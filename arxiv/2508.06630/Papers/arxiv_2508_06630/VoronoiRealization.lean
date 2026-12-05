module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Stadler, Gonzalo G. De Diego, "A note
   on generating Voronoi cells with a given size distribution", arXiv:2508.06630,
   https://arxiv.org/abs/2508.06630v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiconformal.SphericalRing
public import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2508_06630.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Planar Euclidean Voronoi Tessellations and Subdomain Scale Mixing

Formalization of planar Voronoi geometry, mean cell area laws, area-fraction subdomain partitions,
expected point-count mixture identities, equal-area grid mixing, permutation invariance, and the
$20 \times 20 = 400$-cell realization from Sections 1 and 4 of Georg Stadler
and Gonzalo G. De Diego, *"A note on generating Voronoi cells with a given size distribution"*,
`arXiv:2508.06630v1`, under standard Lean axioms, using canonical carriers
`MeasureTheory.voronoiCellIn`, `Metric.voronoiCell`, `Metric.planarRect`, and
`Convexity.StdSimplex` (`dist_le_dist_iff_inner`, `voronoiCellIn_two_sites_witness`,
`isAreaFractionPartition_rectStripSubdomain`, `isAreaFractionPartition_example1_grid`).
-/

public section

namespace Papers.arxiv_2508_06630

open MeasureTheory Convexity
open scoped RealInnerProductSpace

private theorem stdSimplex_pos {K : ℕ} (α : StdSimplex ℝ (Fin K)) : 0 < K := by
  by_contra h
  have hK0 : K = 0 := Nat.eq_zero_of_not_pos h; subst hK0
  exact one_ne_zero (α.total.symm.trans (by simp [Finsupp.sum_fintype]))

private theorem stdSimplex_sum_weights {K : ℕ} (α : StdSimplex ℝ (Fin K)) :
    ∑ i : Fin K, α.weights i = 1 :=
  (Finsupp.sum_fintype α.weights (fun _ r ↦ r) (fun _ ↦ rfl)).symm.trans α.total

private theorem planarIcc_eq_preimage (x₀ x₁ y₀ y₁ : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc x₀ x₁ ∧ x 1 ∈ Set.Icc y₀ y₁} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Set.Icc ![x₀, y₀] ![x₁, y₁] := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply,
    Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto

private theorem volume_planarIcc (x₀ x₁ y₀ y₁ : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc x₀ x₁ ∧ x 1 ∈ Set.Icc y₀ y₁} =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [planarIcc_eq_preimage, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_two]; simp

private theorem sum_volumeReal_eq_of_cover {K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))} (hmeas : ∀ i, MeasurableSet (Ωsub i))
    (hcov : (⋃ i : Fin K, Ωsub i) = Ω)
    (hpw : Pairwise fun i j ↦ AEDisjoint volume (Ωsub i) (Ωsub j)) (hfin : volume Ω ≠ ⊤) :
    ∑ i : Fin K, volume.real (Ωsub i) = volume.real Ω := by
  have hfin_s : ∀ i ∈ (Finset.univ : Finset (Fin K)), volume (Ωsub i) ≠ ⊤ := fun i _ ↦
    ne_top_of_le_ne_top hfin (measure_mono (hcov ▸ Set.subset_iUnion Ωsub i))
  rw [← measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ hpw hij)
      (fun i _ ↦ (hmeas i).nullMeasurableSet) hfin_s,
    show (⋃ i ∈ (Finset.univ : Finset (Fin K)), Ωsub i) = Ω by simpa using hcov]

private theorem fin_prefix_cover {K : ℕ} (hK : 0 < K) {u : Fin K → ℝ} {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ ∑ i : Fin K, u i) :
    ∃ i : Fin K, ∑ j ∈ Finset.Iio i, u j ≤ z ∧ z ≤ ∑ j ∈ Finset.Iic i, u j := by
  let S : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ z ≤ ∑ j ∈ Finset.Iic i, u j
  have hlast : (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show Finset.Iic (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K) = Finset.univ from by
      ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega]; exact hz1
  let i : Fin K := S.min' ⟨_, hlast⟩
  refine ⟨i, ?_, (Finset.mem_filter.mp (S.min'_mem ⟨_, hlast⟩)).2⟩
  by_cases hi0 : i.val = 0
  · rw [show Finset.Iio i = ∅ from by
      ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]; omega,
      Finset.sum_empty]; exact hz0
  · let p : Fin K := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hnot : p ∉ S := fun hm ↦ not_lt.mpr (S.min'_le p hm) (by simp only [Fin.lt_def, p]; omega)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    rw [show Finset.Iic p = Finset.Iio i from by
      ext j; simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def, p]; omega] at hnot
    exact hnot.le

/-! ### Section 1: Planar Euclidean Voronoi Cells and Mean Cell Area -/

/-- `voronoiCellIn Ω P p` equals `Ω ∩ Metric.voronoiCell (P : Set _) p`. -/
theorem voronoiCellIn_eq_inter_voronoiCell (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    voronoiCellIn Ω P p = Ω ∩ Metric.voronoiCell (P : Set (EuclideanSpace ℝ (Fin 2))) p := by
  ext x; simp only [mem_voronoiCellIn_iff, Set.mem_inter_iff, Metric.mem_voronoiCell_iff,
    Finset.mem_coe]
/-- Half-space characterization of Voronoi dominance in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_le_dist_iff_inner {x p q : EuclideanSpace ℝ (Fin 2)} :
    dist x p ≤ dist x q ↔ 2 * @inner ℝ _ _ x (q - p) ≤ ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
  rw [Metric.dist_le_dist_iff_mem_bisectorHalfSpace, Metric.mem_bisectorHalfSpace_iff]
/-- Every Euclidean Voronoi cell inside a convex planar domain `Ω` is convex. -/
theorem convex_voronoiCellIn {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Convex ℝ Ω)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (voronoiCellIn Ω P p) :=
  voronoiCellIn_eq_inter_voronoiCell Ω P p ▸ hΩ.inter (Metric.convex_voronoiCell (P : Set _) p)
/-- Two Voronoi cells of distinct sites `p ≠ q` in `P` have intersection of volume zero. -/
theorem volume_inter_voronoiCellIn_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    volume (voronoiCellIn Ω P p ∩ voronoiCellIn Ω P q) = 0 :=
  measure_mono_null (fun _ ⟨hxp, hxq⟩ ↦
    le_antisymm ((mem_voronoiCellIn_iff.mp hxp).2 q hq) ((mem_voronoiCellIn_iff.mp hxq).2 p hp))
    (volume_bisector_euclidean_eq_zero hpq)
/-- Voronoi cells of sites in `P` are pairwise almost everywhere disjoint under Lebesgue volume. -/
theorem aeDisjoint_voronoiCellIn (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P : Set (EuclideanSpace ℝ (Fin 2))).Pairwise
      (Function.onFun (AEDisjoint volume) (voronoiCellIn Ω P)) :=
  fun _ hp _ hq hpq ↦ volume_inter_voronoiCellIn_eq_zero hp hq hpq

/-- Additivity of planar Lebesgue measure across the Voronoi tessellation of `Ω`. -/
theorem sum_volume_voronoiCellIn {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    ∑ p ∈ P, volume (voronoiCellIn Ω P p) = volume Ω := by
  rw [← measure_biUnion_finset₀ (aeDisjoint_voronoiCellIn Ω P)
      (fun p _ ↦ (measurableSet_voronoiCellIn hΩ P p).nullMeasurableSet),
    biUnion_voronoiCellIn Ω hP]

/-- Additivity of real-valued area across the Voronoi tessellation of a finite-area `Ω`. -/
theorem sum_volumeReal_voronoiCellIn {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    ∑ p ∈ P, volume.real (voronoiCellIn Ω P p) = volume.real Ω := by
  have hfin_c : ∀ p ∈ P, volume (voronoiCellIn Ω P p) ≠ ⊤ :=
    fun p _ ↦ ne_top_of_le_ne_top hfin (measure_mono (voronoiCellIn_subset Ω P p))
  rw [← measureReal_biUnion_finset₀ (aeDisjoint_voronoiCellIn Ω P)
      (fun p _ ↦ (measurableSet_voronoiCellIn hΩ P p).nullMeasurableSet) hfin_c,
    biUnion_voronoiCellIn Ω hP]

/-- Empirical mean Voronoi cell area over `P` in `Ω` equals `volume.real Ω / P.card`. -/
theorem mean_volumeReal_voronoiCellIn {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    (∑ p ∈ P, volume.real (voronoiCellIn Ω P p)) / (P.card : ℝ) =
      volume.real Ω / (P.card : ℝ) := by rw [sum_volumeReal_voronoiCellIn hΩ hfin hP]
/-- Unit-density mean cell area: `P.card` points in area `P.card` have mean area `1`. -/
theorem mean_volumeReal_voronoiCellIn_unit_density {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (harea : volume.real Ω = (P.card : ℝ)) :
    (∑ p ∈ P, volume.real (voronoiCellIn Ω P p)) / (P.card : ℝ) = 1 := by
  rw [mean_volumeReal_voronoiCellIn hΩ hfin hP, harea]
  exact div_self (Nat.cast_ne_zero.mpr hP.card_pos.ne')
/-- Scaled-density mean cell area: `P.card` points in area `s * P.card` have mean area `s`. -/
theorem mean_volumeReal_voronoiCellIn_of_scale {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) {s : ℝ} (harea : volume.real Ω = s * (P.card : ℝ)) :
    (∑ p ∈ P, volume.real (voronoiCellIn Ω P p)) / (P.card : ℝ) = s := by
  rw [mean_volumeReal_voronoiCellIn hΩ hfin hP, harea]
  exact mul_div_cancel_right₀ s (Nat.cast_ne_zero.mpr hP.card_pos.ne')
/-- Point-density mean cell area: `N / s` points in area `N > 0` (`s > 0`) have mean area `s`. -/
theorem mean_volumeReal_voronoiCellIn_of_pointCount {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) {N s : ℝ} (hN : 0 < N) (hs : 0 < s) (harea : volume.real Ω = N)
    (hcard : (P.card : ℝ) = N / s) :
    (∑ p ∈ P, volume.real (voronoiCellIn Ω P p)) / (P.card : ℝ) = s := by
  apply mean_volumeReal_voronoiCellIn_of_scale hΩ hfin hP; rw [harea, hcard]; field_simp [hs.ne',
    hN.ne']

/-- Concrete non-degenerate two-site Voronoi witness on `Metric.planarRect 2 1`. -/
theorem voronoiCellIn_two_sites_witness :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 1 / 2]
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
    p₀ ≠ p₁ ∧ voronoiCellIn (Metric.planarRect 2 1) P p₀ = Metric.planarRect 1 1 ∧
      voronoiCellIn (Metric.planarRect 2 1) P p₁ =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 1 2 ∧ x 1 ∈ Set.Icc 0 1} ∧
      volume.real (voronoiCellIn (Metric.planarRect 2 1) P p₀) = 1 ∧
      volume.real (voronoiCellIn (Metric.planarRect 2 1) P p₁) = 1 := by
  intro p₀ p₁ P
  have hne : p₀ ≠ p₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [p₀, p₁, Matrix.cons_val_zero] at h0; norm_num at h0
  have hbis : ∀ x : EuclideanSpace ℝ (Fin 2),
      (dist x p₀ ≤ dist x p₁ ↔ x 0 ≤ 1) ∧ (dist x p₁ ≤ dist x p₀ ↔ 1 ≤ x 0) := fun x ↦ by
    have hin : 2 * @inner ℝ _ _ x (p₁ - p₀) = 2 * x 0 ∧ ‖p₁‖ ^ 2 - ‖p₀‖ ^ 2 = 2 := by
      rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, p₀, p₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; constructor <;> ring
    rw [dist_le_dist_iff_inner, dist_le_dist_iff_inner, ← neg_sub p₁ p₀, inner_neg_right, mul_neg,
      hin.1, hin.2, show ‖p₀‖ ^ 2 - ‖p₁‖ ^ 2 = -2 by linarith [hin.2]]
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  have hcell₀ : voronoiCellIn (Metric.planarRect 2 1) P p₀ = Metric.planarRect 1 1 := by
    ext x; simp only [mem_voronoiCellIn_iff, Metric.mem_planarRect_iff, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and, (hbis x).1,
      Set.mem_Icc, P]
    exact ⟨fun ⟨⟨⟨hx0, _⟩, hy⟩, hle⟩ ↦ ⟨⟨hx0, hle⟩, hy⟩,
      fun ⟨⟨hx0, hx1⟩, hy⟩ ↦ ⟨⟨⟨hx0, by linarith⟩, hy⟩, hx1⟩⟩
  have hcell₁ : voronoiCellIn (Metric.planarRect 2 1) P p₁ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 1 2 ∧ x 1 ∈ Set.Icc 0 1} := by
    ext x; simp only [mem_voronoiCellIn_iff, Metric.mem_planarRect_iff, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, and_true, (hbis x).2,
      Set.mem_ofPred_eq, Set.mem_Icc, P]
    exact ⟨fun ⟨⟨⟨_, hx2⟩, hy⟩, hge⟩ ↦ ⟨⟨hge, hx2⟩, hy⟩,
      fun ⟨⟨hge, hx2⟩, hy⟩ ↦ ⟨⟨⟨by linarith, hx2⟩, hy⟩, hge⟩⟩
  refine ⟨hne, hcell₀, hcell₁, ?_, ?_⟩
  · rw [hcell₀, Metric.planarRect_def, measureReal_def, volume_planarIcc]; norm_num
  · rw [hcell₁, measureReal_def, volume_planarIcc]; norm_num

/-! ### Section 2: Planar Rectangles, Area-Fraction Partitions, and Mixture Realization -/

/-- Closed axis-aligned planar rectangle `[x₀, x₁] × [y₀, y₁]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarBox (x₀ x₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc x₀ x₁ ∧ x 1 ∈ Set.Icc y₀ y₁}
/-- Unfolding equation for `planarBox`. -/
theorem planarBox_def (x₀ x₁ y₀ y₁ : ℝ) :
    planarBox x₀ x₁ y₀ y₁ = {x | x 0 ∈ Set.Icc x₀ x₁ ∧ x 1 ∈ Set.Icc y₀ y₁} := by rfl
/-- Membership characterization for `planarBox`. -/
@[simp, grind =]
theorem mem_planarBox_iff {x₀ x₁ y₀ y₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarBox x₀ x₁ y₀ y₁ ↔ x 0 ∈ Set.Icc x₀ x₁ ∧ x 1 ∈ Set.Icc y₀ y₁ := by exact Iff.rfl
/-- Compatibility between `planarBox 0 W 0 H` and `Metric.planarRect W H`. -/
theorem planarBox_zero_eq_planarRect (W H : ℝ) : planarBox 0 W 0 H = Metric.planarRect W H := by
  rw [planarBox_def, Metric.planarRect_def]
/-- Every closed axis-aligned planar box is Borel measurable. -/
theorem measurableSet_planarBox (x₀ x₁ y₀ y₁ : ℝ) : MeasurableSet (planarBox x₀ x₁ y₀ y₁) :=
  planarBox_def x₀ x₁ y₀ y₁ ▸ (planarIcc_eq_preimage x₀ x₁ y₀ y₁).symm ▸
    measurableSet_Icc.preimage (MeasurableEquiv.measurable _)
/-- Exact Lebesgue measure of a closed planar box `[x₀, x₁] × [y₀, y₁]`. -/
theorem volume_planarBox (x₀ x₁ y₀ y₁ : ℝ) :
    volume (planarBox x₀ x₁ y₀ y₁) = ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) :=
  planarBox_def x₀ x₁ y₀ y₁ ▸ volume_planarIcc x₀ x₁ y₀ y₁
/-- Every closed axis-aligned planar box has finite Lebesgue measure. -/
theorem volume_planarBox_ne_top (x₀ x₁ y₀ y₁ : ℝ) : volume (planarBox x₀ x₁ y₀ y₁) ≠ ⊤ :=
  volume_planarBox x₀ x₁ y₀ y₁ ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
/-- Exact real-valued area of a nonempty closed planar box `[x₀, x₁] × [y₀, y₁]`. -/
theorem volumeReal_planarBox {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    volume.real (planarBox x₀ x₁ y₀ y₁) = (x₁ - x₀) * (y₁ - y₀) := by
  rw [measureReal_def, volume_planarBox, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx), ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]

private theorem planarBox_inter (x₀ x₁ y₀ y₁ x₂ x₃ y₂ y₃ : ℝ) :
    planarBox x₀ x₁ y₀ y₁ ∩ planarBox x₂ x₃ y₂ y₃ =
      planarBox (max x₀ x₂) (min x₁ x₃) (max y₀ y₂) (min y₁ y₃) := by
  ext x; simp only [Set.mem_inter_iff, mem_planarBox_iff, Set.mem_Icc, max_le_iff, le_min_iff]
  tauto
/-- Two planar boxes overlapping horizontally at most at an endpoint have intersection measure 0. -/
theorem volume_planarBox_inter_eq_zero_of_le_left {x₀ x₁ y₀ y₁ x₂ x₃ y₂ y₃ : ℝ} (hle : x₁ ≤ x₂) :
    volume (planarBox x₀ x₁ y₀ y₁ ∩ planarBox x₂ x₃ y₂ y₃) = 0 := by
  rw [planarBox_inter, volume_planarBox,
    ENNReal.ofReal_of_nonpos (by linarith [min_le_left x₁ x₃, le_max_right x₀ x₂]), zero_mul]
/-- Two planar boxes overlapping vertically at most at an endpoint have intersection measure 0. -/
theorem volume_planarBox_inter_eq_zero_of_le_right {x₀ x₁ y₀ y₁ x₂ x₃ y₂ y₃ : ℝ} (hle : y₁ ≤ y₂) :
    volume (planarBox x₀ x₁ y₀ y₁ ∩ planarBox x₂ x₃ y₂ y₃) = 0 := by
  rw [planarBox_inter, volume_planarBox]
  have hsub : min y₁ y₃ - max y₀ y₂ ≤ 0 := by linarith [min_le_left y₁ y₃, le_max_right y₀ y₂]
  rw [ENNReal.ofReal_of_nonpos hsub, mul_zero]

/-- Every closed planar rectangle `Metric.planarRect W H` is Borel measurable. -/
theorem measurableSet_planarRect (W H : ℝ) : MeasurableSet (Metric.planarRect W H) :=
  planarBox_zero_eq_planarRect W H ▸ measurableSet_planarBox 0 W 0 H
/-- Every closed planar rectangle `Metric.planarRect W H` has finite Lebesgue measure. -/
theorem volume_planarRect_ne_top (W H : ℝ) : volume (Metric.planarRect W H) ≠ ⊤ :=
  planarBox_zero_eq_planarRect W H ▸ volume_planarBox_ne_top 0 W 0 H
/-- For `0 ≤ W` and `0 ≤ H`, `Metric.planarRect W H` has real area `W * H`. -/
theorem volumeReal_planarRect {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) :
    volume.real (Metric.planarRect W H) = W * H := by
  rw [← planarBox_zero_eq_planarRect, volumeReal_planarBox hW hH, sub_zero, sub_zero]
/-- For `0 < W` and `0 < H`, `Metric.planarRect W H` has strictly positive area. -/
theorem volumeReal_planarRect_pos {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    0 < volume.real (Metric.planarRect W H) := by
  rw [volumeReal_planarRect hW.le hH.le]; exact mul_pos hW hH

/-- Measurable, almost-everywhere disjoint partition of `Ω` matching `α : StdSimplex ℝ (Fin K)`. -/
def IsAreaFractionPartition {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α : StdSimplex ℝ (Fin K)) (Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ i, MeasurableSet (Ωsub i)) ∧ (⋃ i : Fin K, Ωsub i) = Ω ∧
    (Pairwise fun i j ↦ AEDisjoint volume (Ωsub i) (Ωsub j)) ∧
    (∀ i : Fin K, volume.real (Ωsub i) = α.weights i * volume.real Ω)
/-- Unfolding equation for `IsAreaFractionPartition`. -/
theorem isAreaFractionPartition_def {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (α : StdSimplex ℝ (Fin K)) (Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))) :
    IsAreaFractionPartition Ω α Ωsub = ((∀ i, MeasurableSet (Ωsub i)) ∧
      (⋃ i : Fin K, Ωsub i) = Ω ∧ (Pairwise fun i j ↦ AEDisjoint volume (Ωsub i) (Ωsub j)) ∧
      (∀ i : Fin K, volume.real (Ωsub i) = α.weights i * volume.real Ω)) := by rfl
/-- Characterization of `IsAreaFractionPartition`. -/
@[simp, grind =]
theorem isAreaFractionPartition_iff {K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {α : StdSimplex ℝ (Fin K)} {Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))} :
    IsAreaFractionPartition Ω α Ωsub ↔ (∀ i, MeasurableSet (Ωsub i)) ∧
      (⋃ i : Fin K, Ωsub i) = Ω ∧ (Pairwise fun i j ↦ AEDisjoint volume (Ωsub i) (Ωsub j)) ∧
      (∀ i : Fin K, volume.real (Ωsub i) = α.weights i * volume.real Ω) := by exact Iff.rfl
section AreaFractionAccessors
variable {K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} {α : StdSimplex ℝ (Fin K)}
  {Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
/-- Each piece of an area-fraction partition is measurable. -/
theorem IsAreaFractionPartition.measurableSet (hpart : IsAreaFractionPartition Ω α Ωsub)
    (i : Fin K) : MeasurableSet (Ωsub i) := hpart.1 i
/-- The union of all pieces of an area-fraction partition equals `Ω`. -/
theorem IsAreaFractionPartition.iUnion_eq (hpart : IsAreaFractionPartition Ω α Ωsub) :
    (⋃ i : Fin K, Ωsub i) = Ω := hpart.2.1
/-- Distinct pieces of an area-fraction partition are almost everywhere disjoint. -/
theorem IsAreaFractionPartition.pairwise_aedisjoint (hpart : IsAreaFractionPartition Ω α Ωsub) :
    Pairwise fun i j ↦ AEDisjoint volume (Ωsub i) (Ωsub j) := hpart.2.2.1
/-- Each piece `Ωsub i` has real area `α.weights i * volume.real Ω`. -/
theorem IsAreaFractionPartition.volumeReal_eq (hpart : IsAreaFractionPartition Ω α Ωsub)
    (i : Fin K) : volume.real (Ωsub i) = α.weights i * volume.real Ω := hpart.2.2.2 i
/-- Ratio form: for `0 < volume.real Ω`, `volume.real (Ωsub i) / volume.real Ω = α.weights i`. -/
theorem IsAreaFractionPartition.volumeReal_div_eq (hpart : IsAreaFractionPartition Ω α Ωsub)
    (hpos : 0 < volume.real Ω) (i : Fin K) :
    volume.real (Ωsub i) / volume.real Ω = α.weights i := by
  rw [hpart.volumeReal_eq i, mul_div_cancel_right₀ _ hpos.ne']
/-- Sum of piece areas in an area-fraction partition of a finite-area domain equals `Ω`'s area. -/
theorem IsAreaFractionPartition.sum_volumeReal (hpart : IsAreaFractionPartition Ω α Ωsub)
    (hfin : volume Ω ≠ ⊤) : ∑ i : Fin K, volume.real (Ωsub i) = volume.real Ω :=
  sum_volumeReal_eq_of_cover hpart.measurableSet hpart.iUnion_eq hpart.pairwise_aedisjoint hfin
end AreaFractionAccessors

/-- Any measurable, pairwise a.e.-disjoint cover `Ωsub` of a finite positive-area domain `Ω`
constructs `α : StdSimplex ℝ (Fin K)` with `IsAreaFractionPartition Ω α Ωsub`. -/
theorem exists_stdSimplex_of_partition {K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))} (hmeas : ∀ i, MeasurableSet (Ωsub i))
    (hcov : (⋃ i : Fin K, Ωsub i) = Ω)
    (hpw : Pairwise fun i j ↦ AEDisjoint volume (Ωsub i) (Ωsub j)) (hfin : volume Ω ≠ ⊤)
    (hpos : 0 < volume.real Ω) :
    ∃ α : StdSimplex ℝ (Fin K), IsAreaFractionPartition Ω α Ωsub := by
  have hsum := sum_volumeReal_eq_of_cover hmeas hcov hpw hfin
  refine ⟨⟨Finsupp.equivFunOnFinite.symm fun i ↦ volume.real (Ωsub i) / volume.real Ω,
    fun i ↦ div_nonneg measureReal_nonneg hpos.le, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      change ∑ i : Fin K, volume.real (Ωsub i) / volume.real Ω = 1
      rw [← Finset.sum_div, hsum, div_self hpos.ne']⟩,
    hmeas, hcov, hpw, fun i ↦ ?_⟩
  change volume.real (Ωsub i) = (volume.real (Ωsub i) / volume.real Ω) * volume.real Ω
  exact (div_mul_cancel₀ _ hpos.ne').symm

/-- Vertical strip realization of `α : StdSimplex ℝ (Fin K)` on `Metric.planarRect W H`. -/
def rectStripSubdomain {K : ℕ} (W H : ℝ) (α : StdSimplex ℝ (Fin K)) (i : Fin K) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  planarBox (W * ∑ j ∈ Finset.Iio i, α.weights j) (W * ∑ j ∈ Finset.Iic i, α.weights j) 0 H
/-- Unfolding equation for `rectStripSubdomain`. -/
theorem rectStripSubdomain_def {K : ℕ} (W H : ℝ) (α : StdSimplex ℝ (Fin K)) (i : Fin K) :
    rectStripSubdomain W H α i = planarBox (W * ∑ j ∈ Finset.Iio i, α.weights j)
      (W * ∑ j ∈ Finset.Iic i, α.weights j) 0 H := by rfl

/-- Every `α : StdSimplex ℝ (Fin K)` is realized on `Metric.planarRect W H` (`0 < W`, `0 < H`)
by `rectStripSubdomain W H α`. -/
theorem isAreaFractionPartition_rectStripSubdomain {K : ℕ}
    {W H : ℝ} (hW : 0 < W) (hH : 0 < H) (α : StdSimplex ℝ (Fin K)) :
    IsAreaFractionPartition (Metric.planarRect W H) α (rectStripSubdomain W H α) := by
  have hsum1 : ∑ j : Fin K, α.weights j = 1 := stdSimplex_sum_weights α
  refine ⟨fun i ↦ measurableSet_planarBox _ _ 0 H, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [rectStripSubdomain_def, mem_planarBox_iff] at hx; rw [Metric.mem_planarRect_iff]
      have hle1 : ∑ j ∈ Finset.Iic i, α.weights j ≤ 1 := hsum1 ▸
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ α.nonneg j
      exact ⟨⟨le_trans (mul_nonneg hW.le (Finset.sum_nonneg fun j _ ↦ α.nonneg j)) hx.1.1,
        le_trans hx.1.2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 hW.le)⟩,
        hx.2⟩
    · rw [Metric.mem_planarRect_iff] at hx
      obtain ⟨i, hi_lo, hi_up⟩ := fin_prefix_cover (stdSimplex_pos α)
        (u := fun j ↦ W * α.weights j) hx.1.1
        (by rw [← Finset.mul_sum, hsum1, mul_one]; exact hx.1.2)
      simp_rw [← Finset.mul_sum] at hi_lo hi_up
      exact Set.mem_iUnion.mpr ⟨i, ⟨⟨hi_lo, hi_up⟩, hx.2⟩⟩
  · have hlt_disj : ∀ {a b : Fin K}, a < b → AEDisjoint volume
        (rectStripSubdomain W H α a) (rectStripSubdomain W H α b) := fun {a b} hab ↦
      volume_planarBox_inter_eq_zero_of_le_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hk ↦ Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hab))
          fun k _ _ ↦ α.nonneg k) hW.le)
    intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hlt_disj hlt
    · exact (hlt_disj hlt).symm
  · intro i
    have hxle : W * ∑ j ∈ Finset.Iio i, α.weights j ≤ W * ∑ j ∈ Finset.Iic i, α.weights j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.Iio_subset_Iic_self
        fun j _ _ ↦ α.nonneg j) hW.le
    have hdiff : (∑ j ∈ Finset.Iic i, α.weights j) - (∑ j ∈ Finset.Iio i, α.weights j) =
        α.weights i := by
      rw [show Finset.Iic i = insert i (Finset.Iio i) from by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt,
        Finset.sum_insert Finset.notMem_Iio_self, add_sub_cancel_right]
    rw [rectStripSubdomain_def, volumeReal_planarBox hxle hH.le, ← mul_sub, hdiff, sub_zero,
      volumeReal_planarRect hW.le hH.le]; ring

/-- Expected number of seed points drawn in `Ωsub i` inside `Ω` at average area scale `s i`. -/
noncomputable def subdomainExpectedPoints {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (s : Fin K → ℝ) (Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))) (i : Fin K) : ℝ :=
  volume.real (Ω ∩ Ωsub i) / s i
/-- Unfolding equation for `subdomainExpectedPoints`. -/
theorem subdomainExpectedPoints_def {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (s : Fin K → ℝ) (Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))) (i : Fin K) :
    subdomainExpectedPoints Ω s Ωsub i = volume.real (Ω ∩ Ωsub i) / s i := by rfl
/-- When `Ωsub i ⊆ Ω`, `subdomainExpectedPoints` simplifies to `volume.real (Ωsub i) / s i`. -/
theorem subdomainExpectedPoints_eq_div_of_subset {K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (s : Fin K → ℝ) {Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))} {i : Fin K}
    (hsub : Ωsub i ⊆ Ω) : subdomainExpectedPoints Ω s Ωsub i = volume.real (Ωsub i) / s i := by
  rw [subdomainExpectedPoints_def, Set.inter_eq_self_of_subset_right hsub]
section ExpectedPointsMixture
variable {K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} {α : StdSimplex ℝ (Fin K)}
  {Ωsub : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
/-- In an area-fraction partition, `subdomainExpectedPoints / volume.real Ω = α.weights i / s i`. -/
theorem subdomainExpectedPoints_div_volumeReal (hpart : IsAreaFractionPartition Ω α Ωsub)
    (hpos : 0 < volume.real Ω) (s : Fin K → ℝ) (i : Fin K) :
    subdomainExpectedPoints Ω s Ωsub i / volume.real Ω = α.weights i / s i := by
  rw [subdomainExpectedPoints_eq_div_of_subset s (hpart.iUnion_eq ▸ Set.subset_iUnion Ωsub i),
    div_right_comm, hpart.volumeReal_div_eq hpos i]
/-- Total expected point density across all subdomains equals `∑ i, α.weights i / s i`. -/
theorem sum_subdomainExpectedPoints_div_volumeReal (hpart : IsAreaFractionPartition Ω α Ωsub)
    (hpos : 0 < volume.real Ω) (s : Fin K → ℝ) :
    (∑ i : Fin K, subdomainExpectedPoints Ω s Ωsub i) / volume.real Ω =
      ∑ i : Fin K, α.weights i / s i := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ subdomainExpectedPoints_div_volumeReal hpart hpos s i
/-- Weighting `scaledVoronoiGammaPDF` by expected point densities recovers
`voronoiMixtureDensity`. -/
theorem sum_subdomainExpectedPoints_div_mul_scaledVoronoiGammaPDF
    (hpart : IsAreaFractionPartition Ω α Ωsub) (hpos : 0 < volume.real Ω) (a b : ℝ)
    (s : Fin K → ℝ) (y : ℝ) :
    ∑ i : Fin K, (subdomainExpectedPoints Ω s Ωsub i / volume.real Ω) *
        scaledVoronoiGammaPDF a b (s i) y = voronoiMixtureDensity a b s α y := by
  rw [voronoiMixtureDensity_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [subdomainExpectedPoints_div_volumeReal hpart hpos s i]
end ExpectedPointsMixture

/-! ### Section 3: Equal-Area Grid Mixing, Shuffling Invariance, and 400-Cell Example 1 -/

/-- Measurable, almost-everywhere disjoint `M`-cell partition of `Ω` into equal-area cells. -/
def IsEqualAreaGrid {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ m, MeasurableSet (cell m)) ∧ (⋃ m : Fin M, cell m) = Ω ∧
    (Pairwise fun m₁ m₂ ↦ AEDisjoint volume (cell m₁) (cell m₂)) ∧
    (∀ m : Fin M, volume.real (cell m) = volume.real Ω / (M : ℝ))
/-- Unfolding equation for `IsEqualAreaGrid`. -/
theorem isEqualAreaGrid_def {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))) :
    IsEqualAreaGrid Ω cell = ((∀ m, MeasurableSet (cell m)) ∧ (⋃ m : Fin M, cell m) = Ω ∧
      (Pairwise fun m₁ m₂ ↦ AEDisjoint volume (cell m₁) (cell m₂)) ∧
      (∀ m : Fin M, volume.real (cell m) = volume.real Ω / (M : ℝ))) := by rfl
/-- Characterization of `IsEqualAreaGrid`. -/
@[simp, grind =]
theorem isEqualAreaGrid_iff {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))} :
    IsEqualAreaGrid Ω cell ↔ (∀ m, MeasurableSet (cell m)) ∧ (⋃ m : Fin M, cell m) = Ω ∧
      (Pairwise fun m₁ m₂ ↦ AEDisjoint volume (cell m₁) (cell m₂)) ∧
      (∀ m : Fin M, volume.real (cell m) = volume.real Ω / (M : ℝ)) := by exact Iff.rfl
section EqualAreaGridAccessors
variable {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
  {cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))}
/-- Each cell of an equal-area grid is measurable. -/
theorem IsEqualAreaGrid.measurableSet (hgrid : IsEqualAreaGrid Ω cell) (m : Fin M) :
    MeasurableSet (cell m) := hgrid.1 m
/-- The union of all cells in an equal-area grid equals `Ω`. -/
theorem IsEqualAreaGrid.iUnion_eq (hgrid : IsEqualAreaGrid Ω cell) :
    (⋃ m : Fin M, cell m) = Ω := hgrid.2.1
/-- Distinct cells of an equal-area grid are almost everywhere disjoint. -/
theorem IsEqualAreaGrid.pairwise_aedisjoint (hgrid : IsEqualAreaGrid Ω cell) :
    Pairwise fun m₁ m₂ ↦ AEDisjoint volume (cell m₁) (cell m₂) := hgrid.2.2.1
/-- Each cell of an equal-area grid has area `volume.real Ω / M`. -/
theorem IsEqualAreaGrid.volumeReal_eq (hgrid : IsEqualAreaGrid Ω cell) (m : Fin M) :
    volume.real (cell m) = volume.real Ω / (M : ℝ) := hgrid.2.2.2 m
end EqualAreaGridAccessors

/-- Aggregated subdomain assigned to scale index `i : Fin K` under `assign : Fin M → Fin K`. -/
def assignedScaleRegion {M K : ℕ} (cell : Fin M → Set (EuclideanSpace ℝ (Fin 2)))
    (assign : Fin M → Fin K) (i : Fin K) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ m ∈ Finset.univ.filter (fun m ↦ assign m = i), cell m
/-- Unfolding equation for `assignedScaleRegion`. -/
theorem assignedScaleRegion_def {M K : ℕ} (cell : Fin M → Set (EuclideanSpace ℝ (Fin 2)))
    (assign : Fin M → Fin K) (i : Fin K) :
    assignedScaleRegion cell assign i =
      ⋃ m ∈ Finset.univ.filter (fun m ↦ assign m = i), cell m := by rfl
/-- Membership characterization for `assignedScaleRegion`. -/
@[simp, grind =]
theorem mem_assignedScaleRegion_iff {M K : ℕ}
    {cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))} {assign : Fin M → Fin K} {i : Fin K}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ assignedScaleRegion cell assign i ↔ ∃ m : Fin M, assign m = i ∧ x ∈ cell m := by
  simp only [assignedScaleRegion_def, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, exists_prop]
/-- Number of grid cells assigned to scale index `i : Fin K` under `assign : Fin M → Fin K`. -/
def assignedCount {M K : ℕ} (assign : Fin M → Fin K) (i : Fin K) : ℕ :=
  (Finset.univ.filter (fun m ↦ assign m = i)).card
/-- Unfolding equation for `assignedCount`. -/
theorem assignedCount_def {M K : ℕ} (assign : Fin M → Fin K) (i : Fin K) :
    assignedCount assign i = (Finset.univ.filter (fun m ↦ assign m = i)).card := by rfl
/-- The assigned cell counts across all scale indices sum to `M`. -/
theorem sum_assignedCount {M K : ℕ} (assign : Fin M → Fin K) :
    ∑ i : Fin K, assignedCount assign i = M := by
  simp_rw [assignedCount_def]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _), Finset.card_fin]

/-- Simplex of empirical area fractions `(assignedCount assign i : ℝ) / M` for `0 < M`. -/
noncomputable def assignedCountSimplex {M K : ℕ} (hM : 0 < M) (assign : Fin M → Fin K) :
    StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin K ↦ (assignedCount assign i : ℝ) / (M : ℝ)
  nonneg i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ i : Fin K, (assignedCount assign i : ℝ) / (M : ℝ) = 1
    rw [← Finset.sum_div, show (∑ i : Fin K, (assignedCount assign i : ℝ)) = (M : ℝ) from by
      exact_mod_cast sum_assignedCount assign, div_self (Nat.cast_ne_zero.mpr hM.ne')]
/-- Coordinate evaluation of `assignedCountSimplex`. -/
@[simp, grind =]
theorem assignedCountSimplex_weights {M K : ℕ} (hM : 0 < M)
    (assign : Fin M → Fin K) (i : Fin K) :
    (assignedCountSimplex hM assign).weights i = (assignedCount assign i : ℝ) / (M : ℝ) := by rfl

section AssignedRegions
variable {M K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
  {cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))}
/-- Measurability of each aggregated scale region from an equal-area grid. -/
theorem measurableSet_assignedScaleRegion (hgrid : IsEqualAreaGrid Ω cell)
    (assign : Fin M → Fin K) (i : Fin K) : MeasurableSet (assignedScaleRegion cell assign i) :=
  assignedScaleRegion_def cell assign i ▸
    Finset.measurableSet_biUnion _ fun m _ ↦ hgrid.measurableSet m
/-- Covering property of the aggregated scale regions. -/
theorem iUnion_assignedScaleRegion (hgrid : IsEqualAreaGrid Ω cell) (assign : Fin M → Fin K) :
    (⋃ i : Fin K, assignedScaleRegion cell assign i) = Ω := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨m, -, hxm⟩ := mem_assignedScaleRegion_iff.mp hx
    exact hgrid.iUnion_eq ▸ Set.mem_iUnion.mpr ⟨m, hxm⟩
  · obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hgrid.iUnion_eq ▸ hx)
    exact Set.mem_iUnion.mpr ⟨assign m, mem_assignedScaleRegion_iff.mpr ⟨m, rfl, hxm⟩⟩
/-- Distinct aggregated scale regions are pairwise almost everywhere disjoint. -/
theorem pairwise_aeDisjoint_assignedScaleRegion (hgrid : IsEqualAreaGrid Ω cell)
    (assign : Fin M → Fin K) : Pairwise fun i j ↦ AEDisjoint volume
      (assignedScaleRegion cell assign i) (assignedScaleRegion cell assign j) := by
  intro i j hij
  change volume (assignedScaleRegion cell assign i ∩ assignedScaleRegion cell assign j) = 0
  have hinter : assignedScaleRegion cell assign i ∩ assignedScaleRegion cell assign j ⊆
      ⋃ m₁ : Fin M, ⋃ m₂ : Fin M, ⋃ (_ : assign m₁ = i ∧ assign m₂ = j), cell m₁ ∩ cell m₂ := by
    intro x ⟨hx₁, hx₂⟩
    obtain ⟨m₁, hm₁, hx₁⟩ := mem_assignedScaleRegion_iff.mp hx₁
    obtain ⟨m₂, hm₂, hx₂⟩ := mem_assignedScaleRegion_iff.mp hx₂
    exact Set.mem_iUnion.mpr ⟨m₁, Set.mem_iUnion.mpr ⟨m₂,
      Set.mem_iUnion.mpr ⟨⟨hm₁, hm₂⟩, hx₁, hx₂⟩⟩⟩
  refine measure_mono_null hinter (measure_iUnion_null fun m₁ ↦
    measure_iUnion_null fun m₂ ↦ measure_iUnion_null fun h ↦
      hgrid.pairwise_aedisjoint (fun heq ↦ hij (h.1.symm.trans (heq ▸ h.2))))
/-- Exact real-valued area of an aggregated scale region in an equal-area `M`-cell grid. -/
theorem volumeReal_assignedScaleRegion (hgrid : IsEqualAreaGrid Ω cell) (hfin : volume Ω ≠ ⊤)
    (assign : Fin M → Fin K) (i : Fin K) : volume.real (assignedScaleRegion cell assign i) =
      ((assignedCount assign i : ℝ) / (M : ℝ)) * volume.real Ω := by
  let S : Finset (Fin M) := Finset.univ.filter (fun m ↦ assign m = i)
  have hfin_c : ∀ m ∈ S, volume (cell m) ≠ ⊤ := fun m _ ↦
    ne_top_of_le_ne_top hfin (measure_mono (hgrid.iUnion_eq ▸ Set.subset_iUnion cell m))
  rw [assignedScaleRegion_def, measureReal_biUnion_finset₀
    (fun _ _ _ _ hne ↦ hgrid.pairwise_aedisjoint hne)
    (fun m _ ↦ (hgrid.measurableSet m).nullMeasurableSet) hfin_c,
    Finset.sum_congr rfl (fun m _ ↦ hgrid.volumeReal_eq m), Finset.sum_const, nsmul_eq_mul,
    ← assignedCount_def assign i]; ring
end AssignedRegions

/-- Area-fraction realization criterion for an equal-area `M`-cell grid (`0 < M`). -/
theorem isAreaFractionPartition_assignedScaleRegion_iff {M K : ℕ} (_hM : 0 < M)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))}
    (hgrid : IsEqualAreaGrid Ω cell) (assign : Fin M → Fin K) (α : StdSimplex ℝ (Fin K))
    (hfin : volume Ω ≠ ⊤) (hpos : 0 < volume.real Ω) :
    IsAreaFractionPartition Ω α (assignedScaleRegion cell assign) ↔
      ∀ i : Fin K, (assignedCount assign i : ℝ) / (M : ℝ) = α.weights i := by
  refine ⟨fun hpart i ↦ mul_right_cancel₀ hpos.ne'
      ((volumeReal_assignedScaleRegion hgrid hfin assign i).symm.trans (hpart.volumeReal_eq i)),
    fun hcount ↦ ⟨measurableSet_assignedScaleRegion hgrid assign,
      iUnion_assignedScaleRegion hgrid assign,
      pairwise_aeDisjoint_assignedScaleRegion hgrid assign, fun i ↦ ?_⟩⟩
  rw [volumeReal_assignedScaleRegion hgrid hfin assign i, hcount i]

/-- Shuffling invariance of `assignedCount` under any permutation `σ : Fin M ≃ Fin M`. -/
theorem assignedCount_comp_equiv {M K : ℕ} (assign : Fin M → Fin K) (σ : Fin M ≃ Fin M)
    (i : Fin K) : assignedCount (assign ∘ σ) i = assignedCount assign i := by
  rw [assignedCount_def, assignedCount_def]
  have hmap : (Finset.univ.filter (fun m ↦ (assign ∘ σ) m = i)).map σ.toEmbedding =
      Finset.univ.filter (fun m ↦ assign m = i) := by
    ext m; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hm ↦ ⟨σ.symm m, by simp [hm], σ.apply_symm_apply m⟩⟩
  rw [← hmap, Finset.card_map]

/-- Shuffling invariance of area-fraction realization under any permutation `σ : Fin M ≃ Fin M`. -/
theorem isAreaFractionPartition_assignedScaleRegion_comp_equiv {M K : ℕ} (hM : 0 < M)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {cell : Fin M → Set (EuclideanSpace ℝ (Fin 2))}
    (hgrid : IsEqualAreaGrid Ω cell) {assign : Fin M → Fin K} {α : StdSimplex ℝ (Fin K)}
    (hfin : volume Ω ≠ ⊤) (hpos : 0 < volume.real Ω)
    (hpart : IsAreaFractionPartition Ω α (assignedScaleRegion cell assign)) (σ : Fin M ≃ Fin M) :
    IsAreaFractionPartition Ω α (assignedScaleRegion cell (assign ∘ σ)) := by
  rw [isAreaFractionPartition_assignedScaleRegion_iff hM hgrid _ α hfin hpos] at hpart ⊢
  intro i; rw [assignedCount_comp_equiv, hpart i]

/-- Explicit `N × N` grid cell on `Metric.planarRect W H` indexed by `m : Fin (N * N)`. -/
noncomputable def gridCell2D (N : ℕ) (W H : ℝ) (m : Fin (N * N)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  planarBox ((m.val % N : ℕ) * (W / N)) (((m.val % N + 1 : ℕ) : ℝ) * (W / N))
    ((m.val / N : ℕ) * (H / N)) (((m.val / N + 1 : ℕ) : ℝ) * (H / N))
/-- Unfolding equation for `gridCell2D`. -/
theorem gridCell2D_def (N : ℕ) (W H : ℝ) (m : Fin (N * N)) :
    gridCell2D N W H m =
      planarBox ((m.val % N : ℕ) * (W / N)) (((m.val % N + 1 : ℕ) : ℝ) * (W / N))
        ((m.val / N : ℕ) * (H / N)) (((m.val / N + 1 : ℕ) : ℝ) * (H / N)) := by rfl

private theorem fin_grid_interval_cover {N : ℕ} (hN : 0 < N) {L z : ℝ} (hz0 : 0 ≤ z) (hzL : z ≤ L) :
    ∃ k : Fin N, (k.val : ℝ) * (L / N) ≤ z ∧ z ≤ ((k.val + 1 : ℕ) : ℝ) * (L / N) := by
  have hsumL : ∑ _k : Fin N, (L / N) = L := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN.ne')]
  obtain ⟨k, hk_lo, hk_up⟩ := fin_prefix_cover hN hz0 (hsumL.symm ▸ hzL)
  rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul] at hk_lo
  rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul] at hk_up
  exact ⟨k, hk_lo, hk_up⟩

/-- For `N > 0`, `W > 0`, `H > 0`, `gridCell2D N W H` is an equal-area grid on
`Metric.planarRect W H`. -/
theorem isEqualAreaGrid_gridCell2D {N : ℕ} (hN : 0 < N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    IsEqualAreaGrid (Metric.planarRect W H) (gridCell2D N W H) := by
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hWN : 0 ≤ W / N := div_nonneg hW.le (Nat.cast_nonneg N)
  have hHN : 0 ≤ H / N := div_nonneg hH.le (Nat.cast_nonneg N)
  refine ⟨fun m ↦ measurableSet_planarBox _ _ _ _, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm (Set.iUnion_subset fun m x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [gridCell2D_def, mem_planarBox_iff] at hx; rw [Metric.mem_planarRect_iff]
      have hup {k : ℕ} {L : ℝ} (hL : 0 ≤ L) (hk : k < N) : ((k + 1 : ℕ) : ℝ) * (L / N) ≤ L :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (hk : k + 1 ≤ N))
          (div_nonneg hL (Nat.cast_nonneg N))).trans_eq (mul_div_cancel₀ L hNreal)
      exact ⟨⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hWN) hx.1.1,
        hx.1.2.trans (hup hW.le (Nat.mod_lt _ hN))⟩,
        ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hHN) hx.2.1,
        hx.2.2.trans (hup hH.le (Nat.div_lt_of_lt_mul m.isLt))⟩⟩
    · rw [Metric.mem_planarRect_iff] at hx
      obtain ⟨c, hc1, hc2⟩ := fin_grid_interval_cover hN hx.1.1 hx.1.2
      obtain ⟨r, hr1, hr2⟩ := fin_grid_interval_cover hN hx.2.1 hx.2.2
      let m : Fin (N * N) := ⟨r.val * N + c.val, by nlinarith [c.isLt, r.isLt]⟩
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      rw [gridCell2D_def, mem_planarBox_iff, show m.val % N = c.val from
        Nat.mul_add_mod_of_lt c.isLt, show m.val / N = r.val from by
          change (r.val * N + c.val) / N = r.val
          rw [mul_comm r.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt c.isLt, add_zero]]
      exact ⟨⟨hc1, hc2⟩, ⟨hr1, hr2⟩⟩
  · intro m₁ m₂ hm_ne
    have hcoord : m₁.val % N ≠ m₂.val % N ∨ m₁.val / N ≠ m₂.val / N := by
      by_contra h; push Not at h
      exact hm_ne (Fin.ext (by rw [← Nat.div_add_mod m₁.val N, ← Nat.div_add_mod m₂.val N,
        h.1, h.2]))
    rcases hcoord with hmod | hdiv
    · rcases lt_or_gt_of_ne hmod with h | h
      · exact volume_planarBox_inter_eq_zero_of_le_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hWN)
      · exact AEDisjoint.symm (volume_planarBox_inter_eq_zero_of_le_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hWN))
    · rcases lt_or_gt_of_ne hdiv with h | h
      · exact volume_planarBox_inter_eq_zero_of_le_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hHN)
      · exact AEDisjoint.symm (volume_planarBox_inter_eq_zero_of_le_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hHN))
  · intro m
    have hle {k : ℕ} {L : ℝ} (hL : 0 ≤ L) : (k : ℝ) * L ≤ ((k + 1 : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hL
    have hdiff (k : ℕ) (L : ℝ) : ((k + 1 : ℕ) : ℝ) * L - (k : ℝ) * L = L := by push_cast; ring
    rw [gridCell2D_def, volumeReal_planarBox (hle hWN) (hle hHN),
      volumeReal_planarRect hW.le hH.le, hdiff, hdiff]
    push_cast; ring

/-- Explicit assignment of 400 grid cells in Example 1 to the four dyadic scales. -/
def example1GridAssign (m : Fin 400) : Fin 4 :=
  if m.val < 192 then 0 else if m.val < 232 then 1 else if m.val < 290 then 2 else 3
/-- Unfolding equation for `example1GridAssign`. -/
theorem example1GridAssign_def (m : Fin 400) :
    example1GridAssign m =
      if m.val < 192 then 0 else if m.val < 232 then 1 else if m.val < 290 then 2 else 3 := by rfl

private theorem card_ex1 (a b n : ℕ) (hb : b ≤ 400) (hba : b - a = n) (k : Fin 4)
    (hp : ∀ m : Fin 400, example1GridAssign m = k ↔ a ≤ m.val ∧ m.val < b) :
    assignedCount example1GridAssign k = n := by
  have himg : (Finset.univ.filter fun m ↦ example1GridAssign m = k).image Fin.val =
      Finset.Ico a b := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ (hp m).mp hm,
      fun ⟨hax, hxb⟩ ↦ ⟨⟨x, lt_of_lt_of_le hxb hb⟩, (hp _).mpr ⟨hax, hxb⟩, rfl⟩⟩
  rw [assignedCount_def, ← Finset.card_image_of_injective _ Fin.val_injective, himg,
    Nat.card_Ico, hba]

/-- Exact cell counts `(192, 40, 58, 110)` for `example1GridAssign`. -/
theorem assignedCount_example1GridAssign :
    assignedCount example1GridAssign = ![192, 40, 58, 110] := by
  ext i; fin_cases i
  · exact card_ex1 0 192 192 (by norm_num) rfl 0 fun m ↦ by
      rw [example1GridAssign_def]; split_ifs <;> simp <;> omega
  · exact card_ex1 192 232 40 (by norm_num) rfl 1 fun m ↦ by
      rw [example1GridAssign_def]; split_ifs <;> simp <;> omega
  · exact card_ex1 232 290 58 (by norm_num) rfl 2 fun m ↦ by
      rw [example1GridAssign_def]; split_ifs <;> simp <;> omega
  · exact card_ex1 290 400 110 (by norm_num) rfl 3 fun m ↦ by
      rw [example1GridAssign_def]; split_ifs <;> simp <;> omega

/-- End-to-end $20 \times 20 = 400$ equal-area grid realization of `example1ReportedAlpha`
on `Metric.planarRect W H`, invariant under arbitrary grid permutations `σ`. -/
theorem isAreaFractionPartition_example1_grid {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (σ : Fin 400 ≃ Fin 400) :
    IsAreaFractionPartition (Metric.planarRect W H) example1ReportedAlpha
      (assignedScaleRegion (gridCell2D 20 W H) (example1GridAssign ∘ σ)) := by
  have hgrid := isEqualAreaGrid_gridCell2D (by norm_num : 0 < 20) hW hH
  refine isAreaFractionPartition_assignedScaleRegion_comp_equiv (by norm_num : 0 < 400) hgrid
    (volume_planarRect_ne_top W H) (volumeReal_planarRect_pos hW hH) ?_ σ
  rw [isAreaFractionPartition_assignedScaleRegion_iff (by norm_num : 0 < 400) hgrid
    example1GridAssign example1ReportedAlpha (volume_planarRect_ne_top W H)
    (volumeReal_planarRect_pos hW hH)]
  intro i; rw [assignedCount_example1GridAssign, example1ReportedAlpha_weights]
  fin_cases i <;> norm_num

/-- Under the shuffled 400-cell realization of Example 1, expected point densities reproduce
`voronoiMixtureDensity a b example1Scales example1ReportedAlpha y`. -/
theorem sum_subdomainExpectedPoints_example1_grid {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (σ : Fin 400 ≃ Fin 400) (a b y : ℝ) :
    ∑ i : Fin 4,
      (subdomainExpectedPoints (Metric.planarRect W H) example1Scales
          (assignedScaleRegion (gridCell2D 20 W H) (example1GridAssign ∘ σ)) i /
        volume.real (Metric.planarRect W H)) *
      scaledVoronoiGammaPDF a b (example1Scales i) y =
    voronoiMixtureDensity a b example1Scales example1ReportedAlpha y :=
  sum_subdomainExpectedPoints_div_mul_scaledVoronoiGammaPDF
    (isAreaFractionPartition_example1_grid hW hH σ)
    (volumeReal_planarRect_pos hW hH) a b example1Scales y

end Papers.arxiv_2508_06630
