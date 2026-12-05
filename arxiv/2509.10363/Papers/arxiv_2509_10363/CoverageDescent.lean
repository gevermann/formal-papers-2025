module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin David Shaffer, Brooks Kinch,
   Joseph Klobusicky, M. Ani Hsieh, Nathaniel Trask, "Physics-informed sensor coverage through
   structure preserving machine learning", arXiv:2509.10363 (v1),
   https://arxiv.org/abs/2509.10363v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DynamicCoverage
public import Papers.arxiv_2509_10363.GeodesicLloyd

import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Lindelof

/-!
# Model-Relative Coverage Descent, True Coverage Bounds, and Two-Scale Adaptive Placement
Coverage descent under evolving densities, true-coverage and error-bound monotonicity, and the
two-scale adaptive sensor placement loop (`arXiv:2509.10363v1`, §§5.5--5.7, 5.9;
`namespace Papers.arxiv_2509_10363`) under standard Lean axioms.

## Main declarations
* `convexDiscreteLloydStep`, `convexDiscreteLloydIter`, `convexDiscreteLloydIter_mem_domain`,
  `cellCentroid_withDensity_eq_euclideanCentroid`,
  `isDiscreteLloydStep_iff_eq_convexDiscreteLloydStep_of_ae_eq`,
  `isDiscreteLloydStep_iff_eq_convexDiscreteLloydStep`,
  `convexDiscreteLloydStep_injective_of_pos_mass`,
  `convexDiscreteLloydIter_injective_of_pos_mass`,
  `isDiscreteLloydIter_iff_eq_convexDiscreteLloydIter_of_injective`,
  `coverageCost_convexDiscreteLloydIter_le`, `coverageCost_convexDiscreteLloydIter_lt`,
  `geodesicCoverageCost_le_of_isDiscreteLloydIter`,
  `geodesicCoverageCost_lt_of_isDiscreteLloydIter`, `domainGeometryConst`, `lloydEnergyChange`,
  `domainGeometryConst_pos_of_open`, `modelEnergyChange`, `coverageCost_sub_eq_model_add_lloyd`,
  `abs_modelEnergyChange_le`, `model_relative_coverage_strict_decrease`,
  `theorem1_condition_of_suboptimality_buffer`, `exists_convex_importance_update_strict_decrease`,
  `true_coverage_sub_eq_three_term`, `true_coverage_sub_le_lloyd_add_two_mul_error`,
  `true_coverage_strict_decrease`, `prediction_error_bound_strict_decrease`,
  `learnedImportanceField`, `adaptivePlacementOuterStep`, `adaptivePlacementOuterLoop`,
  `adaptivePlacementOuterLoop_mem_domain`, `adaptivePlacementOuterStep_joint_strict_decrease`,
  `adaptivePlacementOuterLoop_strict_decrease`, `exists_planar_closedLoop_descent_witness`

## Source correspondence
`methods.tex` (`arXiv:2509.10363v1`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2509_10363
open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-! ### Section 5.5: Convex Discrete Lloyd Inner Algorithm and Strict Energy Descent -/
section ConvexLloydDefs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  (Ω : Set V) (μ : Measure V) (ρ : V → ℝ) (α : ℝ)
/-- Single inner step of the Euclidean convex-domain discrete Lloyd update. -/
noncomputable def convexDiscreteLloydStep {N : ℕ} (s : Fin N → V) : Fin N → V :=
  relaxedDomainLloydStep Ω (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) α s
lemma convexDiscreteLloydStep_def {N : ℕ} (s : Fin N → V) : convexDiscreteLloydStep Ω μ ρ α s =
    relaxedDomainLloydStep Ω (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) α s := by rfl
@[simp, grind =] lemma convexDiscreteLloydStep_apply {N : ℕ} (s : Fin N → V) (i : Fin N) :
    convexDiscreteLloydStep Ω μ ρ α s i = (1 - α) • s i + α • cellCentroid
      (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) (domainVoronoiCell Ω s i) (s i) := by
  rw [convexDiscreteLloydStep_def, relaxedDomainLloydStep_apply]
/-- `m`-step inner loop of the convex-domain discrete Lloyd algorithm (`DiscreteLloyd`). -/
noncomputable def convexDiscreteLloydIter (m : ℕ) {N : ℕ} (s : Fin N → V) : Fin N → V :=
  (convexDiscreteLloydStep Ω μ ρ α)^[m] s
lemma convexDiscreteLloydIter_def (m : ℕ) {N : ℕ} (s : Fin N → V) :
    convexDiscreteLloydIter Ω μ ρ α m s = (convexDiscreteLloydStep Ω μ ρ α)^[m] s := by rfl
@[simp, grind =] lemma convexDiscreteLloydIter_zero {N : ℕ} (s : Fin N → V) :
    convexDiscreteLloydIter Ω μ ρ α 0 s = s := by rfl
/-- Unfolding `m + 1` inner steps of `convexDiscreteLloydIter` from the right. -/
theorem convexDiscreteLloydIter_succ (m : ℕ) {N : ℕ} (s : Fin N → V) :
    convexDiscreteLloydIter Ω μ ρ α (m + 1) s = convexDiscreteLloydIter Ω μ ρ α m
      (convexDiscreteLloydStep Ω μ ρ α s) := iterate_succ_apply _ m s
end ConvexLloydDefs
section CentroidEquiv
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
/-- On positive-mass measurable regions, `Metric.cellCentroid` equals `euclideanCentroid`. -/
theorem cellCentroid_withDensity_eq_euclideanCentroid {A : Set V} (hA : MeasurableSet A)
    {μ : Measure V} {ρ : V → ℝ} (hρ₀ : ∀ q ∈ A, 0 ≤ ρ q) (hρ : IntegrableOn ρ A μ)
    (hM : 0 < ∫ q in A, ρ q ∂μ) (s₀ : V) :
    cellCentroid (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) A s₀ = euclideanCentroid A μ ρ := by
  have hw := hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h1 := setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun _ : V ↦ (1 : ℝ)) hA
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  have hreal : (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)).real A = ∫ q in A, ρ q ∂μ :=
    h1.trans (setIntegral_congr_fun hA fun q hq ↦ by
      rw [ENNReal.toReal_ofReal (hρ₀ q hq), smul_eq_mul, mul_one])
  have hν_ne : (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) A ≠ 0 := fun h0 ↦
    hM.ne' (hreal.symm.trans (by simp [Measure.real, h0]))
  rw [cellCentroid_of_measure_ne_zero hν_ne, hreal, euclideanCentroid_def,
    (setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top) (fun q : V ↦ q) hA).trans (setIntegral_congr_fun hA fun q hq ↦ by
      rw [ENNReal.toReal_ofReal (hρ₀ q hq)])]

/-- Single-step equivalence between relational Algorithm 5.1 (`IsDiscreteLloydStep`) and
`convexDiscreteLloydStep` on convex open/closed bounded `Ω` when geodesic and lexicographic cells
agree `μ`-a.e. and all cells have positive `ρ`-mass. -/
theorem isDiscreteLloydStep_iff_eq_convexDiscreteLloydStep_of_ae_eq [CompleteSpace V]
    [OpensMeasurableSpace V] [SecondCountableTopology V] {Ω : Set V} (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) {μ : Measure V} {ρ : V → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {N : ℕ} {s s' : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω)
    (hae : ∀ i : Fin N, geodesicVoronoiCell Ω s i =ᵐ[μ] domainVoronoiCell Ω s i)
    (hM : ∀ i : Fin N, 0 < ∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) :
    IsDiscreteLloydStep Ω μ ρ α s s' ↔ s' = convexDiscreteLloydStep Ω μ ρ α s := by
  have hΩ_meas := htop.elim IsOpen.measurableSet IsClosed.measurableSet
  have hM_geo : ∀ i : Fin N, 0 < ∫ q in geodesicVoronoiCell Ω s i, ρ q ∂μ := fun i ↦ by
    rw [setIntegral_congr_set (hae i)]; exact hM i
  rw [isDiscreteLloydStep_iff_of_convex hconv htop hbdd hρ₀ hρ hα hs hM_geo, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hA_sub := domainVoronoiCell_subset_domain Ω s i
  rw [convexDiscreteLloydStep_apply, euclideanCentroid_congr_set (hae i),
    cellCentroid_withDensity_eq_euclideanCentroid (measurableSet_domainVoronoiCell hΩ_meas s i)
      (fun q hq ↦ hρ₀ q (hA_sub hq)) (hρ.mono_set hA_sub) (hM i) (s i)]

/-- On convex open/closed bounded `Ω` in finite dimension under a Haar measure `μ`, for injective
`s` with positive cell masses, relational Algorithm 5.1 coincides with `convexDiscreteLloydStep`. -/
theorem isDiscreteLloydStep_iff_eq_convexDiscreteLloydStep [FiniteDimensional ℝ V] [BorelSpace V]
    {Ω : Set V} (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {μ : Measure V} [μ.IsAddHaarMeasure] {ρ : V → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {N : ℕ} {s s' : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω) (hinj : Function.Injective s)
    (hM : ∀ i : Fin N, 0 < ∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) :
    IsDiscreteLloydStep Ω μ ρ α s s' ↔ s' = convexDiscreteLloydStep Ω μ ρ α s :=
  isDiscreteLloydStep_iff_eq_convexDiscreteLloydStep_of_ae_eq hconv htop hbdd hρ₀ hρ hα hs
    (fun i ↦ geodesicVoronoiCell_ae_eq_domainVoronoiCell_of_convex μ hconv
      (fun j ↦ subset_closure (hs j)) hinj i) hM
end CentroidEquiv
section FeasibilityAndDescent
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
  {Ω : Set V} {μ : Measure V} {ρ : V → ℝ} {N : ℕ}
private lemma cellCentroid_domainVoronoiCell_mem_domain (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) (hρ : IntegrableOn ρ Ω μ)
    {s : Fin N → V} {i : Fin N} (hs : s i ∈ Ω) : cellCentroid
      (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q)) (domainVoronoiCell Ω s i) (s i) ∈ Ω := by
  let ν := μ.withDensity fun q ↦ ENNReal.ofReal (ρ q); let A := domainVoronoiCell Ω s i
  have hA_meas := measurableSet_domainVoronoiCell
    (htop.elim IsOpen.measurableSet IsClosed.measurableSet) s i
  have hA_sub := domainVoronoiCell_subset_domain Ω s i
  by_cases hA0 : ν A = 0
  · rw [cellCentroid_of_measure_eq_zero hA0]; exact hs
  · have hA_top : ν A ≠ ⊤ := by
      rw [withDensity_apply _ hA_meas]
      exact ((lintegral_mono fun q ↦ (Real.eNorm_eq_ofReal_abs (ρ q)).symm ▸
        ENNReal.ofReal_le_ofReal (le_abs_self (ρ q))).trans_lt
        (hρ.mono_set hA_sub).hasFiniteIntegral).ne
    have : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hA_top.lt_top⟩
    obtain ⟨R, hR⟩ := (hbdd.subset hA_sub).subset_closedBall (0 : V)
    have hid : IntegrableOn (fun q : V ↦ q) A ν := Integrable.of_bound
      continuous_id.aestronglyMeasurable R (ae_restrict_of_forall_mem hA_meas fun q hq ↦
        by simpa using hR hq)
    rw [cellCentroid_of_measure_ne_zero hA0, ← setAverage_eq]; rcases htop with hopen | hclosed
    · choose r hr_pos hr_sub using fun x : Ω ↦
        Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds x.2)
      obtain ⟨T, hT_cnt, hT_cov⟩ :=
        (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
          (fun x : Ω ↦ ball (x : V) (r x)) (fun _ ↦ isOpen_ball)
          (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
      obtain ⟨x, _, hx_ne⟩ : ∃ x ∈ T, (ν.restrict A) (closedBall (x : V) (r x)) ≠ 0 := by
        by_contra! hz; let U : Set V := ⋃ x ∈ T, closedBall (x : V) (r x)
        have hcovA : A ⊆ U := fun y hy ↦ let ⟨x, hxT, hb⟩ := mem_iUnion₂.mp (hT_cov (hA_sub hy))
          mem_iUnion₂.mpr ⟨x, hxT, ball_subset_closedBall hb⟩
        have hres : (ν.restrict A) U = ν (U ∩ A) := Measure.restrict_apply
          (MeasurableSet.biUnion hT_cnt fun _ _ ↦ measurableSet_closedBall)
        rw [inter_eq_right.mpr hcovA, (measure_biUnion_null_iff hT_cnt).mpr hz] at hres
        exact hA0 hres.symm
      simpa [hopen.interior_eq] using hconv.average_mem_interior_of_set hx_ne
        (ae_restrict_of_forall_mem hA_meas hA_sub) hid <| hopen.interior_eq.symm ▸ hr_sub x
          ((convex_closedBall (x : V) (r x)).set_average_mem isClosed_closedBall hx_ne
            (measure_ne_top _ _) (ae_restrict_of_forall_mem measurableSet_closedBall fun _ h ↦ h)
            hid.integrableOn)
    · exact hconv.set_average_mem hclosed hA0 hA_top
        (ae_restrict_of_forall_mem hA_meas hA_sub) hid
/-- Single-step convex-domain feasibility for `α ∈ [0, 1]`. -/
theorem convexDiscreteLloydStep_mem_domain (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {s : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω) (i : Fin N) :
    convexDiscreteLloydStep Ω μ ρ α s i ∈ Ω :=
  relaxedDomainLloydStep_mem_of_convex hconv _ hα (hs i)
    (cellCentroid_domainVoronoiCell_mem_domain hconv htop hbdd hρ (hs i))
/-- Multi-step convex-domain feasibility for `α ∈ [0, 1]`. -/
theorem convexDiscreteLloydIter_mem_domain (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (m : ℕ) {s : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω) (i : Fin N) :
    convexDiscreteLloydIter Ω μ ρ α m s i ∈ Ω := by
  induction m generalizing s with
  | zero => exact hs i
  | succ k ih => rw [convexDiscreteLloydIter_succ]
                 exact ih (convexDiscreteLloydStep_mem_domain hconv htop hbdd hρ hα hs)
/-- Single-step coverage non-increase for `α ∈ [0, 2]`. -/
theorem coverageCost_convexDiscreteLloydStep_le (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 2) (s : Fin N → V) :
    coverageCost Ω μ ρ (convexDiscreteLloydStep Ω μ ρ α s) ≤ coverageCost Ω μ ρ s := by
  have hle := coverageCost_relaxedDomainLloydStep_le hΩ hbdd hρ₀ hρ α s
  have h0 : 0 ≤ α * (2 - α) * ∑ i : Fin N, (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) *
      ‖s i - cellCentroid (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q))
        (domainVoronoiCell Ω s i) (s i)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα.1 (sub_nonneg.mpr hα.2)) <| Finset.sum_nonneg fun i _ ↦
      mul_nonneg (setIntegral_nonneg (measurableSet_domainVoronoiCell hΩ s i) fun q hq ↦
        hρ₀ q (domainVoronoiCell_subset_domain Ω s i hq)) (sq_nonneg _)
  rw [convexDiscreteLloydStep_def]; linarith
/-- Multi-step coverage non-increase for `α ∈ [0, 2]`. -/
theorem coverageCost_convexDiscreteLloydIter_le (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 2) (m : ℕ) (s : Fin N → V) :
    coverageCost Ω μ ρ (convexDiscreteLloydIter Ω μ ρ α m s) ≤ coverageCost Ω μ ρ s := by
  induction m generalizing s with
  | zero => exact le_rfl
  | succ k ih => rw [convexDiscreteLloydIter_succ]
                 exact (ih _).trans (coverageCost_convexDiscreteLloydStep_le hΩ hbdd hρ₀ hρ hα s)
/-- Strict discrete Lloyd coverage descent (`m ≥ 1`, `α ∈ (0, 2)`) on non-centroidal cells. -/
theorem coverageCost_convexDiscreteLloydIter_lt (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) {m : ℕ} (hm : 1 ≤ m) {s : Fin N → V}
    (h_subopt : ∃ i : Fin N, 0 < (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) ∧
      s i ≠ euclideanCentroid (domainVoronoiCell Ω s i) μ ρ) :
    coverageCost Ω μ ρ (convexDiscreteLloydIter Ω μ ρ α m s) < coverageCost Ω μ ρ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; obtain ⟨i, hi_pos, hi_ne⟩ := h_subopt
  have hA_sub := domainVoronoiCell_subset_domain Ω s i
  have hc_eq := cellCentroid_withDensity_eq_euclideanCentroid
    (measurableSet_domainVoronoiCell hΩ s i) (fun q hq ↦ hρ₀ q (hA_sub hq))
    (hρ.mono_set hA_sub) hi_pos (s i)
  rw [convexDiscreteLloydIter_succ]
  exact (coverageCost_convexDiscreteLloydIter_le hΩ hbdd hρ₀ hρ ⟨hα.1.le, hα.2.le⟩ k _).trans_lt
    (coverageCost_relaxedDomainLloydStep_lt hΩ hbdd hρ₀ hρ hα ⟨i, hi_pos, hc_eq.symm ▸ hi_ne⟩)
end FeasibilityAndDescent

section GeodesicIterBridge
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- Preserved injectivity under one step of `convexDiscreteLloydStep` for `α ∈ [0, 1]` when `s` is
injective in `Ω` and all cells have positive `ρ`-mass. -/
theorem convexDiscreteLloydStep_injective_of_pos_mass [CompleteSpace V] [OpensMeasurableSpace V]
    [SecondCountableTopology V] {Ω : Set V} (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {μ : Measure V} {ρ : V → ℝ} (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {N : ℕ} {s : Fin N → V}
    (hs : ∀ i : Fin N, s i ∈ Ω) (hinj : Function.Injective s)
    (hM : ∀ i : Fin N, 0 < ∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) :
    Function.Injective (convexDiscreteLloydStep Ω μ ρ α s) := by
  have hΩ_meas := htop.elim IsOpen.measurableSet IsClosed.measurableSet
  have hmem : ∀ i : Fin N, convexDiscreteLloydStep Ω μ ρ α s i ∈ domainVoronoiCell Ω s i := by
    intro i
    have hs_cell : s i ∈ domainVoronoiCell Ω s i := mem_domainVoronoiCell_dist_iff.mpr
      ⟨hs i, fun j ↦ by rw [dist_self]; exact dist_nonneg,
        fun j hj ↦ by rw [dist_self]; exact dist_pos.mpr (hinj.ne hj.ne).symm⟩
    have hA_sub := domainVoronoiCell_subset_domain Ω s i
    have hc_cell : cellCentroid (μ.withDensity fun q ↦ ENNReal.ofReal (ρ q))
        (domainVoronoiCell Ω s i) (s i) ∈ domainVoronoiCell Ω s i := by
      rw [cellCentroid_withDensity_eq_euclideanCentroid
        (measurableSet_domainVoronoiCell hΩ_meas s i)
        (fun q hq ↦ hρ₀ q (hA_sub hq)) (hρ.mono_set hA_sub) (hM i) (s i)]
      exact euclideanCentroid_mem_domainVoronoiCell_of_convex hconv htop hbdd hρ₀ hρ s i (hM i)
    rw [convexDiscreteLloydStep_apply]
    exact (convex_domainVoronoiCell hconv s i) hs_cell hc_cell (sub_nonneg.mpr hα.2) hα.1
      (sub_add_cancel 1 α)
  intro i j hij
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_domainVoronoiCell Ω s hne) (hmem i) (hij ▸ hmem j)

/-- Preserved injectivity across `m` steps of `convexDiscreteLloydIter`. -/
theorem convexDiscreteLloydIter_injective_of_pos_mass [CompleteSpace V] [OpensMeasurableSpace V]
    [SecondCountableTopology V] {Ω : Set V} (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {μ : Measure V} {ρ : V → ℝ} (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q)
    (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (m : ℕ) {N : ℕ}
    {s : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω) (hinj : Function.Injective s)
    (hM : ∀ k < m, ∀ i : Fin N,
      0 < ∫ q in domainVoronoiCell Ω (convexDiscreteLloydIter Ω μ ρ α k s) i, ρ q ∂μ) :
    Function.Injective (convexDiscreteLloydIter Ω μ ρ α m s) := by
  induction m generalizing s with
  | zero => exact hinj
  | succ k ih =>
    rw [convexDiscreteLloydIter_succ]
    refine ih (convexDiscreteLloydStep_mem_domain hconv htop hbdd hρ hα hs)
      (convexDiscreteLloydStep_injective_of_pos_mass hconv htop hbdd hρ₀ hρ hα hs hinj
        (hM 0 k.succ_pos)) fun j hj i ↦ ?_
    simpa only [convexDiscreteLloydIter_succ] using hM (j + 1) (Nat.succ_lt_succ hj) i

/-- `m`-iteration equivalence between relational Algorithm 5.1 (`IsDiscreteLloydIter`) and
`convexDiscreteLloydIter` along injective positive-mass trajectories on convex `Ω`. -/
theorem isDiscreteLloydIter_iff_eq_convexDiscreteLloydIter_of_injective [FiniteDimensional ℝ V]
    [BorelSpace V] {Ω : Set V} (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {μ : Measure V} [μ.IsAddHaarMeasure] {ρ : V → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (m : ℕ)
    {N : ℕ} {s s' : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω) (hinj : Function.Injective s)
    (hM : ∀ k < m, ∀ i : Fin N,
      0 < ∫ q in domainVoronoiCell Ω (convexDiscreteLloydIter Ω μ ρ α k s) i, ρ q ∂μ) :
    IsDiscreteLloydIter Ω μ ρ α m s s' ↔ s' = convexDiscreteLloydIter Ω μ ρ α m s := by
  induction m generalizing s with
  | zero => rw [isDiscreteLloydIter_zero, convexDiscreteLloydIter_zero]
  | succ k ih =>
    rw [isDiscreteLloydIter_succ, convexDiscreteLloydIter_succ]
    have hM0 : ∀ i : Fin N, 0 < ∫ q in domainVoronoiCell Ω s i, ρ q ∂μ := hM 0 k.succ_pos
    have hstep_iff : ∀ s_mid : Fin N → V,
        IsDiscreteLloydStep Ω μ ρ α s s_mid ↔ s_mid = convexDiscreteLloydStep Ω μ ρ α s :=
      fun _ ↦ isDiscreteLloydStep_iff_eq_convexDiscreteLloydStep hconv htop hbdd hρ₀ hρ hα hs
        hinj hM0
    simp_rw [hstep_iff, exists_eq_left]
    refine ih (convexDiscreteLloydStep_mem_domain hconv htop hbdd hρ hα hs)
      (convexDiscreteLloydStep_injective_of_pos_mass hconv htop hbdd hρ₀ hρ hα hs hinj hM0)
      fun j hj i ↦ ?_
    simpa only [convexDiscreteLloydIter_succ] using hM (j + 1) (Nat.succ_lt_succ hj) i

/-- Non-increase of intrinsic `geodesicCoverageCost` along relational Algorithm 5.1 iterates. -/
theorem geodesicCoverageCost_le_of_isDiscreteLloydIter [FiniteDimensional ℝ V] [BorelSpace V]
    {Ω : Set V} (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {μ : Measure V} [μ.IsAddHaarMeasure] {ρ : V → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {m : ℕ} {N : ℕ} {s s' : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω) (hinj : Function.Injective s)
    (hM : ∀ k < m, ∀ i : Fin N,
      0 < ∫ q in domainVoronoiCell Ω (convexDiscreteLloydIter Ω μ ρ α k s) i, ρ q ∂μ)
    (hiter : IsDiscreteLloydIter Ω μ ρ α m s s') :
    geodesicCoverageCost Ω μ ρ s' ≤ geodesicCoverageCost Ω μ ρ s := by
  have hΩ_meas := htop.elim IsOpen.measurableSet IsClosed.measurableSet
  obtain rfl := (isDiscreteLloydIter_iff_eq_convexDiscreteLloydIter_of_injective hconv htop hbdd
    hρ₀ hρ hα m hs hinj hM).mp hiter
  rw [geodesicCoverageCost_eq_coverageCost_of_convex hΩ_meas hconv μ ρ
      (fun j ↦ subset_closure (convexDiscreteLloydIter_mem_domain hconv htop hbdd hρ hα m hs j)),
    geodesicCoverageCost_eq_coverageCost_of_convex hΩ_meas hconv μ ρ
      (fun j ↦ subset_closure (hs j))]
  exact coverageCost_convexDiscreteLloydIter_le hΩ_meas hbdd hρ₀ hρ ⟨hα.1, hα.2.trans one_le_two⟩
    m s

/-- Strict decrease of intrinsic `geodesicCoverageCost` along relational Algorithm 5.1 iterates
(`m ≥ 1`, `α ∈ (0, 1]`) on non-centroidal configurations. -/
theorem geodesicCoverageCost_lt_of_isDiscreteLloydIter [FiniteDimensional ℝ V] [BorelSpace V]
    {Ω : Set V} (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {μ : Measure V} [μ.IsAddHaarMeasure] {ρ : V → ℝ}
    (hρ₀ : ∀ q ∈ Ω, 0 ≤ ρ q) (hρ : IntegrableOn ρ Ω μ) {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {N : ℕ} {s s' : Fin N → V} (hs : ∀ i : Fin N, s i ∈ Ω)
    (hinj : Function.Injective s)
    (hM : ∀ k < m, ∀ i : Fin N,
      0 < ∫ q in domainVoronoiCell Ω (convexDiscreteLloydIter Ω μ ρ α k s) i, ρ q ∂μ)
    (h_subopt : ∃ i : Fin N, 0 < (∫ q in domainVoronoiCell Ω s i, ρ q ∂μ) ∧
      s i ≠ euclideanCentroid (domainVoronoiCell Ω s i) μ ρ)
    (hiter : IsDiscreteLloydIter Ω μ ρ α m s s') :
    geodesicCoverageCost Ω μ ρ s' < geodesicCoverageCost Ω μ ρ s := by
  have hΩ_meas := htop.elim IsOpen.measurableSet IsClosed.measurableSet
  have hα' : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  obtain rfl := (isDiscreteLloydIter_iff_eq_convexDiscreteLloydIter_of_injective hconv htop hbdd
    hρ₀ hρ hα' m hs hinj hM).mp hiter
  rw [geodesicCoverageCost_eq_coverageCost_of_convex hΩ_meas hconv μ ρ
      (fun j ↦ subset_closure (convexDiscreteLloydIter_mem_domain hconv htop hbdd hρ hα' m hs j)),
    geodesicCoverageCost_eq_coverageCost_of_convex hΩ_meas hconv μ ρ
      (fun j ↦ subset_closure (hs j))]
  exact coverageCost_convexDiscreteLloydIter_lt hΩ_meas hbdd hρ₀ hρ
    ⟨hα.1, hα.2.trans_lt one_lt_two⟩ hm h_subopt
end GeodesicIterBridge
/-! ### Sections 5.6--5.7: Model-Relative, True Coverage, and Error-Bound Descent -/
section CoverageDescentTheorems
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
section ExplicitDomain
variable (Ω : Set X) (μ : Measure X)
/-- Domain-geometry constant $C_\Omega = \mathrm{voronoiSecondMomentSup}\,\Omega\,\mu\,N$. -/
noncomputable def domainGeometryConst (N : ℕ) : ℝ := voronoiSecondMomentSup Ω μ N
lemma domainGeometryConst_def (N : ℕ) :
    domainGeometryConst Ω μ N = voronoiSecondMomentSup Ω μ N := by rfl
/-- Coverage energy change $\Delta \mathcal{J}_k^{\mathrm{Lloyd}}$ due to the Lloyd update. -/
noncomputable def lloydEnergyChange (ρ_k : X → ℝ) {N : ℕ} (x_k x_next : Fin N → X) : ℝ :=
  coverageCost Ω μ ρ_k x_next - coverageCost Ω μ ρ_k x_k
lemma lloydEnergyChange_def (ρ_k : X → ℝ) {N : ℕ} (x_k x_next : Fin N → X) :
    lloydEnergyChange Ω μ ρ_k x_k x_next = coverageCost Ω μ ρ_k x_next -
      coverageCost Ω μ ρ_k x_k := by rfl
/-- Coverage energy change $\Delta \mathcal{J}_k^{\mathrm{model}}$ due to the density update. -/
noncomputable def modelEnergyChange (ρ_k ρ_next : X → ℝ) {N : ℕ} (x_next : Fin N → X) : ℝ :=
  coverageCost Ω μ ρ_next x_next - coverageCost Ω μ ρ_k x_next
lemma modelEnergyChange_def (ρ_k ρ_next : X → ℝ) {N : ℕ} (x_next : Fin N → X) :
    modelEnergyChange Ω μ ρ_k ρ_next x_next = coverageCost Ω μ ρ_next x_next -
      coverageCost Ω μ ρ_k x_next := by rfl
/-- Two-term telescopic decomposition of model-relative coverage energy change. -/
theorem coverageCost_sub_eq_model_add_lloyd (ρ_k ρ_next : X → ℝ) {N : ℕ}
    (x_k x_next : Fin N → X) : coverageCost Ω μ ρ_next x_next - coverageCost Ω μ ρ_k x_k =
      modelEnergyChange Ω μ ρ_k ρ_next x_next + lloydEnergyChange Ω μ ρ_k x_k x_next := by
  simp only [modelEnergyChange_def, lloydEnergyChange_def]; ring
/-- Three-term decomposition of true coverage energy change across an estimated-density update. -/
theorem true_coverage_sub_eq_three_term {N : ℕ} (ρ_est : (Fin N → X) → (X → ℝ)) (ρ_true : X → ℝ)
    (x_k x_next : Fin N → X) : coverageCost Ω μ ρ_true x_next - coverageCost Ω μ ρ_true x_k =
      (coverageCost Ω μ ρ_true x_next - coverageCost Ω μ (ρ_est x_k) x_next) +
        lloydEnergyChange Ω μ (ρ_est x_k) x_k x_next +
        (coverageCost Ω μ (ρ_est x_k) x_k - coverageCost Ω μ ρ_true x_k) := by
  simp only [lloydEnergyChange_def]; ring
/-- Strict decrease in the $L^\infty$ model prediction error bound `C_Φ * coverageCost`. -/
theorem prediction_error_bound_strict_decrease {N : ℕ} (ρ_est : (Fin N → X) → (X → ℝ))
    (ρ_true : X → ℝ) (x_k x_next : Fin N → X) {C_Φ : ℝ} (hC_Φ : 0 < C_Φ)
    (he_next : eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤)
    (h_err : ∀ x : Fin N → X, (∀ i : Fin N, x i ∈ Ω) →
      eLpNorm (fun q ↦ ρ_est x q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ →
      (eLpNorm (fun q ↦ ρ_est x q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
        C_Φ * coverageCost Ω μ ρ_true x) (hx_next : ∀ i : Fin N, x_next i ∈ Ω)
    (h_desc : coverageCost Ω μ ρ_true x_next < coverageCost Ω μ ρ_true x_k) :
    eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ ∧
      (eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
        C_Φ * coverageCost Ω μ ρ_true x_next ∧
      C_Φ * coverageCost Ω μ ρ_true x_next < C_Φ * coverageCost Ω μ ρ_true x_k :=
  error_bound_strict_mono_of_coverage_descent Ω μ (ρ_est x_next) ρ_true x_k x_next hC_Φ he_next
    h_desc (h_err x_next hx_next he_next)
end ExplicitDomain
variable [OpensMeasurableSpace X] {Ω : Set X} {μ : Measure X}
/-- Lipschitz bound on `modelEnergyChange` via `domainGeometryConst` and $L^\infty$ norm. -/
theorem abs_modelEnergyChange_le (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {ρ_k ρ_next : X → ℝ} (hρ_k : IntegrableOn ρ_k Ω μ) (hρ_next : IntegrableOn ρ_next Ω μ)
    (he : eLpNorm (fun q ↦ ρ_next q - ρ_k q) ⊤ (μ.restrict Ω) ≠ ⊤) {N : ℕ} {x_next : Fin N → X}
    (hx_next : ∀ i : Fin N, x_next i ∈ Ω) (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    |modelEnergyChange Ω μ ρ_k ρ_next x_next| ≤
      domainGeometryConst Ω μ N * (eLpNorm (fun q ↦ ρ_next q - ρ_k q) ⊤ (μ.restrict Ω)).toReal :=
  abs_coverageCost_sub_le_eLpNorm hΩ hbdd hρ_next hρ_k he hx_next hμΩ
/-- Strict decrease of model-relative coverage energy under bounded $L^\infty$ density change. -/
theorem model_relative_coverage_strict_decrease (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ_k ρ_next : X → ℝ} (hρ_k : IntegrableOn ρ_k Ω μ)
    (hρ_next : IntegrableOn ρ_next Ω μ)
    (he : eLpNorm (fun q ↦ ρ_next q - ρ_k q) ⊤ (μ.restrict Ω) ≠ ⊤) {N : ℕ}
    {x_k x_next : Fin N → X} (hx_next : ∀ i : Fin N, x_next i ∈ Ω)
    (hC_pos : 0 < domainGeometryConst Ω μ N) (h_cond :
      (eLpNorm (fun q ↦ ρ_next q - ρ_k q) ⊤ (μ.restrict Ω)).toReal <
        -lloydEnergyChange Ω μ ρ_k x_k x_next / domainGeometryConst Ω μ N)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    coverageCost Ω μ ρ_next x_next < coverageCost Ω μ ρ_k x_k :=
  coverageCost_lt_of_density_diff hΩ hbdd hρ_k hρ_next he hx_next hC_pos le_rfl h_cond hμΩ
/-- Suboptimality buffer guarantee for sufficiently large inner iteration counts `m`. -/
theorem theorem1_condition_of_suboptimality_buffer (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ_k ρ_next : X → ℝ} (hρ_k : IntegrableOn ρ_k Ω μ)
    (hρ_next : IntegrableOn ρ_next Ω μ)
    (he : eLpNorm (fun q ↦ ρ_next q - ρ_k q) ⊤ (μ.restrict Ω) ≠ ⊤) {N : ℕ} {x_k : Fin N → X}
    {x_seq : ℕ → Fin N → X} (hx_seq : ∀ m : ℕ, ∀ i : Fin N, x_seq m i ∈ Ω)
    (hC_pos : 0 < domainGeometryConst Ω μ N) {J_star : ℝ}
    (htend : Tendsto (fun m ↦ coverageCost Ω μ ρ_k (x_seq m)) atTop (nhds J_star))
    (h_buf : (eLpNorm (fun q ↦ ρ_next q - ρ_k q) ⊤ (μ.restrict Ω)).toReal <
      (coverageCost Ω μ ρ_k x_k - J_star) / domainGeometryConst Ω μ N)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) : ∃ M : ℕ, ∀ m ≥ M,
      (eLpNorm (fun q ↦ ρ_next q - ρ_k q) ⊤ (μ.restrict Ω)).toReal <
        -lloydEnergyChange Ω μ ρ_k x_k (x_seq m) / domainGeometryConst Ω μ N ∧
      coverageCost Ω μ ρ_next (x_seq m) < coverageCost Ω μ ρ_k x_k := by
  have htend_rhs : Tendsto (fun m ↦ -lloydEnergyChange Ω μ ρ_k x_k (x_seq m) /
      domainGeometryConst Ω μ N) atTop (nhds ((coverageCost Ω μ ρ_k x_k - J_star) /
      domainGeometryConst Ω μ N)) := by
    simpa only [lloydEnergyChange_def, neg_sub] using (tendsto_const_nhds.sub htend).div_const _
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_rhs.eventually (lt_mem_nhds h_buf))
  exact ⟨M, fun m hm ↦ ⟨hM m hm, model_relative_coverage_strict_decrease hΩ hbdd hρ_k hρ_next
    he (hx_seq m) hC_pos (hM m hm) hμΩ⟩⟩
/-- Existence of a convex damping weight `α ∈ (0, 1)` guaranteeing strict coverage decrease. -/
theorem exists_convex_importance_update_strict_decrease (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {ρ_k ρ_new : X → ℝ} (hρ_k : IntegrableOn ρ_k Ω μ)
    (hρ_new : IntegrableOn ρ_new Ω μ)
    (he : eLpNorm (fun q ↦ ρ_new q - ρ_k q) ⊤ (μ.restrict Ω) ≠ ⊤) {N : ℕ}
    {x_k x_next : Fin N → X} (hx_next : ∀ i : Fin N, x_next i ∈ Ω)
    (hC_pos : 0 < domainGeometryConst Ω μ N) (h_lloyd : lloydEnergyChange Ω μ ρ_k x_k x_next < 0)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      coverageCost Ω μ (convexDampedDensity α ρ_k ρ_new) x_next < coverageCost Ω μ ρ_k x_k :=
  exists_damping_coeff_coverageCost_lt hΩ hbdd hρ_k hρ_new he hx_next hC_pos le_rfl
    (sub_neg.mp h_lloyd) hμΩ
/-- Upper bound on true coverage energy change via `lloydEnergyChange` and $2 C_\Omega$ error. -/
theorem true_coverage_sub_le_lloyd_add_two_mul_error (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {N : ℕ} {ρ_est : (Fin N → X) → (X → ℝ)} {ρ_true : X → ℝ}
    {x_k x_next : Fin N → X} (hρ_est : IntegrableOn (ρ_est x_k) Ω μ)
    (hρ_true : IntegrableOn ρ_true Ω μ)
    (he : eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤)
    (hx_k : ∀ i : Fin N, x_k i ∈ Ω) (hx_next : ∀ i : Fin N, x_next i ∈ Ω)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) : coverageCost Ω μ ρ_true x_next -
      coverageCost Ω μ ρ_true x_k ≤ lloydEnergyChange Ω μ (ρ_est x_k) x_k x_next +
        2 * domainGeometryConst Ω μ N *
          (eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (μ.restrict Ω)).toReal := by
  have h1 := (le_abs_self _).trans ((abs_sub_comm _ _).trans_le
    (abs_coverageCost_sub_le_eLpNorm hΩ hbdd hρ_est hρ_true he hx_next hμΩ))
  have h2 := (le_abs_self _).trans
    (abs_coverageCost_sub_le_eLpNorm hΩ hbdd hρ_est hρ_true he hx_k hμΩ)
  rw [← domainGeometryConst_def] at h1 h2
  linarith [true_coverage_sub_eq_three_term Ω μ ρ_est ρ_true x_k x_next]
/-- Strict decrease of true coverage when `lloydEnergyChange` dominates $2 C_\Omega$ error. -/
theorem true_coverage_strict_decrease (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {N : ℕ} {ρ_est : (Fin N → X) → (X → ℝ)} {ρ_true : X → ℝ} {x_k x_next : Fin N → X}
    (hρ_est : IntegrableOn (ρ_est x_k) Ω μ) (hρ_true : IntegrableOn ρ_true Ω μ)
    (he : eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤)
    (hx_k : ∀ i : Fin N, x_k i ∈ Ω) (hx_next : ∀ i : Fin N, x_next i ∈ Ω)
    (h_cond : lloydEnergyChange Ω μ (ρ_est x_k) x_k x_next < -2 * domainGeometryConst Ω μ N *
      (eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (μ.restrict Ω)).toReal)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    coverageCost Ω μ ρ_true x_next < coverageCost Ω μ ρ_true x_k :=
  coverageCost_true_lt_of_model_error hΩ hbdd hρ_est hρ_true he hx_k hx_next le_rfl h_cond hμΩ
end CoverageDescentTheorems
/-- Strict positivity of `domainGeometryConst` on nonempty open bounded Euclidean domains. -/
theorem domainGeometryConst_pos_of_open {d N : ℕ} [NeZero d] [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) : 0 < domainGeometryConst Ω volume N := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  let y : EuclideanSpace ℝ (Fin d) :=
    x₀ + (3 * r / 4 : ℝ) • EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hd : dist y x₀ = 3 * r / 4 := by simp [y, dist_eq_norm, norm_smul, Real.norm_of_nonneg
    (by positivity : 0 ≤ 3 * r / 4)]
  exact voronoiSecondMomentSup_pos_of_ball hopen.measurableSet hbdd hr_pos hball
    ((Metric.measure_ball_pos volume y (r := r / 4) (by positivity)).trans_le (measure_mono
      fun z hz ↦ ⟨mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z y x₀]),
        fun hcl ↦ by have ht := dist_triangle y z x₀; rw [dist_comm y z] at ht
                     linarith [mem_ball.mp hz, mem_closedBall.mp hcl]⟩)) hbdd.measure_lt_top.ne

/-! ### Section 5.9: Two-Scale Adaptive Sensor Placement Loop and 2D Planar Witness -/
section LoopDefs
/-- Learned normalized importance field $\rho_\theta(\cdot \mid s)$ induced by `S_θ`. -/
noncomputable def learnedImportanceField {X : Type*} [MeasurableSpace X] (Ω : Set X)
    (μ : Measure X) {N : ℕ} (S_θ : (Fin N → X) → (X → ℝ)) (s : Fin N → X) : X → ℝ :=
  normalizedSourceDensity Ω μ (S_θ s)
lemma learnedImportanceField_def {X : Type*} [MeasurableSpace X] (Ω : Set X) (μ : Measure X)
    {N : ℕ} (S_θ : (Fin N → X) → (X → ℝ)) (s : Fin N → X) :
    learnedImportanceField Ω μ S_θ s = normalizedSourceDensity Ω μ (S_θ s) := by rfl
private lemma integrableOn_learnedImportanceField {X : Type*} [MeasurableSpace X] {Ω : Set X}
    {μ : Measure X} {N : ℕ} {S_θ : (Fin N → X) → (X → ℝ)} {s : Fin N → X}
    (hS : IntegrableOn (S_θ s) Ω μ) : IntegrableOn (learnedImportanceField Ω μ S_θ s) Ω μ := by
  rw [learnedImportanceField_def, normalizedSourceDensity_def]; exact hS.div_const _
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  (Ω : Set V) (μ : Measure V) {N : ℕ} (S_θ : (Fin N → V) → (V → ℝ)) (α : ℝ) (m : ℕ)
/-- Single outer iteration of two-scale adaptive sensor placement. -/
noncomputable def adaptivePlacementOuterStep (s : Fin N → V) : Fin N → V :=
  convexDiscreteLloydIter Ω μ (learnedImportanceField Ω μ S_θ s) α m s
lemma adaptivePlacementOuterStep_def (s : Fin N → V) : adaptivePlacementOuterStep Ω μ S_θ α m s =
    convexDiscreteLloydIter Ω μ (learnedImportanceField Ω μ S_θ s) α m s := by rfl
/-- `K`-iteration outer loop of two-scale adaptive sensor placement. -/
noncomputable def adaptivePlacementOuterLoop (K : ℕ) (s₀ : Fin N → V) : Fin N → V :=
  (adaptivePlacementOuterStep Ω μ S_θ α m)^[K] s₀
lemma adaptivePlacementOuterLoop_def (K : ℕ) (s₀ : Fin N → V) :
    adaptivePlacementOuterLoop Ω μ S_θ α m K s₀ =
      (adaptivePlacementOuterStep Ω μ S_θ α m)^[K] s₀ := by rfl
@[simp, grind =] lemma adaptivePlacementOuterLoop_zero (s₀ : Fin N → V) :
    adaptivePlacementOuterLoop Ω μ S_θ α m 0 s₀ = s₀ := by rfl
/-- Unfolding `K + 1` outer iterations of `adaptivePlacementOuterLoop`. -/
theorem adaptivePlacementOuterLoop_succ (K : ℕ) (s₀ : Fin N → V) :
    adaptivePlacementOuterLoop Ω μ S_θ α m (K + 1) s₀ = adaptivePlacementOuterStep Ω μ S_θ α m
      (adaptivePlacementOuterLoop Ω μ S_θ α m K s₀) := iterate_succ_apply' _ K s₀
end LoopDefs
section LoopTheorems
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
  {Ω : Set V} {μ : Measure V} {N : ℕ} {S_θ : (Fin N → V) → (V → ℝ)}
/-- Domain invariance and unit density normalization across all `K` outer iterations. -/
theorem adaptivePlacementOuterLoop_mem_domain (hconv : Convex ℝ Ω) (htop : IsOpen Ω ∨ IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) (hS : ∀ s : Fin N → V, (∀ i : Fin N, s i ∈ Ω) →
      0 < (∫ y in Ω, S_θ s y ∂μ) ∧ IntegrableOn (S_θ s) Ω μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (m K : ℕ) {s₀ : Fin N → V} (hs₀ : ∀ i : Fin N, s₀ i ∈ Ω) :
    (∀ i : Fin N, adaptivePlacementOuterLoop Ω μ S_θ α m K s₀ i ∈ Ω) ∧ ∫ q in Ω,
      learnedImportanceField Ω μ S_θ (adaptivePlacementOuterLoop Ω μ S_θ α m K s₀) q ∂μ = 1 := by
  have hmem (k : ℕ) : ∀ i : Fin N, adaptivePlacementOuterLoop Ω μ S_θ α m k s₀ i ∈ Ω := by
    induction k with
    | zero => exact hs₀
    | succ k ih => intro i; rw [adaptivePlacementOuterLoop_succ, adaptivePlacementOuterStep_def]
                   exact convexDiscreteLloydIter_mem_domain hconv htop hbdd
                     (integrableOn_learnedImportanceField (hS _ ih).2) hα m ih i
  exact ⟨hmem K, setIntegral_normalizedSourceDensity_eq_one (hS _ (hmem K)).1⟩
/-- Joint single-step strict decrease of model-relative and true coverage and error bound. -/
theorem adaptivePlacementOuterStep_joint_strict_decrease (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) {ρ_true : V → ℝ} {α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) {x_k : Fin N → V}
    (hx_k : ∀ i : Fin N, x_k i ∈ Ω) (hS : ∀ x : Fin N → V, (∀ i : Fin N, x i ∈ Ω) →
      (∀ q ∈ Ω, 0 ≤ S_θ x q) ∧ 0 < (∫ y in Ω, S_θ x y ∂μ) ∧ IntegrableOn (S_θ x) Ω μ)
    (h_subopt : ∃ i : Fin N,
      0 < (∫ q in domainVoronoiCell Ω x_k i, learnedImportanceField Ω μ S_θ x_k q ∂μ) ∧
      x_k i ≠ euclideanCentroid (domainVoronoiCell Ω x_k i) μ
        (learnedImportanceField Ω μ S_θ x_k)) (hρ_true : IntegrableOn ρ_true Ω μ)
    (hC_pos : 0 < domainGeometryConst Ω μ N) {C_Φ : ℝ} (hC_Φ : 0 < C_Φ)
    (he_upd : eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ
      (adaptivePlacementOuterStep Ω μ S_θ α m x_k) q - learnedImportanceField Ω μ S_θ x_k q) ⊤
      (μ.restrict Ω) ≠ ⊤)
    (h_thm1 : (eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ
      (adaptivePlacementOuterStep Ω μ S_θ α m x_k) q - learnedImportanceField Ω μ S_θ x_k q) ⊤
      (μ.restrict Ω)).toReal < -lloydEnergyChange Ω μ (learnedImportanceField Ω μ S_θ x_k) x_k
        (adaptivePlacementOuterStep Ω μ S_θ α m x_k) / domainGeometryConst Ω μ N)
    (he_err : eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ x_k q - ρ_true q) ⊤
      (μ.restrict Ω) ≠ ⊤)
    (h_thm2 : lloydEnergyChange Ω μ (learnedImportanceField Ω μ S_θ x_k) x_k
      (adaptivePlacementOuterStep Ω μ S_θ α m x_k) < -2 * domainGeometryConst Ω μ N *
        (eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ x_k q - ρ_true q) ⊤
          (μ.restrict Ω)).toReal)
    (h_thm3 : ∀ x : Fin N → V, (∀ i : Fin N, x i ∈ Ω) →
      eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ x q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ →
      (eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ x q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
        C_Φ * coverageCost Ω μ ρ_true x) (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    let x_next := adaptivePlacementOuterStep Ω μ S_θ α m x_k
    let ρ_est := learnedImportanceField Ω μ S_θ
    (∀ i : Fin N, x_next i ∈ Ω) ∧ lloydEnergyChange Ω μ (ρ_est x_k) x_k x_next < 0 ∧
      coverageCost Ω μ (ρ_est x_next) x_next < coverageCost Ω μ (ρ_est x_k) x_k ∧
      coverageCost Ω μ ρ_true x_next < coverageCost Ω μ ρ_true x_k ∧
      (eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ ∧
        (eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
          C_Φ * coverageCost Ω μ ρ_true x_next ∧
        C_Φ * coverageCost Ω μ ρ_true x_next < C_Φ * coverageCost Ω μ ρ_true x_k) := by
  let x_next := adaptivePlacementOuterStep Ω μ S_θ α m x_k
  let ρ_est := learnedImportanceField Ω μ S_θ
  have hΩ_meas := htop.elim IsOpen.measurableSet IsClosed.measurableSet
  have hρ_int (x) (hx : ∀ i, x i ∈ Ω) := integrableOn_learnedImportanceField (hS x hx).2.2
  have hx_next := convexDiscreteLloydIter_mem_domain hconv htop hbdd (hρ_int x_k hx_k)
    ⟨hα.1.le, hα.2⟩ m hx_k
  have hdesc := true_coverage_strict_decrease hΩ_meas hbdd (hρ_int x_k hx_k) hρ_true he_err
    hx_k hx_next h_thm2 hμΩ
  have he_next : eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ := by
    have hsplit : (fun q ↦ ρ_est x_next q - ρ_true q) =
        (fun q ↦ ρ_est x_next q - ρ_est x_k q) + (fun q ↦ ρ_est x_k q - ρ_true q) := by
      ext q; simp only [Pi.add_apply]; ring
    rw [hsplit]
    exact ((eLpNorm_add_le (p := ⊤) (μ := μ.restrict Ω) le_top).trans_lt
      (ENNReal.add_lt_top.mpr ⟨he_upd.lt_top, he_err.lt_top⟩)).ne
  exact ⟨hx_next, sub_neg.mpr (coverageCost_convexDiscreteLloydIter_lt hΩ_meas hbdd
      (fun q hq ↦ normalizedSourceDensity_nonneg (hS x_k hx_k).1 (hS x_k hx_k).2.1 hq)
      (hρ_int x_k hx_k) ⟨hα.1, hα.2.trans_lt one_lt_two⟩ hm h_subopt),
    model_relative_coverage_strict_decrease hΩ_meas hbdd (hρ_int x_k hx_k)
      (hρ_int x_next hx_next) he_upd hx_next hC_pos h_thm1 hμΩ, hdesc,
    prediction_error_bound_strict_decrease Ω μ ρ_est ρ_true x_k x_next hC_Φ he_next h_thm3
      hx_next hdesc⟩
/-- Multi-step outer-loop strict decrease across `K ≥ 1` outer iterations. -/
theorem adaptivePlacementOuterLoop_strict_decrease (hconv : Convex ℝ Ω)
    (htop : IsOpen Ω ∨ IsClosed Ω) (hbdd : Bornology.IsBounded Ω) {ρ_true : V → ℝ} {α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 1) {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) {x₀ : Fin N → V}
    (hx₀ : ∀ i : Fin N, x₀ i ∈ Ω) (hS : ∀ x : Fin N → V, (∀ i : Fin N, x i ∈ Ω) →
      (∀ q ∈ Ω, 0 ≤ S_θ x q) ∧ 0 < (∫ y in Ω, S_θ x y ∂μ) ∧ IntegrableOn (S_θ x) Ω μ)
    (hρ_true : IntegrableOn ρ_true Ω μ) (hC_pos : 0 < domainGeometryConst Ω μ N) {C_Φ : ℝ}
    (hC_Φ : 0 < C_Φ) (h_thm3 : ∀ x : Fin N → V, (∀ i : Fin N, x i ∈ Ω) →
      eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ x q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ →
      (eLpNorm (fun q ↦ learnedImportanceField Ω μ S_θ x q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
        C_Φ * coverageCost Ω μ ρ_true x)
    (h_steps : ∀ k < K, let x_k := adaptivePlacementOuterLoop Ω μ S_θ α m k x₀
      let x_next := adaptivePlacementOuterLoop Ω μ S_θ α m (k + 1) x₀
      let ρ_est := learnedImportanceField Ω μ S_θ
      (∃ i : Fin N, 0 < (∫ q in domainVoronoiCell Ω x_k i, ρ_est x_k q ∂μ) ∧
        x_k i ≠ euclideanCentroid (domainVoronoiCell Ω x_k i) μ (ρ_est x_k)) ∧
      eLpNorm (fun q ↦ ρ_est x_next q - ρ_est x_k q) ⊤ (μ.restrict Ω) ≠ ⊤ ∧
      (eLpNorm (fun q ↦ ρ_est x_next q - ρ_est x_k q) ⊤ (μ.restrict Ω)).toReal <
        -lloydEnergyChange Ω μ (ρ_est x_k) x_k x_next / domainGeometryConst Ω μ N ∧
      eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ ∧
      lloydEnergyChange Ω μ (ρ_est x_k) x_k x_next < -2 * domainGeometryConst Ω μ N *
        (eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (μ.restrict Ω)).toReal)
    (hμΩ : μ Ω ≠ ⊤ := by finiteness) :
    let x_K := adaptivePlacementOuterLoop Ω μ S_θ α m K x₀
    let ρ_est := learnedImportanceField Ω μ S_θ
    (∀ i : Fin N, x_K i ∈ Ω) ∧ coverageCost Ω μ (ρ_est x_K) x_K < coverageCost Ω μ (ρ_est x₀) x₀ ∧
      coverageCost Ω μ ρ_true x_K < coverageCost Ω μ ρ_true x₀ ∧
      (eLpNorm (fun q ↦ ρ_est x_K q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ ∧
        (eLpNorm (fun q ↦ ρ_est x_K q - ρ_true q) ⊤ (μ.restrict Ω)).toReal ≤
          C_Φ * coverageCost Ω μ ρ_true x_K ∧
        C_Φ * coverageCost Ω μ ρ_true x_K < C_Φ * coverageCost Ω μ ρ_true x₀) := by
  let X := fun k ↦ adaptivePlacementOuterLoop Ω μ S_θ α m k x₀
  let ρ_est := learnedImportanceField Ω μ S_θ
  have hmem (k : ℕ) := (adaptivePlacementOuterLoop_mem_domain hconv htop hbdd
    (fun s hs ↦ (hS s hs).2) ⟨hα.1.le, hα.2⟩ m k hx₀).1
  have hstep (k) (hk : k < K) : coverageCost Ω μ (ρ_est (X (k + 1))) (X (k + 1)) <
      coverageCost Ω μ (ρ_est (X k)) (X k) ∧
      coverageCost Ω μ ρ_true (X (k + 1)) < coverageCost Ω μ ρ_true (X k) := by
    obtain ⟨hsub, he_u, h1, he_e, h2⟩ := h_steps k hk
    dsimp [X]; rw [adaptivePlacementOuterLoop_succ] at he_u h1 h2 ⊢
    have hj := adaptivePlacementOuterStep_joint_strict_decrease hconv htop hbdd hα hm
      (hmem k) hS hsub hρ_true hC_pos hC_Φ he_u h1 he_e h2 h_thm3 hμΩ
    exact ⟨hj.2.2.1, hj.2.2.2.1⟩
  have hchain (n) (hn1 : 1 ≤ n) (hnK : n ≤ K) : coverageCost Ω μ (ρ_est (X n)) (X n) <
      coverageCost Ω μ (ρ_est x₀) x₀ ∧ coverageCost Ω μ ρ_true (X n) <
        coverageCost Ω μ ρ_true x₀ := by
    induction n, hn1 using Nat.le_induction with
    | base => simpa [X] using hstep 0 hnK
    | succ d _ ih => exact ⟨(hstep d hnK).1.trans (ih (Nat.le_of_succ_le hnK)).1,
        (hstep d hnK).2.trans (ih (Nat.le_of_succ_le hnK)).2⟩
  obtain ⟨hmod_K, htrue_K⟩ := hchain K hK le_rfl
  have he_K : eLpNorm (fun q ↦ ρ_est (X K) q - ρ_true q) ⊤ (μ.restrict Ω) ≠ ⊤ := by
    obtain ⟨_, he_u, _, he_e, _⟩ := h_steps (K - 1) (Nat.sub_lt hK Nat.zero_lt_one)
    have hK_eq : (K - 1) + 1 = K := Nat.sub_add_cancel hK
    have hsplit : (fun q ↦ ρ_est (X K) q - ρ_true q) =
        (fun q ↦ ρ_est (X ((K - 1) + 1)) q - ρ_est (X (K - 1)) q) +
          (fun q ↦ ρ_est (X (K - 1)) q - ρ_true q) := by
      ext q; simp only [Pi.add_apply, hK_eq]; ring
    rw [hsplit]
    exact ((eLpNorm_add_le (p := ⊤) (μ := μ.restrict Ω) le_top).trans_lt
      (ENNReal.add_lt_top.mpr ⟨he_u.lt_top, he_e.lt_top⟩)).ne
  exact ⟨hmem K, hmod_K, htrue_K, prediction_error_bound_strict_decrease Ω μ ρ_est ρ_true x₀ (X K)
    hC_Φ he_K h_thm3 (hmem K) htrue_K⟩
end LoopTheorems
/-! ### Joint 2D Planar Non-Vacuity Verification on `(0, 2) × (0, 1)` -/
section PlanarClosedLoopWitness
open EuclideanGeometry
private abbrev planarBox (s t : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s ∧ p 1 ∈ t}
private lemma planarBox_subset_closedBall {s : Set ℝ} (hs : s ⊆ Ioo 0 2) :
    planarBox s (Ioo 0 1) ⊆ closedBall 0 3 := fun p hp ↦ by
  rw [mem_closedBall, dist_zero_right]; have hd := dist_sq_eq p 0
  simp only [PiLp.zero_apply, sub_zero, dist_zero_right] at hd
  have a := hs hp.1; have b := hp.2; rw [mem_Ioo] at a b; nlinarith [norm_nonneg p]
private lemma isOpen_planarBox {a b c d : ℝ} : IsOpen (planarBox (Ioo a b) (Ioo c d)) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
private lemma setIntegral_Ioo_linear {a b c d : ℝ} (hab : a ≤ b) :
    ∫ t in Ioo a b, (c + d * t) ∂volume = c * (b - a) + d * (b ^ 2 - a ^ 2) / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hd (x) (_ : x ∈ uIcc a b) : HasDerivAt (fun t ↦ c * t + d * (t * t) / 2) (c + d * x) x :=
    ((hasDerivAt_id' x).const_mul c |>.congr_deriv (mul_one c)).add
      ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul d).div_const 2 |>.congr_deriv
        (by ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable a b)]; ring
private lemma setIntegral_planarBox_tilt (g : ℝ → ℝ) (s : Set ℝ) (ε₀ : ℝ) :
    ∫ p in planarBox s (Ioo 0 1), (1 / 2 + ε₀ * (p 1 - 1 / 2)) * g (p 0) ∂volume =
      (1 / 2 : ℝ) * ∫ x in s, g x ∂volume := by
  have hpre := volume_preserving_planarMeasurableEquiv.setIntegral_preimage_emb
    planarMeasurableEquiv.measurableEmbedding
    (fun z : ℝ × ℝ ↦ g z.1 * ((1 / 2 - ε₀ / 2) + ε₀ * z.2)) (s ×ˢ Ioo 0 1)
  have hpe : planarMeasurableEquiv ⁻¹' (s ×ˢ Ioo 0 1) = planarBox s (Ioo 0 1) := by ext p; simp
  simp_rw [show ∀ p, (1 / 2 + ε₀ * (p 1 - 1 / 2)) * g (p 0) = g (planarMeasurableEquiv p).1 *
    ((1 / 2 - ε₀ / 2) + ε₀ * (planarMeasurableEquiv p).2) from fun p ↦ by simp; ring]
  rw [hpe] at hpre; rw [hpre, setIntegral_prod_mul (μ := volume) (ν := volume) g
    (fun y : ℝ ↦ (1 / 2 - ε₀ / 2) + ε₀ * y) s (Ioo 0 1), setIntegral_Ioo_linear (by norm_num)]
  norm_num; ring
private lemma mass_and_centroid_unit_planarBox (a ε₀ : ℝ) {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : ∀ q, ρ q = 1 / 2 + ε₀ * (q 1 - 1 / 2)) (s : Set ℝ) (hs_sub : s ⊆ Ioo 0 2)
    (hs_ae : s =ᵐ[volume] Ioo a (a + 1)) : (∫ q in planarBox s (Ioo 0 1), ρ q ∂volume = 1 / 2) ∧
      euclideanCentroid (planarBox s (Ioo 0 1)) volume ρ 0 = a + 1 / 2 := by
  have hm : ∫ q in planarBox s (Ioo 0 1), ρ q ∂volume = 1 / 2 := by
    rw [show ρ = fun q ↦ (1 / 2 + ε₀ * (q 1 - 1 / 2)) * 1 by ext q; rw [hρ, mul_one],
      setIntegral_planarBox_tilt (fun _ ↦ 1), setIntegral_congr_set hs_ae, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, add_sub_cancel_left]; norm_num
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ ρ q • q) := by
    rw [funext hρ]; exact (continuous_const.add (continuous_const.mul
      (((EuclideanSpace.proj 1).continuous).sub continuous_const))).smul continuous_id
  have hp : (∫ q in planarBox s (Ioo 0 1), ρ q • q ∂volume) 0 =
      ∫ q in planarBox s (Ioo 0 1), ρ q * q 0 ∂volume :=
    ((EuclideanSpace.proj (0 : Fin 2)).integral_comp_comm
      ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 3)).mono_set
        (planarBox_subset_closedBall hs_sub))).symm
  refine ⟨hm, ?_⟩; rw [euclideanCentroid_def, hm, PiLp.smul_apply, smul_eq_mul, hp,
    show (fun q : EuclideanSpace ℝ (Fin 2) ↦ ρ q * q 0) = fun q ↦ (1 / 2 + ε₀ * (q 1 - 1 / 2)) *
      (0 + 1 * q 0) by ext q; rw [hρ]; ring, setIntegral_planarBox_tilt (fun x ↦ 0 + 1 * x),
    setIntegral_congr_set hs_ae, setIntegral_Ioo_linear (by linarith)]; norm_num; ring
private lemma eLpNorm_tilt_le {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_sub : ∀ q ∈ Ω, |q 1 - 1 / 2| ≤ 1 / 2) (hΩ_meas : MeasurableSet Ω)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (c : ℝ) (hg : ∀ q, g q = c * (q 1 - 1 / 2)) :
    eLpNorm g ⊤ (volume.restrict Ω) ≠ ⊤ ∧ (eLpNorm g ⊤ (volume.restrict Ω)).toReal ≤ |c| / 2 := by
  have hm : AEStronglyMeasurable g (volume.restrict Ω) := by rw [funext hg]; exact
    (continuous_const.mul (((EuclideanSpace.proj 1).continuous).sub
      continuous_const)).aestronglyMeasurable
  have hb : eLpNorm g ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal (|c| / 2) := by
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) hm
      (ae_restrict_of_forall_mem hΩ_meas fun q hq ↦ by
        rw [hg, Real.norm_eq_abs, abs_mul]
        linarith [mul_le_mul_of_nonneg_left (hΩ_sub q hq) (abs_nonneg c)])
  exact ⟨(hb.trans_lt ENNReal.ofReal_lt_top).ne, (ENNReal.toReal_mono
    ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (by positivity))⟩
private lemma coverageCost_planarBox_uniform_ge (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (1 / 128 : ℝ) ≤
      coverageCost (planarBox (Ioo 0 2) (Ioo 0 1)) volume (fun _ ↦ (1 / 2 : ℝ)) x := by
  let Ω := planarBox (Ioo 0 2) (Ioo 0 1)
  have hbdd := (isBounded_closedBall (x := 0) (r := 3)).subset
    (planarBox_subset_closedBall rfl.subset)
  obtain ⟨m, ⟨hm0, hm2⟩, hsep⟩ : ∃ m : ℝ, (0 ≤ m - 1 / 8 ∧ m + 1 / 8 ≤ 2) ∧
      ∀ j : Fin 2, (3 / 8 : ℝ) ≤ |x j 0 - m| := by
    by_contra! h; obtain ⟨j1, h1⟩ := h (1 / 8) (by norm_num); obtain ⟨j2, h2⟩ := h (7 / 8)
      (by norm_num); obtain ⟨j3, h3⟩ := h (13 / 8) (by norm_num)
    fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
      linarith [abs_lt.mp h1, abs_lt.mp h2, abs_lt.mp h3]
  let U := planarBox (Ioo (m - 1 / 8) (m + 1 / 8)) (Ioo 0 1)
  have hU_sub : U ⊆ Ω := fun q ⟨hq0, hq1⟩ ↦ ⟨⟨hm0.trans_lt hq0.1, hq0.2.trans_le hm2⟩, hq1⟩
  have hint : IntegrableOn (fun q ↦ (1 / 2 : ℝ) * Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin 2 ↦ dist q (x j) ^ 2)) Ω volume := by
    have heq (q) : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ dist q (x j) ^ 2) =
        min (dist q (x 0) ^ 2) (dist q (x 1) ^ 2) := le_antisymm
      (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp)))
      (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp)
    simp_rw [heq]; exact ((continuous_const.mul (((continuous_id.dist continuous_const).pow 2).min
      ((continuous_id.dist continuous_const).pow 2))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 3)).mono_set (planarBox_subset_closedBall rfl.subset)
  rw [coverageCost_eq_integral_inf isOpen_planarBox.measurableSet hbdd
    (integrableOn_const (hs := hbdd.measure_lt_top.ne)) x]
  refine (by
      have hu := setIntegral_planarBox_tilt (fun _ ↦ 1 / 16) (Ioo (m - 1 / 8) (m + 1 / 8)) 0
      simp only [zero_mul, add_zero, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ m + 1 / 8 - (m - 1 / 8))] at hu
      rw [setIntegral_const, smul_eq_mul, Measure.real]; change _ ≤ (volume U).toReal * _
      linarith : (1 / 128 : ℝ) ≤ ∫ _ in U, (1 / 32 : ℝ) ∂volume).trans <|
    (setIntegral_mono_on (integrableOn_const (hs := (hbdd.subset hU_sub).measure_lt_top.ne))
      (hint.mono_set hU_sub) isOpen_planarBox.measurableSet fun q hq ↦ by
        have hle (j : Fin 2) : (1 / 16 : ℝ) ≤ dist q (x j) ^ 2 := by
          have hq0 := hq.1; rw [mem_Ioo] at hq0; have hs := hsep j
          have hsq : (1 / 16 : ℝ) ≤ (q 0 - x j 0) ^ 2 := by
            rcases abs_choice (x j 0 - m) with h | h <;> rw [h] at hs <;> nlinarith
          rw [dist_sq_eq]; nlinarith [sq_nonneg (q 1 - x j 1)]
        linarith [Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ hle j]).trans
      (setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num)
        (Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)) (Eventually.of_forall hU_sub))
/-- Concrete 2D planar closed-loop non-vacuity verification on `(0, 2) × (0, 1)` (`N = 2`). -/
theorem exists_planar_closedLoop_descent_witness :
    let Ω := {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo (0 : ℝ) 2 ∧ p 1 ∈ Ioo (0 : ℝ) 1}
    ∃ (S_θ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρ_true : EuclideanSpace ℝ (Fin 2) → ℝ) (x_k : Fin 2 → EuclideanSpace ℝ (Fin 2)) (C_Φ : ℝ),
      let x_next := adaptivePlacementOuterStep Ω volume S_θ 1 1 x_k
      let ρ_est := learnedImportanceField Ω volume S_θ
      x_k 0 ≠ x_k 1 ∧ x_next 0 ≠ x_next 1 ∧ (∀ i, x_k i ∈ Ω) ∧ (∀ i, x_next i ∈ Ω) ∧
      IsDiscreteLloydStep Ω volume (ρ_est x_k) 1 x_k x_next ∧
      IsDiscreteLloydIter Ω volume (ρ_est x_k) 1 1 x_k x_next ∧
      (∫ q in Ω, ρ_true q ∂volume = 1) ∧ (∫ q in Ω, ρ_est x_k q ∂volume = 1) ∧
      (∫ q in Ω, ρ_est x_next q ∂volume = 1) ∧ ρ_true ≠ ρ_est x_k ∧ ρ_true ≠ ρ_est x_next ∧
      ρ_est x_k ≠ ρ_est x_next ∧ 0 < domainGeometryConst Ω volume 2 ∧ 0 < C_Φ ∧
      lloydEnergyChange Ω volume (ρ_est x_k) x_k x_next < 0 ∧
      (eLpNorm (fun q ↦ ρ_est x_next q - ρ_est x_k q) ⊤ (volume.restrict Ω)).toReal <
        -lloydEnergyChange Ω volume (ρ_est x_k) x_k x_next / domainGeometryConst Ω volume 2 ∧
      lloydEnergyChange Ω volume (ρ_est x_k) x_k x_next < -2 * domainGeometryConst Ω volume 2 *
        (eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (volume.restrict Ω)).toReal ∧
      (∀ x, (∀ i, x i ∈ Ω) →
        eLpNorm (fun q ↦ ρ_est x q - ρ_true q) ⊤ (volume.restrict Ω) ≠ ⊤ ∧
        (eLpNorm (fun q ↦ ρ_est x q - ρ_true q) ⊤ (volume.restrict Ω)).toReal ≤
          C_Φ * coverageCost Ω volume ρ_true x) ∧
      coverageCost Ω volume (ρ_est x_next) x_next < coverageCost Ω volume (ρ_est x_k) x_k ∧
      coverageCost Ω volume ρ_true x_next < coverageCost Ω volume ρ_true x_k ∧
      (eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (volume.restrict Ω) ≠ ⊤ ∧
        (eLpNorm (fun q ↦ ρ_est x_next q - ρ_true q) ⊤ (volume.restrict Ω)).toReal ≤
          C_Φ * coverageCost Ω volume ρ_true x_next ∧
        C_Φ * coverageCost Ω volume ρ_true x_next < C_Φ * coverageCost Ω volume ρ_true x_k) := by
  intro Ω; have hopen : IsOpen Ω := isOpen_planarBox
  have hconv : Convex ℝ Ω := ((convex_Ioo 0 2).linear_preimage
    (EuclideanSpace.proj 0).toLinearMap).inter ((convex_Ioo 0 1).linear_preimage
      (EuclideanSpace.proj 1).toLinearMap)
  have hbdd := (isBounded_closedBall (x := 0) (r := 3)).subset
    (planarBox_subset_closedBall rfl.subset)
  have hvol : volume.real Ω = 2 := by
    have h := setIntegral_planarBox_tilt (fun _ ↦ 2) (Ioo 0 2) 0
    simp only [zero_mul, add_zero, show (1 / 2 : ℝ) * 2 = 1 by norm_num, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo] at h; norm_num at h; exact h
  have hC_pos : 0 < domainGeometryConst Ω volume 2 := domainGeometryConst_pos_of_open hopen hbdd
    ⟨planarPoint 1 (1 / 2), by simp only [Ω, mem_ofPred_eq, planarPoint_apply_zero,
      planarPoint_apply_one, mem_Ioo]; norm_num⟩
  have hC_le : domainGeometryConst Ω volume 2 ≤ 10 := by
    have hd : diam Ω ≤ Real.sqrt 5 := diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun p hp q
      hq ↦ Real.le_sqrt_of_sq_le <| by
        rw [dist_sq_eq]; have a := hp.1; have b := hp.2; have c := hq.1; have d := hq.2
        rw [mem_Ioo] at a b c d; nlinarith
    have h1 := voronoiSecondMomentSup_le_diam_sq_mul_measure hopen.measurableSet hbdd
      (μ := volume) 2 hbdd.measure_lt_top.ne
    have h2 := (pow_le_pow_left₀ diam_nonneg hd 2).trans_eq (Real.sq_sqrt (by norm_num))
    rw [domainGeometryConst_def]; nlinarith
  let ε (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 10000 : ℝ) * (1 + x 0 0)
  let S_θ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    1 + 2 * ε x * (q 1 - 1 / 2)
  let ρ_true : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
  let x_k := ![planarPoint (1 / 4) (1 / 2), planarPoint (7 / 4) (1 / 2)]
  let x_next := adaptivePlacementOuterStep Ω volume S_θ 1 1 x_k
  let ρ_est := learnedImportanceField Ω volume S_θ
  have hS_int_val (x) : ∫ q in Ω, S_θ x q ∂volume = 2 := by
    rw [show S_θ x = fun q ↦ (2 : ℝ) * ((1 / 2 + ε x * (q 1 - 1 / 2)) * 1) by ext q; ring,
      integral_const_mul, setIntegral_planarBox_tilt (fun _ ↦ 1), setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo]; norm_num
  have hρ_est_eq (x q) : ρ_est x q = 1 / 2 + ε x * (q 1 - 1 / 2) := by
    dsimp [ρ_est]; rw [learnedImportanceField_def, normalizedSourceDensity_apply, hS_int_val x]
    dsimp [S_θ]; ring
  have hS_int (x) : IntegrableOn (S_θ x) Ω volume := ((continuous_const.add (continuous_const.mul
    (((EuclideanSpace.proj 1).continuous).sub continuous_const))).continuousOn
    |>.integrableOn_compact (isCompact_closedBall 0 3)).mono_set
      (planarBox_subset_closedBall rfl.subset)
  have hx_k_mem : ∀ i : Fin 2, x_k i ∈ Ω := by simp only [Fin.forall_fin_two, Ω, x_k,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_ofPred_eq,
    planarPoint_apply_zero, planarPoint_apply_one, mem_Ioo]; norm_num
  have hx_k_ne : x_k 0 ≠ x_k 1 := fun h ↦ by
    have h0 := congrArg (fun p ↦ p 0) h; simp only [x_k, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, planarPoint_apply_zero] at h0; norm_num at h0
  have hx_k_inj : Function.Injective x_k := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hd01 (q : EuclideanSpace ℝ (Fin 2)) : dist q (x_k 0) ≤ dist q (x_k 1) ↔ q 0 ≤ 1 := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq]; simp only [x_k,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, planarPoint_apply_zero,
      planarPoint_apply_one]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hV0 : domainVoronoiCell Ω x_k 0 = planarBox (Ioc 0 1) (Ioo 0 1) := by
    ext q; simp only [mem_domainVoronoiCell_dist_iff, Fin.forall_fin_two, Fin.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true, hd01 q, mem_ofPred, mem_Ioo, mem_Ioc]
    exact ⟨fun ⟨⟨a, b⟩, _, c⟩ ↦ ⟨⟨a.1, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ ↦ ⟨⟨⟨a, by linarith⟩, b⟩,
      le_rfl, c⟩⟩
  have hV1 : domainVoronoiCell Ω x_k 1 = planarBox (Ioo 1 2) (Ioo 0 1) := by
    ext q; have hlt1 (j : Fin 2) : j < 1 ↔ j = 0 := by fin_cases j <;> decide
    have hd10 : dist q (x_k 1) < dist q (x_k 0) ↔ 1 < q 0 := by rw [← not_le, hd01, not_le]
    simp only [mem_domainVoronoiCell_dist_iff, Fin.forall_fin_two, hlt1, forall_eq, hd10,
      mem_ofPred, mem_Ioo]
    exact ⟨fun ⟨⟨a, b⟩, _, c⟩ ↦ ⟨⟨c, a.2⟩, b⟩, fun ⟨⟨c, a2⟩, b⟩ ↦ ⟨⟨⟨by linarith, a2⟩, b⟩,
      ⟨(hd10.mpr c).le, le_rfl⟩, c⟩⟩
  have ⟨hM0, hc0_0⟩ := mass_and_centroid_unit_planarBox 0 (ε x_k) (hρ_est_eq x_k) (Ioc 0 1)
    (fun t ht ↦ ⟨ht.1, ht.2.trans_lt one_lt_two⟩) (by simpa using Ioo_ae_eq_Ioc.symm)
  have ⟨hM1, hc1_0⟩ := mass_and_centroid_unit_planarBox 1 (ε x_k) (hρ_est_eq x_k) (Ioo 1 2)
    (fun t ht ↦ ⟨zero_lt_one.trans ht.1, ht.2⟩) (by norm_num)
  rw [← hV0] at hM0 hc0_0; rw [← hV1] at hM1 hc1_0
  have hρk_nonneg (q) (hq : q ∈ Ω) : 0 ≤ ρ_est x_k q := by
    rw [hρ_est_eq]; have h0 := (hx_k_mem 0).1; have h1 := hq.2; rw [mem_Ioo] at h0 h1
    dsimp [ε]; nlinarith
  have hρk_int := integrableOn_learnedImportanceField (hS_int x_k)
  have hMi_all (i : Fin 2) : 0 < ∫ q in domainVoronoiCell Ω x_k i, ρ_est x_k q ∂volume := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> [rw [hM0]; rw [hM1]] <;> norm_num
  have hx_next_eq_step : x_next = convexDiscreteLloydStep Ω volume (ρ_est x_k) 1 x_k := by
    dsimp [x_next]; rw [adaptivePlacementOuterStep_def, convexDiscreteLloydIter_def, iterate_one]
  have hstep_alg : IsDiscreteLloydStep Ω volume (ρ_est x_k) 1 x_k x_next :=
    (isDiscreteLloydStep_iff_eq_convexDiscreteLloydStep hconv (Or.inl hopen) hbdd hρk_nonneg
      hρk_int (by norm_num) hx_k_mem hx_k_inj hMi_all).mpr hx_next_eq_step
  have hiter_alg : IsDiscreteLloydIter Ω volume (ρ_est x_k) 1 1 x_k x_next :=
    (isDiscreteLloydIter_one _ _ _ _ _ _).mpr hstep_alg
  have hx_next_cent (i : Fin 2) :
      x_next i = euclideanCentroid (domainVoronoiCell Ω x_k i) volume (ρ_est x_k) := by
    have hA_sub := domainVoronoiCell_subset_domain Ω x_k i
    rw [hx_next_eq_step, convexDiscreteLloydStep_apply,
      cellCentroid_withDensity_eq_euclideanCentroid
        (measurableSet_domainVoronoiCell hopen.measurableSet x_k i)
        (fun q hq ↦ hρk_nonneg q (hA_sub hq)) (hρk_int.mono_set hA_sub) (hMi_all i) (x_k i)]
    simp
  have hx_next_00 : x_next 0 0 = 1 / 2 := by rw [hx_next_cent 0, hc0_0, zero_add]
  have hx_next_ne : x_next 0 ≠ x_next 1 := fun h ↦ by
    have h0 := congrArg (· 0) h; rw [hx_next_00, hx_next_cent 1, hc1_0] at h0; norm_num at h0
  have hlloyd_le : lloydEnergyChange Ω volume (ρ_est x_k) x_k x_next ≤ -1 / 32 := by
    have hle := coverageCost_relaxedDomainLloydStep_le hopen.measurableSet hbdd hρk_nonneg hρk_int
      1 x_k
    have hceq (i : Fin 2) : cellCentroid (volume.withDensity fun q ↦ ENNReal.ofReal (ρ_est x_k q))
        (domainVoronoiCell Ω x_k i) (x_k i) = x_next i :=
      (congrFun (relaxedDomainLloydStep_one Ω _ x_k) i).symm
    have hnsq : (1 / 16 : ℝ) ≤ ‖x_k 0 - x_next 0‖ ^ 2 := by
      rw [← dist_eq_norm, dist_sq_eq, hx_next_00]; simp only [x_k, Matrix.cons_val_zero,
        planarPoint_apply_zero]; nlinarith [sq_nonneg (x_k 0 1 - x_next 0 1)]
    change coverageCost Ω volume (ρ_est x_k) x_next ≤ _ at hle
    rw [Fin.sum_univ_two, hM0, hM1, hceq 0, hceq 1] at hle; rw [lloydEnergyChange_def]
    nlinarith [sq_nonneg ‖x_k 1 - x_next 1‖]
  have hΩ_sub (q) (hq : q ∈ Ω) : |q 1 - 1 / 2| ≤ 1 / 2 := by
    have h1 := hq.2; rw [mem_Ioo] at h1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htilt (g) (c) (hg : ∀ q, g q = c * (q 1 - 1 / 2)) :=
    eLpNorm_tilt_le hΩ_sub hopen.measurableSet (g := g) c hg
  have hε_k : ε x_k = 1 / 8000 := by
    simp only [ε, x_k, Matrix.cons_val_zero, planarPoint_apply_zero]; norm_num
  have hε_next : ε x_next = 3 / 20000 := by dsimp [ε]; rw [hx_next_00]; norm_num
  obtain ⟨he_upd, hupd_le⟩ := htilt (fun q ↦ ρ_est x_next q - ρ_est x_k q) (ε x_next - ε x_k)
    (fun q ↦ by rw [hρ_est_eq, hρ_est_eq]; ring)
  have h_thm1 : (eLpNorm (fun q ↦ ρ_est x_next q - ρ_est x_k q) ⊤ (volume.restrict Ω)).toReal <
      -lloydEnergyChange Ω volume (ρ_est x_k) x_k x_next / domainGeometryConst Ω volume 2 := by
    have h1 := hupd_le.trans_eq (by rw [hε_next, hε_k]; norm_num : |ε x_next - ε x_k| / 2 =
      1 / 80000)
    have h2 : (1 / 320 : ℝ) ≤ -lloydEnergyChange Ω volume (ρ_est x_k) x_k x_next /
      domainGeometryConst Ω volume 2 := by rw [le_div_iff₀ hC_pos]; nlinarith
    linarith
  obtain ⟨he_err, herr_k_le⟩ := htilt (fun q ↦ ρ_est x_k q - ρ_true q) (ε x_k)
    (fun q ↦ by rw [hρ_est_eq]; dsimp [ρ_true]; ring)
  have h_thm2 : lloydEnergyChange Ω volume (ρ_est x_k) x_k x_next < -2 *
      domainGeometryConst Ω volume 2 *
        (eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (volume.restrict Ω)).toReal := by
    have h1 := herr_k_le.trans_eq (by rw [hε_k]; norm_num : |ε x_k| / 2 = 1 / 16000)
    linarith [mul_le_mul_of_nonneg_right hC_le (ENNReal.toReal_nonneg
      (a := eLpNorm (fun q ↦ ρ_est x_k q - ρ_true q) ⊤ (volume.restrict Ω)))]
  have h_thm3 (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hx : ∀ i : Fin 2, x i ∈ Ω) :
      eLpNorm (fun q ↦ ρ_est x q - ρ_true q) ⊤ (volume.restrict Ω) ≠ ⊤ ∧
      (eLpNorm (fun q ↦ ρ_est x q - ρ_true q) ⊤ (volume.restrict Ω)).toReal ≤
        (1 : ℝ) * coverageCost Ω volume ρ_true x := by
    obtain ⟨he_x, hle_x⟩ := htilt (fun q ↦ ρ_est x q - ρ_true q) (ε x)
      (fun q ↦ by rw [hρ_est_eq]; dsimp [ρ_true]; ring)
    have hx0 := (hx 0).1; rw [mem_Ioo] at hx0
    have hε_abs : |ε x| / 2 ≤ 3 / 20000 := by dsimp [ε]; rw [abs_of_pos (by linarith)]; linarith
    exact ⟨he_x, by linarith [hle_x.trans hε_abs, coverageCost_planarBox_uniform_ge x]⟩
  have hx_next_mem := convexDiscreteLloydIter_mem_domain hconv (Or.inl hopen) hbdd hρk_int
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) 1 hx_k_mem
  have hdesc_true := true_coverage_strict_decrease hopen.measurableSet hbdd hρk_int
    (integrableOn_const (hs := hbdd.measure_lt_top.ne)) he_err hx_k_mem hx_next_mem h_thm2
    hbdd.measure_lt_top.ne
  let q_t := planarPoint 1 (3 / 4)
  have hval (x) : learnedImportanceField Ω volume S_θ x q_t = 1 / 2 + ε x / 4 := by
    change ρ_est x q_t = _; rw [hρ_est_eq]; simp only [q_t, planarPoint_apply_one]; ring
  have hne {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (h : f q_t ≠ g q_t) : f ≠ g :=
    fun e ↦ h (congrFun e _)
  refine ⟨S_θ, ρ_true, x_k, 1, hx_k_ne, hx_next_ne, hx_k_mem, hx_next_mem, hstep_alg, hiter_alg,
    by dsimp [ρ_true]; rw [setIntegral_const, smul_eq_mul, hvol]; norm_num,
    setIntegral_normalizedSourceDensity_eq_one (by rw [hS_int_val]; norm_num),
    setIntegral_normalizedSourceDensity_eq_one (by rw [hS_int_val]; norm_num),
    hne (by rw [hval, hε_k]; norm_num [ρ_true]),
    hne (by rw [hval, hε_next]; norm_num [ρ_true]),
    hne (by rw [hval, hval, hε_k, hε_next]; norm_num),
    hC_pos, one_pos, by linarith, h_thm1, h_thm2, h_thm3,
    model_relative_coverage_strict_decrease hopen.measurableSet hbdd hρk_int
      (integrableOn_learnedImportanceField (hS_int x_next)) he_upd hx_next_mem hC_pos h_thm1
      hbdd.measure_lt_top.ne, hdesc_true, prediction_error_bound_strict_decrease Ω volume ρ_est
      ρ_true x_k x_next one_pos (h_thm3 x_next hx_next_mem).1 (fun x hx _ ↦ (h_thm3 x hx).2)
      hx_next_mem hdesc_true⟩
end PlanarClosedLoopWitness
end Papers.arxiv_2509_10363
end
