module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Voronoi Partitions, Delaunay Graphs, and Time-Varying Coverage Cost

Formalization of Section II ("Preliminaries: Voronoi Partitions and Delaunay Graph") and
Section III ("Problem Statement") of Brandon Bao, Jorge Cortés, and Sonia Martínez,
*Distributed Time-Varying Coverage Control via Singular Perturbations* (`arXiv:2512.02163`).

## Main declarations

* `Papers.arxiv_2512_02163.AgentConfig`: agent position configuration $p = (p_1, \dots, p_n)$
  in $(\mathbb{R}^d)^n$.
* `Papers.arxiv_2512_02163.voronoiRegion`: restricted Voronoi cell $V_i(p) \subseteq Q$.
* `Papers.arxiv_2512_02163.delaunayNeighbors`,
  `Papers.arxiv_2512_02163.delaunayTwoHopNeighbors`: 1-hop and 2-hop Delaunay neighbor sets
  $N_i(p)$ and $N_i^2(p)$.
* `Papers.arxiv_2512_02163.locationalCost`, `Papers.arxiv_2512_02163.voronoiCellCost`:
  coverage cost $H(p, t)$ and its Voronoi-partition sum decomposition.
* `Papers.arxiv_2512_02163.voronoiMass`, `Papers.arxiv_2512_02163.voronoiCentroid`:
  Voronoi region mass $m_i(p, t)$ and centroid $c_i(p, t)$.
* `Papers.arxiv_2512_02163.locationalCost_eq_voronoiCellCost`,
  `Papers.arxiv_2512_02163.voronoiCellCost_le_of_partition`: equivalence of global locational
  cost $H(p, t)$ and Voronoi-cell sum cost, and optimality of the Voronoi partition.
* `Papers.arxiv_2512_02163.hasFDerivAt_locationalCost_update`,
  `Papers.arxiv_2512_02163.voronoiCostGrad_eq_two_smul_mass_sub_centroid`,
  `Papers.arxiv_2512_02163.cvt_criticality_iff`,
  `Papers.arxiv_2512_02163.fderiv_locationalCost_update_eq_zero_iff`,
  `Papers.arxiv_2512_02163.isLocalMin_locationalCost_implies_cvt`,
  `Papers.arxiv_2512_02163.isLocalMin_joint_locationalCost_implies_cvt`,
  `Papers.arxiv_2512_02163.IsLloydSolution`,
  `Papers.arxiv_2512_02163.lloyd_time_varying_cvt_obstruction`: Fréchet derivative of $H$,
  centroid gradient identity, Centroidal Voronoi Tessellation (CVT) criticality and single-agent
  / joint local minima, static Lloyd dynamics, and non-convergence obstruction for time-varying
  densities.
* `Papers.arxiv_2512_02163.densityEx1`, `Papers.arxiv_2512_02163.densityEx2`,
  `Papers.arxiv_2512_02163.densityEx3`, `Papers.arxiv_2512_02163.densityEx4`: benchmark
  time-varying Gaussian target densities from Examples IV.2 and V.6.

## Source correspondence

* `arxiv.tex`:
  - Eq. `(1)`: `voronoiRegion`, `mem_voronoiRegion_iff`,
    `iUnion_voronoiRegion_eq`, `disjoint_interior_voronoiRegion`,
    `voronoiRegion_inter_subset_frontier`.
  - Section II (`N_i`, `N_i^2`, and eq. on 2-hop rewrite): `delaunayNeighbors`,
    `delaunayTwoHopNeighbors`, `delaunayNeighbors_symm`, `delaunayTwoHopNeighbors_symm`,
    `mem_delaunayTwoHopNeighbors_iff'`.
  - Eq. `(7)` and Eq. `(8)`:
    `locationalCost`, `voronoiCellCost`, `locationalCost_eq_voronoiCellCost`,
    `locationalCost_le_of_partition`, `voronoiCellCost_le_of_partition`.
  - Eqs. `(9)`–`(13)` (`\label{def: dHdp}`, and line 393): `voronoiMass`,
    `voronoiCentroid`, `voronoiMass_pos`, `voronoiCentroid_mem`,
    `hasFDerivAt_locationalCost_update`, `voronoiCostGrad_eq_two_smul_mass_sub_centroid`,
    `hasFDerivAt_locationalCost_update_eq_centroid`, `cvt_criticality_iff`,
    `fderiv_locationalCost_update_eq_zero_iff`, `isLocalMin_locationalCost_implies_cvt`,
    `isLocalMin_joint_locationalCost_implies_cvt`, `IsLloydSolution`,
    `lloyd_time_varying_cvt_obstruction`.
  - Examples IV.2 and V.6: `densityEx1`, `densityEx2`, `densityEx3`, `densityEx4`.

## Formalization notes

* Eq. `(11)` (`\label{def: dHdp 2}`, line 416 of `arxiv.tex`) writes
  $\frac{\partial H}{\partial p_i} = -2 m_i (p_i - c_i)^\top$, which has the opposite sign of
  eq. `(9)` ($\int_{V_i(p)} -2(q - p_i)\phi(q,t)\,dq = 2 m_i (p_i - c_i)$); disproved in
  `erratum_def_dHdp2_counterexample` and `erratum_def_dHdp2_fderiv_counterexample`, and
  formalized with the corrected sign in `voronoiCostGrad_eq_two_smul_mass_sub_centroid` and
  `hasFDerivAt_locationalCost_update_eq_centroid`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

section VoronoiGeometry

variable {d n : ℕ}

/-- Spatial configuration of `n` agents in `ℝ^d`, represented on `EuclideanSpace ℝ (Fin d)`. -/
abbrev AgentConfig (d n : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

/-- Closed Voronoi cell $V_i(p) = \{q \in Q : \forall j \ne i,\, \|q - p_i\| \le \|q - p_j\|\}$
restricted to the spatial domain $Q \subseteq \mathbb{R}^d$. -/
noncomputable def voronoiRegion (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (i : Fin n) : Set (EuclideanSpace ℝ (Fin d)) :=
  Q ∩ Metric.voronoiCell (Set.range p) (p i)

/-- Defining equality for `voronoiRegion`. -/
theorem voronoiRegion_def (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n) (i : Fin n) :
    voronoiRegion Q p i = Q ∩ Metric.voronoiCell (Set.range p) (p i) := rfl

/-- Membership characterization of `voronoiRegion` matching eq. `(1)`. -/
@[simp, grind =]
theorem mem_voronoiRegion_iff {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {i : Fin n} {q : EuclideanSpace ℝ (Fin d)} :
    q ∈ voronoiRegion Q p i ↔ q ∈ Q ∧ ∀ j : Fin n, j ≠ i → ‖q - p i‖ ≤ ‖q - p j‖ := by
  simp only [voronoiRegion_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, dist_eq_norm, and_congr_right_iff]
  refine fun _ ↦ ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · exact h j hji

/-- Each agent position `p i ∈ Q` belongs to its own Voronoi region `voronoiRegion Q p i`. -/
theorem self_mem_voronoiRegion {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {i : Fin n} (hpi : p i ∈ Q) : p i ∈ voronoiRegion Q p i :=
  ⟨hpi, Metric.self_mem_voronoiCell _ _⟩

/-- Every Voronoi region `voronoiRegion Q p i` is closed whenever `Q` is closed. -/
theorem isClosed_voronoiRegion {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsClosed Q)
    (p : AgentConfig d n) (i : Fin n) : IsClosed (voronoiRegion Q p i) :=
  hQ.inter (Metric.isClosed_voronoiCell _ _)

/-- Every Voronoi region `voronoiRegion Q p i` is convex whenever `Q` is convex. -/
theorem convex_voronoiRegion {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Convex ℝ Q)
    (p : AgentConfig d n) (i : Fin n) : Convex ℝ (voronoiRegion Q p i) :=
  hQ.inter (Metric.convex_voronoiCell _ _)

/-- Every Voronoi region `voronoiRegion Q p i` is measurable whenever `Q` is measurable. -/
theorem measurableSet_voronoiRegion {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
    (p : AgentConfig d n) (i : Fin n) : MeasurableSet (voronoiRegion Q p i) :=
  hQ.inter (Metric.isClosed_voronoiCell _ _).measurableSet

/-- When `n > 0`, the Voronoi regions `voronoiRegion Q p i` cover the entire domain `Q`. -/
theorem iUnion_voronoiRegion_eq [NeZero n] (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) : (⋃ i : Fin n, voronoiRegion Q p i) = Q := by
  ext q
  simp only [Set.mem_iUnion, voronoiRegion_def, Set.mem_inter_iff]
  refine ⟨fun ⟨_, hq, _⟩ ↦ hq, fun hq ↦ ?_⟩
  have hcov := Metric.iUnion_voronoiCell_of_finite (Set.finite_range p) (Set.range_nonempty p)
  have hmem : q ∈ ⋃ x ∈ Set.range p, Metric.voronoiCell (Set.range p) x := by
    rw [hcov]; exact Set.mem_univ q
  rcases Set.mem_iUnion₂.mp hmem with ⟨_, ⟨i, rfl⟩, hqi⟩
  exact ⟨i, hq, hqi⟩

/-- 1-hop Delaunay neighbor set $N_i(p) = \{j \ne i : (V_i(p) \cap V_j(p)).\mathrm{Nonempty}\}$. -/
noncomputable def delaunayNeighbors (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ j ≠ i ∧ (voronoiRegion Q p i ∩ voronoiRegion Q p j).Nonempty

/-- Membership characterization for `delaunayNeighbors`. -/
@[simp, grind =]
theorem mem_delaunayNeighbors_iff {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {i j : Fin n} :
    j ∈ delaunayNeighbors Q p i ↔ j ≠ i ∧ (voronoiRegion Q p i ∩ voronoiRegion Q p j).Nonempty := by
  classical
  simp [delaunayNeighbors]

/-- An agent is never a 1-hop Delaunay neighbor of itself (`i ∉ N_i`). -/
theorem not_mem_delaunayNeighbors_self (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (i : Fin n) : i ∉ delaunayNeighbors Q p i := by
  simp

/-- Symmetry of the 1-hop Delaunay neighbor relation (`j ∈ N_i ↔ i ∈ N_j`). -/
theorem delaunayNeighbors_symm {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {i j : Fin n} : j ∈ delaunayNeighbors Q p i ↔ i ∈ delaunayNeighbors Q p j := by
  simp only [mem_delaunayNeighbors_iff, ne_comm, Set.inter_comm]

/-- Distinct sites whose restricted Voronoi regions meet form a `Metric.IsDelaunayPair`. -/
theorem isDelaunayPair_of_mem_delaunayNeighbors {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {i j : Fin n} (hp : p i ≠ p j)
    (hj : j ∈ delaunayNeighbors Q p i) :
    Metric.IsDelaunayPair (Set.range p) (p i) (p j) := by
  rcases mem_delaunayNeighbors_iff.mp hj with ⟨_, q, hqi, hqj⟩
  exact Metric.isDelaunayPair_iff.mpr ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hp, ⟨q, hqi.2, hqj.2⟩⟩

/-- 2-hop Delaunay neighbor set $N_i^2(p) = \{j \ne i : (N_i(p) \cap N_j(p)).\mathrm{Nonempty}\}$,
consisting of distinct agents sharing at least one common 1-hop Delaunay neighbor with `i`. -/
noncomputable def delaunayTwoHopNeighbors (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦
    j ≠ i ∧ ((delaunayNeighbors Q p i) ∩ (delaunayNeighbors Q p j)).Nonempty

/-- Membership characterization for `delaunayTwoHopNeighbors`. -/
@[simp, grind =]
theorem mem_delaunayTwoHopNeighbors_iff {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {i j : Fin n} :
    j ∈ delaunayTwoHopNeighbors Q p i ↔
      j ≠ i ∧ (∃ k : Fin n, k ∈ delaunayNeighbors Q p i ∧ k ∈ delaunayNeighbors Q p j) := by
  classical
  simp [delaunayTwoHopNeighbors, Finset.Nonempty]

/-- An agent is never a 2-hop Delaunay neighbor of itself (`i ∉ N_i^2`). -/
theorem not_mem_delaunayTwoHopNeighbors_self (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (i : Fin n) : i ∉ delaunayTwoHopNeighbors Q p i := by
  simp

/-- Symmetry of the 2-hop Delaunay neighbor relation (`j ∈ N_i^2 ↔ i ∈ N_j^2`). -/
theorem delaunayTwoHopNeighbors_symm {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {i j : Fin n} :
    j ∈ delaunayTwoHopNeighbors Q p i ↔ i ∈ delaunayTwoHopNeighbors Q p j := by
  simp only [mem_delaunayTwoHopNeighbors_iff, ne_comm]
  constructor <;> rintro ⟨hne, k, hki, hkj⟩ <;> exact ⟨hne, k, hkj, hki⟩

/-- For two distinct sites `x, z ∈ S` in `EuclideanSpace ℝ (Fin d)`, the intersection of their
closed Voronoi cells has Lebesgue measure zero because it lies in their perpendicular bisector
hyperplane. -/
theorem volume_inter_voronoiCell_eq_zero {S : Set (EuclideanSpace ℝ (Fin d))}
    {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hz : z ∈ S) (hxz : x ≠ z) :
    volume (Metric.voronoiCell S x ∩ Metric.voronoiCell S z) = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ (z - x)).toLinearMap
  let c : ℝ := (‖z‖ ^ 2 - ‖x‖ ^ 2) / 2
  let p₀ : EuclideanSpace ℝ (Fin d) := (c / ‖z - x‖ ^ 2) • (z - x)
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    AffineSubspace.mk' p₀ (LinearMap.ker L)
  have hne_vec : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have hnorm_pos : 0 < ‖z - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_vec)
  have hLp₀ : L p₀ = c := by
    change ⟪z - x, p₀⟫ = c
    dsimp [p₀]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  have hsub : Metric.voronoiCell S x ∩ Metric.voronoiCell S z ⊆ (H : Set _) := by
    intro y ⟨hyx, hyz⟩
    have h1 : 2 * ⟪y, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2 :=
      Metric.mem_bisectorHalfSpace_iff.mp
        (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp (Metric.mem_voronoiCell_iff.mp hyx z hz))
    have h2 : 2 * ⟪y, x - z⟫ ≤ ‖x‖ ^ 2 - ‖z‖ ^ 2 :=
      Metric.mem_bisectorHalfSpace_iff.mp
        (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp (Metric.mem_voronoiCell_iff.mp hyz x hx))
    have h2' : -(2 * ⟪y, z - x⟫) ≤ -(‖z‖ ^ 2 - ‖x‖ ^ 2) := by
      have : x - z = -(z - x) := (neg_sub z x).symm
      rw [this, inner_neg_right] at h2
      linarith
    have heq : ⟪y, z - x⟫ = c := by dsimp [c]; linarith
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub]
    have hLy : L y = c := by
      change ⟪z - x, y⟫ = c
      rwa [real_inner_comm]
    rw [hLy, hLp₀, sub_self]
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : p₀ + (z - x) ∈ H := by
      rw [htop]; exact AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin d)) (p₀ + (z - x))
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hmem
    have hLvec : L (z - x) = ‖z - x‖ ^ 2 := by
      change ⟪z - x, z - x⟫ = ‖z - x‖ ^ 2
      exact real_inner_self_eq_norm_sq _
    linarith
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne_top)

/-- Whenever agents `i` and `j` occupy distinct positions `p i ≠ p j`, their Voronoi regions
intersect on a set of Lebesgue measure zero. -/
theorem volume_inter_voronoiRegion_eq_zero (Q : Set (EuclideanSpace ℝ (Fin d)))
    {p : AgentConfig d n} {i j : Fin n} (hp : p i ≠ p j) :
    volume (voronoiRegion Q p i ∩ voronoiRegion Q p j) = 0 := by
  refine measure_mono_null ?_
    (volume_inter_voronoiCell_eq_zero (S := Set.range p) ⟨i, rfl⟩ ⟨j, rfl⟩ hp)
  exact Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right

private lemma not_mem_interior_voronoiRegion_of_mem_inter
    {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n} {i j : Fin n}
    (hp : p i ≠ p j) {q : EuclideanSpace ℝ (Fin d)}
    (hqj : q ∈ voronoiRegion Q p j) :
    q ∉ interior (voronoiRegion Q p i) := by
  intro hq_int
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq_int) with ⟨r, hr_pos, hr⟩
  set v : EuclideanSpace ℝ (Fin d) := p j - p i
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hp.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set δ : ℝ := r / (2 * ‖v‖)
  have hδ_pos : 0 < δ := by positivity
  set q' : EuclideanSpace ℝ (Fin d) := q + δ • v
  have hq'_ball : q' ∈ Metric.ball q r := by
    rw [Metric.mem_ball, dist_eq_norm, show q' - q = δ • v by simp [q'], norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    have hmul : δ * ‖v‖ = r / 2 := by
      dsimp [δ]
      field_simp [hv_pos.ne']
    linarith
  have hq'_mem : q' ∈ voronoiRegion Q p i := hr hq'_ball
  have hij : i ≠ j := fun h ↦ hp (by rw [h])
  have hq'_le : ‖q' - p i‖ ^ 2 ≤ ‖q' - p j‖ ^ 2 := by
    have hdist := (mem_voronoiRegion_iff.mp hq'_mem).2 j hij.symm
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hq_le : ‖q - p j‖ ^ 2 ≤ ‖q - p i‖ ^ 2 := by
    have hdist := (mem_voronoiRegion_iff.mp hqj).2 i hij
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hdiff_i : q' - p i = (q - p i) + δ • v := by simp [q', add_sub_right_comm]
  have hdiff_j : q' - p j = (q - p j) + δ • v := by simp [q', add_sub_right_comm]
  have hsq_diff : ‖q' - p i‖ ^ 2 - ‖q' - p j‖ ^ 2 =
      (‖q - p i‖ ^ 2 - ‖q - p j‖ ^ 2) + 2 * δ * ‖v‖ ^ 2 := by
    rw [hdiff_i, hdiff_j, norm_add_sq_real, norm_add_sq_real]
    have hinner : ⟪q - p i, δ • v⟫ - ⟪q - p j, δ • v⟫ = δ * ‖v‖ ^ 2 := by
      rw [← inner_sub_left, show (q - p i) - (q - p j) = v by simp [v], real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    linarith
  have hpos_term : 0 < 2 * δ * ‖v‖ ^ 2 := by positivity
  linarith

/-- Whenever agents `i` and `j` occupy distinct positions `p i ≠ p j`, the intersection of their
Voronoi regions lies inside the intersection of their frontiers (eq. `(1)`). -/
theorem voronoiRegion_inter_subset_frontier {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {i j : Fin n} (hp : p i ≠ p j) :
    voronoiRegion Q p i ∩ voronoiRegion Q p j ⊆
      frontier (voronoiRegion Q p i) ∩ frontier (voronoiRegion Q p j) := by
  intro q ⟨hqi, hqj⟩
  exact ⟨⟨subset_closure hqi, not_mem_interior_voronoiRegion_of_mem_inter hp hqj⟩,
    ⟨subset_closure hqj, not_mem_interior_voronoiRegion_of_mem_inter hp.symm hqi⟩⟩

/-- Whenever agents `i` and `j` occupy distinct positions `p i ≠ p j`, the interiors of their
Voronoi regions are disjoint. -/
theorem disjoint_interior_voronoiRegion {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {i j : Fin n} (hp : p i ≠ p j) :
    Disjoint (interior (voronoiRegion Q p i)) (interior (voronoiRegion Q p j)) := by
  rw [Set.disjoint_left]
  intro q hqi hqj
  exact (voronoiRegion_inter_subset_frontier hp ⟨interior_subset hqi, interior_subset hqj⟩).1.2 hqi

/-- Directed 2-hop characterization of `delaunayTwoHopNeighbors`: `j ∈ N_i^2(p)` iff `j ≠ i`
and there exists `k` with `k ∈ N_i(p)` and `j ∈ N_k(p)`. -/
theorem mem_delaunayTwoHopNeighbors_iff' {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {i j : Fin n} :
    j ∈ delaunayTwoHopNeighbors Q p i ↔
      j ≠ i ∧ ∃ k : Fin n, k ∈ delaunayNeighbors Q p i ∧ j ∈ delaunayNeighbors Q p k := by
  rw [mem_delaunayTwoHopNeighbors_iff]
  simp only [delaunayNeighbors_symm (i := j)]

end VoronoiGeometry

section CoverageMetric

variable {d n : ℕ}

/-- Minimum squared Euclidean distance $\min_{i} \|q - p_i\|^2$ from `q` to the agents `p`. -/
noncomputable def minSqDist [NeZero n] (p : AgentConfig d n)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ‖q - p i‖ ^ 2)

/-- On the Voronoi region `voronoiRegion Q p i`, `minSqDist p q` equals `‖q - p i‖ ^ 2`. -/
theorem minSqDist_eq_of_mem_voronoiRegion [NeZero n] {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {i : Fin n} {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ voronoiRegion Q p i) :
    minSqDist p q = ‖q - p i‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le (fun j : Fin n ↦ ‖q - p j‖ ^ 2) (Finset.mem_univ i)
  · dsimp [minSqDist]
    rw [Finset.le_inf'_iff]
    intro j _
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · have hdist := (mem_voronoiRegion_iff.mp hq).2 j hji
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])

/-- Coverage control metric $H(p, t) = \int_Q (\min_{i} \|q - p_i\|^2)\, \phi(q, t)\, dq$
(eq. `(7)`). -/
noncomputable def locationalCost [NeZero n] (Q : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (p : AgentConfig d n) (t : ℝ) : ℝ :=
  ∫ q in Q, minSqDist p q * ϕ q t

/-- Voronoi-partition coverage cost $\sum_{i=1}^n \int_{V_i(p)} \|q - p_i\|^2\, \phi(q, t)\, dq$
(eq. `(8)`). -/
noncomputable def voronoiCellCost (Q : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (p : AgentConfig d n) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∫ q in voronoiRegion Q p i, ‖q - p i‖ ^ 2 * ϕ q t

/-- Mass $m_i(p, t) = \int_{V_i(p)} \phi(q, t)\, dq$ of Voronoi region `i` (eq. `(10)`). -/
noncomputable def voronoiMass (Q : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (p : AgentConfig d n) (t : ℝ) (i : Fin n) : ℝ :=
  ∫ q in voronoiRegion Q p i, ϕ q t

/-- Centroid $c_i(p, t) = \frac{1}{m_i(p, t)} \int_{V_i(p)} q\, \phi(q, t)\, dq$ of Voronoi
region `i` (eq. `(10)`). -/
noncomputable def voronoiCentroid (Q : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (p : AgentConfig d n) (t : ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  (voronoiMass Q ϕ p t i)⁻¹ • ∫ q in voronoiRegion Q p i, ϕ q t • q

private lemma setIntegral_biUnion_aeDisjoint {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ι : Type*} (s : Finset ι) {V : ι → Set E}
    (hV_meas : ∀ i ∈ s, MeasurableSet (V i))
    (hV_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (V i ∩ V j) = 0)
    {f : E → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (V i) μ) :
    ∫ x in ⋃ i ∈ s, V i, f x ∂μ = ∑ i ∈ s, ∫ x in V i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_meas : MeasurableSet (V a) := hV_meas a (Finset.mem_insert_self a t)
    have ht_meas : MeasurableSet (⋃ i ∈ t, V i) :=
      t.measurableSet_biUnion fun i hi ↦ hV_meas i (Finset.mem_insert_of_mem hi)
    have ha_int : IntegrableOn f (V a) μ := hf a (Finset.mem_insert_self a t)
    have ht_int : IntegrableOn f (⋃ i ∈ t, V i) μ :=
      integrableOn_finset_iUnion.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hae_disj : AEDisjoint μ (V a) (⋃ i ∈ t, V i) := by
      change μ (V a ∩ ⋃ i ∈ t, V i) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        hV_disj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h_eq ↦ ha (h_eq ▸ hi))
    rw [setIntegral_union₀ hae_disj ht_meas.nullMeasurableSet ha_int ht_int,
      ih (fun i hi ↦ hV_meas i (Finset.mem_insert_of_mem hi))
         (fun i hi j hj hij ↦ hV_disj i (Finset.mem_insert_of_mem hi)
           j (Finset.mem_insert_of_mem hj) hij)
         (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Equivalence between the global locational cost $H(p, t)$ (eq. `(7)`) and its Voronoi-cell
sum decomposition (eq. `(8)`) whenever the agent positions $p_1, \dots, p_n$ are pairwise
distinct and the integrand is integrable over `Q`. -/
theorem locationalCost_eq_voronoiCellCost [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} (hint : IntegrableOn (fun q ↦ minSqDist p q * ϕ q t) Q) :
    locationalCost Q ϕ p t = voronoiCellCost Q ϕ p t := by
  classical
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin n)), voronoiRegion Q p i) = Q := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_voronoiRegion_eq Q p
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (voronoiRegion Q p i) :=
    fun i _ ↦ measurableSet_voronoiRegion hQ p i
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → volume (voronoiRegion Q p i ∩ voronoiRegion Q p j) = 0 :=
    fun i _ j _ hij ↦ volume_inter_voronoiRegion_eq_zero Q (fun hpi ↦ hij (hp hpi))
  have hint_cell : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun q ↦ minSqDist p q * ϕ q t) (voronoiRegion Q p i) :=
    fun i _ ↦ hint.mono_set Set.inter_subset_left
  calc locationalCost Q ϕ p t
    _ = ∫ q in ⋃ i ∈ (Finset.univ : Finset (Fin n)), voronoiRegion Q p i,
          minSqDist p q * ϕ q t := by rw [locationalCost, hcov]
    _ = ∑ i : Fin n, ∫ q in voronoiRegion Q p i, minSqDist p q * ϕ q t :=
          setIntegral_biUnion_aeDisjoint Finset.univ hmeas hdisj hint_cell
    _ = voronoiCellCost Q ϕ p t := by
          refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hmeas i (Finset.mem_univ i))
            fun q hq ↦ ?_
          rw [minSqDist_eq_of_mem_voronoiRegion hq]

/-- Partition optimality of `locationalCost`: among all measurable a.e.-disjoint covers `W` of
`Q`, the Voronoi partition achieves the minimum coverage cost. -/
theorem locationalCost_le_of_partition [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} {t : ℝ}
    (hϕ_nonneg : ∀ q ∈ Q, 0 ≤ ϕ q t)
    {W : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : ∀ i : Fin n, MeasurableSet (W i))
    (hW_cov : (⋃ i : Fin n, W i) = Q)
    (hW_disj : ∀ i j : Fin n, i ≠ j → volume (W i ∩ W j) = 0)
    (hint_Q : IntegrableOn (fun q ↦ minSqDist p q * ϕ q t) Q)
    (hint_W : ∀ i : Fin n, IntegrableOn (fun q ↦ ‖q - p i‖ ^ 2 * ϕ q t) (W i)) :
    locationalCost Q ϕ p t ≤ ∑ i : Fin n, ∫ q in W i, ‖q - p i‖ ^ 2 * ϕ q t := by
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin n)), W i) = Q := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hW_cov
  have hW_sub : ∀ i : Fin n, W i ⊆ Q := fun i ↦ hW_cov ▸ Set.subset_iUnion W i
  have hint_cell : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun q ↦ minSqDist p q * ϕ q t) (W i) :=
    fun i _ ↦ hint_Q.mono_set (hW_sub i)
  calc locationalCost Q ϕ p t
    _ = ∫ q in ⋃ i ∈ (Finset.univ : Finset (Fin n)), W i, minSqDist p q * ϕ q t := by
          rw [locationalCost, hcov]
    _ = ∑ i : Fin n, ∫ q in W i, minSqDist p q * ϕ q t :=
          setIntegral_biUnion_aeDisjoint Finset.univ (fun i _ ↦ hW_meas i)
            (fun i _ j _ hij ↦ hW_disj i j hij) hint_cell
    _ ≤ ∑ i : Fin n, ∫ q in W i, ‖q - p i‖ ^ 2 * ϕ q t := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine setIntegral_mono_on (hint_Q.mono_set (hW_sub i)) (hint_W i) (hW_meas i) ?_
          intro q hq
          exact mul_le_mul_of_nonneg_right
            (Finset.inf'_le (fun j : Fin n ↦ ‖q - p j‖ ^ 2) (Finset.mem_univ i))
            (hϕ_nonneg q (hW_sub i hq))

/-- Partition optimality of `voronoiCellCost`: when `p` is injective, the Voronoi partition
achieves the minimal cell-sum cost among all measurable a.e.-disjoint partitions `W` of `Q`. -/
theorem voronoiCellCost_le_of_partition [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} (hϕ_nonneg : ∀ q ∈ Q, 0 ≤ ϕ q t)
    {W : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hW_meas : ∀ i : Fin n, MeasurableSet (W i))
    (hW_cov : (⋃ i : Fin n, W i) = Q)
    (hW_disj : ∀ i j : Fin n, i ≠ j → volume (W i ∩ W j) = 0)
    (hint_Q : IntegrableOn (fun q ↦ minSqDist p q * ϕ q t) Q)
    (hint_W : ∀ i : Fin n, IntegrableOn (fun q ↦ ‖q - p i‖ ^ 2 * ϕ q t) (W i)) :
    voronoiCellCost Q ϕ p t ≤ ∑ i : Fin n, ∫ q in W i, ‖q - p i‖ ^ 2 * ϕ q t := by
  rw [← locationalCost_eq_voronoiCellCost hQ hp hint_Q]
  exact locationalCost_le_of_partition hϕ_nonneg hW_meas hW_cov hW_disj hint_Q hint_W

/-- Assignment optimality of `voronoiCellCost`: for any measurable assignment `σ : ℝ^d → Fin n`,
the Voronoi partition has cost no larger than the partition induced by `σ`. -/
theorem voronoiCellCost_le_of_assignment [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} (hϕ_nonneg : ∀ q ∈ Q, 0 ≤ ϕ q t)
    {σ : EuclideanSpace ℝ (Fin d) → Fin n} (hσ : Measurable σ)
    (hint_Q : IntegrableOn (fun q ↦ minSqDist p q * ϕ q t) Q)
    (hint_σ : ∀ i : Fin n, IntegrableOn (fun q ↦ ‖q - p i‖ ^ 2 * ϕ q t) (Q ∩ σ ⁻¹' {i})) :
    voronoiCellCost Q ϕ p t ≤ ∑ i : Fin n, ∫ q in Q ∩ σ ⁻¹' {i}, ‖q - p i‖ ^ 2 * ϕ q t := by
  refine voronoiCellCost_le_of_partition hQ hp hϕ_nonneg
    (fun i ↦ hQ.inter (hσ (MeasurableSet.singleton i))) ?_ ?_ hint_Q hint_σ
  · ext q
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hq, _⟩ ↦ hq, fun hq ↦ ⟨σ q, hq, rfl⟩⟩
  · intro i j hij
    have hemp : (Q ∩ σ ⁻¹' {i}) ∩ (Q ∩ σ ⁻¹' {j}) = ∅ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hqi⟩, ⟨_, hqj⟩⟩
      exact hij (hqi.symm.trans hqj)
    rw [hemp, measure_empty]

/-- Whenever `Q` is convex with nonempty interior, `p` is injective, and `p i ∈ Q`, the
Voronoi region `voronoiRegion Q p i` has nonempty interior. -/
theorem interior_voronoiRegion_nonempty {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {p : AgentConfig d n} (hp : Function.Injective p) {i : Fin n} (hpi : p i ∈ Q) :
    (interior (voronoiRegion Q p i)).Nonempty := by
  rcases hQ_int with ⟨q₀, hq₀⟩
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.openVoronoiCell (Set.range p) (p i)
  have hU_open : IsOpen U := Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range p) (p i)
  have hpi_U : p i ∈ U := by
    rw [Metric.mem_openVoronoiCell_iff]
    rintro z ⟨j, rfl⟩ hzne
    have hji : j ≠ i := fun h ↦ hzne (congrArg p h)
    rw [dist_self, dist_pos]
    exact hp.ne hji.symm
  have hU_sub : U ∩ interior Q ⊆ voronoiRegion Q p i := by
    intro q ⟨hqU, hqQ⟩
    exact ⟨interior_subset hqQ, Metric.openVoronoiCell_subset_voronoiCell _ _ hqU⟩
  have h_open_sub : U ∩ interior Q ⊆ interior (voronoiRegion Q p i) :=
    interior_maximal hU_sub (hU_open.inter isOpen_interior)
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ (1 - θ) • p i + θ • q₀
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 ∈ U := by simpa [f] using hpi_U
  have hnhds : f ⁻¹' U ∈ 𝓝 (0 : ℝ) := hf_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hf0)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ⟩
  set θ : ℝ := min (1 / 2) (δ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ_pos)
  have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hθ_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hfθ_Q : f θ ∈ interior Q :=
    Convex.combo_self_interior_mem_interior hQ_conv hpi hq₀ (sub_nonneg.mpr hθ_lt.le) hθ_pos
      (sub_add_cancel 1 θ)
  exact ⟨f θ, h_open_sub ⟨hδ hθ_ball, hfθ_Q⟩⟩

/-- When `Q` is convex, measurable, and has nonempty interior, `p` is injective, `p i ∈ Q`,
and `ϕ · t > 0` on `Q` with integrable density on `voronoiRegion Q p i`, the Voronoi mass
`voronoiMass Q ϕ p t i` (eq. `(10)`) is strictly positive. -/
theorem voronoiMass_pos {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty) (hQ_meas : MeasurableSet Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} {i : Fin n} (hpi : p i ∈ Q) (hϕ_pos : ∀ q ∈ Q, 0 < ϕ q t)
    (hint : IntegrableOn (fun q ↦ ϕ q t) (voronoiRegion Q p i)) :
    0 < voronoiMass Q ϕ p t i := by
  have hV_meas : MeasurableSet (voronoiRegion Q p i) := measurableSet_voronoiRegion hQ_meas p i
  have hnonneg : 0 ≤ᵐ[volume.restrict (voronoiRegion Q p i)] fun q ↦ ϕ q t :=
    ae_restrict_of_forall_mem hV_meas fun q hq ↦ (hϕ_pos q hq.1).le
  rw [voronoiMass, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  rcases interior_voronoiRegion_nonempty hQ_conv hQ_int hp hpi with ⟨q₀, hq₀⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq₀) with ⟨r, hr_pos, hr⟩
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume q₀ hr_pos) ?_
  refine measure_mono fun q hq ↦ ?_
  have hqV : q ∈ voronoiRegion Q p i := hr hq
  exact ⟨(hϕ_pos q hqV.1).ne', hqV⟩

/-- When `Q` is closed and convex, `voronoiMass Q ϕ p t i > 0`, and `ϕ · t ≥ 0` on
`voronoiRegion Q p i`, the centroid `voronoiCentroid Q ϕ p t i` (eq. `(10)`) lies inside
`voronoiRegion Q p i` (and hence inside `Q`). -/
theorem voronoiCentroid_mem {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} {t : ℝ} {i : Fin n}
    (hm : 0 < voronoiMass Q ϕ p t i)
    (hϕ_nonneg : ∀ q ∈ voronoiRegion Q p i, 0 ≤ ϕ q t)
    (hint₁ : IntegrableOn (fun q ↦ ϕ q t) (voronoiRegion Q p i))
    (hint₂ : IntegrableOn (fun q ↦ ϕ q t • q) (voronoiRegion Q p i)) :
    voronoiCentroid Q ϕ p t i ∈ voronoiRegion Q p i := by
  let V : Set (EuclideanSpace ℝ (Fin d)) := voronoiRegion Q p i
  have hV_closed : IsClosed V := isClosed_voronoiRegion hQ_closed p i
  have hV_conv : Convex ℝ V := convex_voronoiRegion hQ_conv p i
  have hV_meas : MeasurableSet V := hV_closed.measurableSet
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict V
  let w : EuclideanSpace ℝ (Fin d) → NNReal := fun q ↦ Real.toNNReal (ϕ q t)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := ν.withDensity (fun q ↦ (w q : ENNReal))
  have hw_meas : AEMeasurable w ν := hint₁.aestronglyMeasurable.aemeasurable.real_toNNReal
  have h_ae_nonneg : ∀ᵐ q ∂ν, 0 ≤ ϕ q t := ae_restrict_of_forall_mem hV_meas hϕ_nonneg
  have h_ae_eq : ∀ᵐ q ∂ν, (w q : ℝ) = ϕ q t :=
    h_ae_nonneg.mono fun q hq ↦ Real.coe_toNNReal (ϕ q t) hq
  have hμ_univ : μ Set.univ = ENNReal.ofReal (voronoiMass Q ϕ p t i) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hof : (fun q ↦ (w q : ENNReal)) = fun q ↦ ENNReal.ofReal (ϕ q t) := rfl
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint₁ h_ae_nonneg]
    rfl
  have hμ_ne_zero : μ Set.univ ≠ 0 := by
    rw [hμ_univ]
    exact (ENNReal.ofReal_pos.mpr hm).ne'
  have hμ_ne_top : μ Set.univ ≠ ⊤ := by
    rw [hμ_univ]
    exact ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure μ := ⟨hμ_ne_top.lt_top⟩
  have hne0 : NeZero μ := ⟨fun h ↦ hμ_ne_zero (by simp [h])⟩
  have hfs : ∀ᵐ q ∂μ, id q ∈ V :=
    (withDensity_absolutelyContinuous ν _) (ae_restrict_mem hV_meas)
  have hfi : Integrable id μ := by
    rw [integrable_withDensity_iff_integrable_smul₀ hw_meas]
    refine hint₂.congr (h_ae_eq.mono fun q hq ↦ ?_)
    change ϕ q t • q = w q • q
    rw [← hq]; rfl
  have h_avg : ⨍ q, id q ∂μ = voronoiCentroid Q ϕ p t i := by
    rw [MeasureTheory.average, integral_smul_measure, ENNReal.toReal_inv]
    have hμ_real : (μ Set.univ).toReal = voronoiMass Q ϕ p t i := by
      simp [hμ_univ, ENNReal.toReal_ofReal hm.le]
    have hint_μ : ∫ q, id q ∂μ = ∫ q in V, ϕ q t • q := by
      rw [integral_withDensity_eq_integral_smul₀ hw_meas]
      refine integral_congr_ae (h_ae_eq.mono fun q hq ↦ ?_)
      change (w q : ℝ) • q = ϕ q t • q
      rw [hq]
    rw [hμ_real, hint_μ]
    rfl
  rw [← h_avg]
  exact hV_conv.average_mem hV_closed hfs hfi

/-- Partial-derivative identity (eqs. `(9)`–`(11)` repaired): when `voronoiMass Q ϕ p t i ≠ 0`,
the Voronoi cost gradient integral $\int_{V_i(p)} -2 \phi(q, t) (q - p_i)\, dq$ equals
$2 m_i(p, t) (p_i - c_i(p, t))$ (correcting the sign in eq. `(11)`). -/
theorem voronoiCostGrad_eq_two_smul_mass_sub_centroid
    {Q : Set (EuclideanSpace ℝ (Fin d))} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {p : AgentConfig d n} {t : ℝ} {i : Fin n}
    (hint₁ : IntegrableOn (fun q ↦ ϕ q t) (voronoiRegion Q p i))
    (hint₂ : IntegrableOn (fun q ↦ ϕ q t • q) (voronoiRegion Q p i))
    (hm : voronoiMass Q ϕ p t i ≠ 0) :
    (∫ q in voronoiRegion Q p i, (-2 * ϕ q t) • (q - p i)) =
      (2 * voronoiMass Q ϕ p t i) • (p i - voronoiCentroid Q ϕ p t i) := by
  have hfun : (fun q ↦ (-2 * ϕ q t) • (q - p i)) =
      fun q ↦ (-2 : ℝ) • (ϕ q t • q - ϕ q t • p i) := by
    funext q
    rw [smul_sub, smul_sub, ← mul_smul, ← mul_smul]
  have hconst : (∫ q in voronoiRegion Q p i, ϕ q t • p i) =
      voronoiMass Q ϕ p t i • p i := by
    rw [integral_smul_const]
    rfl
  rw [hfun, integral_smul, integral_sub hint₂ (hint₁.smul_const (p i)), hconst]
  have hc : (∫ q in voronoiRegion Q p i, ϕ q t • q) =
      voronoiMass Q ϕ p t i • voronoiCentroid Q ϕ p t i := by
    dsimp [voronoiCentroid]
    rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
  rw [hc, ← smul_sub, smul_smul]
  have hcoeff : -2 * voronoiMass Q ϕ p t i = -(2 * voronoiMass Q ϕ p t i) := by ring
  rw [hcoeff, neg_smul, ← smul_neg, neg_sub]

private lemma abs_minSqDist_update_sub_le [NeZero n] (p : AgentConfig d n) (i : Fin n)
    (x q : EuclideanSpace ℝ (Fin d)) :
    |minSqDist (Function.update p i x) q - minSqDist p q| ≤
      |‖q - x‖ ^ 2 - ‖q - p i‖ ^ 2| := by
  have h1 : minSqDist (Function.update p i x) q ≤
      minSqDist p q + |‖q - x‖ ^ 2 - ‖q - p i‖ ^ 2| := by
    rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin n ↦ ‖q - p k‖ ^ 2) with
      ⟨j, _, hj⟩
    change Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ‖q - p k‖ ^ 2) = ‖q - p j‖ ^ 2 at hj
    have hmin_le : minSqDist (Function.update p i x) q ≤ ‖q - Function.update p i x j‖ ^ 2 :=
      Finset.inf'_le (fun k ↦ ‖q - Function.update p i x k‖ ^ 2) (Finset.mem_univ j)
    have h_eq : minSqDist p q = ‖q - p j‖ ^ 2 := hj
    rw [h_eq]
    refine hmin_le.trans ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      linarith [le_abs_self (‖q - x‖ ^ 2 - ‖q - p j‖ ^ 2)]
    · rw [Function.update_of_ne hji]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have h2 : minSqDist p q ≤
      minSqDist (Function.update p i x) q + |‖q - x‖ ^ 2 - ‖q - p i‖ ^ 2| := by
    rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin n ↦ ‖q - Function.update p i x k‖ ^ 2) with ⟨j, _, hj⟩
    change Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ ‖q - Function.update p i x k‖ ^ 2) = ‖q - Function.update p i x j‖ ^ 2 at hj
    have hmin_le : minSqDist p q ≤ ‖q - p j‖ ^ 2 :=
      Finset.inf'_le (fun k ↦ ‖q - p k‖ ^ 2) (Finset.mem_univ j)
    have h_eq : minSqDist (Function.update p i x) q = ‖q - Function.update p i x j‖ ^ 2 := hj
    rw [h_eq]
    refine hmin_le.trans ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      linarith [neg_le_abs (‖q - x‖ ^ 2 - ‖q - p j‖ ^ 2)]
    · rw [Function.update_of_ne hji]
      exact le_add_of_nonneg_right (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Actual partial Fréchet derivative of `locationalCost` with respect to `p i` (eq. `(9)`):
for compact `Q`, injective `p`, and integrable density `ϕ · t` on `Q`,
`x ↦ locationalCost Q ϕ (Function.update p i x) t` is Fréchet differentiable at `p i` with
derivative `innerSL ℝ (∫ q in voronoiRegion Q p i, (-2 * ϕ q t) • (q - p i))`. -/
theorem hasFDerivAt_locationalCost_update [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} {i : Fin n} (hint : IntegrableOn (fun q ↦ ϕ q t) Q) :
    HasFDerivAt (fun x ↦ locationalCost Q ϕ (Function.update p i x) t)
      (innerSL ℝ (∫ q in voronoiRegion Q p i, (-2 * ϕ q t) • (q - p i))) (p i) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Q
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x q ↦ minSqDist (Function.update p i x) q * ϕ q t
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := by
    classical
    exact fun q ↦ if q ∈ voronoiRegion Q p i then innerSL ℝ ((-2 * ϕ q t) • (q - p i)) else 0
  have hQ_meas : MeasurableSet Q := hQ.isClosed.measurableSet
  have hV_meas : MeasurableSet (voronoiRegion Q p i) :=
    measurableSet_voronoiRegion hQ_meas p i
  have hF_meas : ∀ x ∈ Metric.ball (p i) 1, AEStronglyMeasurable (F x) μ := by
    intro x _
    have hcont : Continuous (fun q ↦ minSqDist (Function.update p i x) q) := by
      dsimp [minSqDist]
      exact Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
    exact hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable
  obtain ⟨C, hC⟩ := hQ.isBounded.exists_norm_le
  let R : ℝ := max C 0 + ‖p i‖
  have hR_bound : ∀ q ∈ Q, ‖q - p i‖ ≤ R := by
    intro q hq
    have hq_le : ‖q‖ ≤ max C 0 := (hC q hq).trans (le_max_left C 0)
    calc ‖q - p i‖ ≤ ‖q‖ + ‖p i‖ := norm_sub_le q (p i)
      _ ≤ max C 0 + ‖p i‖ := add_le_add_left hq_le (‖p i‖)
  have hmin_cont : Continuous (fun q ↦ minSqDist p q) := by
    dsimp [minSqDist]
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  have hF_int : Integrable (F (p i)) μ := by
    have hmin_bdd : ∃ M : ℝ, ∀ q ∈ Q, ‖minSqDist p q‖ ≤ M :=
      hQ.exists_bound_of_continuousOn hmin_cont.continuousOn
    rcases hmin_bdd with ⟨M, hM⟩
    refine (hint.norm.const_mul M).mono'
      ((hF_meas (p i) (Metric.mem_ball_self zero_lt_one)).congr
        (Eventually.of_forall fun q ↦ by simp [F, Function.update_eq_self])) ?_
    filter_upwards [ae_restrict_mem hQ_meas] with q hq
    simp only [F, Function.update_eq_self, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM q hq) (abs_nonneg _)
  have hg_int_Q : IntegrableOn (fun q ↦ (-2 * ϕ q t) • (q - p i)) Q := by
    have hmeas : AEStronglyMeasurable (fun q ↦ (-2 * ϕ q t) • (q - p i)) μ :=
      (hint.aestronglyMeasurable.const_mul (-2)).smul (by fun_prop)
    refine (hint.norm.const_mul (2 * R)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hQ_meas] with q hq
    rw [norm_smul, Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    calc 2 * |ϕ q t| * ‖q - p i‖ = 2 * ‖q - p i‖ * |ϕ q t| := by ring
      _ ≤ 2 * R * |ϕ q t| := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hR_bound q hq) (by norm_num)) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable F' μ := by
    have hinner_meas : AEStronglyMeasurable
        (fun q ↦ innerSL ℝ ((-2 * ϕ q t) • (q - p i))) μ :=
      ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
        hg_int_Q.aestronglyMeasurable)
    have hF'_ind : F' = (voronoiRegion Q p i).indicator
        (fun q ↦ innerSL ℝ ((-2 * ϕ q t) • (q - p i))) := by
      ext q v
      simp [F', Set.indicator]
    rw [hF'_ind]
    exact hinner_meas.indicator hV_meas
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ (2 * R + 1) * |ϕ q t|
  have hbound_int : Integrable bound μ := hint.abs.const_mul (2 * R + 1)
  have hlipsch : ∀ᵐ q ∂μ, ∀ x ∈ Metric.ball (p i) 1,
      ‖F x q - F (p i) q‖ ≤ bound q * ‖x - p i‖ := by
    filter_upwards [ae_restrict_mem hQ_meas] with q hq x hx
    have hq_norm : ‖q - p i‖ ≤ R := hR_bound q hq
    have hx_dist : ‖x - p i‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hqx_norm : ‖q - x‖ ≤ R + 1 := by
      calc ‖q - x‖ = ‖(q - p i) - (x - p i)‖ := by abel_nf
        _ ≤ ‖q - p i‖ + ‖x - p i‖ := norm_sub_le _ _
        _ ≤ R + 1 := add_le_add hq_norm hx_dist.le
    have hsq_diff : |‖q - x‖ ^ 2 - ‖q - p i‖ ^ 2| ≤ (2 * R + 1) * ‖x - p i‖ := by
      rw [sq_sub_sq, abs_mul]
      have hsum : |‖q - x‖ + ‖q - p i‖| ≤ 2 * R + 1 := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        linarith
      have hsub : |‖q - x‖ - ‖q - p i‖| ≤ ‖x - p i‖ := by
        calc |‖q - x‖ - ‖q - p i‖| ≤ ‖(q - x) - (q - p i)‖ := abs_norm_sub_norm_le _ _
          _ = ‖x - p i‖ := by rw [show (q - x) - (q - p i) = -(x - p i) by abel, norm_neg]
      exact mul_le_mul hsum hsub (abs_nonneg _) (by
        have : 0 ≤ R := (norm_nonneg _).trans hq_norm
        linarith)
    have hmin_diff : |minSqDist (Function.update p i x) q - minSqDist p q| ≤
        (2 * R + 1) * ‖x - p i‖ :=
      (abs_minSqDist_update_sub_le p i x q).trans hsq_diff
    simp only [F, Function.update_eq_self, Real.norm_eq_abs, ← sub_mul, abs_mul]
    calc |minSqDist (Function.update p i x) q - minSqDist p q| * |ϕ q t|
      _ ≤ ((2 * R + 1) * ‖x - p i‖) * |ϕ q t| :=
            mul_le_mul_of_nonneg_right hmin_diff (abs_nonneg _)
      _ = bound q * ‖x - p i‖ := by dsimp [bound]; ring
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ (j : Fin n) (k : Fin n) (_ : j ≠ k), (voronoiRegion Q p j ∩ voronoiRegion Q p k)
  have hB_null : volume B = 0 := by
    refine measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦
      measure_iUnion_null fun hjk ↦ ?_
    exact volume_inter_voronoiRegion_eq_zero Q (fun h_eq ↦ hjk (hp h_eq))
  have hdiff : ∀ᵐ q ∂μ, HasFDerivAt (F · q) (F' q) (p i) := by
    have hnotB_vol : ∀ᵐ q, q ∉ B :=
      ae_iff.mpr (by simpa [Set.compl_ofPred] using hB_null)
    have hnotB : ∀ᵐ q ∂μ, q ∉ B := ae_mono Measure.restrict_le_self hnotB_vol
    filter_upwards [ae_restrict_mem hQ_meas, hnotB] with q hqQ hqB
    have hcov : q ∈ ⋃ j : Fin n, voronoiRegion Q p j := by
      rw [iUnion_voronoiRegion_eq Q p]; exact hqQ
    rcases Set.mem_iUnion.mp hcov with ⟨j, hqj⟩
    have hstrict : ∀ k : Fin n, k ≠ j → ‖q - p j‖ < ‖q - p k‖ := by
      intro k hkj
      have hle : ‖q - p j‖ ≤ ‖q - p k‖ := (mem_voronoiRegion_iff.mp hqj).2 k hkj
      refine lt_of_le_of_ne hle fun heq ↦ hqB ?_
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨k, Set.mem_iUnion.mpr ⟨hkj.symm, hqj, ?_⟩⟩⟩
      rw [mem_voronoiRegion_iff]
      refine ⟨hqQ, fun m _ ↦ ?_⟩
      by_cases hmj : m = j
      · subst hmj; exact heq.symm.le
      · exact heq.symm.le.trans ((mem_voronoiRegion_iff.mp hqj).2 m hmj)
    by_cases hji : j = i
    · subst hji
      have hopen : ∀ k ∈ Finset.univ.erase j,
          {x : EuclideanSpace ℝ (Fin d) | ‖q - x‖ < ‖q - p k‖} ∈ 𝓝 (p j) := by
        intro k hk
        have hlt := hstrict k (Finset.ne_of_mem_erase hk)
        have hcont : Continuous (fun x ↦ ‖q - x‖) := by fun_prop
        exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
      have hnhds : (⋂ k ∈ Finset.univ.erase j,
          {x : EuclideanSpace ℝ (Fin d) | ‖q - x‖ < ‖q - p k‖}) ∈ 𝓝 (p j) :=
        (Filter.biInter_finset_mem _).mpr hopen
      have hev : (fun x ↦ F x q) =ᶠ[𝓝 (p j)] fun x ↦ ‖q - x‖ ^ 2 * ϕ q t := by
        filter_upwards [hnhds] with x hx
        have hmin : minSqDist (Function.update p j x) q = ‖q - x‖ ^ 2 := by
          refine le_antisymm ?_ ?_
          · calc minSqDist (Function.update p j x) q
              _ ≤ ‖q - Function.update p j x j‖ ^ 2 :=
                    Finset.inf'_le (fun k ↦ ‖q - Function.update p j x k‖ ^ 2)
                      (Finset.mem_univ j)
              _ = ‖q - x‖ ^ 2 := by rw [Function.update_self]
          · dsimp [minSqDist]
            rw [Finset.le_inf'_iff]
            intro k _
            by_cases hkj : k = j
            · subst hkj; rw [Function.update_self]
            · rw [Function.update_of_ne hkj]
              have hlt : ‖q - x‖ < ‖q - p k‖ := by
                simpa using Set.mem_iInter₂.mp hx k
                  (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                exact hlt.le)
        simp only [F, hmin]
      have hderiv : HasFDerivAt (fun x ↦ ‖q - x‖ ^ 2 * ϕ q t)
          (innerSL ℝ ((-2 * ϕ q t) • (q - p j))) (p j) := by
        rw [hasFDerivAt_iff_tendsto]
        have h_eq : (fun x ↦ ‖x - p j‖⁻¹ *
            ‖(‖q - x‖ ^ 2 * ϕ q t - ‖q - p j‖ ^ 2 * ϕ q t) -
              (innerSL ℝ ((-2 * ϕ q t) • (q - p j))) (x - p j)‖) =
            fun x ↦ |ϕ q t| * ‖x - p j‖ := by
          funext x
          have hqx_sq : ‖q - x‖ ^ 2 - ‖q - p j‖ ^ 2 -
              (innerSL ℝ ((-2 : ℝ) • (q - p j))) (x - p j) = ‖x - p j‖ ^ 2 := by
            have hdecomp : q - x = (q - p j) - (x - p j) := by abel
            rw [hdecomp, norm_sub_sq_real, innerSL_apply_apply, real_inner_smul_left]
            ring
          have hinner_eq : (innerSL ℝ ((-2 * ϕ q t) • (q - p j))) (x - p j) =
              ϕ q t * (innerSL ℝ ((-2 : ℝ) • (q - p j))) (x - p j) := by
            simp only [innerSL_apply_apply, real_inner_smul_left]
            ring
          have hfac : (‖q - x‖ ^ 2 * ϕ q t - ‖q - p j‖ ^ 2 * ϕ q t) -
              (innerSL ℝ ((-2 * ϕ q t) • (q - p j))) (x - p j) =
              ϕ q t * ‖x - p j‖ ^ 2 := by
            rw [hinner_eq]
            linear_combination ϕ q t * hqx_sq
          rw [hfac, norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _)]
          by_cases hx : x = p j
          · simp [hx]
          · have hpos : ‖x - p j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
            field_simp [hpos]
        rw [h_eq]
        have hcont : Continuous (fun x ↦ |ϕ q t| * ‖x - p j‖) := by fun_prop
        simpa using (hcont.continuousAt (x := p j)).tendsto
      have hF' : F' q = innerSL ℝ ((-2 * ϕ q t) • (q - p j)) := by
        dsimp only [F']
        split_ifs
        rfl
      rw [hF']
      exact hderiv.congr_of_eventuallyEq hev
    · have hnot_mem : q ∉ voronoiRegion Q p i := by
        intro hqi
        exact hqB (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
          ⟨i, Set.mem_iUnion.mpr ⟨hji, hqj, hqi⟩⟩⟩)
      have hlt : ‖q - p j‖ < ‖q - p i‖ := hstrict i (fun h ↦ hji h.symm)
      have hnhds : {x : EuclideanSpace ℝ (Fin d) | ‖q - p j‖ < ‖q - x‖} ∈ 𝓝 (p i) :=
        (by fun_prop : Continuous (fun x ↦ ‖q - x‖)).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hlt)
      have hev : (fun x ↦ F x q) =ᶠ[𝓝 (p i)] fun _ ↦ ‖q - p j‖ ^ 2 * ϕ q t := by
        filter_upwards [hnhds] with x hx
        have hmin : minSqDist (Function.update p i x) q = ‖q - p j‖ ^ 2 := by
          refine le_antisymm ?_ ?_
          · calc minSqDist (Function.update p i x) q
              _ ≤ ‖q - Function.update p i x j‖ ^ 2 :=
                    Finset.inf'_le (fun k ↦ ‖q - Function.update p i x k‖ ^ 2)
                      (Finset.mem_univ j)
              _ = ‖q - p j‖ ^ 2 := by rw [Function.update_of_ne hji]
          · dsimp [minSqDist]
            rw [Finset.le_inf'_iff]
            intro k _
            by_cases hki : k = i
            · subst hki
              rw [Function.update_self]
              have hlt' : ‖q - p j‖ < ‖q - x‖ := hx
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                exact hlt'.le)
            · rw [Function.update_of_ne hki]
              by_cases hkj : k = j
              · subst hkj; exact le_rfl
              · exact sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                  exact (hstrict k hkj).le)
        simp only [F, hmin]
      have hF' : F' q = 0 := by
        dsimp only [F']
        split_ifs
        rfl
      rw [hF']
      exact (hasFDerivAt_const (‖q - p j‖ ^ 2 * ϕ q t) (p i)).congr_of_eventuallyEq hev
  have hmain := (hasFDerivAt_integral_of_dominated_loc_of_lip'
    (Metric.ball_mem_nhds (p i) zero_lt_one)
    hF_meas hF_int hF'_meas hlipsch hbound_int hdiff).2
  have hint_eq : ∫ q, F' q ∂μ =
      innerSL ℝ (∫ q in voronoiRegion Q p i, (-2 * ϕ q t) • (q - p i)) := by
    have hV_sub : voronoiRegion Q p i ⊆ Q := Set.inter_subset_left
    have hF'_ind : F' = (voronoiRegion Q p i).indicator
        (fun q ↦ innerSL ℝ ((-2 * ϕ q t) • (q - p i))) := by
      ext q v
      simp [F', Set.indicator]
    rw [hF'_ind]
    change ∫ q in Q, (voronoiRegion Q p i).indicator
        (fun q ↦ innerSL ℝ ((-2 * ϕ q t) • (q - p i))) q = _
    rw [setIntegral_indicator hV_meas, Set.inter_eq_self_of_subset_right hV_sub]
    have hg_int_V : Integrable (fun q ↦ (-2 * ϕ q t) • (q - p i))
        (volume.restrict (voronoiRegion Q p i)) :=
      hg_int_Q.mono_set hV_sub
    exact (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).integral_comp_comm hg_int_V
  rw [hint_eq] at hmain
  convert hmain using 1
  ext x
  rfl

/-- Partial Fréchet derivative of `locationalCost` expressed via Voronoi mass and centroid
(eq. `(11)` repaired): when `voronoiMass Q ϕ p t i ≠ 0`, the derivative of
`x ↦ locationalCost Q ϕ (Function.update p i x) t` at `p i` is
`innerSL ℝ ((2 * voronoiMass Q ϕ p t i) • (p i - voronoiCentroid Q ϕ p t i))`. -/
theorem hasFDerivAt_locationalCost_update_eq_centroid [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} {i : Fin n} (hint : IntegrableOn (fun q ↦ ϕ q t) Q)
    (hm : voronoiMass Q ϕ p t i ≠ 0) :
    HasFDerivAt (fun x ↦ locationalCost Q ϕ (Function.update p i x) t)
      (innerSL ℝ ((2 * voronoiMass Q ϕ p t i) • (p i - voronoiCentroid Q ϕ p t i))) (p i) := by
  have hint₁ : IntegrableOn (fun q ↦ ϕ q t) (voronoiRegion Q p i) :=
    hint.mono_set Set.inter_subset_left
  have hint₂ : IntegrableOn (fun q ↦ ϕ q t • q) (voronoiRegion Q p i) := by
    obtain ⟨M, hM⟩ := hQ.isBounded.exists_norm_le
    refine (IntegrableOn.mono_set (hint.norm.const_mul M) Set.inter_subset_left).mono'
      ((hint₁.aestronglyMeasurable).smul (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_voronoiRegion hQ.isClosed.measurableSet p i)]
      with q hq
    rw [norm_smul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM q hq.1) (abs_nonneg _)
  rw [← voronoiCostGrad_eq_two_smul_mass_sub_centroid hint₁ hint₂ hm]
  exact hasFDerivAt_locationalCost_update hQ hp hint

/-- CVT criticality via Fréchet derivative (eq. `(12)`): when `voronoiMass Q ϕ p t i ≠ 0`,
`fderiv ℝ (fun x ↦ locationalCost Q ϕ (Function.update p i x) t) (p i) = 0` iff
`p i = voronoiCentroid Q ϕ p t i`. -/
theorem fderiv_locationalCost_update_eq_zero_iff [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} {i : Fin n} (hint : IntegrableOn (fun q ↦ ϕ q t) Q)
    (hm : voronoiMass Q ϕ p t i ≠ 0) :
    fderiv ℝ (fun x ↦ locationalCost Q ϕ (Function.update p i x) t) (p i) = 0 ↔
      p i = voronoiCentroid Q ϕ p t i := by
  rw [(hasFDerivAt_locationalCost_update_eq_centroid hQ hp hint hm).fderiv]
  have hzero : (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) = innerSL ℝ 0 := (map_zero (innerSL ℝ)).symm
  rw [hzero, innerSL_inj, smul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hm), sub_eq_zero]

/-- Local minima of `locationalCost` (eq. `(7)`) are centroidal Voronoi configurations
(`arxiv.tex` line 393): if each agent position `p i` is a local minimum of
`x ↦ locationalCost Q ϕ (Function.update p i x) t` and all Voronoi masses are nonzero, then
`p i = voronoiCentroid Q ϕ p t i` for every `i`. -/
theorem isLocalMin_locationalCost_implies_cvt [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} (hint : IntegrableOn (fun q ↦ ϕ q t) Q)
    (hm : ∀ i : Fin n, voronoiMass Q ϕ p t i ≠ 0)
    (hmin : ∀ i : Fin n,
      IsLocalMin (fun x ↦ locationalCost Q ϕ (Function.update p i x) t) (p i)) :
    ∀ i : Fin n, p i = voronoiCentroid Q ϕ p t i := fun i ↦
  (fderiv_locationalCost_update_eq_zero_iff hQ hp hint (hm i)).mp (hmin i).fderiv_eq_zero

/-- Joint-configuration local minima of `locationalCost` (eq. `(7)`) are centroidal Voronoi
configurations (`arxiv.tex` lines 391–393): if `p : AgentConfig d n` is a local minimum of
`p' ↦ locationalCost Q ϕ p' t` and all Voronoi masses are nonzero, then `p` is a CVT. -/
theorem isLocalMin_joint_locationalCost_implies_cvt [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} (hp : Function.Injective p)
    {t : ℝ} (hint : IntegrableOn (fun q ↦ ϕ q t) Q)
    (hm : ∀ i : Fin n, voronoiMass Q ϕ p t i ≠ 0)
    (hmin : IsLocalMin (fun p' : AgentConfig d n ↦ locationalCost Q ϕ p' t) p) :
    ∀ i : Fin n, p i = voronoiCentroid Q ϕ p t i := by
  refine isLocalMin_locationalCost_implies_cvt hQ hp hint hm fun i ↦ ?_
  have hcont : Continuous (Function.update p i) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using continuous_id'
    · simpa [hji] using continuous_const
  have htend : Tendsto (Function.update p i) (𝓝 (p i)) (𝓝 p) := by
    simpa [Function.update_eq_self] using (hcont.continuousAt (x := p i)).tendsto
  simpa [IsLocalMin, IsMinFilter, Function.update_eq_self] using htend.eventually hmin

/-- Counterexample to eq. `(11)` (`\label{def: dHdp 2}`, line 416 of `arxiv.tex`): for a single
agent at `p 0 = 0` in `Q = closedBall c₀ 1 ⊆ EuclideanSpace ℝ (Fin 1)` (`c₀ = ![1]`) with
uniform positive density `ϕ _ _ = 1`, `voronoiMass Q ϕ p 0 0 ≠ 0` and the eq. `(9)` gradient
integral is nonzero, so it cannot equal its negation `-2 m_0 (p_0 - c_0)`. -/
theorem erratum_def_dHdp2_counterexample :
    let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall c₀ 1
    let ϕ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ 1
    let p : AgentConfig 1 1 := fun _ ↦ 0
    voronoiMass Q ϕ p 0 0 ≠ 0 ∧
      (∫ q in voronoiRegion Q p 0, (-2 * ϕ q 0) • (q - p 0)) ≠
        (-2 * voronoiMass Q ϕ p 0 0) • (p 0 - voronoiCentroid Q ϕ p 0 0) := by
  intro c₀ Q ϕ p
  have hreg : voronoiRegion Q p 0 = Q := by
    ext q
    simp [voronoiRegion, Fin.eq_zero]
  have hQ_pos : 0 < volume Q :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume c₀ zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)
  have hQ_ne_top : volume Q ≠ ⊤ := (isCompact_closedBall c₀ 1).measure_lt_top.ne
  have hm : voronoiMass Q ϕ p 0 0 ≠ 0 := by
    rw [voronoiMass, hreg, setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ne_zero.mpr ⟨hQ_pos.ne', hQ_ne_top⟩
  have hint₁ : IntegrableOn (fun q ↦ ϕ q 0) (voronoiRegion Q p 0) := by
    rw [hreg]; exact integrableOn_const hQ_ne_top
  have hint₂ : IntegrableOn (fun q ↦ ϕ q 0 • q) (voronoiRegion Q p 0) := by
    rw [hreg]; exact ContinuousOn.integrableOn_compact (isCompact_closedBall c₀ 1) (by fun_prop)
  have heq := voronoiCostGrad_eq_two_smul_mass_sub_centroid hint₁ hint₂ hm
  refine ⟨hm, fun hfalse ↦ ?_⟩
  have hadd := congrArg
    (fun v ↦ v + (2 * voronoiMass Q ϕ p 0 0) • (p 0 - voronoiCentroid Q ϕ p 0 0)) hfalse
  rw [heq, ← add_smul, ← add_smul,
    show (-2 * voronoiMass Q ϕ p 0 0) + 2 * voronoiMass Q ϕ p 0 0 = 0 by ring,
    zero_smul, show 2 * voronoiMass Q ϕ p 0 0 + 2 * voronoiMass Q ϕ p 0 0 =
      4 * voronoiMass Q ϕ p 0 0 by ring] at hadd
  have hdiff : p 0 = voronoiCentroid Q ϕ p 0 0 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hadd).resolve_left (mul_ne_zero (by norm_num) hm))
  have hint_Q0 : (∫ q in Q, q) = 0 := by
    have hc0 : voronoiCentroid Q ϕ p 0 0 = 0 := by simpa [p] using hdiff.symm
    dsimp [voronoiCentroid] at hc0
    rw [hreg] at hc0
    rcases smul_eq_zero.mp hc0 with hinv | hint0
    · exact absurd hinv (inv_ne_zero hm)
    · simpa [ϕ] using hint0
  have hc₀_norm : ‖c₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [c₀]
  have hinner_nonneg : ∀ q ∈ Q, 0 ≤ ⟪c₀, q⟫ := by
    intro q hq
    have hdist : ‖q - c₀‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_eq_norm] using hq
    have hsplit : ⟪c₀, q⟫ = ‖c₀‖ ^ 2 + ⟪c₀, q - c₀⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, add_sub_cancel]
    have hneg_cs : -‖q - c₀‖ ≤ ⟪c₀, q - c₀⟫ := by
      have h1 := real_inner_le_norm c₀ (-(q - c₀))
      rw [inner_neg_right, norm_neg, hc₀_norm, one_mul] at h1
      linarith
    rw [hsplit, hc₀_norm, one_pow]
    linarith
  have hinner_pos : 0 < ∫ q in Q, ⟪c₀, q⟫ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet hinner_nonneg)
      (ContinuousOn.integrableOn_compact (isCompact_closedBall c₀ 1) (by fun_prop))]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume c₀ (by norm_num : (0 : ℝ) < 1 / 2)) ?_
    refine measure_mono fun q (hq : q ∈ Metric.ball c₀ (1 / 2)) ↦ ?_
    have hdist : ‖q - c₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hsplit : ⟪c₀, q⟫ = ‖c₀‖ ^ 2 + ⟪c₀, q - c₀⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, add_sub_cancel]
    have hneg_cs : -‖q - c₀‖ ≤ ⟪c₀, q - c₀⟫ := by
      have h1 := real_inner_le_norm c₀ (-(q - c₀))
      rw [inner_neg_right, norm_neg, hc₀_norm, one_mul] at h1
      linarith
    have hgt : 0 < ⟪c₀, q⟫ := by
      rw [hsplit, hc₀_norm, one_pow]
      linarith
    exact ⟨hgt.ne', Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hq)⟩
  have hL_comm : (innerSL ℝ c₀) (∫ q in Q, q) = ∫ q in Q, ⟪c₀, q⟫ := by
    have hint_id : Integrable (fun q : EuclideanSpace ℝ (Fin 1) ↦ q) (volume.restrict Q) :=
      (ContinuousOn.integrableOn_compact (isCompact_closedBall c₀ 1) (by fun_prop))
    simpa [innerSL_apply_apply] using ((innerSL ℝ c₀).integral_comp_comm hint_id).symm
  rw [hint_Q0, map_zero] at hL_comm
  linarith

/-- Direct Fréchet-derivative refutation of eq. `(11)` (`\label{def: dHdp 2}`, line 416 of
`arxiv.tex`): `locationalCost` is differentiable at `p 0`, and its derivative cannot equal
`innerSL ℝ ((-2 * m_0) • (p_0 - c_0))`. -/
theorem erratum_def_dHdp2_fderiv_counterexample :
    let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall c₀ 1
    let ϕ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ 1
    let p : AgentConfig 1 1 := fun _ ↦ 0
    voronoiMass Q ϕ p 0 0 ≠ 0 ∧
      ¬ HasFDerivAt (fun x ↦ locationalCost Q ϕ (Function.update p 0 x) 0)
        (innerSL ℝ ((-2 * voronoiMass Q ϕ p 0 0) • (p 0 - voronoiCentroid Q ϕ p 0 0)))
        (p 0) := by
  intro c₀ Q ϕ p
  rcases erratum_def_dHdp2_counterexample with ⟨hm, hne⟩
  refine ⟨hm, fun hfalse ↦ ?_⟩
  have htrue := hasFDerivAt_locationalCost_update (isCompact_closedBall c₀ 1)
    (ϕ := ϕ) (p := p) (fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b])
    (ContinuousOn.integrableOn_compact (isCompact_closedBall c₀ 1) continuousOn_const)
    (i := 0) (t := 0)
  have heq : (∫ q in voronoiRegion Q p 0, (-2 * ϕ q 0) • (q - p 0)) =
      (-2 * voronoiMass Q ϕ p 0 0) • (p 0 - voronoiCentroid Q ϕ p 0 0) :=
    innerSL_inj.mp (htrue.unique hfalse)
  exact hne heq

/-- Centroidal Voronoi Tessellation (CVT) criticality characterization (eq. `(12)`): when all
Voronoi masses are nonzero, the gradient expressions `2 m_i (p_i - c_i)` vanish simultaneously iff
`p i = voronoiCentroid Q ϕ p t i` for every `i`. -/
theorem cvt_criticality_iff {Q : Set (EuclideanSpace ℝ (Fin d))}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {p : AgentConfig d n} {t : ℝ}
    (hm : ∀ i : Fin n, voronoiMass Q ϕ p t i ≠ 0) :
    (∀ i : Fin n, (2 * voronoiMass Q ϕ p t i) • (p i - voronoiCentroid Q ϕ p t i) = 0) ↔
      ∀ i : Fin n, p i = voronoiCentroid Q ϕ p t i := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ by rw [h i, sub_self, smul_zero]⟩
  have hne : 2 * voronoiMass Q ϕ p t i ≠ 0 := mul_ne_zero (by norm_num) (hm i)
  rcases smul_eq_zero.mp (h i) with h0 | hdiff
  · exact absurd h0 hne
  · exact sub_eq_zero.mp hdiff

/-- Solution predicate for the static Lloyd gradient flow
$\dot{p}_i(t) = -\kappa (p_i(t) - c_i(p(t)))$ on `[0, ∞)` (eq. `(13)`). -/
def IsLloydSolution (c : AgentConfig d n → AgentConfig d n) (κ : ℝ)
    (p₀ : AgentConfig d n) (p : ℝ → AgentConfig d n) : Prop :=
  ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ p s i) (-κ • (p t i - c (p t) i)) (Set.Ici 0) t

/-- Obstruction showing that uncompensated static Lloyd dynamics (eq. `(13)`) do not in general
converge to a time-varying CVT (`arxiv.tex` lines 429–437): on `Q = closedBall 0 1 ⊆ ℝ¹` with
strictly positive density `ϕ q t = 1 + (1 / 2) * q 0 * sin t` and `κ = 1`, exact trajectories of
both the instantaneous-centroid ODE and the frozen-time static Lloyd flow fail to satisfy
`‖p t 0 - voronoiCentroid Q ϕ (p t) t 0‖ → 0` as `t → ∞`. -/
theorem lloyd_time_varying_cvt_obstruction :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ϕ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun q t ↦ 1 + (1 / 2) * (q 0) * Real.sin t
    let κ : ℝ := 1
    (∀ q ∈ Q, ∀ t : ℝ, 0 < ϕ q t) ∧
      (∃ p : ℝ → AgentConfig 1 1,
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ p s 0)
          (-κ • (p t 0 - voronoiCentroid Q ϕ (p t) t 0)) (Set.Ici 0) t) ∧
        ¬ Tendsto (fun t ↦ ‖p t 0 - voronoiCentroid Q ϕ (p t) t 0‖) atTop (𝓝 0)) ∧
      (∃ p_stat : ℝ → AgentConfig 1 1,
        IsLloydSolution (fun q ↦ voronoiCentroid Q ϕ q 0) κ (fun _ ↦ 0) p_stat ∧
        ¬ Tendsto (fun t ↦ ‖p_stat t 0 - voronoiCentroid Q ϕ (p_stat t) t 0‖) atTop (𝓝 0)) := by
  intro Q ϕ κ
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u₀]
  have hvec_eq : ∀ v : EuclideanSpace ℝ (Fin 1), v = (v 0) • u₀ := by
    intro v
    ext i
    rw [Fin.eq_zero i]
    simp [u₀]
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have he_apply : ∀ q : EuclideanSpace ℝ (Fin 1), e q = q 0 := fun q ↦ rfl
  have hQ_preimage : Q = e ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext q
    simp only [Q, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs, Set.mem_preimage, Set.mem_Icc, he_apply]
    exact abs_le
  have hmass_eq : ∀ q₀ : AgentConfig 1 1, ∀ t : ℝ, voronoiMass Q ϕ q₀ t 0 = 2 := by
    intro q₀ t
    have hreg : voronoiRegion Q q₀ 0 = Q := by
      ext q; simp [voronoiRegion, Fin.eq_zero]
    rw [voronoiMass, hreg, hQ_preimage]
    have hcomp : ∫ q in e ⁻¹' Set.Icc (-1 : ℝ) 1, ϕ q t =
        ∫ x in Set.Icc (-1 : ℝ) 1, (1 + (1 / 2) * x * Real.sin t) := by
      simpa [ϕ, he_apply] using
        (he_mp.setIntegral_preimage_emb e.measurableEmbedding
          (fun x : ℝ ↦ 1 + (1 / 2) * x * Real.sin t) (Set.Icc (-1 : ℝ) 1))
    rw [hcomp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y + (1 / 4) * Real.sin t * y ^ 2)
          (1 + (1 / 2) * x * Real.sin t) x := by
      intro x _
      have hd : HasDerivAt (fun y : ℝ ↦ y + (1 / 4) * Real.sin t * y ^ 2)
          (1 + (1 / 4) * Real.sin t * (2 * x ^ (2 - 1))) x :=
        (hasDerivAt_id x).add (((hasDerivAt_pow 2 x).const_mul ((1 / 4) * Real.sin t)))
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hcent_eq : ∀ q₀ : AgentConfig 1 1, ∀ t : ℝ,
      voronoiCentroid Q ϕ q₀ t 0 = ((1 / 6) * Real.sin t) • u₀ := by
    intro q₀ t
    have hreg : voronoiRegion Q q₀ 0 = Q := by
      ext q; simp [voronoiRegion, Fin.eq_zero]
    have h_int : (∫ q in Q, ϕ q t • q) = ((1 / 3) * Real.sin t) • u₀ := by
      have hfun : (fun q : EuclideanSpace ℝ (Fin 1) ↦ ϕ q t • q) =
          fun q ↦ (ϕ q t * q 0) • u₀ := by
        funext q
        conv_lhs => rhs; rw [hvec_eq q]
        rw [smul_smul]
      rw [hfun, integral_smul_const, hQ_preimage]
      have hcomp : ∫ q in e ⁻¹' Set.Icc (-1 : ℝ) 1, ϕ q t * q 0 =
          ∫ x in Set.Icc (-1 : ℝ) 1, ((1 + (1 / 2) * x * Real.sin t) * x) := by
        simpa [ϕ, he_apply] using
          (he_mp.setIntegral_preimage_emb e.measurableEmbedding
            (fun x : ℝ ↦ (1 + (1 / 2) * x * Real.sin t) * x) (Set.Icc (-1 : ℝ) 1))
      rw [hcomp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ (1 / 2) * y ^ 2 + (1 / 6) * Real.sin t * y ^ 3)
            ((1 + (1 / 2) * x * Real.sin t) * x) x := by
        intro x _
        have hd := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).add
          ((hasDerivAt_pow 3 x).const_mul ((1 / 6) * Real.sin t))
        convert hd using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      congr 1
      ring
    rw [voronoiCentroid, hmass_eq q₀ t, hreg, h_int, smul_smul]
    congr 1
    ring
  have hϕ_pos : ∀ q ∈ Q, ∀ t : ℝ, 0 < ϕ q t := by
    intro q hq t
    have hq_abs : |q 0| ≤ 1 := by
      have := hQ_preimage ▸ hq
      exact abs_le.mpr (by simpa [he_apply] using this)
    have hsin_abs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hprod : |q 0 * Real.sin t| ≤ 1 := by
      calc |q 0 * Real.sin t| = |q 0| * |Real.sin t| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hq_abs hsin_abs (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hge := neg_le_of_abs_le hprod
    dsimp [ϕ]
    linarith
  refine ⟨hϕ_pos, ?_, ?_⟩
  · refine ⟨fun t _ ↦ ((1 / 12 : ℝ) * (Real.sin t - Real.cos t)) • u₀, ?_, ?_⟩
    · intro t _
      have hd_scalar : HasDerivAt (fun s ↦ (1 / 12 : ℝ) * (Real.sin s - Real.cos s))
          ((1 / 12 : ℝ) * (Real.cos t - -Real.sin t)) t :=
        ((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).const_mul (1 / 12 : ℝ)
      have hd : HasDerivAt (fun s ↦ ((1 / 12 : ℝ) * (Real.sin s - Real.cos s)) • u₀)
          (((1 / 12 : ℝ) * (Real.cos t - -Real.sin t)) • u₀) t :=
        hd_scalar.smul_const u₀
      rw [hcent_eq, ← sub_smul, smul_smul]
      have hcoeff : -κ * ((1 / 12 : ℝ) * (Real.sin t - Real.cos t) - (1 / 6) * Real.sin t) =
          (1 / 12 : ℝ) * (Real.cos t - -Real.sin t) := by
        dsimp [κ]; ring
      rw [hcoeff]
      exact hd.hasDerivWithinAt
    · intro hlim
      have hsub : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      have hcomp := hlim.comp hsub
      dsimp only [Function.comp_def] at hcomp
      have hconst : (fun k : ℕ ↦
          ‖((1 / 12 : ℝ) * (Real.sin (2 * Real.pi * k) - Real.cos (2 * Real.pi * k))) • u₀ -
            voronoiCentroid Q ϕ
              (fun _ : Fin 1 ↦
                ((1 / 12 : ℝ) * (Real.sin (2 * Real.pi * k) - Real.cos (2 * Real.pi * k)))
                  • u₀) (2 * Real.pi * k) 0‖) = fun _ : ℕ ↦ (1 / 12 : ℝ) := by
        funext k
        rw [hcent_eq, ← sub_smul, norm_smul, hu₀_norm, mul_one]
        have harg : 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
        have hsin : Real.sin (2 * Real.pi * k) = 0 := by rw [harg, Real.sin_nat_mul_pi]
        have hcos : Real.cos (2 * Real.pi * k) = 1 := by
          rw [harg, Real.cos_nat_mul_pi, pow_mul]
          norm_num
        rw [hsin, hcos]
        norm_num
      rw [hconst] at hcomp
      have h0 : (0 : ℝ) = 1 / 12 := tendsto_nhds_unique hcomp (tendsto_const_nhds (x :=
        (1 / 12 : ℝ)))
      norm_num at h0
  · refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
    · refine ⟨continuousOn_const, rfl, fun t _ i ↦ ?_⟩
      rw [Fin.eq_zero i]
      dsimp only
      rw [hcent_eq]
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 (Set.Ici 0) t :=
        hasDerivWithinAt_const t (Set.Ici 0) 0
      simpa [Real.sin_zero] using h0
    · intro hlim
      have hsub : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) + Real.pi / 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop (Real.pi / 2)
          (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
      have hcomp := hlim.comp hsub
      dsimp only [Function.comp_def] at hcomp
      have hconst : (fun k : ℕ ↦
          ‖(0 : EuclideanSpace ℝ (Fin 1)) -
            voronoiCentroid Q ϕ (fun _ : Fin 1 ↦ 0) (2 * Real.pi * k + Real.pi / 2) 0‖) =
          fun _ : ℕ ↦ (1 / 6 : ℝ) := by
        funext k
        rw [zero_sub, norm_neg, hcent_eq, norm_smul, hu₀_norm, mul_one]
        have harg : 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
        have hsin : Real.sin (2 * Real.pi * k + Real.pi / 2) = 1 := by
          rw [Real.sin_add_pi_div_two, harg, Real.cos_nat_mul_pi, pow_mul]
          norm_num
        rw [hsin]
        norm_num
      rw [hconst] at hcomp
      have h0 : (0 : ℝ) = 1 / 6 := tendsto_nhds_unique hcomp (tendsto_const_nhds (x := (1 / 6 : ℝ)))
      norm_num at h0

end CoverageMetric

section BenchmarkDensities

/-- Benchmark time-varying target density $\phi_1(q, t) = \exp(-((q_x - 2\sin(t/5))^2 + q_y^2))$
from Example IV.2. -/
noncomputable def densityEx1 (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-((q 0 - 2 * Real.sin (t / 5)) ^ 2 + (q 1) ^ 2))

/-- Benchmark time-varying target density
$\phi_2(q, t) = \exp(-((q_x - \sin(t/5))^2 + (q_y + \sin(2t/5))^2))$ from Example IV.2. -/
noncomputable def densityEx2 (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-((q 0 - Real.sin (t / 5)) ^ 2 + (q 1 + Real.sin (2 * t / 5)) ^ 2))

/-- Benchmark time-varying target density
$\phi_3(q, t) = \exp(-((q_x - 2\cos(t/5))^2 + (q_y - 2\sin(t/5))^2))$ from Example IV.2. -/
noncomputable def densityEx3 (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.exp (-((q 0 - 2 * Real.cos (t / 5)) ^ 2 + (q 1 - 2 * Real.sin (t / 5)) ^ 2))

/-- Benchmark 3D time-varying target density
$\phi_4(q, t) = \exp(-((q_x - 4\cos(t/5))^2 + (q_y - 4\sin(t/5))^2 + q_z^2))$ from Example V.6. -/
noncomputable def densityEx4 (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.exp (-((q 0 - 4 * Real.cos (t / 5)) ^ 2 + (q 1 - 4 * Real.sin (t / 5)) ^ 2 + (q 2) ^ 2))

/-- Strict positivity of `densityEx1`. -/
theorem densityEx1_pos (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : 0 < densityEx1 q t :=
  Real.exp_pos _

/-- Strict positivity of `densityEx2`. -/
theorem densityEx2_pos (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : 0 < densityEx2 q t :=
  Real.exp_pos _

/-- Strict positivity of `densityEx3`. -/
theorem densityEx3_pos (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : 0 < densityEx3 q t :=
  Real.exp_pos _

/-- Strict positivity of `densityEx4`. -/
theorem densityEx4_pos (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : 0 < densityEx4 q t :=
  Real.exp_pos _

/-- Non-vacuity witness in 2D with two agents (`d = 2, n = 2`) on `Q = closedBall 0 2` and
density `densityEx1`: verifies injectivity, domain containment, strictly positive Voronoi masses,
centroid membership, cost decomposition, interior disjointness, and Fréchet differentiability of
`locationalCost`. -/
theorem voronoiCoverage_nonvacuity_witness :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let p : AgentConfig 2 2 := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let ϕ := densityEx1
    Function.Injective p ∧
      (∀ i : Fin 2, p i ∈ Q) ∧
      (∀ i : Fin 2, 0 < voronoiMass Q ϕ p 0 i) ∧
      (∀ i : Fin 2, voronoiCentroid Q ϕ p 0 i ∈ voronoiRegion Q p i) ∧
      locationalCost Q ϕ p 0 = voronoiCellCost Q ϕ p 0 ∧
      Disjoint (interior (voronoiRegion Q p 0)) (interior (voronoiRegion Q p 1)) ∧
      (∀ i : Fin 2, HasFDerivAt (fun x ↦ locationalCost Q ϕ (Function.update p i x) 0)
        (innerSL ℝ ((2 * voronoiMass Q ϕ p 0 i) • (p i - voronoiCentroid Q ϕ p 0 i)))
        (p i)) := by
  intro Q p ϕ
  have hne01 : p 0 ≠ p 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    dsimp [p] at h0
    norm_num at h0
  have hp_inj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne01
    · exact absurd hab.symm hne01
    · rfl
  have hp_mem : ∀ i : Fin 2, p i ∈ Q := by
    intro i
    fin_cases i <;>
    · simp only [Q, p, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
        Fin.sum_univ_two, Real.norm_eq_abs]
      norm_num
  have hQ_compact : IsCompact Q := isCompact_closedBall 0 2
  have hQ_closed : IsClosed Q := Metric.isClosed_closedBall
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 2
  have hQ_meas : MeasurableSet Q := hQ_closed.measurableSet
  have hQ_int : (interior Q).Nonempty := ⟨0, Metric.ball_subset_interior_closedBall (by simp)⟩
  have hϕ_cont : Continuous (fun q ↦ ϕ q 0) := by
    dsimp [ϕ, densityEx1]
    fun_prop
  have hint_Q : IntegrableOn (fun q ↦ ϕ q 0) Q :=
    ContinuousOn.integrableOn_compact hQ_compact hϕ_cont.continuousOn
  have hmass : ∀ i : Fin 2, 0 < voronoiMass Q ϕ p 0 i := fun i ↦
    voronoiMass_pos hQ_conv hQ_int hQ_meas hp_inj (hp_mem i) (fun q _ ↦ densityEx1_pos q 0)
      (hint_Q.mono_set Set.inter_subset_left)
  have hcent : ∀ i : Fin 2, voronoiCentroid Q ϕ p 0 i ∈ voronoiRegion Q p i := by
    intro i
    have hint₁ : IntegrableOn (fun q ↦ ϕ q 0) (voronoiRegion Q p i) :=
      hint_Q.mono_set Set.inter_subset_left
    have hcont2 : Continuous (fun q ↦ ϕ q 0 • q) := by fun_prop
    have hint₂ : IntegrableOn (fun q ↦ ϕ q 0 • q) (voronoiRegion Q p i) :=
      ContinuousOn.integrableOn_compact
        (hQ_compact.inter_right (Metric.isClosed_voronoiCell _ _)) hcont2.continuousOn
    exact voronoiCentroid_mem hQ_closed hQ_conv (hmass i)
      (fun q _ ↦ (densityEx1_pos q 0).le) hint₁ hint₂
  have hmin_cont : Continuous (fun q ↦ minSqDist p q * ϕ q 0) := by
    have h1 : Continuous (fun q ↦ minSqDist p q) := by
      dsimp [minSqDist]
      exact Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
    exact h1.mul hϕ_cont
  have hint_min : IntegrableOn (fun q ↦ minSqDist p q * ϕ q 0) Q :=
    ContinuousOn.integrableOn_compact hQ_compact hmin_cont.continuousOn
  refine ⟨hp_inj, hp_mem, hmass, hcent,
    locationalCost_eq_voronoiCellCost hQ_meas hp_inj hint_min,
    disjoint_interior_voronoiRegion hne01, ?_⟩
  intro i
  exact hasFDerivAt_locationalCost_update_eq_centroid hQ_compact hp_inj hint_Q (hmass i).ne'

end BenchmarkDensities

end Papers.arxiv_2512_02163
