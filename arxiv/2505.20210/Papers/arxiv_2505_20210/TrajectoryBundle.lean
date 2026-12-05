module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Trajectory Bundles and the Connection-Proportion Algorithm

This module formalizes Section 4 of Kun Huang, Irene M. Gamba, and Chi-Wang Shu,
*"A structure-preserving multiscale solver for particle-wave interaction in non-uniform
magnetized plasmas"* (`arXiv:2505.20210v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20210.trajBundle`, `Papers.arxiv_2505_20210.image_trajBundle_eq`,
  `Papers.arxiv_2505_20210.IsTrajectoryBundleFamily`, and
  `Papers.arxiv_2505_20210.trajectoryBundles`: trajectory-bundle range invariance, finite
  connected bundle decompositions, and canonical connected components of $\Omega_b \cap H^{-1}(I)$.
* `Papers.arxiv_2505_20210.bundleIndicator`,
  `Papers.arxiv_2505_20210.tsum_bundleIndicator_eq_one_off_levels`,
  `Papers.arxiv_2505_20210.sum_bundleIndicator_eq_one_off_levels`, and
  `Papers.arxiv_2505_20210.integral_bundleIndicator_mul`: indicator basis functions, $L^2$
  membership, vanishing derivative away from $\partial S$, partition of unity, and orthogonality.
* `Papers.arxiv_2505_20210.TriangularMesh`, `Papers.arxiv_2505_20210.rectSplitMesh`, and
  `Papers.arxiv_2505_20210.IsPiecewiseAffineOnMesh`: 2D triangular meshes, the $N_x \times N_y$
  split-rectangle mesh on $(a, b) \times (c, d)$, and continuous piecewise-affine Hamiltonians.
* `Papers.arxiv_2505_20210.minTriangleCover`,
  `Papers.arxiv_2505_20210.disjoint_minTriangleCover`,
  `Papers.arxiv_2505_20210.mem_of_mem_closure_minTriangleCover`,
  `Papers.arxiv_2505_20210.connectionMatrix`, `Papers.arxiv_2505_20210.connectionComponents`,
  and `Papers.arxiv_2505_20210.connectionComponents_eq_image_minTriangleCover`: minimal triangle
  covers and exact graph-component equivalence of the connection matrix.
* `Papers.arxiv_2505_20210.refSimplexProportion`,
  `Papers.arxiv_2505_20210.triangleProportion_eq_refSimplexProportion`,
  `Papers.arxiv_2505_20210.refSimplexProportion_Ioi_eq_sq`, and
  `Papers.arxiv_2505_20210.volume_trajectoryBundle_eq_sum`: vertex-value dependence of triangle
  area proportions, explicit quadratic tail ratio, and exact bundle measure decomposition.

## Source correspondence

* Section 4.1 (`arXiv:2505.20210v1`, lines 312–370): `trajBundle`, `image_trajBundle_eq` (line 319);
  `IsTrajectoryBundleFamily`, `trajectoryBundles` (Definition 1, lines 324–338); `bundleIndicator`,
  `memLp_bundleIndicator`, `fderiv_bundleIndicator_eq_zero`,
  `tsum_bundleIndicator_eq_one_off_levels`, `ae_tsum_bundleIndicator_eq_one`,
  `sum_bundleIndicator_eq_one_off_levels`, `ae_sum_bundleIndicator_eq_one`,
  `integral_bundleIndicator_mul`, `inner_bundleIndicator_toLp` (lines 340–365, 482).
* Section 4.2 (`arXiv:2505.20210v1`, lines 380–525) & Section 8.2 (line 1110): `TriangularMesh`,
  `rectSplitMesh`, `IsPiecewiseAffineOnMesh`, `isTrajectoryBundleFamily_trajectoryBundleFinset`;
  `minTriangleCover`, `minTriangleCover_subset_of_cover` (Definition 2); `disjoint_minTriangleCover`
  (Proposition 1); `mem_of_mem_closure_minTriangleCover` (Corollary 1);
  `connectionMatrix`, `connectionGraph`, `connectionComponents` (Definition 3);
  `connectionComponents_eq_image_minTriangleCover` (Theorem 2);
  `triangleProportion_eq_refSimplexProportion`, `refSimplexProportion_Ioi_eq_sq`,
  `triangleProportion_Ioi_eq_sq` (Theorem 3, line 505); `volume_trajectoryBundle_eq_sum` (line 519).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Topology ENNReal Pointwise

namespace Papers.arxiv_2505_20210

/-! ### Section 4.1: Trajectory Range Invariance, Trajectory Bundles, and Indicator Basis -/

/-- The trajectory bundle generated by a set `A` of initial phase-space states under `traj`. -/
def trajBundle {α : Type*} (traj : α → Set α) (A : Set α) : Set α := ⋃ z₀ ∈ A, traj z₀

theorem trajBundle_def {α : Type*} (traj : α → Set α) (A : Set α) :
    trajBundle traj A = ⋃ z₀ ∈ A, traj z₀ := by rfl

@[simp, grind =] theorem mem_trajBundle_iff {α : Type*} {traj : α → Set α} {A : Set α} {z : α} :
    z ∈ trajBundle traj A ↔ ∃ z₀ ∈ A, z ∈ traj z₀ := by simp [trajBundle]

/-- Hamiltonian range invariance along trajectories starting in `A`. -/
theorem image_trajBundle_eq_of_mem {α β : Type*} {traj : α → Set α} {A : Set α} {H : α → β}
    (hrefl : ∀ z₀ ∈ A, z₀ ∈ traj z₀) (hconst : ∀ z₀ ∈ A, ∀ z ∈ traj z₀, H z = H z₀) :
    H '' trajBundle traj A = H '' A := by
  ext y; refine ⟨?_, fun ⟨z₀, hz₀, hy⟩ ↦ ⟨z₀, mem_trajBundle_iff.mpr ⟨z₀, hz₀, hrefl z₀ hz₀⟩, hy⟩⟩
  rintro ⟨z, hz, rfl⟩; rcases mem_trajBundle_iff.mp hz with ⟨z₀, hz₀, hzz₀⟩
  exact ⟨z₀, hz₀, (hconst z₀ hz₀ z hzz₀).symm⟩

/-- Global form of Hamiltonian range invariance: `H '' trajBundle traj A = H '' A`. -/
theorem image_trajBundle_eq {α β : Type*} {traj : α → Set α} (A : Set α) {H : α → β}
    (hrefl : ∀ z₀, z₀ ∈ traj z₀) (hconst : ∀ z₀, ∀ z ∈ traj z₀, H z = H z₀) :
    H '' trajBundle traj A = H '' A :=
  image_trajBundle_eq_of_mem (fun z₀ _ ↦ hrefl z₀) (fun z₀ _ z hz ↦ hconst z₀ z hz)

/-- Predicate asserting that `F` is a finite family of connected trajectory bundles in `Ω_b` whose
union is `{ z ∈ Ω_b | H z ∈ (Ha, Hb) }` and whose pairwise closure intersections in `Ω_b` are
countable. -/
def IsTrajectoryBundleFamily (Ω_b : Set (EuclideanSpace ℝ (Fin 2)))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (Ha Hb : ℝ)
    (F : Finset (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  ((∀ S ∈ F, S ⊆ Ω_b) ∧ ⋃ S ∈ F, S = { z ∈ Ω_b | H z ∈ Set.Ioo Ha Hb }) ∧
    (∀ S ∈ F, IsConnected S) ∧
    (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → (closure S₁ ∩ closure S₂ ∩ Ω_b).Countable)

theorem isTrajectoryBundleFamily_def (Ω_b : Set (EuclideanSpace ℝ (Fin 2)))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (Ha Hb : ℝ)
    (F : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsTrajectoryBundleFamily Ω_b H Ha Hb F =
      (((∀ S ∈ F, S ⊆ Ω_b) ∧ ⋃ S ∈ F, S = { z ∈ Ω_b | H z ∈ Set.Ioo Ha Hb }) ∧
        (∀ S ∈ F, IsConnected S) ∧
        (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → (closure S₁ ∩ closure S₂ ∩ Ω_b).Countable)) := by rfl

@[simp, grind =] theorem isTrajectoryBundleFamily_iff {Ω_b : Set (EuclideanSpace ℝ (Fin 2))}
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} {Ha Hb : ℝ}
    {F : Finset (Set (EuclideanSpace ℝ (Fin 2)))} :
    IsTrajectoryBundleFamily Ω_b H Ha Hb F ↔
      ((∀ S ∈ F, S ⊆ Ω_b) ∧ ⋃ S ∈ F, S = { z ∈ Ω_b | H z ∈ Set.Ioo Ha Hb }) ∧
        (∀ S ∈ F, IsConnected S) ∧
        (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → (closure S₁ ∩ closure S₂ ∩ Ω_b).Countable) := by rfl

/-- Canonical family of trajectory bundles on `Ω_b` generated by `I ⊆ ℝ`, defined as the connected
components of `Ω_b ∩ H ⁻¹' I`. -/
noncomputable def trajectoryBundles (Ω_b : Set (EuclideanSpace ℝ (Fin 2)))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (I : Set ℝ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  (connectedComponentIn (Ω_b ∩ H ⁻¹' I)) '' (Ω_b ∩ H ⁻¹' I)

section CanonicalBundles
variable {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {H : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ}
  {S S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}

theorem trajectoryBundles_def (Ω_b : Set (EuclideanSpace ℝ (Fin 2)))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (I : Set ℝ) :
    trajectoryBundles Ω_b H I = (connectedComponentIn (Ω_b ∩ H ⁻¹' I)) '' (Ω_b ∩ H ⁻¹' I) := by rfl

@[simp, grind =] theorem mem_trajectoryBundles_iff :
    S ∈ trajectoryBundles Ω_b H I ↔
      ∃ z ∈ Ω_b ∩ H ⁻¹' I, connectedComponentIn (Ω_b ∩ H ⁻¹' I) z = S := by rfl

theorem connectedComponentIn_mem_trajectoryBundles {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Ω_b ∩ H ⁻¹' I) :
    connectedComponentIn (Ω_b ∩ H ⁻¹' I) z ∈ trajectoryBundles Ω_b H I := ⟨z, hz, rfl⟩
theorem nonempty_of_mem_trajectoryBundles (hS : S ∈ trajectoryBundles Ω_b H I) : S.Nonempty := by
  rcases mem_trajectoryBundles_iff.mp hS with ⟨z, hz, rfl⟩; exact ⟨z, mem_connectedComponentIn hz⟩
theorem isConnected_of_mem_trajectoryBundles (hS : S ∈ trajectoryBundles Ω_b H I) :
    IsConnected S := by
  rcases mem_trajectoryBundles_iff.mp hS with ⟨z, hz, rfl⟩
  exact isConnected_connectedComponentIn_iff.mpr hz
theorem subset_of_mem_trajectoryBundles (hS : S ∈ trajectoryBundles Ω_b H I) :
    S ⊆ Ω_b ∩ H ⁻¹' I := by
  rcases mem_trajectoryBundles_iff.mp hS with ⟨z, _, rfl⟩; exact connectedComponentIn_subset _ z
theorem subset_domain_of_mem_trajectoryBundles (hS : S ∈ trajectoryBundles Ω_b H I) : S ⊆ Ω_b :=
  (subset_of_mem_trajectoryBundles hS).trans Set.inter_subset_left
theorem eq_connectedComponentIn_of_mem {z : EuclideanSpace ℝ (Fin 2)}
    (hS : S ∈ trajectoryBundles Ω_b H I) (hz : z ∈ S) :
    S = connectedComponentIn (Ω_b ∩ H ⁻¹' I) z := by
  rcases mem_trajectoryBundles_iff.mp hS with ⟨_, _, rfl⟩; exact connectedComponentIn_eq hz

theorem disjoint_of_mem_trajectoryBundles (hS₁ : S₁ ∈ trajectoryBundles Ω_b H I)
    (hS₂ : S₂ ∈ trajectoryBundles Ω_b H I) (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne ((eq_connectedComponentIn_of_mem hS₁ hz₁).trans
    (eq_connectedComponentIn_of_mem hS₂ hz₂).symm)

@[simp] theorem sUnion_trajectoryBundles (Ω_b : Set (EuclideanSpace ℝ (Fin 2)))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (I : Set ℝ) :
    ⋃₀ trajectoryBundles Ω_b H I = Ω_b ∩ H ⁻¹' I := by
  ext z; exact ⟨fun ⟨_, hS, hz⟩ ↦ subset_of_mem_trajectoryBundles hS hz, fun hz ↦
    ⟨_, connectedComponentIn_mem_trajectoryBundles hz, mem_connectedComponentIn hz⟩⟩

theorem isOpen_domain_inter_preimage (hΩ : IsOpen Ω_b) (hH : ContinuousOn H Ω_b) (hI : IsOpen I) :
    IsOpen (Ω_b ∩ H ⁻¹' I) := hH.isOpen_inter_preimage hΩ hI

/-- Every canonical trajectory bundle on an open domain with continuous `H` and open `I` is open. -/
theorem isOpen_of_mem_trajectoryBundles (hΩ : IsOpen Ω_b) (hH : ContinuousOn H Ω_b)
    (hI : IsOpen I) (hS : S ∈ trajectoryBundles Ω_b H I) : IsOpen S := by
  rcases mem_trajectoryBundles_iff.mp hS with ⟨_, _, rfl⟩
  exact IsOpen.connectedComponentIn (isOpen_domain_inter_preimage hΩ hH hI)

/-- Every canonical trajectory bundle on an open domain with continuous `H` and open `I` is Borel
measurable. -/
theorem measurableSet_of_mem_trajectoryBundles (hΩ : IsOpen Ω_b) (hH : ContinuousOn H Ω_b)
    (hI : IsOpen I) (hS : S ∈ trajectoryBundles Ω_b H I) : MeasurableSet S :=
  (isOpen_of_mem_trajectoryBundles hΩ hH hI hS).measurableSet

theorem disjoint_closure_right_of_mem_trajectoryBundles (hΩ : IsOpen Ω_b) (hH : ContinuousOn H Ω_b)
    (hI : IsOpen I) (hS₁ : S₁ ∈ trajectoryBundles Ω_b H I) (hS₂ : S₂ ∈ trajectoryBundles Ω_b H I)
    (hne : S₁ ≠ S₂) : Disjoint S₁ (closure S₂) :=
  (disjoint_of_mem_trajectoryBundles hS₁ hS₂ hne).closure_right
    (isOpen_of_mem_trajectoryBundles hΩ hH hI hS₁)

/-- Closures of distinct canonical trajectory bundles do not intersect inside `Ω_b ∩ H ⁻¹' I`. -/
theorem closure_inter_closure_inter_preimage_eq_empty (hΩ : IsOpen Ω_b) (hH : ContinuousOn H Ω_b)
    (hI : IsOpen I) (hS₁ : S₁ ∈ trajectoryBundles Ω_b H I) (hS₂ : S₂ ∈ trajectoryBundles Ω_b H I)
    (hne : S₁ ≠ S₂) : closure S₁ ∩ closure S₂ ∩ (Ω_b ∩ H ⁻¹' I) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨hz₁, hz₂⟩, hzU⟩
  let C := connectedComponentIn (Ω_b ∩ H ⁻¹' I) z
  have hC_mem : C ∈ trajectoryBundles Ω_b H I := connectedComponentIn_mem_trajectoryBundles hzU
  have hC_open : IsOpen C := isOpen_of_mem_trajectoryBundles hΩ hH hI hC_mem
  have hzC : z ∈ C := mem_connectedComponentIn hzU
  rcases mem_closure_iff.mp hz₁ C hC_open hzC with ⟨w₁, hw₁C, hw₁S⟩
  rcases mem_closure_iff.mp hz₂ C hC_open hzC with ⟨w₂, hw₂C, hw₂S⟩
  have hCS₁ : C = S₁ := by
    by_contra h1
    exact Set.disjoint_left.mp (disjoint_of_mem_trajectoryBundles hC_mem hS₁ h1) hw₁C hw₁S
  have hCS₂ : C = S₂ := by
    by_contra h2
    exact Set.disjoint_left.mp (disjoint_of_mem_trajectoryBundles hC_mem hS₂ h2) hw₂C hw₂S
  exact hne (hCS₁.symm.trans hCS₂)
end CanonicalBundles

/-- Indicator basis function `1_S` associated with a subset `S`. -/
noncomputable def bundleIndicator {α : Type*} (S : Set α) : α → ℝ := S.indicator 1
theorem bundleIndicator_def {α : Type*} (S : Set α) : bundleIndicator S = S.indicator 1 := by rfl
@[simp, grind =] theorem bundleIndicator_of_mem {α : Type*} {S : Set α} {z : α} (hz : z ∈ S) :
    bundleIndicator S z = 1 := Set.indicator_of_mem hz 1
@[simp, grind =] theorem bundleIndicator_of_notMem {α : Type*} {S : Set α} {z : α} (hz : z ∉ S) :
    bundleIndicator S z = 0 := Set.indicator_of_notMem hz 1
theorem bundleIndicator_apply {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] (z : α) :
    bundleIndicator S z = if z ∈ S then 1 else 0 := by
  split_ifs with hz; exacts [bundleIndicator_of_mem hz, bundleIndicator_of_notMem hz]
theorem bundleIndicator_nonneg {α : Type*} (S : Set α) (z : α) : 0 ≤ bundleIndicator S z := by
  classical rw [bundleIndicator_apply]; split_ifs <;> norm_num
theorem bundleIndicator_le_one {α : Type*} (S : Set α) (z : α) : bundleIndicator S z ≤ 1 := by
  classical rw [bundleIndicator_apply]; split_ifs <;> norm_num
@[simp, grind =] theorem bundleIndicator_mul_self {α : Type*} (S : Set α) (z : α) :
    bundleIndicator S z * bundleIndicator S z = bundleIndicator S z := by
  classical rw [bundleIndicator_apply]; split_ifs <;> norm_num
theorem bundleIndicator_mul {α : Type*} (S₁ S₂ : Set α) (z : α) :
    bundleIndicator S₁ z * bundleIndicator S₂ z = bundleIndicator (S₁ ∩ S₂) z := by
  classical by_cases h₁ : z ∈ S₁ <;> by_cases h₂ : z ∈ S₂ <;> simp [h₁, h₂]
theorem bundleIndicator_mul_eq_zero_of_disjoint {α : Type*} {S₁ S₂ : Set α}
    (hdisj : Disjoint S₁ S₂) (z : α) : bundleIndicator S₁ z * bundleIndicator S₂ z = 0 := by
  rw [bundleIndicator_mul, hdisj.inter_eq]; simp
theorem measurable_bundleIndicator {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (bundleIndicator S) := measurable_const.indicator hS

/-- When `S` is measurable and `Ω_b` has finite volume, `bundleIndicator S` lies in `L^2(Ω_b)`. -/
theorem memLp_bundleIndicator {Ω_b S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hΩ : volume Ω_b ≠ ⊤) :
    MemLp (bundleIndicator S) 2 (volume.restrict Ω_b) := by
  have : IsFiniteMeasure (volume.restrict Ω_b) := ⟨by simpa [lt_top_iff_ne_top] using hΩ⟩
  refine MemLp.of_bound (measurable_bundleIndicator hS).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (bundleIndicator_nonneg S z)]; exact bundleIndicator_le_one S z

/-- On `interior S ∪ interior Sᶜ`, `bundleIndicator S` has zero Fréchet derivative. -/
theorem hasFDerivAt_bundleIndicator_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) {z : E} (hz : z ∈ interior S ∪ interior Sᶜ) :
    HasFDerivAt (bundleIndicator S) (0 : E →L[ℝ] ℝ) z := by
  rcases hz with hz | hz
  · refine (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hz] with _ hw
    exact bundleIndicator_of_mem (interior_subset hw)
  · refine (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hz] with _ hw
    exact bundleIndicator_of_notMem (interior_subset hw)

theorem fderiv_bundleIndicator_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) {z : E} (hz : z ∈ interior S ∪ interior Sᶜ) :
    fderiv ℝ (bundleIndicator S) z = 0 := (hasFDerivAt_bundleIndicator_zero S hz).fderiv

/-- Union of canonical trajectory bundles across an energy segmentation `seg : Fin (N + 1) → ℝ`. -/
noncomputable def segmentedTrajectoryBundles (Ω_b : Set (EuclideanSpace ℝ (Fin 2)))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) {N : ℕ} (seg : Fin (N + 1) → ℝ) :
    Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  ⋃ j : Fin N, trajectoryBundles Ω_b H (Set.Ioo (seg j.castSucc) (seg j.succ))

section SegmentedBasis

variable {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {H : EuclideanSpace ℝ (Fin 2) → ℝ}
  {N : ℕ} {seg : Fin (N + 1) → ℝ}

theorem segmentedTrajectoryBundles_def (Ω_b : Set (EuclideanSpace ℝ (Fin 2)))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) {N : ℕ} (seg : Fin (N + 1) → ℝ) :
    segmentedTrajectoryBundles Ω_b H seg =
      ⋃ j : Fin N, trajectoryBundles Ω_b H (Set.Ioo (seg j.castSucc) (seg j.succ)) := by rfl

@[simp, grind =]
theorem mem_segmentedTrajectoryBundles_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ segmentedTrajectoryBundles Ω_b H seg ↔
      ∃ j : Fin N, S ∈ trajectoryBundles Ω_b H (Set.Ioo (seg j.castSucc) (seg j.succ)) := by
  simp [segmentedTrajectoryBundles]

private theorem disjoint_seg_Ioo (hmono : Monotone seg) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    Disjoint (Set.Ioo (seg j₁.castSucc) (seg j₁.succ))
      (Set.Ioo (seg j₂.castSucc) (seg j₂.succ)) := by
  rw [Set.disjoint_left]; intro y hy₁ hy₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j₁.succ ≤ j₂.castSucc := hlt
    exact lt_irrefl y (hy₁.2.trans_le ((hmono hle).trans hy₂.1.le))
  · have hle : j₂.succ ≤ j₁.castSucc := hgt
    exact lt_irrefl y (hy₂.2.trans_le ((hmono hle).trans hy₁.1.le))

private theorem exists_mem_seg_Ioo :
    ∀ {M : ℕ} (s : Fin (M + 1) → ℝ) {y : ℝ},
      s 0 ≤ y → y ≤ s (Fin.last M) → (∀ k : Fin (M + 1), y ≠ s k) →
      ∃ j : Fin M, y ∈ Set.Ioo (s j.castSucc) (s j.succ)
  | 0, s, _, h0, hlast, hne => False.elim (hne 0 (le_antisymm hlast h0))
  | M + 1, s, _, h0, hlast, hne => by
      rcases lt_or_gt_of_ne (hne (Fin.last M).castSucc) with hlt | hgt
      · obtain ⟨j, hj⟩ := exists_mem_seg_Ioo (fun k : Fin (M + 1) ↦ s k.castSucc)
          h0 hlt.le (fun k ↦ hne k.castSucc)
        exact ⟨j.castSucc, by simpa [Fin.castSucc_succ] using hj⟩
      · exact ⟨Fin.last M, ⟨hgt, by
          simpa [Fin.succ_last] using lt_of_le_of_ne hlast (hne (Fin.last (M + 1)))⟩⟩

theorem disjoint_of_mem_segmentedTrajectoryBundles (hmono : Monotone seg)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₁ : S₁ ∈ segmentedTrajectoryBundles Ω_b H seg)
    (hS₂ : S₂ ∈ segmentedTrajectoryBundles Ω_b H seg) (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  rcases mem_segmentedTrajectoryBundles_iff.mp hS₁ with ⟨j₁, hj₁⟩
  rcases mem_segmentedTrajectoryBundles_iff.mp hS₂ with ⟨j₂, hj₂⟩
  by_cases hj : j₁ = j₂
  · subst hj; exact disjoint_of_mem_trajectoryBundles hj₁ hj₂ hne
  · exact Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ Set.disjoint_left.mp (disjoint_seg_Ioo hmono hj)
      (subset_of_mem_trajectoryBundles hj₁ hz₁).2 (subset_of_mem_trajectoryBundles hj₂ hz₂).2

/-- Partition of unity off segmentation level sets (`tsum` formulation). -/
theorem tsum_bundleIndicator_eq_one_off_levels (hmono : Monotone seg)
    (hcov : ∀ w ∈ Ω_b, seg 0 ≤ H w ∧ H w ≤ seg (Fin.last N))
    {z : EuclideanSpace ℝ (Fin 2)} (hzΩ : z ∈ Ω_b) (hne : ∀ k : Fin (N + 1), H z ≠ seg k) :
    (∑' S : ↥(segmentedTrajectoryBundles Ω_b H seg), bundleIndicator S.1 z) = 1 := by
  obtain ⟨j, hj⟩ := exists_mem_seg_Ioo seg (hcov z hzΩ).1 (hcov z hzΩ).2 hne
  let S₀ := connectedComponentIn (Ω_b ∩ H ⁻¹' Set.Ioo (seg j.castSucc) (seg j.succ)) z
  have hS₀ : S₀ ∈ segmentedTrajectoryBundles Ω_b H seg :=
    mem_segmentedTrajectoryBundles_iff.mpr ⟨j, connectedComponentIn_mem_trajectoryBundles ⟨hzΩ, hj⟩⟩
  have hzS₀ : z ∈ S₀ := mem_connectedComponentIn ⟨hzΩ, hj⟩
  rw [tsum_eq_single ⟨S₀, hS₀⟩]
  · exact bundleIndicator_of_mem hzS₀
  · intro S hS_ne
    have hdisj := disjoint_of_mem_segmentedTrajectoryBundles hmono S.2 hS₀
      (fun heq ↦ hS_ne (Subtype.ext heq))
    exact bundleIndicator_of_notMem (fun hzS ↦ Set.disjoint_left.mp hdisj hzS hzS₀)

private theorem ae_eq_one_of_off_levels (hΩ : MeasurableSet Ω_b)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hoff : ∀ z ∈ Ω_b, (∀ k : Fin (N + 1), H z ≠ seg k) → g z = 1)
    (hnull : ∀ k : Fin (N + 1), volume (Ω_b ∩ H ⁻¹' {seg k}) = 0) :
    g =ᵐ[volume.restrict Ω_b] 1 := by
  refine (ae_restrict_iff' hΩ).mpr (ae_iff.mpr ?_)
  refine measure_mono_null (fun z hz ↦ ?_) (measure_iUnion_null hnull)
  push Not at hz
  have hex : ∃ k : Fin (N + 1), H z = seg k := by
    by_contra hall; push Not at hall; exact hz.2 (hoff z hz.1 hall)
  rcases hex with ⟨k, hk⟩
  exact Set.mem_iUnion.mpr ⟨k, ⟨hz.1, hk⟩⟩

/-- Almost-everywhere partition of unity (`tsum` formulation) on measurable `Ω_b` when each level
set `Ω_b ∩ H ⁻¹' {seg k}` has measure zero. -/
theorem ae_tsum_bundleIndicator_eq_one (hΩ : MeasurableSet Ω_b) (hmono : Monotone seg)
    (hcov : ∀ w ∈ Ω_b, seg 0 ≤ H w ∧ H w ≤ seg (Fin.last N))
    (hnull : ∀ k : Fin (N + 1), volume (Ω_b ∩ H ⁻¹' {seg k}) = 0) :
    (fun z ↦ ∑' S : ↥(segmentedTrajectoryBundles Ω_b H seg), bundleIndicator S.1 z)
      =ᵐ[volume.restrict Ω_b] 1 :=
  ae_eq_one_of_off_levels hΩ
    (fun _ hz hne ↦ tsum_bundleIndicator_eq_one_off_levels hmono hcov hz hne) hnull

/-- Finite-sum partition of unity off segmentation level sets for any `Finset` `F` realizing
`segmentedTrajectoryBundles Ω_b H seg`. -/
theorem sum_bundleIndicator_eq_one_off_levels {F : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hF : (F : Set (Set (EuclideanSpace ℝ (Fin 2)))) = segmentedTrajectoryBundles Ω_b H seg)
    (hmono : Monotone seg) (hcov : ∀ w ∈ Ω_b, seg 0 ≤ H w ∧ H w ≤ seg (Fin.last N))
    {z : EuclideanSpace ℝ (Fin 2)} (hzΩ : z ∈ Ω_b) (hne : ∀ k : Fin (N + 1), H z ≠ seg k) :
    ∑ S ∈ F, bundleIndicator S z = 1 := by
  obtain ⟨j, hj⟩ := exists_mem_seg_Ioo seg (hcov z hzΩ).1 (hcov z hzΩ).2 hne
  let S₀ := connectedComponentIn (Ω_b ∩ H ⁻¹' Set.Ioo (seg j.castSucc) (seg j.succ)) z
  have hS₀_seg : S₀ ∈ segmentedTrajectoryBundles Ω_b H seg :=
    mem_segmentedTrajectoryBundles_iff.mpr ⟨j, connectedComponentIn_mem_trajectoryBundles ⟨hzΩ, hj⟩⟩
  have hS₀_F : S₀ ∈ F := Finset.mem_coe.mp (hF.symm ▸ hS₀_seg)
  have hzS₀ : z ∈ S₀ := mem_connectedComponentIn ⟨hzΩ, hj⟩
  rw [Finset.sum_eq_single S₀]
  · exact bundleIndicator_of_mem hzS₀
  · intro S hSF hS_ne
    have hdisj := disjoint_of_mem_segmentedTrajectoryBundles hmono (hF ▸ Finset.mem_coe.mpr hSF)
      hS₀_seg hS_ne
    exact bundleIndicator_of_notMem (fun hzS ↦ Set.disjoint_left.mp hdisj hzS hzS₀)
  · exact fun hnot ↦ False.elim (hnot hS₀_F)

/-- Almost-everywhere finite-sum partition of unity on measurable `Ω_b`. -/
theorem ae_sum_bundleIndicator_eq_one (hΩ : MeasurableSet Ω_b)
    {F : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hF : (F : Set (Set (EuclideanSpace ℝ (Fin 2)))) = segmentedTrajectoryBundles Ω_b H seg)
    (hmono : Monotone seg) (hcov : ∀ w ∈ Ω_b, seg 0 ≤ H w ∧ H w ≤ seg (Fin.last N))
    (hnull : ∀ k : Fin (N + 1), volume (Ω_b ∩ H ⁻¹' {seg k}) = 0) :
    (fun z ↦ ∑ S ∈ F, bundleIndicator S z) =ᵐ[volume.restrict Ω_b] 1 :=
  ae_eq_one_of_off_levels hΩ
    (fun _ hz hne ↦ sum_bundleIndicator_eq_one_off_levels hF hmono hcov hz hne) hnull

end SegmentedBasis

/-- Exact $L^2(\Omega_b)$ orthogonality and diagonal mass identity for indicator basis functions. -/
theorem integral_bundleIndicator_mul {Ω_b S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₁ : MeasurableSet S₁) (hsub₁ : S₁ ⊆ Ω_b) (hdisj : S₁ ≠ S₂ → Disjoint S₁ S₂) :
    ∫ z in Ω_b, bundleIndicator S₁ z * bundleIndicator S₂ z =
      if S₁ = S₂ then (volume S₁).toReal else 0 := by
  split_ifs with heq
  · subst heq
    simp_rw [bundleIndicator_mul_self, bundleIndicator]
    rw [setIntegral_indicator hS₁, Set.inter_eq_right.mpr hsub₁]
    simp [measureReal_def]
  · simp_rw [bundleIndicator_mul_eq_zero_of_disjoint (hdisj heq)]; simp

/-- Inner product formulation of exact $L^2(\Omega_b)$ orthogonality on `Lp ℝ 2`. -/
theorem inner_bundleIndicator_toLp {Ω_b S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hsub₁ : S₁ ⊆ Ω_b)
    (hΩ : volume Ω_b ≠ ⊤) (hdisj : S₁ ≠ S₂ → Disjoint S₁ S₂) :
    inner ℝ ((memLp_bundleIndicator hS₁ hΩ).toLp (bundleIndicator S₁))
      ((memLp_bundleIndicator hS₂ hΩ).toLp (bundleIndicator S₂)) =
      if S₁ = S₂ then (volume S₁).toReal else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun z ↦ inner ℝ ((memLp_bundleIndicator hS₁ hΩ).toLp (bundleIndicator S₁) z)
      ((memLp_bundleIndicator hS₂ hΩ).toLp (bundleIndicator S₂) z))
      =ᵐ[volume.restrict Ω_b] fun z ↦ bundleIndicator S₁ z * bundleIndicator S₂ z := by
    filter_upwards [(memLp_bundleIndicator hS₁ hΩ).coeFn_toLp,
      (memLp_bundleIndicator hS₂ hΩ).coeFn_toLp] with z hz₁ hz₂
    rw [hz₁, hz₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, integral_bundleIndicator_mul hS₁ hsub₁ hdisj]

/-! ### Section 4.2: 2D Triangular Mesh, Rectangular-Split Witness, and Piecewise-Affine Maps -/

private noncomputable def affineBasisOfTriangle {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := v
  ind' := hv
  tot' := hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)

@[simp]
private theorem affineBasisOfTriangle_apply {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) (k : Fin 3) : affineBasisOfTriangle hv k = v k := rfl

private theorem nonempty_interior_triangle {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) : (interior (convexHull ℝ (Set.range v))).Nonempty :=
  ⟨_, (affineBasisOfTriangle hv).centroid_mem_interior_convexHull⟩

private theorem closure_interior_triangle {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) :
    closure (interior (convexHull ℝ (Set.range v))) = convexHull ℝ (Set.range v) := by
  rw [(convex_convexHull ℝ (Set.range v)).closure_interior_eq_closure_of_nonempty_interior
    (nonempty_interior_triangle hv)]
  exact ((Set.finite_range v).isClosed_convexHull ℝ).closure_eq

private theorem volume_convexHull_diff_interior_triangle {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) :
    volume (convexHull ℝ (Set.range v) \ interior (convexHull ℝ (Set.range v))) = 0 := by
  let b := affineBasisOfTriangle hv
  let Hk : Fin 3 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ (affineSpan ℝ {(0 : ℝ)}).comap (b.coord k)
  have hsub : convexHull ℝ (Set.range v) \ interior (convexHull ℝ (Set.range v)) ⊆
      ⋃ k : Fin 3, (Hk k : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro z ⟨hz_conv, hz_nint⟩
    have hconv : convexHull ℝ (Set.range v) = {x | ∀ k : Fin 3, 0 ≤ b.coord k x} :=
      b.convexHull_eq_nonneg_coord
    have hint : interior (convexHull ℝ (Set.range v)) = {x | ∀ k : Fin 3, 0 < b.coord k x} :=
      b.interior_convexHull
    rw [hconv, Set.mem_ofPred_eq] at hz_conv
    rw [hint, Set.mem_ofPred_eq] at hz_nint; push Not at hz_nint
    rcases hz_nint with ⟨k, hk_le⟩
    exact Set.mem_iUnion.mpr ⟨k, by simp [Hk, le_antisymm hk_le (hz_conv k)]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  refine Measure.addHaar_affineSubspace volume (Hk k) fun htop ↦ ?_
  have hvk : b k ∈ (Hk k : Set (EuclideanSpace ℝ (Fin 2))) := by simp [htop]
  simp [Hk] at hvk

/-- A finite 2D triangular mesh on an open planar domain `Ω_b ⊆ ℝ²`, consisting of affinely
independent 2-simplices whose open interiors lie pairwise disjointly in `Ω_b` and whose closed
triangles cover `Ω_b`. -/
@[ext]
structure TriangularMesh (Ω_b : Set (EuclideanSpace ℝ (Fin 2))) (ι : Type*) [Fintype ι] where
  /-- Vertex coordinates of each mesh triangle. -/
  verts : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)
  /-- Every triangle has affinely independent vertices in `ℝ²`. -/
  affineIndep : ∀ i, AffineIndependent ℝ (verts i)
  /-- The domain `Ω_b` is open. -/
  isOpen_domain : IsOpen Ω_b
  /-- Every open triangle cell lies inside `Ω_b`. -/
  cell_subset : ∀ i, interior (convexHull ℝ (Set.range (verts i))) ⊆ Ω_b
  /-- Distinct open triangle cells are disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦
    Disjoint (interior (convexHull ℝ (Set.range (verts i))))
      (interior (convexHull ℝ (Set.range (verts j))))
  /-- The union of the closed triangles covers `Ω_b`. -/
  subset_iUnion_closure : Ω_b ⊆ ⋃ i, convexHull ℝ (Set.range (verts i))

namespace TriangularMesh
variable {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type*} [Fintype ι] (M : TriangularMesh Ω_b ι)

/-- The open triangular cell `V_i = interior (convexHull (range (verts i)))` of a mesh. -/
def cell (i : ι) : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (convexHull ℝ (Set.range (M.verts i)))
theorem cell_def (i : ι) : M.cell i = interior (convexHull ℝ (Set.range (M.verts i))) := by rfl
theorem convex_cell (i : ι) : Convex ℝ (M.cell i) :=
  (convex_convexHull ℝ (Set.range (M.verts i))).interior
theorem isOpen_cell (i : ι) : IsOpen (M.cell i) := isOpen_interior
theorem measurableSet_cell (i : ι) : MeasurableSet (M.cell i) := (M.isOpen_cell i).measurableSet
theorem cell_nonempty (i : ι) : (M.cell i).Nonempty := nonempty_interior_triangle (M.affineIndep i)
@[simp] theorem closure_cell (i : ι) : closure (M.cell i) = convexHull ℝ (Set.range (M.verts i)) :=
  closure_interior_triangle (M.affineIndep i)
theorem verts_mem_closure_cell (i : ι) (k : Fin 3) : M.verts i k ∈ closure (M.cell i) := by
  rw [M.closure_cell]; exact subset_convexHull ℝ (Set.range (M.verts i)) ⟨k, rfl⟩
theorem subset_iUnion_closure_cell : Ω_b ⊆ ⋃ i, closure (M.cell i) := by
  simpa [M.closure_cell] using M.subset_iUnion_closure
theorem volume_cell_pos (i : ι) : 0 < volume (M.cell i) :=
  (M.isOpen_cell i).measure_pos volume (M.cell_nonempty i)
theorem volume_cell_lt_top (i : ι) : volume (M.cell i) < ⊤ :=
  (measure_mono interior_subset).trans_lt
    (((Set.finite_range (M.verts i)).isCompact_convexHull ℝ).measure_lt_top)
theorem volume_cell_toReal_pos (i : ι) : 0 < (volume (M.cell i)).toReal :=
  ENNReal.toReal_pos (M.volume_cell_pos i).ne' (M.volume_cell_lt_top i).ne
theorem volume_closure_diff_cell (i : ι) : volume (closure (M.cell i) \ M.cell i) = 0 := by
  rw [M.closure_cell]; exact volume_convexHull_diff_interior_triangle (M.affineIndep i)

/-- The mesh skeleton inside `Ω_b` has 2D Lebesgue measure zero. -/
theorem volume_domain_diff_iUnion_cell : volume (Ω_b \ ⋃ i, M.cell i) = 0 := by
  refine measure_mono_null (t := ⋃ i, (closure (M.cell i) \ M.cell i)) (fun z ⟨hzΩ, hz_not⟩ ↦ ?_)
    (measure_iUnion_null fun i ↦ M.volume_closure_diff_cell i)
  rcases Set.mem_iUnion.mp (M.subset_iUnion_closure_cell hzΩ) with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, ⟨hi, fun hci ↦ hz_not (Set.mem_iUnion.mpr ⟨i, hci⟩)⟩⟩

theorem volume_domain_lt_top (M : TriangularMesh Ω_b ι) : volume Ω_b < ⊤ :=
  (measure_mono M.subset_iUnion_closure).trans_lt <|
    (measure_iUnion_fintype_le volume _).trans_lt <| ENNReal.sum_lt_top.mpr fun i _ ↦
      ((Set.finite_range (M.verts i)).isCompact_convexHull ℝ).measure_lt_top
end TriangularMesh

/-- Open axis-aligned rectangle `(a, b) × (c, d)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectDomain (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { z | a < z 0 ∧ z 0 < b ∧ c < z 1 ∧ z 1 < d }
theorem rectDomain_def (a b c d : ℝ) :
    rectDomain a b c d = { z | a < z 0 ∧ z 0 < b ∧ c < z 1 ∧ z 1 < d } := by rfl
@[simp, grind =] theorem mem_rectDomain_iff {a b c d : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ rectDomain a b c d ↔ a < z 0 ∧ z 0 < b ∧ c < z 1 ∧ z 1 < d := by rfl
theorem isOpen_rectDomain (a b c d : ℝ) : IsOpen (rectDomain a b c d) := by
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const h0).inter <| (isOpen_lt h0 continuous_const).inter <|
    (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
@[simp] private theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] private theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

private def splitCellVerts (x₀ hx y₀ hy : ℝ) (upper : Bool) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  if upper then ![vec2 x₀ (y₀ + hy), vec2 (x₀ + hx) (y₀ + hy), vec2 x₀ y₀]
  else ![vec2 (x₀ + hx) y₀, vec2 (x₀ + hx) (y₀ + hy), vec2 x₀ y₀]
private noncomputable def splitCellWeights (x₀ hx y₀ hy : ℝ) (upper : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  let ξ := (z 0 - x₀) / hx; let η := (z 1 - y₀) / hy
  if upper then ![η - ξ, ξ, 1 - η] else ![ξ - η, η, 1 - ξ]
private theorem sum_splitCellWeights (x₀ hx y₀ hy : ℝ) (upper : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) : ∑ k : Fin 3, splitCellWeights x₀ hx y₀ hy upper z k = 1 := by
  cases upper <;> simp [splitCellWeights, Fin.sum_univ_three]
private theorem linear_combination_splitCellVerts (x₀ y₀ : ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (upper : Bool) (z : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 3, splitCellWeights x₀ hx y₀ hy upper z k •
      splitCellVerts x₀ hx y₀ hy upper k = z := by
  have hx' : hx ≠ 0 := hhx.ne'; have hy' : hy ≠ 0 := hhy.ne'
  ext j; fin_cases j <;> dsimp
  · cases upper <;> simp [splitCellWeights, splitCellVerts, Fin.sum_univ_three] <;>
      field_simp [hx'] <;> ring
  · cases upper <;> simp [splitCellWeights, splitCellVerts, Fin.sum_univ_three] <;>
      field_simp [hy'] <;> ring

private theorem affineIndependent_splitCellVerts (x₀ y₀ : ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (upper : Bool) :
    AffineIndependent ℝ (splitCellVerts x₀ hx y₀ hy upper) := by
  have htop : affineSpan ℝ (Set.range (splitCellVerts x₀ hx y₀ hy upper)) = ⊤ := by
    ext z; simp only [AffineSubspace.mem_top, iff_true]
    have hw := sum_splitCellWeights x₀ hx y₀ hy upper z
    have hcomb : Finset.univ.affineCombination ℝ (splitCellVerts x₀ hx y₀ hy upper)
        (splitCellWeights x₀ hx y₀ hy upper z) = z := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
      exact linear_combination_splitCellVerts x₀ y₀ hhx hhy upper z
    rw [← hcomb]; exact affineCombination_mem_affineSpan hw _
  have hdir : vectorSpan ℝ (Set.range (splitCellVerts x₀ hx y₀ hy upper)) = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (n := 2) (by simp),
    hdir, finrank_top, finrank_euclideanSpace_fin]

private theorem coord_splitCellVerts (x₀ y₀ : ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (upper : Bool) (z : EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    (affineBasisOfTriangle (affineIndependent_splitCellVerts x₀ y₀ hhx hhy upper)).coord k z =
      splitCellWeights x₀ hx y₀ hy upper z k := by
  let b := affineBasisOfTriangle (affineIndependent_splitCellVerts x₀ y₀ hhx hhy upper)
  have hw := sum_splitCellWeights x₀ hx y₀ hy upper z
  have hz : z = Finset.univ.affineCombination ℝ b (splitCellWeights x₀ hx y₀ hy upper z) := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
    exact (linear_combination_splitCellVerts x₀ y₀ hhx hhy upper z).symm
  conv_lhs => rw [hz]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ k) hw

private theorem mem_interior_splitCellVerts_iff (x₀ y₀ : ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (upper : Bool) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ interior (convexHull ℝ (Set.range (splitCellVerts x₀ hx y₀ hy upper))) ↔
      0 < (z 0 - x₀) / hx ∧ (z 0 - x₀) / hx < 1 ∧
      0 < (z 1 - y₀) / hy ∧ (z 1 - y₀) / hy < 1 ∧
      (if upper then (z 0 - x₀) / hx < (z 1 - y₀) / hy
       else (z 1 - y₀) / hy < (z 0 - x₀) / hx) := by
  let b := affineBasisOfTriangle (affineIndependent_splitCellVerts x₀ y₀ hhx hhy upper)
  change z ∈ interior (convexHull ℝ (Set.range b)) ↔ _
  rw [b.interior_convexHull, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [coord_splitCellVerts x₀ y₀ hhx hhy upper z 0] at h0
    rw [coord_splitCellVerts x₀ y₀ hhx hhy upper z 1] at h1
    rw [coord_splitCellVerts x₀ y₀ hhx hhy upper z 2] at h2
    cases upper <;>
      simp only [splitCellWeights, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        at h0 h1 h2 ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro ⟨hξ0, hξ1, hη0, hη1, hcmp⟩ k
    rw [coord_splitCellVerts x₀ y₀ hhx hhy upper z k]
    fin_cases k <;> dsimp <;> cases upper <;>
      simp only [splitCellWeights, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        at hcmp ⊢ <;>
      linarith

private theorem mem_convexHull_splitCellVerts_of_le (x₀ y₀ : ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (upper : Bool) (z : EuclideanSpace ℝ (Fin 2))
    (h : 0 ≤ (z 0 - x₀) / hx ∧ (z 0 - x₀) / hx ≤ 1 ∧
      0 ≤ (z 1 - y₀) / hy ∧ (z 1 - y₀) / hy ≤ 1 ∧
      (if upper then (z 0 - x₀) / hx ≤ (z 1 - y₀) / hy
       else (z 1 - y₀) / hy ≤ (z 0 - x₀) / hx)) :
    z ∈ convexHull ℝ (Set.range (splitCellVerts x₀ hx y₀ hy upper)) := by
  rcases h with ⟨hξ0, hξ1, hη0, hη1, hcmp⟩
  let b := affineBasisOfTriangle (affineIndependent_splitCellVerts x₀ y₀ hhx hhy upper)
  change z ∈ convexHull ℝ (Set.range b)
  rw [b.convexHull_eq_nonneg_coord, Set.mem_ofPred_eq]; intro k
  rw [coord_splitCellVerts x₀ y₀ hhx hhy upper z k]
  fin_cases k <;> dsimp <;> cases upper <;>
    simp only [splitCellWeights, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      at hcmp ⊢ <;>
    linarith

private theorem fin_eq_of_grid_interval {N : ℕ} {i₁ i₂ : Fin N} {a h w : ℝ} (hh : 0 < h)
    (h0₁ : 0 < (w - (a + i₁.1 * h)) / h) (h1₁ : (w - (a + i₁.1 * h)) / h < 1)
    (h0₂ : 0 < (w - (a + i₂.1 * h)) / h) (h1₂ : (w - (a + i₂.1 * h)) / h < 1) : i₁ = i₂ := by
  by_contra hne
  have := (div_pos_iff_of_pos_right hh).mp h0₁
  have := (div_lt_one hh).mp h1₁
  have := (div_pos_iff_of_pos_right hh).mp h0₂
  have := (div_lt_one hh).mp h1₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : (i₁.1 + 1 : ℝ) ≤ i₂.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
    have := mul_le_mul_of_nonneg_right hle hh.le; linarith
  · have hle : (i₂.1 + 1 : ℝ) ≤ i₁.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
    have := mul_le_mul_of_nonneg_right hle hh.le; linarith

/-- Concrete non-degenerate 2D triangular mesh on `rectDomain a b c d` (`a < b`, `c < d`) obtained
by partitioning `(a, b) × (c, d)` into an `Nx × Ny` Cartesian grid (`0 < Nx`, `0 < Ny`) and
splitting each grid rectangle along its diagonal into lower (`false`) and upper (`true`)
triangles. -/
noncomputable def rectSplitMesh {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    TriangularMesh (rectDomain a b c d) (Fin Nx × Fin Ny × Bool) where
  verts := fun ⟨ix, iy, upper⟩ ↦
    splitCellVerts (a + ix.1 * ((b - a) / Nx)) ((b - a) / Nx)
      (c + iy.1 * ((d - c) / Ny)) ((d - c) / Ny) upper
  affineIndep := fun ⟨ix, iy, upper⟩ ↦
    affineIndependent_splitCellVerts _ _
      (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hNx))
      (div_pos (sub_pos.mpr hcd) (Nat.cast_pos.mpr hNy)) upper
  isOpen_domain := isOpen_rectDomain a b c d
  cell_subset := by
    rintro ⟨ix, iy, upper⟩ z hz
    set hx := (b - a) / Nx; set hy := (d - c) / Ny
    have hhx : 0 < hx := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hNx)
    have hhy : 0 < hy := div_pos (sub_pos.mpr hcd) (Nat.cast_pos.mpr hNy)
    rcases (mem_interior_splitCellVerts_iff _ _ hhx hhy upper z).mp hz with
      ⟨hξ0, hξ1, hη0, hη1, _⟩
    have := (div_pos_iff_of_pos_right hhx).mp hξ0; have := (div_lt_one hhx).mp hξ1
    have := (div_pos_iff_of_pos_right hhy).mp hη0; have := (div_lt_one hhy).mp hη1
    have := mul_nonneg (Nat.cast_nonneg ix.1) hhx.le
    have := mul_nonneg (Nat.cast_nonneg iy.1) hhy.le
    have hix1 : (ix.1 + 1 : ℝ) * hx ≤ b - a := by
      have hle : (ix.1 + 1 : ℝ) ≤ Nx := by exact_mod_cast Nat.succ_le_of_lt ix.2
      calc (ix.1 + 1 : ℝ) * hx ≤ Nx * ((b - a) / Nx) := mul_le_mul_of_nonneg_right hle hhx.le
        _ = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hNx.ne')
    have hiy1 : (iy.1 + 1 : ℝ) * hy ≤ d - c := by
      have hle : (iy.1 + 1 : ℝ) ≤ Ny := by exact_mod_cast Nat.succ_le_of_lt iy.2
      calc (iy.1 + 1 : ℝ) * hy ≤ Ny * ((d - c) / Ny) := mul_le_mul_of_nonneg_right hle hhy.le
        _ = d - c := mul_div_cancel₀ (d - c) (Nat.cast_ne_zero.mpr hNy.ne')
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  pairwise_disjoint := by
    rintro ⟨ix₁, iy₁, up₁⟩ ⟨ix₂, iy₂, up₂⟩ hne
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    have hhx : 0 < (b - a) / Nx := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hNx)
    have hhy : 0 < (d - c) / Ny := div_pos (sub_pos.mpr hcd) (Nat.cast_pos.mpr hNy)
    rcases (mem_interior_splitCellVerts_iff _ _ hhx hhy up₁ z).mp hz₁ with
      ⟨hξ0₁, hξ1₁, hη0₁, hη1₁, hcmp₁⟩
    rcases (mem_interior_splitCellVerts_iff _ _ hhx hhy up₂ z).mp hz₂ with
      ⟨hξ0₂, hξ1₂, hη0₂, hη1₂, hcmp₂⟩
    have hix := fin_eq_of_grid_interval hhx hξ0₁ hξ1₁ hξ0₂ hξ1₂
    have hiy := fin_eq_of_grid_interval hhy hη0₁ hη1₁ hη0₂ hη1₂
    subst hix hiy
    cases up₁ <;> cases up₂
    · exact hne rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp₁ hcmp₂; linarith
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp₁ hcmp₂; linarith
    · exact hne rfl
  subset_iUnion_closure := by
    intro z ⟨haz, hzb, hcz, hzd⟩
    set hx := (b - a) / Nx; set hy := (d - c) / Ny
    have hhx : 0 < hx := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hNx)
    have hhy : 0 < hy := div_pos (sub_pos.mpr hcd) (Nat.cast_pos.mpr hNy)
    let ux := (z 0 - a) / hx; let uy := (z 1 - c) / hy
    have hux0 : 0 ≤ ux := div_nonneg (sub_nonneg.mpr haz.le) hhx.le
    have huy0 : 0 ≤ uy := div_nonneg (sub_nonneg.mpr hcz.le) hhy.le
    have huxN : ux < Nx := (div_lt_iff₀ hhx).mpr <| by
      have := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hNx.ne'); linarith
    have huyN : uy < Ny := (div_lt_iff₀ hhy).mpr <| by
      have := mul_div_cancel₀ (d - c) (Nat.cast_ne_zero.mpr hNy.ne'); linarith
    let ix : Fin Nx := ⟨⌊ux⌋₊, (Nat.floor_lt hux0).mpr huxN⟩
    let iy : Fin Ny := ⟨⌊uy⌋₊, (Nat.floor_lt huy0).mpr huyN⟩
    have hξ_eq : (z 0 - (a + ix.1 * hx)) / hx = ux - ix.1 := by
      change (z 0 - (a + ix.1 * hx)) / hx = (z 0 - a) / hx - ix.1; field_simp [hhx.ne']; ring
    have hη_eq : (z 1 - (c + iy.1 * hy)) / hy = uy - iy.1 := by
      change (z 1 - (c + iy.1 * hy)) / hy = (z 1 - c) / hy - iy.1; field_simp [hhy.ne']; ring
    have := Nat.floor_le hux0; have := (Nat.lt_floor_add_one ux).le
    have := Nat.floor_le huy0; have := (Nat.lt_floor_add_one uy).le
    rcases le_total ((z 1 - (c + iy.1 * hy)) / hy) ((z 0 - (a + ix.1 * hx)) / hx) with hle | hge
    · exact Set.mem_iUnion.mpr ⟨(ix, iy, false), mem_convexHull_splitCellVerts_of_le _ _ hhx hhy
        false z ⟨by linarith, by linarith, by linarith, by linarith, by simpa using hle⟩⟩
    · exact Set.mem_iUnion.mpr ⟨(ix, iy, true), mem_convexHull_splitCellVerts_of_le _ _ hhx hhy
        true z ⟨by linarith, by linarith, by linarith, by linarith, by simpa using hge⟩⟩

/-- Predicate asserting that `H : ℝ² → ℝ` is continuous on the union of closed triangles of `M`
and coincides with an affine functional on each closed triangle. -/
def IsPiecewiseAffineOnMesh {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type*} [Fintype ι]
    (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContinuousOn H (⋃ i, closure (M.cell i)) ∧
    ∀ i, ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, Set.EqOn H L (closure (M.cell i))

theorem isPiecewiseAffineOnMesh_def {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type*} [Fintype ι]
    (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPiecewiseAffineOnMesh M H =
      (ContinuousOn H (⋃ i, closure (M.cell i)) ∧
        ∀ i, ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, Set.EqOn H L (closure (M.cell i))) := by rfl
@[simp, grind =] theorem isPiecewiseAffineOnMesh_iff {Ω_b : Set (EuclideanSpace ℝ (Fin 2))}
    {ι : Type*} [Fintype ι] {M : TriangularMesh Ω_b ι} {H : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPiecewiseAffineOnMesh M H ↔
      ContinuousOn H (⋃ i, closure (M.cell i)) ∧
        ∀ i, ∃ L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, Set.EqOn H L (closure (M.cell i)) := by rfl

/-- Every global affine functional `L : ℝ² →ᵃ[ℝ] ℝ` is piecewise-affine on any triangular mesh `M`
(in particular on `rectSplitMesh`). -/
theorem isPiecewiseAffineOnMesh_of_affineMap {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type*}
    [Fintype ι] (M : TriangularMesh Ω_b ι) (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    IsPiecewiseAffineOnMesh M L :=
  ⟨L.continuous_of_finiteDimensional.continuousOn, fun _ ↦ ⟨L, Set.eqOn_refl L _⟩⟩

section MeshBundles
variable {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type*} [Fintype ι]
  {M : TriangularMesh Ω_b ι} {H : EuclideanSpace ℝ (Fin 2) → ℝ}

theorem IsPiecewiseAffineOnMesh.continuousOn_domain (hH : IsPiecewiseAffineOnMesh M H) :
    ContinuousOn H Ω_b := hH.1.mono M.subset_iUnion_closure_cell

/-- Each cell preimage `M.cell i ∩ H ⁻¹' I` of convex `I` under piecewise-affine `H` is convex. -/
theorem IsPiecewiseAffineOnMesh.convex_cell_inter_preimage (hH : IsPiecewiseAffineOnMesh M H)
    {I : Set ℝ} (hI : Convex ℝ I) (i : ι) : Convex ℝ (M.cell i ∩ H ⁻¹' I) := by
  rcases hH.2 i with ⟨L, hL⟩
  have heq : M.cell i ∩ H ⁻¹' I = M.cell i ∩ L ⁻¹' I := by
    ext z; exact ⟨fun ⟨hz, hI⟩ ↦ ⟨hz, by simpa [hL (subset_closure hz)] using hI⟩,
      fun ⟨hz, hI⟩ ↦ ⟨hz, by simpa [← hL (subset_closure hz)] using hI⟩⟩
  rw [heq]; exact (M.convex_cell i).inter (hI.affine_preimage L)

theorem IsPiecewiseAffineOnMesh.isPreconnected_cell_inter_preimage
    (hH : IsPiecewiseAffineOnMesh M H) {I : Set ℝ} (hI : Convex ℝ I) (i : ι) :
    IsPreconnected (M.cell i ∩ H ⁻¹' I) := (hH.convex_cell_inter_preimage hI i).isPreconnected

/-- Every canonical trajectory bundle for open `I` meets at least one open cell `M.cell i`. -/
theorem IsPiecewiseAffineOnMesh.exists_cell_inter_nonempty_of_mem_trajectoryBundles
    (hH : IsPiecewiseAffineOnMesh M H) {I : Set ℝ} (hI : IsOpen I)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H I) :
    ∃ i : ι, (M.cell i ∩ S).Nonempty := by
  obtain ⟨z, hzS⟩ := nonempty_of_mem_trajectoryBundles hS
  obtain ⟨i, hi_cl⟩ := Set.mem_iUnion.mp
    (M.subset_iUnion_closure_cell (subset_domain_of_mem_trajectoryBundles hS hzS))
  have hS_open := isOpen_of_mem_trajectoryBundles M.isOpen_domain hH.continuousOn_domain hI hS
  obtain ⟨w, hwS, hw_cell⟩ := mem_closure_iff.mp hi_cl S hS_open hzS
  exact ⟨i, w, hw_cell, hwS⟩

/-- When `Ha` and `Hb` avoid every vertex value, no mesh vertex lies on `H ⁻¹' {Ha, Hb}`. -/
theorem verts_notMem_frontier_levels (M : TriangularMesh Ω_b ι) {Ha Hb : ℝ}
    (hverts : ∀ i k, H (M.verts i k) ≠ Ha ∧ H (M.verts i k) ≠ Hb) (i : ι) (k : Fin 3) :
    M.verts i k ∉ H ⁻¹' ({Ha, Hb} : Set ℝ) := by simp [(hverts i k).1, (hverts i k).2]

/-! ### Minimal Triangle Covers, Connection Matrix, and Graph Component Equivalence -/

/-- Minimal triangle cover `R_min(S) = { i : M.cell i ∩ S ≠ ∅ }` of `S ⊆ ℝ²`. -/
noncomputable def minTriangleCover (M : TriangularMesh Ω_b ι)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ (M.cell i ∩ S).Nonempty
theorem minTriangleCover_def (M : TriangularMesh Ω_b ι) (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun i ↦ (M.cell i ∩ S).Nonempty] :
    minTriangleCover M S = Finset.univ.filter fun i ↦ (M.cell i ∩ S).Nonempty := by
  classical ext i; simp [minTriangleCover]
@[simp, grind =] theorem mem_minTriangleCover_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {i : ι} :
    i ∈ minTriangleCover M S ↔ (M.cell i ∩ S).Nonempty := by classical simp [minTriangleCover]

/-- Minimality of `minTriangleCover`: if `S ⊆ ⋃ j ∈ R, closure (M.cell j)`, then
`minTriangleCover M S ⊆ R`. -/
theorem minTriangleCover_subset_of_cover (M : TriangularMesh Ω_b ι)
    {S : Set (EuclideanSpace ℝ (Fin 2))} {R : Finset ι}
    (hcov : S ⊆ ⋃ j ∈ R, closure (M.cell j)) : minTriangleCover M S ⊆ R := by
  intro i hi
  rcases mem_minTriangleCover_iff.mp hi with ⟨x, hx_cell, hxS⟩
  rcases Set.mem_iUnion₂.mp (hcov hxS) with ⟨j, hjR, hx_cl⟩
  by_cases hij : i = j
  · exact hij ▸ hjR
  · exact False.elim <| Set.disjoint_left.mp
      ((M.pairwise_disjoint hij).closure_right (M.isOpen_cell i)) hx_cell hx_cl

theorem nonempty_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H) {I : Set ℝ} (hI : IsOpen I)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H I) :
    (minTriangleCover M S).Nonempty := by
  rcases hH.exists_cell_inter_nonempty_of_mem_trajectoryBundles hI hS with ⟨i, hi⟩
  exact ⟨i, mem_minTriangleCover_iff.mpr hi⟩

/-- For `m ∈ minTriangleCover M S` and convex `I`, `M.cell m ∩ S = M.cell m ∩ H ⁻¹' I`. -/
theorem cell_inter_eq_of_mem_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H) {I : Set ℝ}
    (hI : Convex ℝ I) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H I)
    {m : ι} (hm : m ∈ minTriangleCover M S) : M.cell m ∩ S = M.cell m ∩ H ⁻¹' I := by
  rcases mem_minTriangleCover_iff.mp hm with ⟨x, hx_cell, hxS⟩
  have hS_sub := subset_of_mem_trajectoryBundles hS
  have hsub : M.cell m ∩ H ⁻¹' I ⊆ Ω_b ∩ H ⁻¹' I := fun _ hw ↦ ⟨M.cell_subset m hw.1, hw.2⟩
  refine Set.Subset.antisymm (fun z ⟨hzc, hzS⟩ ↦ ⟨hzc, (hS_sub hzS).2⟩) fun z ⟨hzc, hzI⟩ ↦ ⟨hzc, ?_⟩
  rw [eq_connectedComponentIn_of_mem hS hxS]
  exact (hH.isPreconnected_cell_inter_preimage hI m).subset_connectedComponentIn
    ⟨hx_cell, (hS_sub hxS).2⟩ hsub ⟨hzc, hzI⟩

/-- Distinct trajectory bundles generated by `(Ha, Hb)` have disjoint minimal triangle covers. -/
theorem disjoint_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₁ : S₁ ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb))
    (hS₂ : S₂ ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) (hne : S₁ ≠ S₂) :
    Disjoint (minTriangleCover M S₁) (minTriangleCover M S₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rcases mem_minTriangleCover_iff.mp hi₁ with ⟨x, hx⟩
  have hx₂ : x ∈ M.cell i ∩ S₂ := by
    rwa [cell_inter_eq_of_mem_minTriangleCover hH (convex_Ioo Ha Hb) hS₂ hi₂,
      ← cell_inter_eq_of_mem_minTriangleCover hH (convex_Ioo Ha Hb) hS₁ hi₁]
  exact Set.disjoint_left.mp (disjoint_of_mem_trajectoryBundles hS₁ hS₂ hne) hx.2 hx₂.2

theorem subset_biUnion_closure_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) :
    S ⊆ ⋃ i ∈ minTriangleCover M S, closure (M.cell i) := by
  intro z hzS
  rcases Set.mem_iUnion.mp
    (M.subset_iUnion_closure_cell (subset_domain_of_mem_trajectoryBundles hS hzS)) with ⟨i, hi_cl⟩
  have hS_open := isOpen_of_mem_trajectoryBundles M.isOpen_domain hH.continuousOn_domain
    isOpen_Ioo hS
  rcases mem_closure_iff.mp hi_cl S hS_open hzS with ⟨w, hwS, hw_cell⟩
  exact Set.mem_biUnion (mem_minTriangleCover_iff.mpr ⟨w, hw_cell, hwS⟩) hi_cl

/-- Membership characterization via `minTriangleCover`: if `z ∈ Ω_b` lies in the union of closed
cells of `minTriangleCover M S` and `H z ∈ (Ha, Hb)`, then `z ∈ S`. -/
theorem mem_of_mem_closure_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb))
    {z : EuclideanSpace ℝ (Fin 2)} (hzΩ : z ∈ Ω_b)
    (hcov : z ∈ ⋃ i ∈ minTriangleCover M S, closure (M.cell i))
    (hzI : H z ∈ Set.Ioo Ha Hb) : z ∈ S := by
  rcases Set.mem_iUnion₂.mp hcov with ⟨i, hiS, hz_cl⟩
  let S' := connectedComponentIn (Ω_b ∩ H ⁻¹' Set.Ioo Ha Hb) z
  have hS' : S' ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb) :=
    connectedComponentIn_mem_trajectoryBundles ⟨hzΩ, hzI⟩
  have hzS' : z ∈ S' := mem_connectedComponentIn ⟨hzΩ, hzI⟩
  have hS'_open := isOpen_of_mem_trajectoryBundles M.isOpen_domain hH.continuousOn_domain
    isOpen_Ioo hS'
  rcases mem_closure_iff.mp hz_cl S' hS'_open hzS' with ⟨w, hwS', hw_cell⟩
  have heq : S = S' := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_minTriangleCover hH hS hS' hne) hiS
      (mem_minTriangleCover_iff.mpr ⟨w, hw_cell, hwS'⟩)
  exact heq ▸ hzS'

private theorem exists_inj_trajectoryBundles (hH : IsPiecewiseAffineOnMesh M H) (Ha Hb : ℝ) :
    ∃ f : ↥(trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) → ι, Function.Injective f := by
  let pick : ↥(trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) → ι :=
    fun S ↦ (nonempty_minTriangleCover hH isOpen_Ioo S.2).choose
  refine ⟨pick, fun S₁ S₂ hf ↦ ?_⟩; by_contra hne
  have h1 : pick S₁ ∈ minTriangleCover M S₁.1 :=
    (nonempty_minTriangleCover hH isOpen_Ioo S₁.2).choose_spec
  have h2 : pick S₂ ∈ minTriangleCover M S₂.1 :=
    (nonempty_minTriangleCover hH isOpen_Ioo S₂.2).choose_spec
  rw [hf] at h1
  exact Finset.disjoint_left.mp
    (disjoint_minTriangleCover hH S₁.2 S₂.2 (fun h ↦ hne (Subtype.ext h))) h1 h2

/-- Finiteness of `trajectoryBundles Ω_b H (Set.Ioo Ha Hb)` for piecewise-affine `H` on `M`. -/
theorem IsPiecewiseAffineOnMesh.finite_trajectoryBundles (hH : IsPiecewiseAffineOnMesh M H)
    (Ha Hb : ℝ) : (trajectoryBundles Ω_b H (Set.Ioo Ha Hb)).Finite := by
  rcases exists_inj_trajectoryBundles hH Ha Hb with ⟨f, hf⟩
  have : Finite ↥(trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) := Finite.of_injective f hf
  exact Set.toFinite _

/-- The cardinality of `trajectoryBundles Ω_b H (Set.Ioo Ha Hb)` is at most `Fintype.card ι`. -/
theorem IsPiecewiseAffineOnMesh.ncard_trajectoryBundles_le (hH : IsPiecewiseAffineOnMesh M H)
    (Ha Hb : ℝ) : (trajectoryBundles Ω_b H (Set.Ioo Ha Hb)).ncard ≤ Fintype.card ι := by
  rcases exists_inj_trajectoryBundles hH Ha Hb with ⟨f, hf⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_injective f hf

/-- Finite set of canonical trajectory bundles generated by `(Ha, Hb)` on `M`. -/
noncomputable def TriangularMesh.trajectoryBundleFinset (M : TriangularMesh Ω_b ι)
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (hH : IsPiecewiseAffineOnMesh M H) (Ha Hb : ℝ) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := (hH.finite_trajectoryBundles Ha Hb).toFinset
@[simp, grind =] theorem mem_trajectoryBundleFinset_iff {hH : IsPiecewiseAffineOnMesh M H}
    {Ha Hb : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ M.trajectoryBundleFinset H hH Ha Hb ↔ S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb) :=
  (hH.finite_trajectoryBundles Ha Hb).mem_toFinset

private theorem affine_line_combination {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ᵃ[ℝ] ℝ) (p₁ p₂ : E) (t : ℝ) :
    L (t • p₁ + (1 - t) • p₂) = t * L p₁ + (1 - t) * L p₂ := by
  have heq : t • p₁ + (1 - t) • p₂ = t • (p₁ -ᵥ p₂) +ᵥ p₂ := by
    simp [vsub_eq_sub, vadd_eq_add, sub_smul, smul_sub, one_smul]; abel
  rw [heq, AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub, vsub_eq_sub,
    vadd_eq_add, smul_eq_mul]; ring

/-- When no mesh vertex lies on `{Ha, Hb}`, closure intersections inside `Ω_b` of distinct
trajectory bundles generated by `(Ha, Hb)` are finite. -/
theorem finite_closure_inter_closure_of_verts_ne (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ}
    (hverts : ∀ i k, H (M.verts i k) ≠ Ha ∧ H (M.verts i k) ≠ Hb)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₁ : S₁ ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb))
    (hS₂ : S₂ ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) (hne : S₁ ≠ S₂) :
    (closure S₁ ∩ closure S₂ ∩ Ω_b).Finite := by
  let crossing : ι × Fin 3 × Fin 3 × Bool → EuclideanSpace ℝ (Fin 2) := fun ⟨i, k₁, k₂, flag⟩ ↦
    let c := if flag then Ha else Hb
    let t := (c - H (M.verts i k₂)) / (H (M.verts i k₁) - H (M.verts i k₂))
    t • M.verts i k₁ + (1 - t) • M.verts i k₂
  refine (Set.finite_range crossing).subset fun z ⟨⟨hz₁, hz₂⟩, hzΩ⟩ ↦ ?_
  have hz_Icc : H z ∈ Set.Icc Ha Hb := by
    by_contra hz_not
    have hIcc_compl : IsOpen (Set.Icc Ha Hb)ᶜ := isClosed_Icc.isOpen_compl
    have hV := hH.continuousOn_domain.isOpen_inter_preimage M.isOpen_domain hIcc_compl
    rcases mem_closure_iff.mp hz₁ _ hV ⟨hzΩ, hz_not⟩ with ⟨w, ⟨_, hw_not⟩, hwS₁⟩
    have hw_Ioo := (subset_of_mem_trajectoryBundles hS₁ hwS₁).2
    exact hw_not ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩
  have hz_not_Ioo : H z ∉ Set.Ioo Ha Hb := fun hz_Ioo ↦
    Set.eq_empty_iff_forall_notMem.mp (closure_inter_closure_inter_preimage_eq_empty
      M.isOpen_domain hH.continuousOn_domain isOpen_Ioo hS₁ hS₂ hne) z ⟨⟨hz₁, hz₂⟩, ⟨hzΩ, hz_Ioo⟩⟩
  have hz_level : H z = Ha ∨ H z = Hb := by
    rcases eq_or_lt_of_le hz_Icc.1 with heq | hlt
    · exact Or.inl heq.symm
    · rcases eq_or_lt_of_le hz_Icc.2 with heq | hlt'
      · exact Or.inr heq
      · exact False.elim (hz_not_Ioo ⟨hlt, hlt'⟩)
  have hz_not_cell : ∀ i, z ∉ M.cell i := fun i hzi ↦ by
    rcases mem_closure_iff.mp hz₁ (M.cell i) (M.isOpen_cell i) hzi with ⟨w₁, hw₁c, hw₁S⟩
    rcases mem_closure_iff.mp hz₂ (M.cell i) (M.isOpen_cell i) hzi with ⟨w₂, hw₂c, hw₂S⟩
    exact Finset.disjoint_left.mp (disjoint_minTriangleCover hH hS₁ hS₂ hne)
      (mem_minTriangleCover_iff.mpr ⟨w₁, hw₁c, hw₁S⟩)
      (mem_minTriangleCover_iff.mpr ⟨w₂, hw₂c, hw₂S⟩)
  rcases Set.mem_iUnion.mp (M.subset_iUnion_closure_cell hzΩ) with ⟨i, hz_cl⟩
  let b := affineBasisOfTriangle (M.affineIndep i)
  have hz_nonneg : ∀ k : Fin 3, 0 ≤ b.coord k z := by
    have hconv : convexHull ℝ (Set.range (M.verts i)) = {x | ∀ k : Fin 3, 0 ≤ b.coord k x} :=
      b.convexHull_eq_nonneg_coord
    rw [M.closure_cell i, hconv, Set.mem_ofPred_eq] at hz_cl; exact hz_cl
  have hz_zero_ex : ∃ k₀ : Fin 3, b.coord k₀ z = 0 := by
    have hnint : z ∉ interior (convexHull ℝ (Set.range (M.verts i))) := hz_not_cell i
    have hint : interior (convexHull ℝ (Set.range (M.verts i))) =
        {x | ∀ k : Fin 3, 0 < b.coord k x} := b.interior_convexHull
    rw [hint, Set.mem_ofPred_eq] at hnint; push Not at hnint
    rcases hnint with ⟨k₀, hk₀⟩; exact ⟨k₀, le_antisymm hk₀ (hz_nonneg k₀)⟩
  rcases hz_zero_ex with ⟨k₀, hk₀⟩
  have hsum := b.sum_coord_apply_eq_one z; have hcomb := b.linear_combination_coord_eq_self z
  rw [Fin.sum_univ_three] at hsum hcomb
  obtain ⟨k₁, k₂, t, hzt⟩ :
      ∃ k₁ k₂ : Fin 3, ∃ t : ℝ, z = t • M.verts i k₁ + (1 - t) • M.verts i k₂ := by
    fin_cases k₀ <;> dsimp at hk₀
    · refine ⟨1, 2, b.coord 1 z, ?_⟩
      have h2 : b.coord 2 z = 1 - b.coord 1 z := by linarith
      have hc := hcomb.symm; rw [hk₀, h2] at hc; simpa [b] using hc
    · refine ⟨0, 2, b.coord 0 z, ?_⟩
      have h2 : b.coord 2 z = 1 - b.coord 0 z := by linarith
      have hc := hcomb.symm; rw [hk₀, h2] at hc; simpa [b] using hc
    · refine ⟨0, 1, b.coord 0 z, ?_⟩
      have h1 : b.coord 1 z = 1 - b.coord 0 z := by linarith
      have hc := hcomb.symm; rw [hk₀, h1] at hc; simpa [b] using hc
  rcases hH.2 i with ⟨L, hL⟩
  have hz_aff : H z = H (M.verts i k₂) + t * (H (M.verts i k₁) - H (M.verts i k₂)) := by
    rw [hL hz_cl, hzt, affine_line_combination L, ← hL (M.verts_mem_closure_cell i k₁),
      ← hL (M.verts_mem_closure_cell i k₂)]; ring
  rcases hz_level with hHa | hHb
  · have hdiff_ne : H (M.verts i k₁) - H (M.verts i k₂) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, add_zero] at hz_aff; exact (hverts i k₂).1 (hz_aff.symm.trans hHa)
    have ht : t = (Ha - H (M.verts i k₂)) / (H (M.verts i k₁) - H (M.verts i k₂)) :=
      eq_div_of_mul_eq hdiff_ne (by linarith)
    exact ⟨(i, k₁, k₂, true), by simp [crossing, ht, hzt]⟩
  · have hdiff_ne : H (M.verts i k₁) - H (M.verts i k₂) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, add_zero] at hz_aff; exact (hverts i k₂).2 (hz_aff.symm.trans hHb)
    have ht : t = (Hb - H (M.verts i k₂)) / (H (M.verts i k₁) - H (M.verts i k₂)) :=
      eq_div_of_mul_eq hdiff_ne (by linarith)
    exact ⟨(i, k₁, k₂, false), by simp [crossing, ht, hzt]⟩

/-- Existence of `IsTrajectoryBundleFamily`: when no mesh vertex value equals `Ha` or `Hb`,
`M.trajectoryBundleFinset H hH Ha Hb` satisfies `IsTrajectoryBundleFamily Ω_b H Ha Hb`. -/
theorem isTrajectoryBundleFamily_trajectoryBundleFinset (M : TriangularMesh Ω_b ι)
    (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ}
    (hverts : ∀ i k, H (M.verts i k) ≠ Ha ∧ H (M.verts i k) ≠ Hb) :
    IsTrajectoryBundleFamily Ω_b H Ha Hb (M.trajectoryBundleFinset H hH Ha Hb) := by
  rw [isTrajectoryBundleFamily_iff]
  refine ⟨⟨fun S hS ↦ subset_domain_of_mem_trajectoryBundles (mem_trajectoryBundleFinset_iff.mp hS),
    ?_⟩, fun S hS ↦ isConnected_of_mem_trajectoryBundles (mem_trajectoryBundleFinset_iff.mp hS),
    fun S₁ hS₁ S₂ hS₂ hne ↦ (finite_closure_inter_closure_of_verts_ne hH hverts
      (mem_trajectoryBundleFinset_iff.mp hS₁) (mem_trajectoryBundleFinset_iff.mp hS₂)
      hne).countable⟩
  ext z; simp only [Set.mem_iUnion, mem_trajectoryBundleFinset_iff]
  exact ⟨fun ⟨S, hS, hz⟩ ↦ subset_of_mem_trajectoryBundles hS hz, fun hz ↦
    ⟨_, connectedComponentIn_mem_trajectoryBundles hz, mem_connectedComponentIn hz⟩⟩

/-- Finite set of all trajectory bundles across an energy segmentation `seg` on `M`. -/
noncomputable def TriangularMesh.segmentedBundleFinset (M : TriangularMesh Ω_b ι)
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (hH : IsPiecewiseAffineOnMesh M H)
    {N : ℕ} (seg : Fin (N + 1) → ℝ) : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact Finset.univ.biUnion fun j : Fin N ↦
    M.trajectoryBundleFinset H hH (seg j.castSucc) (seg j.succ)
@[simp] theorem coe_segmentedBundleFinset (M : TriangularMesh Ω_b ι)
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (hH : IsPiecewiseAffineOnMesh M H)
    {N : ℕ} (seg : Fin (N + 1) → ℝ) :
    (M.segmentedBundleFinset H hH seg : Set (Set (EuclideanSpace ℝ (Fin 2)))) =
      segmentedTrajectoryBundles Ω_b H seg := by
  classical ext S; simp [TriangularMesh.segmentedBundleFinset, segmentedTrajectoryBundles]

/-- Connection matrix `A_{ij}(I)` taking value `1` when
`closure (M.cell i) ∩ closure (M.cell j) ∩ (Ω_b ∩ H ⁻¹' I)` is nonempty and `0` otherwise. -/
noncomputable def connectionMatrix (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I : Set ℝ) (i j : ι) : ℕ := by
  classical
  exact if (closure (M.cell i) ∩ closure (M.cell j) ∩ (Ω_b ∩ H ⁻¹' I)).Nonempty then 1 else 0
theorem connectionMatrix_def (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I : Set ℝ) (i j : ι)
    [Decidable (closure (M.cell i) ∩ closure (M.cell j) ∩ (Ω_b ∩ H ⁻¹' I)).Nonempty] :
    connectionMatrix M H I i j =
      if (closure (M.cell i) ∩ closure (M.cell j) ∩ (Ω_b ∩ H ⁻¹' I)).Nonempty then 1 else 0 := by
  unfold connectionMatrix
  by_cases h : (closure (M.cell i) ∩ closure (M.cell j) ∩ (Ω_b ∩ H ⁻¹' I)).Nonempty <;>
    simp only [h, ite_true, ite_false]
@[simp, grind =] theorem connectionMatrix_eq_one_iff {I : Set ℝ} {i j : ι} :
    connectionMatrix M H I i j = 1 ↔
      (closure (M.cell i) ∩ closure (M.cell j) ∩ (Ω_b ∩ H ⁻¹' I)).Nonempty := by
  unfold connectionMatrix
  by_cases h : (closure (M.cell i) ∩ closure (M.cell j) ∩ (Ω_b ∩ H ⁻¹' I)).Nonempty <;>
    simp only [h, ite_true, ite_false, Nat.reduceEqDiff]
theorem connectionMatrix_symm (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I : Set ℝ) (i j : ι) : connectionMatrix M H I i j = connectionMatrix M H I j i := by
  unfold connectionMatrix; rw [Set.inter_comm (closure (M.cell i)) (closure (M.cell j))]

/-- Subtype of active mesh triangles `{ i : ι // connectionMatrix M H I i i = 1 }`. -/
abbrev ActiveCell (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ) (I : Set ℝ) :
    Type _ := { i : ι // connectionMatrix M H I i i = 1 }
/-- Simple graph on `ActiveCell M H I` induced by `connectionMatrix`. -/
noncomputable def connectionGraph (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I : Set ℝ) : SimpleGraph (ActiveCell M H I) where
  Adj u v := u ≠ v ∧ connectionMatrix M H I u.1 v.1 = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [connectionMatrix_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- `Finset ι` support of a connected component of `connectionGraph M H I`. -/
noncomputable def connectionComponentFinset (M : TriangularMesh Ω_b ι)
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (I : Set ℝ)
    (c : (connectionGraph M H I).ConnectedComponent) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦
    ∃ hi : connectionMatrix M H I i i = 1,
      (connectionGraph M H I).connectedComponentMk ⟨i, hi⟩ = c
@[simp, grind =] theorem mem_connectionComponentFinset_iff {I : Set ℝ}
    {c : (connectionGraph M H I).ConnectedComponent} {i : ι} :
    i ∈ connectionComponentFinset M H I c ↔
      ∃ hi : connectionMatrix M H I i i = 1,
        (connectionGraph M H I).connectedComponentMk ⟨i, hi⟩ = c := by
  unfold connectionComponentFinset; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
/-- Family of `Finset ι` supports of connected components of `connectionGraph M H I`. -/
noncomputable def connectionComponents (M : TriangularMesh Ω_b ι)
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) (I : Set ℝ) : Set (Finset ι) :=
  Set.range (connectionComponentFinset M H I)
theorem connectionComponents_def (M : TriangularMesh Ω_b ι) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (I : Set ℝ) : connectionComponents M H I = Set.range (connectionComponentFinset M H I) := by rfl
@[simp, grind =] theorem mem_connectionComponents_iff {I : Set ℝ} {R : Finset ι} :
    R ∈ connectionComponents M H I ↔
      ∃ c : (connectionGraph M H I).ConnectedComponent,
        connectionComponentFinset M H I c = R := by rfl

private theorem diag_connectionMatrix_eq_one_iff (hH : IsPiecewiseAffineOnMesh M H) {I : Set ℝ}
    (hI : IsOpen I) (i : ι) :
    connectionMatrix M H I i i = 1 ↔ (M.cell i ∩ (Ω_b ∩ H ⁻¹' I)).Nonempty := by
  rw [connectionMatrix_eq_one_iff, Set.inter_self]
  refine ⟨fun ⟨z, hz_cl, hzU⟩ ↦ ?_, fun ⟨w, hwc, hwU⟩ ↦ ⟨w, subset_closure hwc, hwU⟩⟩
  rcases mem_closure_iff.mp hz_cl _
    (isOpen_domain_inter_preimage M.isOpen_domain hH.continuousOn_domain hI) hzU with ⟨w, hwU, hwc⟩
  exact ⟨w, hwc, hwU⟩

private theorem reachable_imp_mem_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb))
    {u v : ActiveCell M H (Set.Ioo Ha Hb)} (hu : u.1 ∈ minTriangleCover M S)
    (hreach : (connectionGraph M H (Set.Ioo Ha Hb)).Reachable u v) :
    v.1 ∈ minTriangleCover M S := by
  rcases hreach with ⟨walk⟩; induction walk generalizing S with
  | nil => exact hu
  | @cons x y _ hadj _ ih =>
    rcases connectionMatrix_eq_one_iff.mp hadj.2 with ⟨z, ⟨hz_x, hz_y⟩, hzU⟩
    let Sz := connectedComponentIn (Ω_b ∩ H ⁻¹' Set.Ioo Ha Hb) z
    have hSz : Sz ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb) :=
      connectedComponentIn_mem_trajectoryBundles hzU
    have hzSz : z ∈ Sz := mem_connectedComponentIn hzU
    have hSz_open := isOpen_of_mem_trajectoryBundles M.isOpen_domain hH.continuousOn_domain
      isOpen_Ioo hSz
    rcases mem_closure_iff.mp hz_x Sz hSz_open hzSz with ⟨p, hpSz, hp_x⟩
    rcases mem_closure_iff.mp hz_y Sz hSz_open hzSz with ⟨q, hqSz, hq_y⟩
    have hx_Sz : x.1 ∈ minTriangleCover M Sz := mem_minTriangleCover_iff.mpr ⟨p, hp_x, hpSz⟩
    have hy_Sz : y.1 ∈ minTriangleCover M Sz := mem_minTriangleCover_iff.mpr ⟨q, hq_y, hqSz⟩
    have hEq : S = Sz := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_minTriangleCover hH hS hSz hne) hu hx_Sz
    exact hEq ▸ ih hSz hy_Sz

private theorem connectedComponentMk_eq_of_mem_minTriangleCover
    (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb))
    (u v : ActiveCell M H (Set.Ioo Ha Hb))
    (hu : u.1 ∈ minTriangleCover M S) (hv : v.1 ∈ minTriangleCover M S) :
    (connectionGraph M H (Set.Ioo Ha Hb)).connectedComponentMk u =
      (connectionGraph M H (Set.Ioo Ha Hb)).connectedComponentMk v := by
  classical
  by_contra hne_cc
  let I := Set.Ioo Ha Hb; let G := connectionGraph M H I; let c := G.connectedComponentMk u
  let R₁ := connectionComponentFinset M H I c; let R₂ := minTriangleCover M S \ R₁
  have hu_R₁ : u.1 ∈ R₁ := mem_connectionComponentFinset_iff.mpr ⟨u.2, rfl⟩
  have hv_R₂ : v.1 ∈ R₂ := Finset.mem_sdiff.mpr ⟨hv, fun hvR₁ ↦ by
    rcases mem_connectionComponentFinset_iff.mp hvR₁ with ⟨hv', heq⟩
    have hv_eq : (⟨v.1, hv'⟩ : ActiveCell M H I) = v := Subtype.ext rfl
    rw [hv_eq] at heq; exact hne_cc heq.symm⟩
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k ∈ R₁, closure (M.cell k)
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ l ∈ R₂, closure (M.cell l)
  have hS_sub : S ⊆ C₁ ∪ C₂ := fun z hzS ↦ by
    rcases Set.mem_iUnion₂.mp (subset_biUnion_closure_minTriangleCover hH hS hzS) with ⟨m, hmS, hzm⟩
    exact if hm₁ : m ∈ R₁ then Or.inl (Set.mem_biUnion hm₁ hzm)
      else Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hmS, hm₁⟩) hzm)
  have hne₁ : (S ∩ C₁).Nonempty := by
    rcases mem_minTriangleCover_iff.mp hu with ⟨x, hxc, hxS⟩
    exact ⟨x, hxS, Set.mem_biUnion hu_R₁ (subset_closure hxc)⟩
  have hne₂ : (S ∩ C₂).Nonempty := by
    rcases mem_minTriangleCover_iff.mp hv with ⟨y, hyc, hyS⟩
    exact ⟨y, hyS, Set.mem_biUnion hv_R₂ (subset_closure hyc)⟩
  rcases isPreconnected_closed_iff.mp (isConnected_of_mem_trajectoryBundles hS).isPreconnected
    C₁ C₂ (R₁.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
    (R₂.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure) hS_sub hne₁ hne₂
    with ⟨z, hzS, hzC₁, hzC₂⟩
  rcases Set.mem_iUnion₂.mp hzC₁ with ⟨k, hkR₁, hzk⟩
  rcases Set.mem_iUnion₂.mp hzC₂ with ⟨l, hlR₂, hzl⟩
  have hl_sdiff := Finset.mem_sdiff.mp hlR₂
  rcases mem_connectionComponentFinset_iff.mp hkR₁ with ⟨hk_act, hk_cc⟩
  have hl_act : connectionMatrix M H I l l = 1 := by
    rw [diag_connectionMatrix_eq_one_iff hH isOpen_Ioo]
    rcases mem_minTriangleCover_iff.mp hl_sdiff.1 with ⟨q, hqc, hqS⟩
    exact ⟨q, hqc, subset_of_mem_trajectoryBundles hS hqS⟩
  have hadj : G.Adj ⟨k, hk_act⟩ ⟨l, hl_act⟩ :=
    ⟨fun heq ↦ by have hkl : k = l := congrArg Subtype.val heq; exact hl_sdiff.2 (hkl ▸ hkR₁),
      connectionMatrix_eq_one_iff.mpr ⟨z, ⟨hzk, hzl⟩, subset_of_mem_trajectoryBundles hS hzS⟩⟩
  exact hl_sdiff.2 (mem_connectionComponentFinset_iff.mpr
    ⟨hl_act, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hk_cc⟩)

private theorem connectionComponentFinset_eq_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H)
    {Ha Hb : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb))
    (u : ActiveCell M H (Set.Ioo Ha Hb)) (hu : u.1 ∈ minTriangleCover M S) :
    connectionComponentFinset M H (Set.Ioo Ha Hb)
      ((connectionGraph M H (Set.Ioo Ha Hb)).connectedComponentMk u) = minTriangleCover M S := by
  ext k; constructor
  · intro hk_cc; rcases mem_connectionComponentFinset_iff.mp hk_cc with ⟨_, heq⟩
    exact reachable_imp_mem_minTriangleCover hH hS hu
      (SimpleGraph.ConnectedComponent.exact heq.symm)
  · intro hk_min
    have hk_act : connectionMatrix M H (Set.Ioo Ha Hb) k k = 1 := by
      rw [diag_connectionMatrix_eq_one_iff hH isOpen_Ioo]
      rcases mem_minTriangleCover_iff.mp hk_min with ⟨y, hyc, hyS⟩
      exact ⟨y, hyc, subset_of_mem_trajectoryBundles hS hyS⟩
    exact mem_connectionComponentFinset_iff.mpr
      ⟨hk_act, connectedComponentMk_eq_of_mem_minTriangleCover hH hS ⟨k, hk_act⟩ u hk_min hu⟩

/-- Exact correspondence between connected components of `connectionGraph M H (Set.Ioo Ha Hb)` and
minimal triangle covers of canonical bundles in `trajectoryBundles Ω_b H (Set.Ioo Ha Hb)`. -/
theorem connectionComponents_eq_image_minTriangleCover (hH : IsPiecewiseAffineOnMesh M H)
    (Ha Hb : ℝ) : connectionComponents M H (Set.Ioo Ha Hb) =
      (minTriangleCover M) '' trajectoryBundles Ω_b H (Set.Ioo Ha Hb) := by
  let I := Set.Ioo Ha Hb; ext R; constructor
  · rintro ⟨c, rfl⟩; induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      rcases (diag_connectionMatrix_eq_one_iff hH isOpen_Ioo u.1).mp u.2 with ⟨x, hxc, hxU⟩
      let S := connectedComponentIn (Ω_b ∩ H ⁻¹' I) x
      have hS : S ∈ trajectoryBundles Ω_b H I := connectedComponentIn_mem_trajectoryBundles hxU
      have hu : u.1 ∈ minTriangleCover M S :=
        mem_minTriangleCover_iff.mpr ⟨x, hxc, mem_connectedComponentIn hxU⟩
      exact ⟨S, hS, (connectionComponentFinset_eq_minTriangleCover hH hS u hu).symm⟩
  · rintro ⟨S, hS, rfl⟩
    rcases nonempty_minTriangleCover hH isOpen_Ioo hS with ⟨i, hi_min⟩
    have hi_act : connectionMatrix M H I i i = 1 := by
      rw [diag_connectionMatrix_eq_one_iff hH isOpen_Ioo]
      rcases mem_minTriangleCover_iff.mp hi_min with ⟨x, hxc, hxS⟩
      exact ⟨x, hxc, subset_of_mem_trajectoryBundles hS hxS⟩
    exact ⟨(connectionGraph M H I).connectedComponentMk ⟨i, hi_act⟩,
      connectionComponentFinset_eq_minTriangleCover hH hS ⟨i, hi_act⟩ hi_min⟩
end MeshBundles

/-! ### Reference Simplex Area Proportions, Quadratic Tail Ratio, and Bundle Measure -/

/-- Open reference 2-simplex `{ w ∈ ℝ² | 0 < w₀ ∧ 0 < w₁ ∧ w₀ + w₁ < 1 }`. -/
def refSimplex2 : Set (EuclideanSpace ℝ (Fin 2)) := { w | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1 }
theorem refSimplex2_def :
    refSimplex2 = { w : EuclideanSpace ℝ (Fin 2) | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1 } := by rfl
@[simp, grind =] theorem mem_refSimplex2_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ refSimplex2 ↔ 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1 := by rfl
theorem isOpen_refSimplex2 : IsOpen refSimplex2 := by
  have h0 : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const h0).inter <|
    (isOpen_lt continuous_const h1).inter (isOpen_lt (h0.add h1) continuous_const)
theorem nonempty_refSimplex2 : refSimplex2.Nonempty :=
  ⟨vec2 (1 / 3) (1 / 3), by rw [mem_refSimplex2_iff]; norm_num⟩
theorem volume_refSimplex2_pos : 0 < volume refSimplex2 :=
  isOpen_refSimplex2.measure_pos volume nonempty_refSimplex2
theorem volume_refSimplex2_lt_top : volume refSimplex2 < ⊤ := by
  refine (measure_mono (t := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) fun w hw ↦ ?_).trans_lt
    measure_ball_lt_top
  rw [mem_refSimplex2_iff] at hw
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [hw.1, hw.2.1, hw.2.2])
theorem volume_refSimplex2_toReal_pos : 0 < (volume refSimplex2).toReal :=
  ENNReal.toReal_pos volume_refSimplex2_pos.ne' volume_refSimplex2_lt_top.ne

/-- Area proportion of `refSimplex2` where the affine interpolant with vertex values `(H₁, H₂, H₃)`
lies in `I`. -/
noncomputable def refSimplexProportion (H₁ H₂ H₃ : ℝ) (I : Set ℝ) : ℝ :=
  (volume (refSimplex2 ∩ { w | H₃ + w 0 * (H₁ - H₃) + w 1 * (H₂ - H₃) ∈ I })).toReal /
    (volume refSimplex2).toReal
theorem refSimplexProportion_def (H₁ H₂ H₃ : ℝ) (I : Set ℝ) :
    refSimplexProportion H₁ H₂ H₃ I =
      (volume (refSimplex2 ∩ { w | H₃ + w 0 * (H₁ - H₃) + w 1 * (H₂ - H₃) ∈ I })).toReal /
        (volume refSimplex2).toReal := by rfl

private def triangleLinearMap (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun w := w 0 • (v 0 - v 2) + w 1 • (v 1 - v 2)
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [mul_smul, smul_add]
private theorem triangleLinearMap_apply (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    triangleLinearMap v w = w 0 • (v 0 - v 2) + w 1 • (v 1 - v 2) := rfl
private theorem triangleAffine_eq_combination (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    v 2 + triangleLinearMap v w =
      Finset.univ.affineCombination ℝ v ![w 0, w 1, 1 - w 0 - w 1] := by
  have hw : ∑ k : Fin 3, (![w 0, w 1, 1 - w 0 - w 1] : Fin 3 → ℝ) k = 1 := by
    simp [Fin.sum_univ_three]
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw, Fin.sum_univ_three,
    triangleLinearMap_apply]
  simp [smul_sub, sub_smul, one_smul]; abel

/-- For any affinely independent triangle `v : Fin 3 → ℝ²`, any affine functional `L : ℝ² →ᵃ[ℝ] ℝ`,
and any `I ⊆ ℝ`, the area proportion `(volume (V ∩ L ⁻¹' I)).toReal / (volume V).toReal` on
`V = interior (convexHull ℝ (Set.range v))` equals `refSimplexProportion (L (v 0)) (L (v 1))
(L (v 2)) I`. -/
theorem triangleProportion_eq_refSimplexProportion {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (I : Set ℝ) :
    let V := interior (convexHull ℝ (Set.range v))
    (volume (V ∩ L ⁻¹' I)).toReal / (volume V).toReal =
      refSimplexProportion (L (v 0)) (L (v 1)) (L (v 2)) I := by
  intro V
  let b := affineBasisOfTriangle hv; let A := triangleLinearMap v
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ v 2 + A w
  let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ vec2 (b.coord 0 x) (b.coord 1 x)
  have hcoordΦ : ∀ w, b.coord 0 (Φ w) = w 0 ∧ b.coord 1 (Φ w) = w 1 ∧
      b.coord 2 (Φ w) = 1 - w 0 - w 1 := fun w ↦ by
    have hw : ∑ k : Fin 3, (![w 0, w 1, 1 - w 0 - w 1] : Fin 3 → ℝ) k = 1 := by
      simp [Fin.sum_univ_three]
    have hΦ : Φ w = Finset.univ.affineCombination ℝ b ![w 0, w 1, 1 - w 0 - w 1] :=
      triangleAffine_eq_combination v w
    rw [hΦ]
    exact ⟨by simpa using b.coord_apply_combination_of_mem (Finset.mem_univ 0) hw,
      by simpa using b.coord_apply_combination_of_mem (Finset.mem_univ 1) hw,
      by simpa using b.coord_apply_combination_of_mem (Finset.mem_univ 2) hw⟩
  have hleft : Function.LeftInverse Ψ Φ := fun w ↦ by
    ext j; fin_cases j <;> dsimp [Ψ]
    · exact (hcoordΦ w).1
    · exact (hcoordΦ w).2.1
  have hright : Function.RightInverse Ψ Φ := fun x ↦ by
    have hsum := b.sum_coord_apply_eq_one x; have hcomb := b.linear_combination_coord_eq_self x
    rw [Fin.sum_univ_three] at hsum hcomb
    have h2 : b.coord 2 x = 1 - b.coord 0 x - b.coord 1 x := by linarith
    dsimp [Φ, Ψ, A]; rw [triangleLinearMap_apply, vec2_zero, vec2_one]
    calc v 2 + (b.coord 0 x • (v 0 - v 2) + b.coord 1 x • (v 1 - v 2))
        = b.coord 0 x • b 0 + b.coord 1 x • b 1 + (1 - b.coord 0 x - b.coord 1 x) • b 2 := by
          simp [b, smul_sub, sub_smul, one_smul]; abel
      _ = b.coord 0 x • b 0 + b.coord 1 x • b 1 + b.coord 2 x • b 2 := by rw [h2]
      _ = x := hcomb
  have hA_bij : Function.Bijective A :=
    ⟨fun _ _ heq ↦ hleft.injective (by simp [Φ, heq]),
     fun y ↦ ⟨Ψ (v 2 + y), add_left_cancel (hright (v 2 + y))⟩⟩
  have hdet_pos : 0 < |LinearMap.det A| :=
    abs_pos.mpr (LinearEquiv.ofBijective A hA_bij).isUnit_det'.ne_zero
  have hvol_Φ : ∀ s : Set (EuclideanSpace ℝ (Fin 2)),
      (volume (Φ '' s)).toReal = |LinearMap.det A| * (volume s).toReal := fun s ↦ by
    have himg : Φ '' s = (v 2 + ·) '' (A '' s) := (Set.image_image (v 2 + ·) A s).symm
    rw [himg, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le]
  have himg_V : Φ '' refSimplex2 = V := by
    ext x; have hint : V = {z | ∀ k : Fin 3, 0 < b.coord k z} := b.interior_convexHull
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_refSimplex2_iff] at hw; rw [hint, Set.mem_ofPred_eq]
      intro k; fin_cases k <;> dsimp
      · rw [(hcoordΦ w).1]; exact hw.1
      · rw [(hcoordΦ w).2.1]; exact hw.2.1
      · rw [(hcoordΦ w).2.2]; linarith
    · intro hx; refine ⟨Ψ x, ?_, hright x⟩
      rw [hint, Set.mem_ofPred_eq] at hx; rw [mem_refSimplex2_iff]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      have hsum := b.sum_coord_apply_eq_one x; rw [Fin.sum_univ_three] at hsum
      dsimp [Ψ, vec2]; exact ⟨h0, h1, by linarith⟩
  have hL_Φ : ∀ w, L (Φ w) =
      L (v 2) + w 0 * (L (v 0) - L (v 2)) + w 1 * (L (v 1) - L (v 2)) := fun w ↦ by
    have heq : Φ w = (w 0 • (v 0 -ᵥ v 2) + w 1 • (v 1 -ᵥ v 2)) +ᵥ v 2 := by
      simp [Φ, A, triangleLinearMap_apply, vsub_eq_sub, vadd_eq_add]; abel
    rw [heq, AffineMap.map_vadd, map_add, LinearMap.map_smul, LinearMap.map_smul,
      AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub,
      vadd_eq_add, smul_eq_mul, smul_eq_mul]; ring
  let S_ref := refSimplex2 ∩ { w | L (v 2) + w 0 * (L (v 0) - L (v 2)) +
    w 1 * (L (v 1) - L (v 2)) ∈ I }
  have himg_inter : Φ '' S_ref = V ∩ L ⁻¹' I := by
    ext x; constructor
    · rintro ⟨w, ⟨hw_ref, hw_I⟩, rfl⟩
      exact ⟨himg_V ▸ ⟨w, hw_ref, rfl⟩, by change L (Φ w) ∈ I; rwa [hL_Φ w]⟩
    · rintro ⟨hxV, hxI⟩
      rcases himg_V.symm ▸ hxV with ⟨w, hw_ref, rfl⟩
      exact ⟨w, ⟨hw_ref, by
        change L (v 2) + w 0 * (L (v 0) - L (v 2)) + w 1 * (L (v 1) - L (v 2)) ∈ I
        rwa [← hL_Φ w]⟩, rfl⟩
  rw [← himg_inter, ← himg_V, hvol_Φ S_ref, hvol_Φ refSimplex2,
    mul_div_mul_left _ _ hdet_pos.ne', refSimplexProportion]

/-- Two triangles with identical affine vertex values `(L₁ (v₁ k) = L₂ (v₂ k))` have identical area
proportions. -/
theorem triangleProportion_eq_of_eq_verts {v₁ v₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv₁ : AffineIndependent ℝ v₁) (hv₂ : AffineIndependent ℝ v₂)
    (L₁ L₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hvals : ∀ k : Fin 3, L₁ (v₁ k) = L₂ (v₂ k)) (I : Set ℝ) :
    let V₁ := interior (convexHull ℝ (Set.range v₁))
    let V₂ := interior (convexHull ℝ (Set.range v₂))
    (volume (V₁ ∩ L₁ ⁻¹' I)).toReal / (volume V₁).toReal =
      (volume (V₂ ∩ L₂ ⁻¹' I)).toReal / (volume V₂).toReal := by
  intro V₁ V₂
  rw [triangleProportion_eq_refSimplexProportion hv₁ L₁ I,
    triangleProportion_eq_refSimplexProportion hv₂ L₂ I, hvals 0, hvals 1, hvals 2]

/-- Explicit quadratic tail-proportion formula on `refSimplex2`: when `H₁ = H₂ < Ha ≤ H₃`,
`refSimplexProportion H₁ H₂ H₃ (Set.Ioi Ha) = ((H₃ - Ha) / (H₃ - H₁)) ^ 2`. -/
theorem refSimplexProportion_Ioi_eq_sq {H₁ H₂ H₃ Ha : ℝ}
    (h12 : H₁ = H₂) (h1a : H₁ < Ha) (ha3 : Ha ≤ H₃) :
    refSimplexProportion H₁ H₂ H₃ (Set.Ioi Ha) = ((H₃ - Ha) / (H₃ - H₁)) ^ 2 := by
  have h13 : 0 < H₃ - H₁ := sub_pos.mpr (h1a.trans_le ha3)
  let r := (H₃ - Ha) / (H₃ - H₁)
  have hr_nonneg : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha3) h13.le
  have hr_lt_one : r < 1 := (div_lt_one h13).mpr (by linarith)
  have hset : refSimplex2 ∩ { w | H₃ + w 0 * (H₁ - H₃) + w 1 * (H₂ - H₃) ∈ Set.Ioi Ha } =
      { w : EuclideanSpace ℝ (Fin 2) | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < r } := by
    ext w; simp only [Set.mem_inter_iff, mem_refSimplex2_iff, Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨⟨hw0, hw1, _⟩, hineq⟩ ↦ ⟨hw0, hw1, (lt_div_iff₀ h13).mpr (by subst h12; linarith)⟩,
      fun ⟨hw0, hw1, hsum_r⟩ ↦ ⟨⟨hw0, hw1, hsum_r.trans hr_lt_one⟩, ?_⟩⟩
    have := (lt_div_iff₀ h13).mp hsum_r; subst h12; linarith
  rw [refSimplexProportion, hset]
  rcases eq_or_lt_of_le hr_nonneg with hr_zero | hr_pos
  · have hempty : { w : EuclideanSpace ℝ (Fin 2) | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < r } = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro w ⟨hw0, hw1, hwr⟩; linarith
    change 0 = (H₃ - Ha) / (H₃ - H₁) at hr_zero; rw [hempty, ← hr_zero]; simp
  · have hsmul : { w : EuclideanSpace ℝ (Fin 2) | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < r } =
        r • refSimplex2 := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, mem_refSimplex2_iff]
      refine ⟨fun ⟨hw0, hw1, hwr⟩ ↦ ⟨r⁻¹ • w, ⟨mul_pos (inv_pos.mpr hr_pos) hw0,
        mul_pos (inv_pos.mpr hr_pos) hw1, ?_⟩, smul_inv_smul₀ hr_pos.ne' w⟩,
        fun ⟨u, ⟨hu0, hu1, hur⟩, hw⟩ ↦ hw ▸ ⟨mul_pos hr_pos hu0, mul_pos hr_pos hu1, ?_⟩⟩
      · change r⁻¹ * w 0 + r⁻¹ * w 1 < 1
        have := mul_lt_mul_of_pos_left hwr (inv_pos.mpr hr_pos)
        have := inv_mul_cancel₀ hr_pos.ne'; linarith
      · change r * u 0 + r * u 1 < r
        have := mul_lt_mul_of_pos_left hur hr_pos; linarith
    rw [hsmul, Measure.addHaar_smul_of_nonneg volume hr_nonneg refSimplex2,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
      mul_div_cancel_right₀ _ volume_refSimplex2_toReal_pos.ne']

/-- Explicit quadratic tail-proportion formula on an arbitrary affinely independent triangle `v`
when `L (v 0) = L (v 1) < Ha ≤ L (v 2)`. -/
theorem triangleProportion_Ioi_eq_sq {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) {Ha : ℝ}
    (h01 : L (v 0) = L (v 1)) (h0a : L (v 0) < Ha) (ha2 : Ha ≤ L (v 2)) :
    let V := interior (convexHull ℝ (Set.range v))
    (volume (V ∩ L ⁻¹' Set.Ioi Ha)).toReal / (volume V).toReal =
      ((L (v 2) - Ha) / (L (v 2) - L (v 0))) ^ 2 := by
  intro V; rw [triangleProportion_eq_refSimplexProportion hv L (Set.Ioi Ha)]
  exact refSimplexProportion_Ioi_eq_sq h01 h0a ha2

/-- Exact measure decomposition of `S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb)` across its minimal
triangle cover `minTriangleCover M S` weighted by cell area proportions. -/
theorem volume_trajectoryBundle_eq_sum {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type*}
    [Fintype ι] {M : TriangularMesh Ω_b ι} {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) :
    (volume S).toReal = ∑ m ∈ minTriangleCover M S,
      ((volume (M.cell m ∩ H ⁻¹' Set.Ioo Ha Hb)).toReal / (volume (M.cell m)).toReal) *
        (volume (M.cell m)).toReal := by
  let I := Set.Ioo Ha Hb; let A := ⋃ m ∈ minTriangleCover M S, (M.cell m ∩ S)
  have hS_open := isOpen_of_mem_trajectoryBundles M.isOpen_domain hH.continuousOn_domain
    isOpen_Ioo hS
  have hA_sub : A ⊆ S := Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hdiff_null : volume (S \ A) = 0 := by
    refine measure_mono_null (fun z ⟨hzS, hz_notA⟩ ↦ ?_) M.volume_domain_diff_iUnion_cell
    refine ⟨subset_domain_of_mem_trajectoryBundles hS hzS, fun hz_union ↦ hz_notA ?_⟩
    rcases Set.mem_iUnion.mp hz_union with ⟨m, hzm⟩
    exact Set.mem_biUnion (mem_minTriangleCover_iff.mpr ⟨z, hzm, hzS⟩) ⟨hzm, hzS⟩
  have hvol_eq : volume S = volume A := by
    have hle : volume S ≤ volume A := calc
      volume S = volume (A ∪ (S \ A)) := congrArg volume (Set.union_sdiff_cancel hA_sub).symm
      _ ≤ volume A + volume (S \ A) := measure_union_le A (S \ A)
      _ = volume A := by rw [hdiff_null, add_zero]
    exact le_antisymm hle (measure_mono hA_sub)
  have hdisj : (minTriangleCover M S : Set ι).PairwiseDisjoint (fun m ↦ M.cell m ∩ S) :=
    fun _ _ _ _ hne ↦ (M.pairwise_disjoint hne).mono Set.inter_subset_left Set.inter_subset_left
  have hvol_sum : volume A = ∑ m ∈ minTriangleCover M S, volume (M.cell m ∩ H ⁻¹' I) := by
    rw [measure_biUnion_finset hdisj (fun m _ ↦ ((M.isOpen_cell m).inter hS_open).measurableSet)]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [cell_inter_eq_of_mem_minTriangleCover hH (convex_Ioo Ha Hb) hS hm]
  have hfin : ∀ m ∈ minTriangleCover M S, volume (M.cell m ∩ H ⁻¹' I) ≠ ⊤ :=
    fun m _ ↦ ((measure_mono Set.inter_subset_left).trans_lt (M.volume_cell_lt_top m)).ne
  rw [hvol_eq, hvol_sum, ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun m _ ↦ (div_mul_cancel₀ _ (M.volume_cell_toReal_pos m).ne').symm

/-- Exact closed-form bundle measure formula combining the minimal triangle cover decomposition with
the reference-simplex vertex-value area proportion on each mesh cell. -/
theorem volume_trajectoryBundle_eq_sum_refSimplexProportion
    {Ω_b : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type*} [Fintype ι]
    {M : TriangularMesh Ω_b ι} {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsPiecewiseAffineOnMesh M H) {Ha Hb : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ trajectoryBundles Ω_b H (Set.Ioo Ha Hb)) :
    (volume S).toReal = ∑ m ∈ minTriangleCover M S,
      refSimplexProportion (H (M.verts m 0)) (H (M.verts m 1)) (H (M.verts m 2))
        (Set.Ioo Ha Hb) * (volume (M.cell m)).toReal := by
  rw [volume_trajectoryBundle_eq_sum hH hS]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases hH.2 m with ⟨L, hL⟩
  have heq : M.cell m ∩ H ⁻¹' Set.Ioo Ha Hb = M.cell m ∩ L ⁻¹' Set.Ioo Ha Hb := by
    ext z; exact ⟨fun ⟨hz, hI⟩ ↦ ⟨hz, by simpa [hL (subset_closure hz)] using hI⟩,
      fun ⟨hz, hI⟩ ↦ ⟨hz, by simpa [← hL (subset_closure hz)] using hI⟩⟩
  rw [heq, M.cell_def m, triangleProportion_eq_refSimplexProportion (M.affineIndep m) L,
    hL (M.verts_mem_closure_cell m 0), hL (M.verts_mem_closure_cell m 1),
    hL (M.verts_mem_closure_cell m 2)]

end Papers.arxiv_2505_20210
