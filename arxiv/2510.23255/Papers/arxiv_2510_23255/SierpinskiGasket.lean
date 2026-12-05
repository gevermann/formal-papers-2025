module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2510_23255.PostCriticallyCountable

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Iterated Sierpinski Gasket IFS and Almost-Sure Total Disconnectedness

Formalization of the iterated Sierpiński gasket example in Section 2 (`arXivVer2.tex`, lines
603–615) of `arXiv:2510.23255v2` (*On the topology of the limit sets of non-autonomous iterated
function systems* by Yuto Nakajima and Takayuki Watanabe), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_23255.equilateralStd`, `equilateralAffineBasis`, `gasketTriangle`,
  `gasketOpenTriangle`: concrete unit equilateral triangle, barycentric affine basis, closed
  convex triangle hull, and open triangle interior in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2510_23255.gasketMap`, `sierpinskiGasket`, `gasketIterMap`:
  $1/2$-similarity IFS $\{g_0, g_1, g_2\}$, Sierpiński gasket attractor $X$, and $n$-fold
  iterates $f_{\mathbf{i}} = g_{i_0} \circ \dots \circ g_{i_{n-1}}$.
- `Papers.arxiv_2510_23255.gasketMap_image_sierpinskiGasket_inter`,
  `satisfiesOSC_gasketIterMap`, `isPcfIFS_gasketIterMap`,
  `isPostCriticallyFinite_gasketTriangleIterMap`: pairwise overlaps, Open Set Condition,
  Kigami `Dynamics.IsPcfIFS`, and post-critical finiteness.
- `Papers.arxiv_2510_23255.codimOneFinset`, `codimOneUniformMeasure`,
  `ae_isTotallyDisconnected_limitSet_sierpinski`,
  `ae_isTotallyDisconnected_sierpinskiSubLimitSet`: uniform random deletion on $\mathcal{P}_1(I)$
  and almost-sure total disconnectedness.

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`, lines 603–615):
  `gasketMap`, `sierpinskiGasket`, `gasketIterMap`, `isPcfIFS_gasketIterMap`,
  `isPostCriticallyFinite_gasketTriangleIterMap`, `ae_isTotallyDisconnected_limitSet_sierpinski`.
-/

public section

namespace Papers.arxiv_2510_23255

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Equilateral triangles, barycentric coordinates, and the bounding triangle -/

/-- Concrete unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)` with vertices
$(0, 0)$, $(1, 0)$, and $(1/2, \sqrt{3}/2)$. -/
noncomputable def equilateralStd : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]

@[simp] theorem equilateralStd_zero : equilateralStd 0 = !₂[0, 0] := by rfl
@[simp] theorem equilateralStd_one : equilateralStd 1 = !₂[1, 0] := by rfl
@[simp] theorem equilateralStd_two : equilateralStd 2 = !₂[1 / 2, Real.sqrt 3 / 2] := by rfl

private lemma dist_sq_euclid2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- `equilateralStd` has pairwise vertex distance `1`. -/
theorem equilateralStd_dist :
    ∀ i j : Fin 3, i ≠ j → dist (equilateralStd i) (equilateralStd j) = 1 := by
  intro i j hij
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq : dist (equilateralStd i) (equilateralStd j) ^ 2 = 1 ^ 2 := by
    (fin_cases i <;> fin_cases j <;> try exact absurd rfl hij) <;>
      (rw [dist_sq_euclid2_eq]; simp) <;> norm_num [hsq3]
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq

/-- Any equilateral triangle of side length `L > 0` in `EuclideanSpace ℝ (Fin 2)` is affinely
independent. -/
theorem affineIndependent_equilateral {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
  intro c hc j
  have h01 : ‖p 1 - p 0‖ = L := by rw [← dist_eq_norm]; exact hp 1 0 (by decide)
  have h02 : ‖p 2 - p 0‖ = L := by rw [← dist_eq_norm]; exact hp 2 0 (by decide)
  have h12 : ‖(p 1 - p 0) - (p 2 - p 0)‖ = L := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hp 1 2 (by decide)
  have hnorm := norm_sub_sq_real (p 1 - p 0) (p 2 - p 0)
  rw [h01, h02, h12] at hnorm
  have hin : inner ℝ (p 1 - p 0) (p 2 - p 0) = L ^ 2 / 2 := by linarith
  have hin' : inner ℝ (p 2 - p 0) (p 1 - p 0) = L ^ 2 / 2 := (real_inner_comm _ _).trans hin
  have hs : (∑ k : {x : Fin 3 // x ≠ 0}, c k • (p k.1 -ᵥ p 0)) =
      c ⟨1, by decide⟩ • (p 1 - p 0) + c ⟨2, by decide⟩ • (p 2 - p 0) := by
    have heq : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [heq, Finset.sum_pair (by decide)]; simp only [vsub_eq_sub]
  have hsum : c ⟨1, by decide⟩ • (p 1 - p 0) + c ⟨2, by decide⟩ • (p 2 - p 0) = 0 := hs ▸ hc
  have h1 := congrArg (inner ℝ (p 1 - p 0)) hsum
  have h2 := congrArg (inner ℝ (p 2 - p 0)) hsum
  simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
    h01, h02, hin, hin'] at h1 h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
  have hc1 : c ⟨1, by decide⟩ = 0 := by
    have hcomb : L ^ 2 * (3 / 2 * c ⟨1, by decide⟩) = 0 := by linarith
    rcases mul_eq_zero.mp hcomb with h0 | h0
    · exact (hL2 h0).elim
    · linarith
  have hc2 : c ⟨2, by decide⟩ = 0 := by
    rw [hc1] at h2
    exact (mul_eq_zero.mp (by linarith : L ^ 2 * c ⟨2, by decide⟩ = 0)).resolve_left hL2
  rcases j with ⟨k, hk⟩; fin_cases k <;> [exact (hk rfl).elim; exact hc1; exact hc2]

/-- Canonical `AffineBasis` on `EuclideanSpace ℝ (Fin 2)` formed by equilateral vertices `p`. -/
noncomputable def equilateralAffineBasis {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun := p
  ind' := affineIndependent_equilateral hL hp
  tot' := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one
    (affineIndependent_equilateral hL hp)).mpr (by rw [finrank_euclideanSpace_fin]; decide)

@[simp] theorem coe_equilateralAffineBasis {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    ⇑(equilateralAffineBasis hL hp) = p := by rfl

/-- The closed convex triangle `convexHull ℝ (Set.range p)` spanned by `p`. -/
def gasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range p)

theorem gasketTriangle_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    gasketTriangle p = convexHull ℝ (Set.range p) := by rfl
@[simp] theorem mem_gasketTriangle_iff {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gasketTriangle p ↔ x ∈ convexHull ℝ (Set.range p) := by rfl

theorem mem_gasketTriangle_iff_coord {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gasketTriangle p ↔ ∀ i : Fin 3, 0 ≤ (equilateralAffineBasis hL hp).coord i x := by
  have hr : Set.range (equilateralAffineBasis hL hp) = Set.range p := by
    rw [coe_equilateralAffineBasis]
  rw [gasketTriangle_def, ← hr, (equilateralAffineBasis hL hp).convexHull_eq_nonneg_coord]; rfl

theorem coord_nonneg_of_mem_gasketTriangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gasketTriangle p) (i : Fin 3) :
    0 ≤ (equilateralAffineBasis hL hp).coord i x := (mem_gasketTriangle_iff_coord hL hp).mp hx i

theorem coord_le_one_of_mem_gasketTriangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gasketTriangle p) (i : Fin 3) :
    (equilateralAffineBasis hL hp).coord i x ≤ 1 := by
  let b := equilateralAffineBasis hL hp
  have hsum : ∑ k : Fin 3, b.coord k x = 1 := b.sum_coord_apply_eq_one x
  have hle : b.coord i x ≤ ∑ k : Fin 3, b.coord k x :=
    Finset.single_le_sum (fun k _ ↦ coord_nonneg_of_mem_gasketTriangle hL hp hx k)
      (Finset.mem_univ i)
  linarith

theorem isCompact_gasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsCompact (gasketTriangle p) := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range p)
theorem isClosed_gasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsClosed (gasketTriangle p) := (isCompact_gasketTriangle p).isClosed
theorem vertex_mem_gasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    p i ∈ gasketTriangle p := subset_convexHull ℝ (Set.range p) (Set.mem_range_self i)
theorem gasketTriangle_nonempty (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (gasketTriangle p).Nonempty := ⟨p 0, vertex_mem_gasketTriangle p 0⟩

instance instCompactSpaceGasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    CompactSpace ↥(gasketTriangle p) := isCompact_iff_compactSpace.mp (isCompact_gasketTriangle p)
instance instNonemptyGasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Nonempty ↥(gasketTriangle p) := ⟨⟨p 0, vertex_mem_gasketTriangle p 0⟩⟩

/-- Every pair of points in `gasketTriangle p` has distance `≤ L`. -/
theorem dist_le_of_mem_gasketTriangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gasketTriangle p) (hy : y ∈ gasketTriangle p) :
    dist x y ≤ L := by
  have hsub_pt : ∀ z, gasketTriangle p ⊆ Metric.closedBall z L ↔
      ∀ i : Fin 3, p i ∈ Metric.closedBall z L := fun z ↦
    ⟨fun h i ↦ h (vertex_mem_gasketTriangle p i),
     fun h ↦ convexHull_min (Set.range_subset_iff.mpr h) (convex_closedBall z L)⟩
  have hx_ball : ∀ i : Fin 3, x ∈ Metric.closedBall (p i) L := fun i ↦
    (hsub_pt (p i)).mpr (fun j ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      rcases eq_or_ne i j with rfl | hij
      · rw [dist_self]; exact hL.le
      · rw [hp i j hij]) hx
  have hy_ball : y ∈ Metric.closedBall x L :=
    (hsub_pt x).mpr (fun i ↦ Metric.mem_closedBall.mpr
      (by rw [dist_comm]; exact Metric.mem_closedBall.mp (hx_ball i))) hy
  rw [dist_comm]; exact Metric.mem_closedBall.mp hy_ball

/-- Diameter of `gasketTriangle p` equals the side length `L`. -/
theorem diam_gasketTriangle_eq {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    Metric.diam (gasketTriangle p) = L := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hL.le
    fun _ hx _ hy ↦ dist_le_of_mem_gasketTriangle hL hp hx hy) ?_
  rw [← hp 0 1 (by decide)]
  exact Metric.dist_le_diam_of_mem (isCompact_gasketTriangle p).isBounded
    (vertex_mem_gasketTriangle p 0) (vertex_mem_gasketTriangle p 1)

/-- The open interior `interior (gasketTriangle p)` of the equilateral triangle. -/
def gasketOpenTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (gasketTriangle p)

theorem gasketOpenTriangle_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    gasketOpenTriangle p = interior (gasketTriangle p) := by rfl
theorem isOpen_gasketOpenTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsOpen (gasketOpenTriangle p) := isOpen_interior
theorem gasketOpenTriangle_subset (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    gasketOpenTriangle p ⊆ gasketTriangle p := interior_subset
theorem isBounded_gasketOpenTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Bornology.IsBounded (gasketOpenTriangle p) :=
  (isCompact_gasketTriangle p).isBounded.subset (gasketOpenTriangle_subset p)

theorem mem_gasketOpenTriangle_iff {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gasketOpenTriangle p ↔ ∀ i : Fin 3, 0 < (equilateralAffineBasis hL hp).coord i x := by
  have hr : Set.range (equilateralAffineBasis hL hp) = Set.range p := by
    rw [coe_equilateralAffineBasis]
  rw [gasketOpenTriangle_def, gasketTriangle_def, ← hr,
    (equilateralAffineBasis hL hp).interior_convexHull]; rfl

theorem gasketOpenTriangle_nonempty {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    (gasketOpenTriangle p).Nonempty := by
  have hr : Set.range (equilateralAffineBasis hL hp) = Set.range p := by
    rw [coe_equilateralAffineBasis]
  rw [gasketOpenTriangle_def, gasketTriangle_def, ← hr]
  exact ⟨_, (equilateralAffineBasis hL hp).centroid_mem_interior_convexHull⟩

/-! ### 2. Sierpinski gasket contractions, iterated IFS, and attractor equality -/

/-- Branch contraction $g_i(x) = (x - p_i)/2 + p_i$ of the Sierpiński gasket IFS. -/
noncomputable def gasketMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (x - p i) + p i

theorem gasketMap_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    gasketMap p i = fun x ↦ (1 / 2 : ℝ) • (x - p i) + p i := by rfl
@[simp] theorem gasketMap_apply (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : gasketMap p i x = (1 / 2 : ℝ) • (x - p i) + p i := by rfl

theorem gasketMap_eq_midpoint (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : gasketMap p i x = midpoint ℝ (p i) x := by
  rw [gasketMap_apply, midpoint_eq_smul_add, invOf_eq_inv]; ext k; simp; ring

theorem gasketMap_self (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    gasketMap p i (p i) = p i := by simp [gasketMap_apply]

theorem gasketMap_injective (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Function.Injective (gasketMap p i) := fun x y hxy ↦ by
  simp only [gasketMap_apply, add_left_inj] at hxy
  have hsub := sub_eq_zero.mpr hxy; rw [← smul_sub, smul_eq_zero] at hsub
  rcases hsub with h0 | hxy'
  · norm_num at h0
  · exact sub_eq_zero.mp (by simpa [sub_sub_sub_cancel_right] using hxy')

theorem dist_gasketMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (gasketMap p i x) (gasketMap p i y) = (1 / 2 : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, gasketMap_apply, gasketMap_apply]
  have hsub : ((1 / 2 : ℝ) • (x - p i) + p i) - ((1 / 2 : ℝ) • (y - p i) + p i) =
      (1 / 2 : ℝ) • (x - y) := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

theorem isContractingSimilarity_gasketMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Dynamics.IsContractingSimilarity (1 / 2) (gasketMap p i) :=
  ⟨by norm_num, by norm_num, fun x y ↦ dist_gasketMap p i x y⟩

theorem isHyperbolicIFSWith_gasketMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Dynamics.IsHyperbolicIFSWith (1 / 2) (gasketMap p) :=
  ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_gasketMap p i x y]; push_cast; exact le_rfl⟩

/-- The Sierpiński gasket attractor $X$ generated by $\{g_0, g_1, g_2\}$. -/
noncomputable def sierpinskiGasket (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  (isHyperbolicIFSWith_gasketMap p).attractor

theorem sierpinskiGasket_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    sierpinskiGasket p = (isHyperbolicIFSWith_gasketMap p).attractor := by rfl

theorem mapsTo_gasketMap_gasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Set.MapsTo (gasketMap p i) (gasketTriangle p) (gasketTriangle p) := fun x hx ↦ by
  rw [gasketMap_eq_midpoint]
  exact (convex_convexHull ℝ (Set.range p)).midpoint_mem (vertex_mem_gasketTriangle p i) hx

theorem sierpinskiGasket_subset_gasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) ⊆ gasketTriangle p := by
  rw [sierpinskiGasket_def, (isHyperbolicIFSWith_gasketMap p).attractor_eq]
  exact Dynamics.attractor_subset_of_mapsTo (isHyperbolicIFSWith_gasketMap p).isHyperbolicIFS
    (isClosed_gasketTriangle p) (gasketTriangle_nonempty p) (mapsTo_gasketMap_gasketTriangle p)

theorem vertex_mem_sierpinskiGasket (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    p i ∈ (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) := by
  let hw := isHyperbolicIFSWith_gasketMap p
  have hf_lip : ContractingWith (1 / 2 : ℝ≥0) (gasketMap p i) := hw.contractingWith i
  obtain ⟨π, hπ, _⟩ := Dynamics.existsUnique_codingMap hw
  let const_i : ℕ → Fin 3 := fun _ ↦ i
  have hfix : gasketMap p i (π const_i) = π const_i := by
    have hprep : Dynamics.seqPrepend i const_i = const_i := by funext k; cases k <;> rfl
    calc gasketMap p i (π const_i)
        = π (Dynamics.seqPrepend i const_i) := (hπ.map_seqPrepend i const_i).symm
      _ = π const_i := by rw [hprep]
  have huniq := (hf_lip.fixedPoint_unique hfix).trans
    (hf_lip.fixedPoint_unique (gasketMap_self p i)).symm
  rw [sierpinskiGasket_def, ← huniq]; exact hπ.mem_attractor const_i

/-- $n$-fold iterated contraction $f_{\mathbf{i}} = g_{i_0} \circ \dots \circ g_{i_{n-1}}$. -/
noncomputable def gasketIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (n : ℕ) → (Fin n → Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => id
  | n + 1, w => gasketMap p (w 0) ∘ gasketIterMap p n (Fin.tail w)

@[simp] theorem gasketIterMap_zero (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 0 → Fin 3) :
    gasketIterMap p 0 w = id := by rfl
@[simp] theorem gasketIterMap_succ (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin (n + 1) → Fin 3) :
    gasketIterMap p (n + 1) w = gasketMap p (w 0) ∘ gasketIterMap p n (Fin.tail w) := by rfl

theorem gasketIterMap_eq_wordMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin n → Fin 3) : gasketIterMap p n w = Dynamics.wordMap (gasketMap p) (List.ofFn w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Dynamics.wordMap_cons, gasketIterMap_succ]
    exact congrArg (gasketMap p (w 0) ∘ ·) (ih (Fin.tail w))

theorem gasketIterMap_injective (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin n → Fin 3) : Function.Injective (gasketIterMap p n w) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => rw [gasketIterMap_succ]; exact (gasketMap_injective p (w 0)).comp (ih _)

theorem dist_gasketIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin n → Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (gasketIterMap p n w x) (gasketIterMap p n w y) = (1 / 2 : ℝ) ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [gasketIterMap_succ, Function.comp_apply, dist_gasketMap, ih, pow_succ']; ring

theorem isContractingSimilarity_gasketIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 3) :
    Dynamics.IsContractingSimilarity ((1 / 2 : ℝ) ^ n) (gasketIterMap p n w) :=
  ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega),
   fun x y ↦ dist_gasketIterMap p n w x y⟩

theorem isHyperbolicIFSWith_gasketIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.IsHyperbolicIFSWith ((1 / 2 : ℝ≥0) ^ n) (gasketIterMap p n) :=
  ⟨pow_lt_one₀ (by norm_num) (by norm_num) (by omega),
   fun w ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
     rw [dist_gasketIterMap p n w x y]; push_cast; exact le_rfl⟩

theorem mapsTo_gasketIterMap_gasketTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin n → Fin 3) :
    Set.MapsTo (gasketIterMap p n w) (gasketTriangle p) (gasketTriangle p) := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx; rw [gasketIterMap_succ, Function.comp_apply]
    exact mapsTo_gasketMap_gasketTriangle p (w 0) (ih (Fin.tail w) hx)

theorem iUnion_image_gasketIterMap_sierpinskiGasket (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (n : ℕ) :
    (⋃ w : Fin n → Fin 3,
        gasketIterMap p n w '' (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2)))) =
      (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : (⋃ i : Fin 3, gasketMap p i '' (sierpinskiGasket p : Set _)) =
      (sierpinskiGasket p : Set _) := by
    rw [sierpinskiGasket_def, (isHyperbolicIFSWith_gasketMap p).attractor_eq]
    exact Dynamics.iUnion_image_attractor (isHyperbolicIFSWith_gasketMap p).isHyperbolicIFS
  induction n with
  | zero =>
    ext x; simp only [Set.mem_iUnion, Set.mem_image, gasketIterMap_zero, id_eq, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Fin.elim0, h⟩⟩
  | succ n ih =>
    ext x; simp only [Set.mem_iUnion, Set.mem_image, gasketIterMap_succ, Function.comp_apply]
    constructor
    · rintro ⟨w, y, hy, rfl⟩
      have hmem : gasketIterMap p n (Fin.tail w) y ∈ (sierpinskiGasket p : Set _) := by
        rw [← ih]; exact Set.mem_iUnion.mpr ⟨Fin.tail w, y, hy, rfl⟩
      rw [← h1]
      exact Set.mem_iUnion.mpr ⟨w 0, _, hmem, rfl⟩
    · intro hx
      rw [← h1] at hx; rcases Set.mem_iUnion.mp hx with ⟨i, z, hz, rfl⟩
      rw [← ih] at hz; rcases Set.mem_iUnion.mp hz with ⟨u, y, hy, rfl⟩
      exact ⟨Fin.cons i u, y, hy, by simp⟩

theorem attractor_gasketIterMap_eq (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n) :
    (isHyperbolicIFSWith_gasketIterMap p hn).attractor = sierpinskiGasket p := by
  symm; rw [(isHyperbolicIFSWith_gasketIterMap p hn).attractor_eq, sierpinskiGasket_def]
  exact Dynamics.eq_attractor_of_iUnion_image_eq
    (isHyperbolicIFSWith_gasketIterMap p hn).isHyperbolicIFS
    (iUnion_image_gasketIterMap_sierpinskiGasket p n)

/-! ### 3. Barycentric overlaps, Open Set Condition, `IsPcfIFS`, and `IsPostCriticallyFinite` -/

theorem coord_gasketMap {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    (equilateralAffineBasis hL hp).coord j (gasketMap p i x) =
      (1 / 2 : ℝ) * (equilateralAffineBasis hL hp).coord j x + if j = i then 1 / 2 else 0 := by
  let b := equilateralAffineBasis hL hp
  have hmid : gasketMap p i x = AffineMap.lineMap (p i) x (1 / 2 : ℝ) := by
    rw [gasketMap_apply, AffineMap.lineMap_apply_module']
  rw [hmid, (b.coord j).apply_lineMap, AffineMap.lineMap_apply_module']
  have hbi : b.coord j (p i) = if j = i then 1 else 0 := by
    change b.coord j (b i) = if j = i then 1 else 0; rw [b.coord_apply]
  rw [hbi]; split_ifs <;> ring

private lemma eq_vertex_of_coord_eq_one {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gasketTriangle p) {i : Fin 3}
    (hcoord : (equilateralAffineBasis hL hp).coord i x = 1) : x = p i := by
  let b := equilateralAffineBasis hL hp
  have hsum : ∑ k : Fin 3, b.coord k x = 1 := b.sum_coord_apply_eq_one x
  have hnn := coord_nonneg_of_mem_gasketTriangle hL hp hx
  refine b.ext_elem fun k ↦ ?_
  change b.coord k x = b.coord k (b i); rw [b.coord_apply]
  split_ifs with hki
  · subst hki; exact hcoord
  · have hpair : ∑ m ∈ ({k, i} : Finset (Fin 3)), b.coord m x ≤ ∑ m : Fin 3, b.coord m x :=
      Finset.sum_le_univ_sum_of_nonneg hnn
    rw [Finset.sum_pair hki] at hpair; linarith [hnn k]

theorem gasketMap_eq_vertex_iff {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {i j : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gasketTriangle p) :
    gasketMap p i x = p j ↔ i = j ∧ x = p j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let b := equilateralAffineBasis hL hp
    have hc : b.coord i (gasketMap p i x) = b.coord i (p j) := congrArg (b.coord i) h
    rw [coord_gasketMap hL hp i i x] at hc; simp only [ite_true] at hc
    change (1 / 2 : ℝ) * b.coord i x + 1 / 2 = b.coord i (b j) at hc
    rw [b.coord_apply] at hc
    by_cases hij : i = j
    · subst hij; simp only [ite_true] at hc
      exact ⟨rfl, eq_vertex_of_coord_eq_one hL hp hx (by linarith)⟩
    · simp only [hij, ite_false] at hc
      linarith [coord_nonneg_of_mem_gasketTriangle hL hp hx i]
  · rintro ⟨rfl, rfl⟩; exact gasketMap_self p i

theorem gasketMap_image_triangle_inter {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {i j : Fin 3} (hij : i ≠ j) :
    gasketMap p i '' gasketTriangle p ∩ gasketMap p j '' gasketTriangle p =
      {midpoint ℝ (p i) (p j)} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    let b := equilateralAffineBasis hL hp
    have hci := congrArg (b.coord i) hyx.symm
    rw [coord_gasketMap hL hp i i x, coord_gasketMap hL hp j i y] at hci
    simp only [ite_true, hij, ite_false, add_zero] at hci
    have hxi0 := coord_nonneg_of_mem_gasketTriangle hL hp hx i
    have hyi1 := coord_le_one_of_mem_gasketTriangle hL hp hy i
    rw [← hyx, eq_vertex_of_coord_eq_one hL hp hy (by linarith), gasketMap_eq_midpoint,
      midpoint_comm]
  · rintro rfl
    exact ⟨⟨p j, vertex_mem_gasketTriangle p j, gasketMap_eq_midpoint p i (p j)⟩,
      ⟨p i, vertex_mem_gasketTriangle p i, by rw [gasketMap_eq_midpoint, midpoint_comm]⟩⟩

theorem gasketMap_image_sierpinskiGasket_inter {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {i j : Fin 3} (hij : i ≠ j) :
    gasketMap p i '' (sierpinskiGasket p : Set _) ∩
        gasketMap p j '' (sierpinskiGasket p : Set _) = {midpoint ℝ (p i) (p j)} := by
  refine Set.Subset.antisymm ((Set.inter_subset_inter
      (Set.image_mono (sierpinskiGasket_subset_gasketTriangle p))
      (Set.image_mono (sierpinskiGasket_subset_gasketTriangle p))).trans
      (gasketMap_image_triangle_inter hL hp hij).subset) ?_
  rintro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
  exact ⟨⟨p j, vertex_mem_sierpinskiGasket p j, gasketMap_eq_midpoint p i (p j)⟩,
    ⟨p i, vertex_mem_sierpinskiGasket p i, by rw [gasketMap_eq_midpoint, midpoint_comm]⟩⟩

theorem mapsTo_gasketMap_gasketOpenTriangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) (i : Fin 3) :
    Set.MapsTo (gasketMap p i) (gasketOpenTriangle p) (gasketOpenTriangle p) := fun x hx ↦ by
  rw [mem_gasketOpenTriangle_iff hL hp] at hx ⊢
  intro k; rw [coord_gasketMap hL hp i k x]; have hxk := hx k; split_ifs <;> linarith

theorem disjoint_gasketMap_image_gasketOpenTriangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (gasketMap p i '' gasketOpenTriangle p) (gasketMap p j '' gasketOpenTriangle p) := by
  rw [Set.disjoint_left]; rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  let b := equilateralAffineBasis hL hp
  have hx' := (mem_gasketOpenTriangle_iff hL hp).mp hx
  have hy' := (mem_gasketOpenTriangle_iff hL hp).mp hy
  have hci := congrArg (b.coord i) hyx.symm
  rw [coord_gasketMap hL hp i i x, coord_gasketMap hL hp j i y] at hci
  simp only [ite_true, hij, ite_false, add_zero] at hci
  have hsum : ∑ k : Fin 3, b.coord k y = 1 := b.sum_coord_apply_eq_one y
  have hpair : ∑ k ∈ ({i, j} : Finset (Fin 3)), b.coord k y ≤ ∑ k : Fin 3, b.coord k y :=
    Finset.sum_le_univ_sum_of_nonneg (fun k ↦ (hy' k).le)
  rw [Finset.sum_pair hij] at hpair; linarith [hx' i, hy' j]

theorem mapsTo_gasketIterMap_gasketOpenTriangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    (n : ℕ) (w : Fin n → Fin 3) :
    Set.MapsTo (gasketIterMap p n w) (gasketOpenTriangle p) (gasketOpenTriangle p) := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx; rw [gasketIterMap_succ, Function.comp_apply]
    exact mapsTo_gasketMap_gasketOpenTriangle hL hp (w 0) (ih (Fin.tail w) hx)

theorem disjoint_gasketIterMap_image_gasketOpenTriangle
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {n : ℕ} {w₁ w₂ : Fin n → Fin 3} (hw : w₁ ≠ w₂) :
    Disjoint (gasketIterMap p n w₁ '' gasketOpenTriangle p)
      (gasketIterMap p n w₂ '' gasketOpenTriangle p) := by
  induction n with
  | zero => exact (hw (Subsingleton.elim w₁ w₂)).elim
  | succ n ih =>
    rw [gasketIterMap_succ, gasketIterMap_succ, Set.image_comp, Set.image_comp]
    by_cases h0 : w₁ 0 = w₂ 0
    · have htail : Fin.tail w₁ ≠ Fin.tail w₂ :=
        fun ht ↦ hw (funext (Fin.cases h0 (congrFun ht)))
      rw [h0]
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rw [Set.mem_image] at hz₁ hz₂
      rcases hz₁ with ⟨u₁, hu₁, rfl⟩
      rcases hz₂ with ⟨u₂, hu₂, hu⟩
      have heq := gasketMap_injective p (w₂ 0) hu
      rw [heq] at hu₂
      exact Set.disjoint_left.mp (ih htail) hu₁ hu₂
    · refine (disjoint_gasketMap_image_gasketOpenTriangle hL hp h0).mono ?_ ?_ <;>
        exact Set.image_mono (mapsTo_gasketIterMap_gasketOpenTriangle hL hp n _).image_subset

/-- The iterated Sierpiński gasket IFS `{gasketIterMap p n w}` satisfies the Open Set Condition. -/
theorem satisfiesOSC_gasketIterMap {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) (n : ℕ) :
    Dynamics.SatisfiesOSC (gasketIterMap p n) :=
  ⟨gasketOpenTriangle p, isOpen_gasketOpenTriangle p, isBounded_gasketOpenTriangle p,
    gasketOpenTriangle_nonempty hL hp,
    fun w ↦ (mapsTo_gasketIterMap_gasketOpenTriangle hL hp n w).image_subset,
    fun _ _ hw ↦ disjoint_gasketIterMap_image_gasketOpenTriangle hL hp hw⟩

/-- Restriction of `gasketIterMap p n w` to the compact nonempty triangle `↥(gasketTriangle p)`.
-/
noncomputable def gasketTriangleIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin n → Fin 3) (x : ↥(gasketTriangle p)) : ↥(gasketTriangle p) :=
  ⟨gasketIterMap p n w x.1, mapsTo_gasketIterMap_gasketTriangle p n w x.2⟩

@[simp] theorem coe_gasketTriangleIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin n → Fin 3) (x : ↥(gasketTriangle p)) :
    (gasketTriangleIterMap p n w x : EuclideanSpace ℝ (Fin 2)) =
      gasketIterMap p n w x.1 := by rfl

theorem gasketTriangleIterMap_injective (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (w : Fin n → Fin 3) : Function.Injective (gasketTriangleIterMap p n w) :=
  fun _ _ hxy ↦ Subtype.ext (gasketIterMap_injective p n w (congrArg Subtype.val hxy))

theorem isHyperbolicIFSWith_gasketTriangleIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.IsHyperbolicIFSWith ((1 / 2 : ℝ≥0) ^ n) (gasketTriangleIterMap p n) :=
  ⟨pow_lt_one₀ (by norm_num) (by norm_num) (by omega),
   fun w ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
     rw [Subtype.dist_eq, Subtype.dist_eq, coe_gasketTriangleIterMap, coe_gasketTriangleIterMap,
       dist_gasketIterMap]; push_cast; exact le_rfl⟩

theorem image_val_attractor_gasketTriangleIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) :
    Subtype.val '' ((isHyperbolicIFSWith_gasketTriangleIterMap p hn).attractor :
        Set ↥(gasketTriangle p)) =
      (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) := by
  let K_tri : Set ↥(gasketTriangle p) :=
    Subtype.val ⁻¹' (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2)))
  have hcomp : IsCompact K_tri :=
    (isClosed_gasketTriangle p).isClosedEmbedding_subtypeVal.isCompact_preimage
      (sierpinskiGasket p).isCompact
  have hval : Subtype.val '' K_tri = (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) :=
    Set.image_preimage_eq_iff.mpr
      (by rw [Subtype.range_coe]; exact sierpinskiGasket_subset_gasketTriangle p)
  have hne : K_tri.Nonempty := by
    obtain ⟨x, hx⟩ := (sierpinskiGasket p).nonempty
    exact ⟨⟨x, sierpinskiGasket_subset_gasketTriangle p hx⟩, hx⟩
  let B : TopologicalSpace.NonemptyCompacts ↥(gasketTriangle p) := ⟨⟨K_tri, hcomp⟩, hne⟩
  have hfix : (⋃ w : Fin n → Fin 3, gasketTriangleIterMap p n w '' (B : Set _)) =
      (B : Set _) := by
    ext ⟨x, hxT⟩
    have hx_iff := Set.ext_iff.mp (iUnion_image_gasketIterMap_sierpinskiGasket p n) x
    simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_image] at hx_iff
    have hB_mem : ∀ z : ↥(gasketTriangle p), z ∈ (B : Set _) ↔ z.1 ∈ sierpinskiGasket p :=
      fun _ ↦ Iff.rfl
    simp only [Set.mem_iUnion, Set.mem_image, hB_mem, Subtype.ext_iff, coe_gasketTriangleIterMap]
    rw [← hx_iff]
    exact ⟨fun ⟨w, y, hy, h⟩ ↦ ⟨w, y.1, hy, h⟩,
      fun ⟨w, y, hy, h⟩ ↦ ⟨w, ⟨y, sierpinskiGasket_subset_gasketTriangle p hy⟩, hy, h⟩⟩
  have hB : B = (isHyperbolicIFSWith_gasketTriangleIterMap p hn).attractor := by
    rw [(isHyperbolicIFSWith_gasketTriangleIterMap p hn).attractor_eq]
    exact Dynamics.eq_attractor_of_iUnion_image_eq
      (isHyperbolicIFSWith_gasketTriangleIterMap p hn).isHyperbolicIFS hfix
  rw [← hB]; exact hval

private lemma gasketIterMap_eq_vertex {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    ∀ (m : ℕ) (u : Fin m → Fin 3) (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 3),
      y ∈ gasketTriangle p → gasketIterMap p m u y = p j →
      (∀ k : Fin m, u k = j) ∧ y = p j
  | 0, _, y, j, _, hy => ⟨fun k ↦ Fin.elim0 k, hy⟩
  | m + 1, u, y, j, hyT, heq => by
    rw [gasketIterMap_succ, Function.comp_apply] at heq
    have hmidT := mapsTo_gasketIterMap_gasketTriangle p m (Fin.tail u) hyT
    obtain ⟨hu0, hmid_eq⟩ := (gasketMap_eq_vertex_iff hL hp hmidT).mp heq
    obtain ⟨htail, hy_eq⟩ := gasketIterMap_eq_vertex hL hp m (Fin.tail u) y j hyT hmid_eq
    exact ⟨Fin.cases hu0 htail, hy_eq⟩

private lemma exists_vertex_of_gasketIterMap_eq {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) :
    ∀ (m : ℕ) {w₁ w₂ : Fin m → Fin 3} {y₁ y₂ : EuclideanSpace ℝ (Fin 2)},
      w₁ ≠ w₂ → y₁ ∈ gasketTriangle p → y₂ ∈ gasketTriangle p →
      gasketIterMap p m w₁ y₁ = gasketIterMap p m w₂ y₂ → ∃ j : Fin 3, y₁ = p j
  | 0, w₁, w₂, _, _, hw, _, _, _ => (hw (Subsingleton.elim w₁ w₂)).elim
  | m + 1, w₁, w₂, y₁, y₂, hw, hy₁, hy₂, heq => by
    rw [gasketIterMap_succ, gasketIterMap_succ, Function.comp_apply, Function.comp_apply] at heq
    by_cases h0 : w₁ 0 = w₂ 0
    · have htail : Fin.tail w₁ ≠ Fin.tail w₂ := fun ht ↦ hw (funext (Fin.cases h0 (congrFun ht)))
      rw [h0] at heq
      exact exists_vertex_of_gasketIterMap_eq hL hp m htail hy₁ hy₂
        (gasketMap_injective p (w₂ 0) heq)
    · have hinter : gasketMap p (w₁ 0) (gasketIterMap p m (Fin.tail w₁) y₁) ∈
          gasketMap p (w₁ 0) '' gasketTriangle p ∩ gasketMap p (w₂ 0) '' gasketTriangle p :=
        ⟨⟨_, mapsTo_gasketIterMap_gasketTriangle p m _ hy₁, rfl⟩,
         ⟨_, mapsTo_gasketIterMap_gasketTriangle p m _ hy₂, heq.symm⟩⟩
      rw [gasketMap_image_triangle_inter hL hp h0, Set.mem_singleton_iff,
        ← gasketMap_eq_midpoint] at hinter
      have hz_eq := gasketMap_injective p (w₁ 0) hinter
      exact ⟨w₂ 0, (gasketIterMap_eq_vertex hL hp m (Fin.tail w₁) y₁ (w₂ 0) hy₁ hz_eq).2⟩

/-- Canonical symbolic coding map for `gasketIterMap p n` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gasketIterCodingMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (hn : 1 ≤ n) (ω : ℕ → Fin n → Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  ((NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_gasketTriangleIterMap p hn)).codingMap
    ω).1

theorem gasketIterCodingMap_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n) :
    gasketIterCodingMap p hn = Subtype.val ∘
      (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_gasketTriangleIterMap p hn)).codingMap :=
  by rfl

private lemma gasketIterCodingMap_eq_gasketIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Fin n → Fin 3) :
    gasketIterCodingMap p hn ω =
      gasketIterMap p n (ω 0) (gasketIterCodingMap p hn (Dynamics.seqShift ω)) := by
  let hr := isHyperbolicIFSWith_gasketTriangleIterMap p hn
  have hcod := NonautonomousIFS.isCodingMap_codingMap_ofAutonomous hr
  have h1 : (NonautonomousIFS.ofAutonomous hr).codingMap ω =
      gasketTriangleIterMap p n (ω 0)
        ((NonautonomousIFS.ofAutonomous hr).codingMap (Dynamics.seqShift ω)) := by
    conv_lhs => rw [← Dynamics.seqPrepend_zero_seqShift ω]
    exact hcod.map_seqPrepend (ω 0) (Dynamics.seqShift ω)
  exact congrArg Subtype.val h1

private lemma postCriticalSet_gasketTriangleIterMap_subset
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) {n : ℕ} (hn : 1 ≤ n) :
    autonomousPostCriticalSet (isHyperbolicIFSWith_gasketTriangleIterMap p hn) ⊆
      Set.range (fun (j : Fin 3) (_ : ℕ) (_ : Fin n) ↦ j) := by
  let hr := isHyperbolicIFSWith_gasketTriangleIterMap p hn
  let π := (NonautonomousIFS.ofAutonomous hr).codingMap
  have hshift_vertex : ∀ (j : Fin 3) (τ : ℕ → Fin n → Fin 3),
      (π τ : EuclideanSpace ℝ (Fin 2)) = p j → τ = (fun (_ : ℕ) (_ : Fin n) ↦ j) := by
    intro j τ hτ
    have hstep : ∀ ν : ℕ → Fin n → Fin 3, (π ν : EuclideanSpace ℝ (Fin 2)) = p j →
        ν 0 = (fun _ : Fin n ↦ j) ∧
          (π (Dynamics.seqShift ν) : EuclideanSpace ℝ (Fin 2)) = p j := fun ν hν ↦ by
      have hcod := gasketIterCodingMap_eq_gasketIterMap p hn ν
      change (π ν : EuclideanSpace ℝ (Fin 2)) =
        gasketIterMap p n (ν 0) (π (Dynamics.seqShift ν) : EuclideanSpace ℝ (Fin 2)) at hcod
      obtain ⟨h0, htail⟩ :=
        gasketIterMap_eq_vertex hL hp n (ν 0) _ j (π (Dynamics.seqShift ν)).2 (hν ▸ hcod).symm
      exact ⟨funext h0, htail⟩
    have hall : ∀ r : ℕ, τ r = (fun _ : Fin n ↦ j) ∧
        (π (Dynamics.seqShift^[r + 1] τ) : EuclideanSpace ℝ (Fin 2)) = p j := fun r ↦ by
      induction r with
      | zero => exact hstep τ hτ
      | succ r ih =>
        have hs := hstep (Dynamics.seqShift^[r + 1] τ) ih.2
        exact ⟨by simpa [Dynamics.seqShift_iterate] using hs.1,
          by simpa [Function.iterate_succ_apply'] using hs.2⟩
    funext r; exact (hall r).1
  rintro ω hω
  rw [mem_autonomousPostCriticalSet_iff, Dynamics.mem_postCriticalSet_iff] at hω
  rcases hω with ⟨m, τ, hτ, rfl⟩
  rw [Dynamics.mem_criticalSet_iff, Dynamics.mem_criticalOverlap_iff] at hτ
  rcases hτ with ⟨w₁, w₂, hw, ⟨y₁, _, hy₁⟩, ⟨y₂, _, hy₂⟩⟩
  have hcod : (π τ : EuclideanSpace ℝ (Fin 2)) =
      gasketIterMap p n (τ 0) (π (Dynamics.seqShift τ) : EuclideanSpace ℝ (Fin 2)) :=
    gasketIterCodingMap_eq_gasketIterMap p hn τ
  have hex : ∃ j : Fin 3, (π (Dynamics.seqShift τ) : EuclideanSpace ℝ (Fin 2)) = p j := by
    by_cases h01 : τ 0 = w₁
    · exact exists_vertex_of_gasketIterMap_eq hL hp n (h01 ▸ hw)
        (π (Dynamics.seqShift τ)).2 y₂.2 (hcod.symm.trans (congrArg Subtype.val hy₂.symm))
    · exact exists_vertex_of_gasketIterMap_eq hL hp n h01
        (π (Dynamics.seqShift τ)).2 y₁.2 (hcod.symm.trans (congrArg Subtype.val hy₁.symm))
  rcases hex with ⟨j, hj⟩
  refine ⟨j, ?_⟩; funext r k
  rw [Function.iterate_succ_apply, hshift_vertex j (Dynamics.seqShift τ) hj]
  simp [Dynamics.seqShift_iterate]

/-- For every `n ≥ 1`, `gasketTriangleIterMap p n` is post-critically finite. -/
theorem isPostCriticallyFinite_gasketTriangleIterMap {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ} (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {n : ℕ} (hn : 1 ≤ n) :
    IsPostCriticallyFinite (isHyperbolicIFSWith_gasketTriangleIterMap p hn) :=
  isPostCriticallyFinite_iff.mpr
    ((Set.finite_range _).subset (postCriticalSet_gasketTriangleIterMap_subset hL hp hn))

/-- For every `n ≥ 1`, `gasketTriangleIterMap p n` satisfies Kigami's `Dynamics.IsPcfIFS`. -/
theorem isPcfIFS_gasketTriangleIterMap {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.IsPcfIFS ((1 / 2 : ℝ≥0) ^ n) (gasketTriangleIterMap p n)
      ((isHyperbolicIFSWith_gasketTriangleIterMap p hn).attractor : Set ↥(gasketTriangle p))
      (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_gasketTriangleIterMap p hn)).codingMap :=
  (isPcfIFS_iff_isPostCriticallyFinite _).mpr
    ⟨gasketTriangleIterMap_injective p n, isPostCriticallyFinite_gasketTriangleIterMap hL hp hn⟩

private lemma coe_wordMap_gasketTriangleIterMap (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (n : ℕ)
    (u : Dynamics.Word (Fin n → Fin 3)) (y : ↥(gasketTriangle p)) :
    (Dynamics.wordMap (gasketTriangleIterMap p n) u y).1 =
      Dynamics.wordMap (gasketIterMap p n) u y.1 := by
  induction u generalizing y with
  | nil => rfl
  | cons w u ih => simp [Dynamics.wordMap_cons, ih]

/-- For every `n ≥ 1`, `gasketIterMap p n` on `EuclideanSpace ℝ (Fin 2)` satisfies
`Dynamics.IsPcfIFS` onto `sierpinskiGasket p`. -/
theorem isPcfIFS_gasketIterMap {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L) {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.IsPcfIFS ((1 / 2 : ℝ≥0) ^ n) (gasketIterMap p n)
      (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) (gasketIterCodingMap p hn) := by
  let hr := isHyperbolicIFSWith_gasketTriangleIterMap p hn
  have hpcf := isPcfIFS_gasketTriangleIterMap hL hp hn
  have hcod_tri := hpcf.isCodingMap
  have hval := image_val_attractor_gasketTriangleIterMap p hn
  have hcod_amb : Dynamics.IsCodingMap (gasketIterMap p n)
      (sierpinskiGasket p : Set (EuclideanSpace ℝ (Fin 2))) (gasketIterCodingMap p hn) := by
    refine ⟨?_, fun w ω ↦ congrArg Subtype.val (hcod_tri.map_seqPrepend w ω), fun ω ↦ ?_⟩
    · rw [gasketIterCodingMap_def, Set.range_comp, hcod_tri.range_eq, hval]
    · have hcell : ∀ k : ℕ, Dynamics.ifsCell (gasketIterMap p n)
          (sierpinskiGasket p : Set _) (Dynamics.seqRestrict ω k) =
          Subtype.val '' Dynamics.ifsCell (gasketTriangleIterMap p n)
            (hr.attractor : Set _) (Dynamics.seqRestrict ω k) := fun k ↦ by
        rw [Dynamics.ifsCell_def, Dynamics.ifsCell_def, ← hval, Set.image_image, Set.image_image]
        ext x; simp only [Set.mem_image, coe_wordMap_gasketTriangleIterMap]
      ext x; simp only [Set.mem_iInter, hcell, Set.mem_image, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun h k ↦ h ▸ ⟨_, hcod_tri.mem_ifsCell_seqRestrict ω k, rfl⟩⟩
      obtain ⟨y₀, _, hy₀⟩ := hx 0
      have hy_iInter : y₀ ∈ ⋂ k : ℕ, Dynamics.ifsCell (gasketTriangleIterMap p n)
          (hr.attractor : Set _) (Dynamics.seqRestrict ω k) :=
        Set.mem_iInter.mpr fun k ↦ by
          obtain ⟨y, hy, hyx⟩ := hx k; exact (Subtype.ext (hyx.trans hy₀.symm)) ▸ hy
      rw [hcod_tri.iInter_ifsCell_eq ω, Set.mem_singleton_iff] at hy_iInter
      rw [← hy₀, hy_iInter]; rfl
  refine ⟨isHyperbolicIFSWith_gasketIterMap p hn, gasketIterMap_injective p n, hcod_amb, ?_⟩
  have hpost_sub : Dynamics.postCriticalSet (gasketIterMap p n)
      (sierpinskiGasket p : Set _) (gasketIterCodingMap p hn) ⊆
      Dynamics.postCriticalSet (gasketTriangleIterMap p n) (hr.attractor : Set _)
        (NonautonomousIFS.ofAutonomous hr).codingMap := by
    rintro ν hν
    rcases Dynamics.mem_postCriticalSet_iff.mp hν with ⟨m, τ, hτ, rfl⟩
    rw [Dynamics.mem_criticalSet_iff, Dynamics.mem_criticalOverlap_iff] at hτ
    rcases hτ with ⟨w₁, w₂, hw, ⟨y₁, hy₁, hy₁_eq⟩, ⟨y₂, hy₂, hy₂_eq⟩⟩
    rw [← hval] at hy₁ hy₂; rcases hy₁ with ⟨z₁, hz₁, rfl⟩; rcases hy₂ with ⟨z₂, hz₂, rfl⟩
    exact Dynamics.mem_postCriticalSet_iff.mpr ⟨m, τ, Dynamics.mem_criticalSet_iff.mpr
      (Dynamics.mem_criticalOverlap_iff.mpr ⟨w₁, w₂, hw,
        ⟨z₁, hz₁, Subtype.ext (by simpa [gasketIterCodingMap] using hy₁_eq)⟩,
        ⟨z₂, hz₂, Subtype.ext (by simpa [gasketIterCodingMap] using hy₂_eq)⟩⟩), rfl⟩
  exact hpcf.finite_postCriticalSet.subset hpost_sub

/-! ### 4. Codimension-1 random deletion and almost-sure total disconnectedness -/

private lemma complement_singleton_nonempty {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 3) :
    (({w} : Set (Fin n → Fin 3))ᶜ).Nonempty := by
  let w' : Fin n → Fin 3 := fun _ ↦ if w ⟨0, hn⟩ = 0 then 1 else 0
  refine ⟨w', fun hw ↦ ?_⟩
  have h0 : w' ⟨0, hn⟩ = w ⟨0, hn⟩ := congrFun (Set.mem_singleton_iff.mp hw) ⟨0, hn⟩
  dsimp only [w'] at h0; split_ifs at h0 with h
  · rw [h] at h0; revert h0; decide
  · exact h h0.symm

private def complementSingletonEmb {n : ℕ} (hn : 1 ≤ n) :
    (Fin n → Fin 3) ↪ NonemptySubsets (Fin n → Fin 3) where
  toFun w := ⟨({w} : Set (Fin n → Fin 3))ᶜ, complement_singleton_nonempty hn w⟩
  inj' _ _ h := Set.singleton_eq_singleton_iff.mp (compl_inj_iff.mp (congrArg Subtype.val h))

/-- Finite collection $\mathcal{P}_1(I)$ of subsets of $I = \mathrm{Fin}\,n \to \mathrm{Fin}\,3$
of cardinality $3^n - 1$. -/
def codimOneFinset (n : ℕ) (hn : 1 ≤ n) : Finset (NonemptySubsets (Fin n → Fin 3)) :=
  Finset.univ.map (complementSingletonEmb hn)

theorem card_codimOneFinset (n : ℕ) (hn : 1 ≤ n) : (codimOneFinset n hn).card = 3 ^ n := by
  rw [codimOneFinset, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

theorem mem_codimOneFinset_iff {n : ℕ} (hn : 1 ≤ n) {S : NonemptySubsets (Fin n → Fin 3)} :
    S ∈ codimOneFinset n hn ↔ S.1.ncard = 3 ^ n - 1 := by
  have hcardI : Nat.card (Fin n → Fin 3) = 3 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpow_pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
  constructor
  · intro hS; rw [codimOneFinset, Finset.mem_map] at hS; rcases hS with ⟨w, _, rfl⟩
    change (({w} : Set (Fin n → Fin 3))ᶜ).ncard = 3 ^ n - 1
    refine Set.ncard_compl_of_ncard_eq_add {w} ?_; rw [Set.ncard_singleton, hcardI]; omega
  · intro hS
    have hcompl : S.1ᶜ.ncard = 1 := by
      refine Set.ncard_compl_of_ncard_eq_add S.1 ?_; rw [hcardI, hS]; omega
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcompl
    have hEq : S = complementSingletonEmb hn w := Subtype.ext <| by
      change S.1 = ({w} : Set (Fin n → Fin 3))ᶜ; rw [← hw, compl_compl]
    rw [hEq, codimOneFinset]; exact Finset.mem_map_of_mem _ (Finset.mem_univ w)

/-- The uniform probability measure $\mu$ on $\mathcal{P}_1(I) \subseteq
\mathrm{NonemptySubsets}\,I$. -/
noncomputable def codimOneUniformMeasure (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))] :
    Measure (NonemptySubsets (Fin n → Fin 3)) :=
  Measure.uniformOfFinset (codimOneFinset n hn)

theorem codimOneUniformMeasure_def (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))] :
    codimOneUniformMeasure n hn = Measure.uniformOfFinset (codimOneFinset n hn) := by
  rfl

instance isProbabilityMeasure_codimOneUniformMeasure (n : ℕ) (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))]
    [DiscreteMeasurableSpace (NonemptySubsets (Fin n → Fin 3))] :
    IsProbabilityMeasure (codimOneUniformMeasure n hn) := by
  refine ⟨?_⟩
  rw [codimOneUniformMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, card_codimOneFinset n hn]
  exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)

theorem codimOneUniformMeasure_notMem_pos {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))]
    [DiscreteMeasurableSpace (NonemptySubsets (Fin n → Fin 3))] (w : Fin n → Fin 3) :
    0 < codimOneUniformMeasure n hn {S : NonemptySubsets (Fin n → Fin 3) | w ∉ S.1} := by
  let S₀ : NonemptySubsets (Fin n → Fin 3) := complementSingletonEmb hn w
  have hS₀_mem : S₀ ∈ codimOneFinset n hn := Finset.mem_map_of_mem _ (Finset.mem_univ w)
  have hS₀_not : w ∉ S₀.1 := by change w ∉ ({w} : Set (Fin n → Fin 3))ᶜ; simp
  have hpos : 0 < codimOneUniformMeasure n hn {S₀} := by
    rw [codimOneUniformMeasure, Measure.uniformOfFinset_apply_singleton_of_mem hS₀_mem,
      card_codimOneFinset n hn]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hS₀_not))

/-- Ambient limit set in `EuclideanSpace ℝ (Fin 2)` of the non-autonomous sub-IFS. -/
noncomputable def sierpinskiSubLimitSet (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Subtype.val '' (NonautonomousIFS.subIFS
    (isHyperbolicIFSWith_gasketTriangleIterMap p hn) ω).limitSet

theorem sierpinskiSubLimitSet_def (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → NonemptySubsets (Fin n → Fin 3)) :
    sierpinskiSubLimitSet p hn ω =
      Subtype.val '' (NonautonomousIFS.subIFS
        (isHyperbolicIFSWith_gasketTriangleIterMap p hn) ω).limitSet := by rfl

/-- Random deletion theorem for the iterated Sierpiński gasket (`arXivVer2.tex`, L610–613). -/
theorem ae_isTotallyDisconnected_limitSet_sierpinski
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))]
    [DiscreteMeasurableSpace (NonemptySubsets (Fin n → Fin 3))] :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ codimOneUniformMeasure n hn),
      IsTotallyDisconnected (NonautonomousIFS.subIFS
        (isHyperbolicIFSWith_gasketTriangleIterMap p hn) ω).limitSet :=
  ae_isTotallyDisconnected_limitSet_subIFS (isHyperbolicIFSWith_gasketTriangleIterMap p hn)
    (isPostCriticallyFinite_gasketTriangleIterMap hL hp hn).isPostCriticallyCountable
    (gasketTriangleIterMap_injective p n)
    (codimOneUniformMeasure n hn) (codimOneUniformMeasure_notMem_pos hn)

/-- Ambient `EuclideanSpace ℝ (Fin 2)` version of `ae_isTotallyDisconnected_limitSet_sierpinski`.
-/
theorem ae_isTotallyDisconnected_sierpinskiSubLimitSet
    {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hp : ∀ i j : Fin 3, i ≠ j → dist (p i) (p j) = L)
    {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (NonemptySubsets (Fin n → Fin 3))]
    [DiscreteMeasurableSpace (NonemptySubsets (Fin n → Fin 3))] :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ codimOneUniformMeasure n hn),
      IsTotallyDisconnected (sierpinskiSubLimitSet p hn ω) := by
  filter_upwards [ae_isTotallyDisconnected_limitSet_sierpinski hL hp hn] with ω htd
  rw [sierpinskiSubLimitSet_def]
  exact ((IsClosed.isClosedEmbedding_subtypeVal
    (isClosed_gasketTriangle p)).isEmbedding.isTotallyDisconnected_image).mpr htd

end Papers.arxiv_2510_23255
