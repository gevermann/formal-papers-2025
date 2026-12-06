module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Haddad, C. Hugo Jiménez, Rafael
   Villa, "Centroids of sections of convex bodies and Lusternik-Schnirelmann category",
   arXiv:2511.22393 (v1), https://arxiv.org/abs/2511.22393v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.PointTriangulation.Basic
public import PaperLib.Optimization.FirstOrder.StripeProjection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Canonical Convex-Geometric and Variational Definitions for `arXiv:2511.22393v1`

This module develops the geometric, measure-theoretic, and variational objects and foundational
APIs under standard Lean axioms for Julian Haddad, C. Hugo Jiménez, and Rafael Villa,
*"Centroids of sections of convex bodies and Lusternik-Schnirelmann category"*
(`arXiv:2511.22393v1`). It reuses the canonical shared carriers `Convex.IsConvexBody`,
`Convex.IsCenteredSymmetricConvexBody`, `Convex.supportFun`, `Convex.centroid`, `Convex.inradius`,
`TauCeti.PDE.IsSupportingHyperplane`, `Geometry.IsAffineHyperplane`, and
`InnerProductSpace.hyperplane`.

## Main declarations

* `isCenteredSymmetricConvexBody_iff_isConvexBody_and_neg_eq`,
  `closedBall_zero_subset_interior_of_lt_inradius`: bridges for canonical convex bodies,
  origin-symmetric convex bodies, and Euclidean inradius in `ℝⁿ`.
* `hyperplane`, `IsAffineHyperplane`, `IsStrictlyConvexBody`: hyperplanes, supporting-hyperplane
  characterizations via `TauCeti.PDE.IsSupportingHyperplane`,
  `inter_eq_frontier_inter_of_isSupportingHyperplane`, strict convexity, and the Hahn–Banach
  equivalence with `StrictConvex ℝ L`.
* `supportFun_neg_of_symm`, `sectionVolume`, `sectionCentroid`: evenness of support functions of
  symmetric bodies, `(n - 1)`-dimensional Euclidean Hausdorff section volumes and centroids, their
  isometric bridge to `(ℝ ∙ x)ᗮ`, and `GrunbaumQuestion`, `barycentricSectionCount`,
  `loewnerMinBarycentricSections`, and `BarkerLarmanQuestion`.
* `orthProj`, `IsSphereC1`, `radialSphereExtend`, `sphereGradient`, `IsSphereCriticalPoint`:
  orthogonal projection onto `x^⊥`, `C^1` sphere functions, and Riemannian gradient on `S^{n-1}`.
* `supportContactPoint`, `IsStrictlyConvexBody.contDiffOn_supportFun`,
  `IsStrictlyConvexBody.gradient_supportFun_eq_add_sphereGradient`: Schneider's theorem on `C^1`
  regularity and gradient decomposition of `Convex.supportFun` on `ℝⁿ \ {0}`.

## Source correspondence

* Introduction (`main_2.tex`, lines 59–137): convex bodies, centroids, Questions 1–3, strict
  convexity, and inradius.
* Section 1 (`main_2.tex`, lines 147–157, 184, 276, 290–298): `C^1` functions and Riemannian
  gradient on `S^{n-1}` (Eq. (1)), hyperplanes `H_{t,x}`, and support-function regularity.
-/

public section

open Convex MeasureTheory Metric Set Filter
open TauCeti.PDE (IsSupportingHyperplane isSupportingHyperplane_def isSupportingHyperplane_iff)
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2511_22393

/-! ### Bridges for canonical convex bodies, symmetric convex bodies, and inradius -/

section Bodies

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- A convex body equals the closure of its interior. -/
theorem closure_interior_eq_of_isConvexBody (hK : IsConvexBody K) : closure (interior K) = K := by
  rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior,
    hK.isClosed.closure_eq]

/-- Every centered symmetric convex body in `ℝⁿ` is a convex body. -/
theorem isConvexBody_of_isCenteredSymmetricConvexBody (hK : IsCenteredSymmetricConvexBody K) :
    IsConvexBody K :=
  ⟨hK.convex, isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed, hK.isBounded⟩,
    ⟨0, hK.zero_mem_interior⟩⟩

/-- Negating a centered symmetric convex body leaves it unchanged (`-K = K`). -/
theorem neg_eq_of_isCenteredSymmetricConvexBody
    (hK : IsCenteredSymmetricConvexBody K) : -K = K := by
  ext x
  simp [Set.mem_neg, hK.neg_mem_iff]

/-- A subset `K ⊆ ℝⁿ` is a centered symmetric convex body if and only if it is a convex body
satisfying `-K = K`. -/
theorem isCenteredSymmetricConvexBody_iff_isConvexBody_and_neg_eq :
    IsCenteredSymmetricConvexBody K ↔ IsConvexBody K ∧ -K = K := by
  refine ⟨fun hK ↦ ⟨isConvexBody_of_isCenteredSymmetricConvexBody hK,
      neg_eq_of_isCenteredSymmetricConvexBody hK⟩, fun ⟨hK, hneg⟩ ↦ ?_⟩
  have hmem_neg : ∀ x ∈ K, -x ∈ K := fun x hx ↦ hneg ▸ Set.neg_mem_neg.mpr hx
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K := by
    obtain ⟨p, hp⟩ := hK.nonempty_interior
    have hcomb : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) = 0 := by rw [smul_neg, add_neg_cancel]
    rw [← hcomb]
    exact hK.convex.combo_interior_self_mem_interior hp (hmem_neg p (interior_subset hp))
      (by positivity) (by positivity) (by norm_num)
  exact ⟨hK.convex, hK.isClosed, hK.isBounded, h0_int, hmem_neg⟩

/-- For `n ≥ 1`, every convex body in `ℝⁿ` has strictly positive inradius. -/
theorem inradius_pos_of_isConvexBody (hn : 1 ≤ n) (hK : IsConvexBody K) : 0 < inradius K := by
  let _inst : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
      simp at h0⟩⟩
  have hpos : 0 < inradius (interior K) :=
    inradius_pos_of_isOpen isOpen_interior hK.nonempty_interior
      (hK.isBounded.subset interior_subset)
  have hsub : {r : ℝ | 0 < r ∧ ∃ x ∈ interior K, ball x r ⊆ interior K} ⊆
      {r : ℝ | 0 < r ∧ ∃ x ∈ K, ball x r ⊆ K} := fun r ⟨hr, x, hx, hball⟩ ↦
    ⟨hr, x, interior_subset hx, hball.trans interior_subset⟩
  have hbdd : BddAbove {r : ℝ | 0 < r ∧ ∃ x ∈ K, ball x r ⊆ K} :=
    ⟨Metric.diam K / 2, fun s ⟨_, _, _, hs_sub⟩ ↦ by
      linarith [two_mul_le_diam_of_ball_subset hK.isBounded hs_sub]⟩
  obtain ⟨r, hr_mem, hr_pos⟩ := exists_lt_of_lt_csSup
    (by
      rcases Metric.isOpen_iff.mp isOpen_interior hK.nonempty_interior.some
          hK.nonempty_interior.some_mem with ⟨r₀, hr₀, hball₀⟩
      exact ⟨r₀, hr₀, hK.nonempty_interior.some, hK.nonempty_interior.some_mem, hball₀⟩)
    hpos
  exact hr_pos.trans_le (le_csSup hbdd (hsub hr_mem))

/-- For `n ≥ 1` and `r ≥ 0`, the Euclidean inradius of `closedBall c r` in `ℝⁿ` equals `r`. -/
theorem inradius_closedBall (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    inradius (closedBall c r) = r := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let _inst : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨e, 0, fun h ↦ by simp [h] at he⟩⟩
  have hbdd : BddAbove {s : ℝ | 0 < s ∧ ∃ x ∈ closedBall c r, ball x s ⊆ closedBall c r} :=
    ⟨Metric.diam (closedBall c r) / 2, fun s ⟨_, _, _, hs_sub⟩ ↦ by
      linarith [two_mul_le_diam_of_ball_subset isBounded_closedBall hs_sub]⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hemp : {s : ℝ | 0 < s ∧ ∃ x ∈ closedBall c 0, ball x s ⊆ closedBall c 0} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hs x hx hsub
      have hmem : x + (s / 2) • e ∈ closedBall c 0 := hsub <| by
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity), he,
          mul_one]
        exact half_lt_self hs
      rw [mem_closedBall, dist_le_zero] at hx
      rw [mem_closedBall, hx, dist_le_zero] at hmem
      have h0 : (s / 2) • e = 0 := add_eq_left.mp hmem
      rcases smul_eq_zero.mp h0 with hs0 | he0
      · linarith
      · simp [he0] at he
    rw [inradius_def, hemp, Real.sSup_empty]
  · refine le_antisymm ?_
      (le_csSup hbdd ⟨hr_pos, c, mem_closedBall_self hr, ball_subset_closedBall⟩)
    rcases Set.eq_empty_or_nonempty
        {s : ℝ | 0 < s ∧ ∃ x ∈ closedBall c r, ball x s ⊆ closedBall c r} with hemp | hne
    · rw [inradius_def, hemp, Real.sSup_empty]; exact hr
    · refine csSup_le hne fun s ⟨hs, d, _, hd⟩ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := max (s - ε / 2) 0
      have ht_nonneg : 0 ≤ t := le_max_right _ _
      by_cases hst : s ≤ ε / 2
      · linarith
      · push Not at hst
        have ht_lt : t < s := by
          dsimp only [t]
          rw [max_eq_left (sub_pos.mpr hst).le]
          exact sub_lt_self s (half_pos hε)
        have h1 : d + t • e ∈ closedBall c r := hd <| by
          rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_nonneg, he, mul_one]
          exact ht_lt
        have h2 : d - t • e ∈ closedBall c r := hd <| by
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg ht_nonneg, he, mul_one]
          exact ht_lt
        have hvec : (d + t • e) - (d - t • e) = (2 * t) • e := by rw [two_mul, add_smul]; abel
        have hdiff : 2 * t = dist (d + t • e) (d - t • e) := by
          rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
        have htri : dist (d + t • e) (d - t • e) ≤ r + r :=
          (dist_triangle (d + t • e) c (d - t • e)).trans
            (add_le_add (mem_closedBall.mp h1) (mem_closedBall'.mp h2))
        have ht_ge : s - ε / 2 ≤ t := le_max_left _ _
        linarith

/-- If `K ⊆ ℝⁿ` is a centered symmetric convex body and `t < inradius K`, then `closedBall 0 t`
is contained in `interior K`. -/
theorem closedBall_zero_subset_interior_of_lt_inradius (hK : IsCenteredSymmetricConvexBody K)
    {t : ℝ} (ht : t < inradius K) : closedBall (0 : EuclideanSpace ℝ (Fin n)) t ⊆ interior K := by
  by_cases ht0 : t < 0
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz
    linarith [norm_nonneg z]
  · push Not at ht0
    have hinr_pos : 0 < inradius K := lt_of_le_of_lt ht0 ht
    have hS_ne : {r : ℝ | 0 < r ∧ ∃ x ∈ K, ball x r ⊆ K}.Nonempty := by
      by_contra! hemp
      rw [inradius_def, hemp, Real.sSup_empty] at hinr_pos
      exact lt_irrefl 0 hinr_pos
    have hS_bdd : BddAbove {r : ℝ | 0 < r ∧ ∃ x ∈ K, ball x r ⊆ K} := by
      by_contra hnot
      rw [inradius_def, Real.sSup_of_not_bddAbove hnot] at hinr_pos
      exact lt_irrefl 0 hinr_pos
    obtain ⟨r, ⟨-, c, -, hball⟩, htr⟩ := (lt_csSup_iff hS_bdd hS_ne).mp ht
    have h0r : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K := fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz
      have hcz1 : c + z ∈ K := hball (by rwa [mem_ball, dist_self_add_left])
      have hcz2 : z - c ∈ K := by
        have hcmz : c - z ∈ K :=
          hball (by rwa [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg])
        simpa using hK.neg_mem hcmz
      have hmid : (1 / 2 : ℝ) • (c + z) + (1 / 2 : ℝ) • (z - c) = z := by
        calc (1 / 2 : ℝ) • (c + z) + (1 / 2 : ℝ) • (z - c)
            = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z := by rw [smul_add, smul_sub]; abel
          _ = z := by rw [← add_smul]; norm_num
      rw [← hmid]
      exact hK.convex hcz1 hcz2 (by positivity) (by positivity) (by norm_num)
    exact (closedBall_subset_ball htr).trans (isOpen_ball.subset_interior_iff.mpr h0r)

end Bodies

/-! ### Hyperplanes, support function, supporting hyperplanes, and strict convexity -/

section Support

variable {n : ℕ} {L H : Set (EuclideanSpace ℝ (Fin n))}

/-- The level-set hyperplane `{y ∈ ℝⁿ : ⟪x, y⟫ = t}` orthogonal to `x` at parameter `t`,
aliasing `InnerProductSpace.hyperplane x t`. -/
public noncomputable abbrev hyperplane {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  PaperLib.InnerProductSpace.hyperplane x t
/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplane t x = {y | ⟪x, y⟫ = t} :=
  PaperLib.InnerProductSpace.hyperplane_def x t
/-- Membership in `hyperplane t x`. -/
theorem mem_hyperplane_iff {t : ℝ} {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ hyperplane t x ↔ ⟪x, y⟫ = t :=
  PaperLib.InnerProductSpace.mem_hyperplane_iff
/-- Membership in `hyperplane t x` written with `y` in the first inner-product slot. -/
theorem mem_hyperplane_iff_inner_right {t : ℝ} {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ hyperplane t x ↔ ⟪y, x⟫ = t := by rw [mem_hyperplane_iff, real_inner_comm]
/-- Pointwise negation of `hyperplane t x` negates the normal vector. -/
@[simp]
theorem neg_hyperplane (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -hyperplane t x = hyperplane t (-x) := by
  ext y; rw [Set.mem_neg, mem_hyperplane_iff, mem_hyperplane_iff, inner_neg_left, inner_neg_right]
/-- Simultaneous negation of `t` and `x` leaves `hyperplane t x` invariant. -/
@[simp]
theorem hyperplane_neg_neg (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplane (-t) (-x) = hyperplane t x := by
  ext y; rw [mem_hyperplane_iff, mem_hyperplane_iff, inner_neg_left, neg_inj]
/-- Every `hyperplane t x` is closed. -/
theorem isClosed_hyperplane (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : IsClosed (hyperplane t x) :=
  PaperLib.InnerProductSpace.isClosed_hyperplane x t
/-- Every `hyperplane t x` is Borel measurable. -/
theorem measurableSet_hyperplane (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (hyperplane t x) := (isClosed_hyperplane t x).measurableSet
/-- Every `hyperplane t x` is convex. -/
theorem convex_hyperplane (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (hyperplane t x) :=
  PaperLib.InnerProductSpace.convex_hyperplane x t

/-- A subset `H ⊆ ℝⁿ` is an affine hyperplane (`Geometry.IsAffineHyperplane H`), i.e., a level
set of a nonzero linear functional (equivalently, the underlying set of a nonempty affine subspace
whose direction is a coatom of `ℝⁿ`). -/
public abbrev IsAffineHyperplane {n : ℕ} (H : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  PaperLib.Geometry.IsAffineHyperplane H
/-- Affine-subspace characterization of `IsAffineHyperplane`. -/
theorem isAffineHyperplane_def (H : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineHyperplane H = ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
      (A : Set (EuclideanSpace ℝ (Fin n))) = H ∧
        (A : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧ IsCoatom A.direction := by
  refine propext ?_
  dsimp only [IsAffineHyperplane]
  rw [PaperLib.Geometry.isAffineHyperplane_iff_exists_affineSubspace_isCoatom]
  exact ⟨fun ⟨A, hne, hco, hEq⟩ ↦ ⟨A, hEq.symm, hne, hco⟩,
    fun ⟨A, hEq, hne, hco⟩ ↦ ⟨A, hne, hco, hEq.symm⟩⟩

/-- For any nonzero vector `u`, `hyperplane t u` is an affine hyperplane. -/
theorem isAffineHyperplane_hyperplane (t : ℝ) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    IsAffineHyperplane (hyperplane t u) := by
  refine PaperLib.Geometry.isAffineHyperplane_iff.mpr
    ⟨innerₛₗ ℝ u, t, fun h0 ↦ ?_, hyperplane_def t u⟩
  have hu0 : ⟪u, u⟫ = 0 := LinearMap.congr_fun h0 u
  rw [real_inner_self_eq_norm_sq] at hu0
  exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hu0))

/-- `H ⊆ ℝⁿ` is an affine hyperplane iff `H = hyperplane t x` for some `x ∈ S^{n-1}` and `t ∈ ℝ`. -/
theorem isAffineHyperplane_iff_exists_unit :
    IsAffineHyperplane H ↔
      ∃ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ t : ℝ, H = hyperplane t x := by
  constructor
  · intro hH
    obtain ⟨f, c, hf_ne, rfl⟩ := PaperLib.Geometry.isAffineHyperplane_iff.mp hH
    let u : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f.toContinuousLinearMap
    have hfu : ∀ y : EuclideanSpace ℝ (Fin n), ⟪u, y⟫ = f y := fun y ↦ by simp [u]
    have hu_ne : u ≠ 0 := fun hu0 ↦ hf_ne <| LinearMap.ext fun y ↦ by
      rw [← hfu y, hu0, inner_zero_left, LinearMap.zero_apply]
    have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
    let v : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_norm]
    refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩, ‖u‖⁻¹ * c, ?_⟩
    ext y
    change f y = c ↔ y ∈ hyperplane (‖u‖⁻¹ * c) v
    rw [mem_hyperplane_iff, ← hfu y]
    simp only [v, inner_smul_left, RCLike.conj_to_real, mul_eq_mul_left_iff, inv_eq_zero, hu_norm,
      or_false]
  · rintro ⟨x, t, rfl⟩
    have hx_norm := mem_sphere_zero_iff_norm.mp x.2
    exact isAffineHyperplane_hyperplane t (fun h0 ↦ by simp [h0] at hx_norm)

/-- Pointwise negation preserves affine hyperplanes. -/
theorem IsAffineHyperplane.neg (hH : IsAffineHyperplane H) : IsAffineHyperplane (-H) := by
  obtain ⟨x, t, rfl⟩ := isAffineHyperplane_iff_exists_unit.mp hH
  rw [neg_hyperplane]; exact isAffineHyperplane_iff_exists_unit.mpr ⟨-x, t, rfl⟩

/-- For `u ≠ 0`, a convex body `L` attains `supportFun L u` at a boundary point `y ∈ ∂L`. -/
theorem exists_mem_frontier_inner_eq_supportFun (hL : IsConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∃ y ∈ frontier L, ⟪u, y⟫ = supportFun L u := by
  obtain ⟨y, hyL, hy_eq⟩ := exists_mem_inner_eq_supportFun hL.isCompact hL.nonempty u
  refine ⟨y, ⟨subset_closure hyL, fun hy_int ↦ ?_⟩, by rw [real_inner_comm]; exact hy_eq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z : EuclideanSpace ℝ (Fin n) := y + (ε / (2 * ‖u‖)) • u
  have hz_mem : z ∈ L := hball <| by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hu_pos.ne']
    exact half_lt_self hε
  have hz_le := inner_le_supportFun hL.isBounded hz_mem u
  have hz_gt : supportFun L u < ⟪z, u⟫ := by
    rw [← hy_eq]
    simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hpos : 0 < (ε / (2 * ‖u‖)) * ‖u‖ ^ 2 := by positivity
    linarith
  exact hz_le.not_gt hz_gt

/-- The support function of a convex body is globally continuous on `ℝⁿ`. -/
theorem continuous_supportFun (hL : IsConvexBody L) : Continuous (supportFun L) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hL.isBounded
  let C : NNReal := ⟨max M 0, le_max_right _ _⟩
  refine (lipschitzWith_iff_dist_le_mul (K := C)).mpr (fun u v ↦ ?_) |>.continuous
  have hbound : ∀ a b : EuclideanSpace ℝ (Fin n),
      supportFun L a - supportFun L b ≤ (C : ℝ) * ‖a - b‖ := fun a b ↦ by
    have h1 : supportFun L a ≤ supportFun L (a - b) + supportFun L b := by
      simpa [sub_add_cancel] using supportFun_add_le hL.nonempty hL.isBounded (a - b) b
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_inner_eq_supportFun hL.isCompact hL.nonempty (a - b)
    have h2 : supportFun L (a - b) ≤ (C : ℝ) * ‖a - b‖ := by
      rw [← hy_eq]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (norm_nonneg _))
    linarith
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨hbound u v, norm_sub_rev u v ▸ hbound v u⟩

/-- For a centered symmetric convex body `L`, `supportFun L` is an even function. -/
theorem supportFun_neg_of_symm (hL : IsCenteredSymmetricConvexBody L)
    (u : EuclideanSpace ℝ (Fin n)) : supportFun L (-u) = supportFun L u := by
  rw [← Convex.supportFun_neg L u, neg_eq_of_isCenteredSymmetricConvexBody hL]

/-- For a centered symmetric convex body `L` and `u ≠ 0`, `supportFun L u > 0`. -/
theorem supportFun_pos_of_symm (hL : IsCenteredSymmetricConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) : 0 < supportFun L u := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL.zero_mem_interior)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z : EuclideanSpace ℝ (Fin n) := (ε / (2 * ‖u‖)) • u
  have hz_mem : z ∈ L := hball <| by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hu_pos.ne']
    exact half_lt_self hε
  have hz_pos : 0 < ⟪z, u⟫ := by
    simp only [z, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
  exact hz_pos.trans_le (inner_le_supportFun hL.isBounded hz_mem u)

/-- Every supporting hyperplane is an affine hyperplane. -/
theorem isAffineHyperplane_of_isSupportingHyperplane (hH : IsSupportingHyperplane L H) :
    IsAffineHyperplane H := by
  obtain ⟨u, t, hu, rfl, -, -⟩ := (isSupportingHyperplane_iff L H).mp hH
  exact isAffineHyperplane_hyperplane t hu

/-- A supporting hyperplane of `L` is disjoint from `interior L`. -/
theorem disjoint_interior_of_isSupportingHyperplane (hH : IsSupportingHyperplane L H) :
    Disjoint (interior L) H := by
  obtain ⟨u, t, hu, rfl, hle, -⟩ := (isSupportingHyperplane_iff L H).mp hH
  refine disjoint_left.mpr fun y hy_int hy_H ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z : EuclideanSpace ℝ (Fin n) := y + (ε / (2 * ‖u‖)) • u
  have hz_mem : z ∈ L := hball <| by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hu_pos.ne']
    exact half_lt_self hε
  have hz_le := hle z hz_mem
  have hy_eq : ⟪u, y⟫ = t := hy_H
  have hz_gt : t < ⟪u, z⟫ := by
    simp only [z, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hy_eq]
    have hpos : 0 < (ε / (2 * ‖u‖)) * ‖u‖ ^ 2 := by positivity
    linarith
  exact hz_le.not_gt hz_gt

/-- For any supporting hyperplane `H` of `L`, `L ∩ H ⊆ frontier L ∩ H`. -/
theorem inter_subset_frontier_inter_of_isSupportingHyperplane (hH : IsSupportingHyperplane L H) :
    L ∩ H ⊆ frontier L ∩ H :=
  fun _ ⟨hyL, hyH⟩ ↦
    ⟨⟨subset_closure hyL,
      disjoint_right.mp (disjoint_interior_of_isSupportingHyperplane hH) hyH⟩, hyH⟩

/-- For any closed set `L` and supporting hyperplane `H` of `L`, `L ∩ H = frontier L ∩ H`. -/
theorem inter_eq_frontier_inter_of_isSupportingHyperplane (hH : IsSupportingHyperplane L H)
    (hL : IsClosed L) : L ∩ H = frontier L ∩ H :=
  Subset.antisymm (inter_subset_frontier_inter_of_isSupportingHyperplane hH)
    fun _ ⟨hyF, hyH⟩ ↦ ⟨hL.frontier_subset hyF, hyH⟩

/-- For any convex body `L` and `u ≠ 0`, `hyperplane (supportFun L u) u` supports `L`. -/
theorem isSupportingHyperplane_hyperplane_supportFun (hL : IsConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    IsSupportingHyperplane L (hyperplane (supportFun L u) u) := by
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_inner_eq_supportFun hL.isCompact hL.nonempty u
  exact (isSupportingHyperplane_iff _ _).mpr
    ⟨u, supportFun L u, hu, hyperplane_def _ _,
      (fun _ hz ↦ by rw [real_inner_comm]; exact inner_le_supportFun hL.isBounded hz u),
      ⟨y, hy, by rw [mem_hyperplane_iff, real_inner_comm]; exact hy_eq⟩⟩

/-- For a convex body `L`, the supporting hyperplanes of `L` are `hyperplane (supportFun L x) x`
for `x ∈ S^{n-1}`. -/
theorem isSupportingHyperplane_iff_exists_sphere (hL : IsConvexBody L) :
    IsSupportingHyperplane L H ↔
      ∃ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        H = hyperplane (supportFun L x) (x : EuclideanSpace ℝ (Fin n)) := by
  constructor
  · intro hH
    obtain ⟨u, t, hu, rfl, hle, ⟨y₀, hy₀L, hy₀H⟩⟩ := (isSupportingHyperplane_iff L H).mp hH
    have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    let x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖u‖⁻¹ • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hu_norm]⟩
    have hy₀_eq : ⟪y₀, u⟫ = t := by rw [real_inner_comm]; exact hy₀H
    have ht_eq : supportFun L u = t := le_antisymm
      ((supportFun_le_iff hL.nonempty hL.isBounded).mpr fun y hy ↦ by
        rw [real_inner_comm]; exact hle y hy)
      (hy₀_eq ▸ inner_le_supportFun hL.isBounded hy₀L u)
    refine ⟨x, ?_⟩
    ext y
    have hx_sup : supportFun L x = ‖u‖⁻¹ * t := by
      simpa [x, ht_eq] using
        supportFun_smul_of_nonneg hL.nonempty hL.isBounded u (inv_nonneg.mpr (norm_nonneg u))
    rw [mem_ofPred_eq, mem_hyperplane_iff, hx_sup]
    simp only [x, inner_smul_left, RCLike.conj_to_real, mul_eq_mul_left_iff, inv_eq_zero, hu_norm,
      or_false]
  · rintro ⟨x, rfl⟩
    have hx_norm := mem_sphere_zero_iff_norm.mp x.2
    exact isSupportingHyperplane_hyperplane_supportFun hL (fun h0 ↦ by simp [h0] at hx_norm)

/-- For a convex body `L`, `x ↦ hyperplane (supportFun L x) x` on `S^{n-1}` is injective. -/
theorem hyperplane_supportFun_inj (hL : IsConvexBody L)
    {x₁ x₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hH : hyperplane (supportFun L x₁) (x₁ : EuclideanSpace ℝ (Fin n)) =
      hyperplane (supportFun L x₂) (x₂ : EuclideanSpace ℝ (Fin n))) : x₁ = x₂ := by
  obtain ⟨p, hp⟩ := hL.nonempty_interior
  have hx₁_norm : ‖(x₁ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x₁.2
  have hx₂_norm : ‖(x₂ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x₂.2
  have hpos : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < supportFun L x - ⟪(x : EuclideanSpace ℝ (Fin n)), p⟫ := fun x ↦ by
    have hx1 := mem_sphere_zero_iff_norm.mp x.2
    have hx_ne : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    have hne : ⟪(x : EuclideanSpace ℝ (Fin n)), p⟫ ≠ supportFun L x := fun heq ↦
      disjoint_left.mp
        (disjoint_interior_of_isSupportingHyperplane
          (isSupportingHyperplane_hyperplane_supportFun hL hx_ne))
        hp (mem_hyperplane_iff.mpr heq)
    have hle : ⟪(x : EuclideanSpace ℝ (Fin n)), p⟫ ≤ supportFun L x :=
      (real_inner_comm _ _).trans_le (inner_le_supportFun hL.isBounded (interior_subset hp) x)
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  set c₁ : ℝ := supportFun L x₁ - ⟪(x₁ : EuclideanSpace ℝ (Fin n)), p⟫ with hc₁_def
  set c₂ : ℝ := supportFun L x₂ - ⟪(x₂ : EuclideanSpace ℝ (Fin n)), p⟫ with hc₂_def
  have hc₁ : 0 < c₁ := hpos x₁
  have hc₂ : 0 < c₂ := hpos x₂
  have hy₁ : p + c₁ • (x₁ : EuclideanSpace ℝ (Fin n)) ∈
      hyperplane (supportFun L x₂) (x₂ : EuclideanSpace ℝ (Fin n)) := by
    rw [← hH, mem_hyperplane_iff, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hx₁_norm]; simp [hc₁_def]
  have hy₂ : p + c₂ • (x₂ : EuclideanSpace ℝ (Fin n)) ∈
      hyperplane (supportFun L x₁) (x₁ : EuclideanSpace ℝ (Fin n)) := by
    rw [hH, mem_hyperplane_iff, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hx₂_norm]; simp [hc₂_def]
  rw [mem_hyperplane_iff, inner_add_right, inner_smul_right] at hy₁ hy₂
  set s : ℝ := ⟪(x₁ : EuclideanSpace ℝ (Fin n)), (x₂ : EuclideanSpace ℝ (Fin n))⟫ with hs_def
  rw [real_inner_comm (x₁ : EuclideanSpace ℝ (Fin n)) x₂, ← hs_def] at hy₁
  have hs1 : c₁ * s = c₂ := by linarith [hy₁, hc₂_def]
  have hs2 : c₂ * s = c₁ := by linarith [hy₂, hc₁_def]
  have hs_eq : s = 1 := by nlinarith
  have hsq : ‖(x₁ : EuclideanSpace ℝ (Fin n)) - (x₂ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hx₁_norm, hx₂_norm, ← hs_def]; linarith
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))

/-- Pointwise negation preserves supporting hyperplanes of a centered symmetric convex body. -/
theorem isSupportingHyperplane_neg_of_symm (hL : IsCenteredSymmetricConvexBody L)
    (hH : IsSupportingHyperplane L H) : IsSupportingHyperplane L (-H) := by
  have hLb := isConvexBody_of_isCenteredSymmetricConvexBody hL
  obtain ⟨x, rfl⟩ := (isSupportingHyperplane_iff_exists_sphere hLb).mp hH
  rw [neg_hyperplane]
  exact (isSupportingHyperplane_iff_exists_sphere hLb).mpr
    ⟨-x, by simp [supportFun_neg_of_symm hL]⟩

/-- A convex body `L ⊆ ℝⁿ` is strictly convex if every supporting hyperplane meets `∂L` in a
unique point. -/
def IsStrictlyConvexBody {n : ℕ} (L : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsConvexBody L ∧ ∀ H, IsSupportingHyperplane L H → ∃! x, x ∈ frontier L ∩ H
/-- Definitional unfolding of `IsStrictlyConvexBody`. -/
theorem isStrictlyConvexBody_def (L : Set (EuclideanSpace ℝ (Fin n))) :
    IsStrictlyConvexBody L =
      (IsConvexBody L ∧ ∀ H, IsSupportingHyperplane L H → ∃! x, x ∈ frontier L ∩ H) := by rfl
/-- Characterization of `IsStrictlyConvexBody`. -/
@[simp, grind =]
theorem isStrictlyConvexBody_iff :
    IsStrictlyConvexBody L ↔
      IsConvexBody L ∧ ∀ H, IsSupportingHyperplane L H → ∃! x, x ∈ frontier L ∩ H := by rfl
/-- Every strictly convex body is a convex body. -/
theorem IsStrictlyConvexBody.isConvexBody (hL : IsStrictlyConvexBody L) : IsConvexBody L := hL.1

/-- A set `L ⊆ ℝⁿ` is a strictly convex body (each supporting hyperplane meets `∂L` in a single
point) if and only if `L` is a convex body satisfying `StrictConvex ℝ L`. -/
theorem isStrictlyConvexBody_iff_strictConvex :
    IsStrictlyConvexBody L ↔ IsConvexBody L ∧ StrictConvex ℝ L := by
  constructor
  · rintro ⟨hL, huniq⟩
    refine ⟨hL, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    by_contra hz_not_int
    let z : EuclideanSpace ℝ (Fin n) := a • x + b • y
    have hzL : z ∈ L := hL.convex hx hy ha.le hb.le hab
    obtain ⟨f, hf_ne, hf_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hL.convex hz_not_int hL.nonempty_interior
    let u : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
    have hu_ne : u ≠ 0 := fun hu0 ↦
      hf_ne (by simpa [u] using congrArg (InnerProductSpace.toDual ℝ _) hu0)
    have hfu : ∀ w : EuclideanSpace ℝ (Fin n), ⟪u, w⟫ = f w := fun w ↦ by simp [u]
    let t : ℝ := ⟪u, z⟫
    have hsupp : IsSupportingHyperplane L (hyperplane t u) :=
      (isSupportingHyperplane_iff _ _).mpr
        ⟨u, t, hu_ne, hyperplane_def t u,
          (fun w hw ↦ by rw [hfu w]; exact (hf_le w hw).trans_eq (hfu z).symm),
          ⟨z, hzL, mem_hyperplane_iff.mpr rfl⟩⟩
    have hux : ⟪u, x⟫ ≤ t := by rw [hfu x]; exact (hf_le x hx).trans_eq (hfu z).symm
    have huy : ⟪u, y⟫ ≤ t := by rw [hfu y]; exact (hf_le y hy).trans_eq (hfu z).symm
    have hcomb : a * ⟪u, x⟫ + b * ⟪u, y⟫ = (a + b) * t := by
      rw [hab, one_mul, ← inner_smul_right, ← inner_smul_right, ← inner_add_right]
    have hinter := inter_eq_frontier_inter_of_isSupportingHyperplane hsupp hL.isClosed
    have hxF : x ∈ frontier L ∩ hyperplane t u :=
      hinter ▸ ⟨hx, by rw [mem_hyperplane_iff]; nlinarith⟩
    have hyF : y ∈ frontier L ∩ hyperplane t u :=
      hinter ▸ ⟨hy, by rw [mem_hyperplane_iff]; nlinarith⟩
    exact hxy ((huniq _ hsupp).unique hxF hyF)
  · rintro ⟨hL, hsc⟩
    refine ⟨hL, fun H hH ↦ ?_⟩
    have hinter := inter_eq_frontier_inter_of_isSupportingHyperplane hH hL.isClosed
    have hdisj := disjoint_interior_of_isSupportingHyperplane hH
    obtain ⟨u, t, -, rfl, -, ⟨p, hp⟩⟩ := (isSupportingHyperplane_iff L H).mp hH
    rw [← hyperplane_def t u] at hinter hdisj hp ⊢
    refine ⟨p, hinter ▸ hp, fun q hq ↦ ?_⟩
    by_contra hqp
    have hq' : q ∈ L ∩ hyperplane t u := hinter.symm ▸ hq
    have hm_int : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p ∈ interior L :=
      hsc hq'.1 hp.1 hqp (by positivity) (by positivity) (by norm_num)
    have hm_H : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p ∈ hyperplane t u :=
      convex_hyperplane t u hq'.2 hp.2 (by positivity) (by positivity) (by norm_num)
    exact disjoint_left.mp hdisj hm_int hm_H

/-- Every closed Euclidean ball of strictly positive radius is a strictly convex body. -/
theorem isStrictlyConvexBody_closedBall (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsStrictlyConvexBody (closedBall c r) :=
  isStrictlyConvexBody_iff_strictConvex.mpr
    ⟨isConvexBody_closedBall c hr, strictConvex_closedBall ℝ c r⟩

end Support

/-! ### Volumes, centroids, coordinate hyperplane bridge, and background questions -/

section Centroids

variable {n : ℕ} {K H S : Set (EuclideanSpace ℝ (Fin n))}

/-- The `(n - 1)`-dimensional Euclidean Hausdorff volume `vol_{n-1}(S)` of `S ⊆ ℝⁿ`. -/
noncomputable def sectionVolume {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (μHE[n - 1]).real S
/-- Definitional unfolding of `sectionVolume`. -/
theorem sectionVolume_def (S : Set (EuclideanSpace ℝ (Fin n))) :
    sectionVolume S = (μHE[n - 1]).real S := by rfl
/-- The centroid `c(K ∩ H) = vol_{n-1}(K ∩ H)⁻¹ • ∫_{K ∩ H} x dμHE[n - 1]` of `K ∩ H`. -/
noncomputable def sectionCentroid {n : ℕ} (K H : Set (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) := (sectionVolume (K ∩ H))⁻¹ • ∫ x in K ∩ H, x ∂μHE[n - 1]
/-- Definitional unfolding of `sectionCentroid`. -/
theorem sectionCentroid_def (K H : Set (EuclideanSpace ℝ (Fin n))) :
    sectionCentroid K H = (sectionVolume (K ∩ H))⁻¹ • ∫ x in K ∩ H, x ∂μHE[n - 1] := by rfl

private def hyperplaneSliceEmbed (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (w : (ℝ ∙ x)ᗮ) : EuclideanSpace ℝ (Fin n) := (w : EuclideanSpace ℝ (Fin n)) + t • x
private theorem isometry_hyperplaneSliceEmbed (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Isometry (hyperplaneSliceEmbed t x) :=
  Isometry.of_dist_eq fun _ _ ↦ by simp [hyperplaneSliceEmbed, dist_add_right, Subtype.dist_eq]

private theorem range_hyperplaneSliceEmbed (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    range (hyperplaneSliceEmbed t x) = hyperplane t x := by
  ext y; constructor
  · rintro ⟨w, rfl⟩
    have hw : ⟪x, (w : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    rw [mem_hyperplane_iff, hyperplaneSliceEmbed, inner_add_right, hw, inner_smul_right,
      real_inner_self_eq_norm_sq, hx]; ring
  · intro hy; rw [mem_hyperplane_iff] at hy
    refine ⟨⟨y - t • x, ?_⟩, by simp [hyperplaneSliceEmbed]⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hy,
      inner_smul_right, real_inner_self_eq_norm_sq, hx]; ring

private theorem volume_orthogonal_eq_euclideanHausdorffMeasure
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) : (volume : Measure (ℝ ∙ x)ᗮ) = μHE[n - 1] := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hsum := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx_ne, finrank_euclideanSpace_fin] at hsum
  have hrank : Module.finrank ℝ (ℝ ∙ x)ᗮ = n - 1 := by omega
  rw [← hrank, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- Pushing forward Lebesgue measure on `(ℝ ∙ x)ᗮ` (`‖x‖ = 1`) under `w ↦ w + t • x` yields
`(μHE[n - 1]).restrict (hyperplane t x)`. -/
theorem map_hyperplaneSlice_volume_eq (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    Measure.map (fun w : (ℝ ∙ x)ᗮ ↦ (w : EuclideanSpace ℝ (Fin n)) + t • x) volume =
      (μHE[n - 1]).restrict (hyperplane t x) := by
  change Measure.map (hyperplaneSliceEmbed t x) volume = (μHE[n - 1]).restrict (hyperplane t x)
  rw [volume_orthogonal_eq_euclideanHausdorffMeasure hx,
    (isometry_hyperplaneSliceEmbed t x).map_euclideanHausdorffMeasure,
    range_hyperplaneSliceEmbed t hx]
/-- For `‖x‖ = 1`, `sectionVolume (K ∩ hyperplane t x)` equals the Lebesgue volume of
`{w ∈ (ℝ ∙ x)ᗮ | w + t • x ∈ K}`. -/
theorem sectionVolume_inter_hyperplane_eq (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    sectionVolume (K ∩ hyperplane t x) =
      volume.real {w : (ℝ ∙ x)ᗮ | (w : EuclideanSpace ℝ (Fin n)) + t • x ∈ K} := by
  have hmeas : μHE[n - 1] (K ∩ hyperplane t x) =
      volume {w : (ℝ ∙ x)ᗮ | (w : EuclideanSpace ℝ (Fin n)) + t • x ∈ K} := by
    rw [← range_hyperplaneSliceEmbed t hx,
      ← (isometry_hyperplaneSliceEmbed t x).euclideanHausdorffMeasure_preimage,
      volume_orthogonal_eq_euclideanHausdorffMeasure hx]; rfl
  simp only [sectionVolume, measureReal_def, hmeas]
/-- Integrating `f` over `K ∩ hyperplane t x` (`‖x‖ = 1`) w.r.t. `μHE[n - 1]` coincides with
integrating `w ↦ f (w + t • x)` over `{w ∈ (ℝ ∙ x)ᗮ | w + t • x ∈ K}`. -/
theorem setIntegral_inter_hyperplane_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ z in K ∩ hyperplane t x, f z ∂μHE[n - 1] =
      ∫ w in {w : (ℝ ∙ x)ᗮ | (w : EuclideanSpace ℝ (Fin n)) + t • x ∈ K},
        f ((w : EuclideanSpace ℝ (Fin n)) + t • x) := by
  have hemb : MeasurableEmbedding (hyperplaneSliceEmbed t x) :=
    (isometry_hyperplaneSliceEmbed t x).isClosedEmbedding.measurableEmbedding
  rw [← Measure.restrict_restrict' (measurableSet_hyperplane t x),
    ← map_hyperplaneSlice_volume_eq t hx]
  exact hemb.setIntegral_map f K

/-- For a convex body `K` and `‖x‖ = 1`, `⟪x, ∫_{K ∩ hyperplane t x} z⟫` equals
`t * sectionVolume (K ∩ hyperplane t x)`. -/
theorem inner_setIntegral_id_inter_hyperplane (hK : IsConvexBody K) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ⟪x, ∫ z in K ∩ hyperplane t x, z ∂μHE[n - 1]⟫ = t * sectionVolume (K ∩ hyperplane t x) := by
  let U : Set (ℝ ∙ x)ᗮ := {w : (ℝ ∙ x)ᗮ | (w : EuclideanSpace ℝ (Fin n)) + t • x ∈ K}
  have hU_compact : IsCompact U := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage (continuous_subtype_val.add continuous_const),
      (isometry_hyperplaneSliceEmbed t x).antilipschitzWith.isBounded_preimage hK.isBounded⟩
  have hint : IntegrableOn (fun w : (ℝ ∙ x)ᗮ ↦ (w : EuclideanSpace ℝ (Fin n)) + t • x) U volume :=
    (continuous_subtype_val.add continuous_const).continuousOn.integrableOn_compact hU_compact
  rw [setIntegral_inter_hyperplane_eq K t hx (fun z ↦ z), sectionVolume_inter_hyperplane_eq K t hx]
  change (innerSL ℝ x) (∫ w in U, ((w : EuclideanSpace ℝ (Fin n)) + t • x)) = t * volume.real U
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  have hconst : ∀ w : (ℝ ∙ x)ᗮ,
      (innerSL ℝ x) ((w : EuclideanSpace ℝ (Fin n)) + t • x) = t := fun w ↦ by
    have hw : ⟪x, (w : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    simp [inner_add_right, hw, inner_smul_right, hx]
  simp_rw [hconst]; rw [setIntegral_const, smul_eq_mul, mul_comm]
/-- For `‖x‖ = 1` and `sectionVolume (K ∩ hyperplane t x) ≠ 0`,
`⟪x, sectionCentroid K (hyperplane t x)⟫ = t`. -/
theorem inner_sectionCentroid_hyperplane (hK : IsConvexBody K) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hvol : sectionVolume (K ∩ hyperplane t x) ≠ 0) :
    ⟪x, sectionCentroid K (hyperplane t x)⟫ = t := by
  rw [sectionCentroid, inner_smul_right, inner_setIntegral_id_inter_hyperplane hK t hx,
    mul_comm t, inv_mul_cancel_left₀ hvol]
/-- When `sectionVolume (K ∩ hyperplane t x) ≠ 0`, the section centroid lies on `hyperplane t x`. -/
theorem sectionCentroid_mem_hyperplane (hK : IsConvexBody K) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hvol : sectionVolume (K ∩ hyperplane t x) ≠ 0) :
    sectionCentroid K (hyperplane t x) ∈ hyperplane t x :=
  mem_hyperplane_iff.mpr (inner_sectionCentroid_hyperplane hK t hx hvol)
/-- If `hyperplane t x` (`‖x‖ = 1`) meets `interior K`, then `sectionVolume (K ∩ hyperplane t x)`
is strictly positive. -/
theorem sectionVolume_pos_of_inter_interior_nonempty (hK : IsConvexBody K) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hne : (interior K ∩ hyperplane t x).Nonempty) :
    0 < sectionVolume (K ∩ hyperplane t x) := by
  obtain ⟨z, hz_int, hz_hyp⟩ := hne; rw [sectionVolume_inter_hyperplane_eq K t hx]
  have hpos : 0 < volume {w : (ℝ ∙ x)ᗮ | (w : EuclideanSpace ℝ (Fin n)) + t • x ∈ K} :=
    TauCeti.volume_hyperplaneSection_pos x hx ⟨z, hz_int, mem_hyperplane_iff.mp hz_hyp⟩
  exact ENNReal.toReal_pos hpos.ne' (hK.isBounded.volume_hyperplaneSection_lt_top x t).ne

/-- Negation commutes with `Convex.centroid`. -/
theorem centroid_neg (K : Set (EuclideanSpace ℝ (Fin n))) :
    centroid (-K) = -centroid K := by
  let g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun c x ↦ (smul_neg c x).symm
      norm_map' := norm_neg }
  have hneg_img : g '' K = -K := by
    ext x
    simp only [g, mem_image, Set.mem_neg, LinearIsometryEquiv.coe_mk]
    change (∃ y ∈ K, -y = x) ↔ -x ∈ K
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  rw [← hneg_img, centroid_image_linearIsometryEquiv]
  rfl

/-- The centroid of a centered symmetric convex body is the origin. -/
theorem centroid_eq_zero_of_isCenteredSymmetricConvexBody
    (hK : IsCenteredSymmetricConvexBody K) : centroid K = 0 := by
  have h := centroid_neg K
  rw [neg_eq_of_isCenteredSymmetricConvexBody hK] at h
  have h2 : (2 : ℝ) • centroid K = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Pointwise negation preserves `(n - 1)`-dimensional Euclidean Hausdorff volume. -/
@[simp]
theorem sectionVolume_neg (S : Set (EuclideanSpace ℝ (Fin n))) :
    sectionVolume (-S) = sectionVolume S := by
  have hmp :=
    (IsometryEquiv.neg (EuclideanSpace ℝ (Fin n))).measurePreserving_euclideanHausdorffMeasure
      (n - 1)
  have hemb := (IsometryEquiv.neg (EuclideanSpace ℝ (Fin n))).toHomeomorph.measurableEmbedding
  simp only [sectionVolume, measureReal_def]; congr 1; exact hmp.measure_preimage_emb hemb S
/-- Pointwise negation of both `K` and `H` negates `sectionCentroid K H`. -/
@[simp]
theorem sectionCentroid_neg (K H : Set (EuclideanSpace ℝ (Fin n))) :
    sectionCentroid (-K) (-H) = -sectionCentroid K H := by
  have hinter : (-K) ∩ (-H) = -(K ∩ H) := by ext x; simp [Set.mem_neg]
  let e := IsometryEquiv.neg (EuclideanSpace ℝ (Fin n))
  have hmp := e.measurePreserving_euclideanHausdorffMeasure (n - 1)
  have hemb := e.toHomeomorph.measurableEmbedding
  have hint : ∫ x in -(K ∩ H), x ∂μHE[n - 1] = -∫ y in K ∩ H, y ∂μHE[n - 1] := by
    have hpre : -(K ∩ H) = e ⁻¹' (K ∩ H) := rfl
    have h := hmp.setIntegral_preimage_emb hemb (fun y : EuclideanSpace ℝ (Fin n) ↦ -y) (K ∩ H)
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ -e x) = fun x ↦ x := by ext x; simp [e]
    simp_rw [hfun] at h; rw [hpre, h, integral_neg]
  rw [sectionCentroid, sectionCentroid, hinter, sectionVolume_neg, hint, smul_neg]
/-- Any central hyperplane section `K ∩ hyperplane 0 x` of a centered symmetric convex body `K`
has centroid at the origin. -/
theorem sectionCentroid_central_eq_zero (hK : IsCenteredSymmetricConvexBody K)
    (x : EuclideanSpace ℝ (Fin n)) : sectionCentroid K (hyperplane 0 x) = 0 := by
  have h0 : -hyperplane 0 x = hyperplane 0 x := by
    rw [neg_hyperplane, ← hyperplane_neg_neg 0 x, neg_zero]
  have h := sectionCentroid_neg K (hyperplane 0 x)
  rw [neg_eq_of_isCenteredSymmetricConvexBody hK, h0] at h
  have h2 : (2 : ℝ) • sectionCentroid K (hyperplane 0 x) = 0 := by
    rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Grünbaum's question: whether the centroid `c(K)` of every convex body `K ⊆ ℝⁿ` coincides with
the centroid `c(K ∩ H)` of at least `n + 1` distinct affine hyperplane sections through `c(K)`. -/
def GrunbaumQuestion (n : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
    ∃ H : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
      Function.Injective H ∧
      ∀ i, IsAffineHyperplane (H i) ∧ centroid K ∈ H i ∧
        sectionCentroid K (H i) = centroid K
/-- Definitional unfolding of `GrunbaumQuestion`. -/
theorem grunbaumQuestion_def (n : ℕ) :
    GrunbaumQuestion n =
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
        ∃ H : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
          Function.Injective H ∧
          ∀ i, IsAffineHyperplane (H i) ∧ centroid K ∈ H i ∧
            sectionCentroid K (H i) = centroid K) := by rfl
/-- For `K ⊆ ℝⁿ`, `μ(K)` is the cardinal number in `ℕ∞` of affine hyperplanes `H` through `c(K)`
with `c(K ∩ H) = c(K)`. -/
noncomputable def barycentricSectionCount {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) : ENat :=
  Set.encard {H : Set (EuclideanSpace ℝ (Fin n)) |
    IsAffineHyperplane H ∧ centroid K ∈ H ∧ sectionCentroid K H = centroid K}
/-- Definitional unfolding of `barycentricSectionCount`. -/
theorem barycentricSectionCount_def (K : Set (EuclideanSpace ℝ (Fin n))) :
    barycentricSectionCount K =
      Set.encard {H : Set (EuclideanSpace ℝ (Fin n)) |
        IsAffineHyperplane H ∧ centroid K ∈ H ∧ sectionCentroid K H = centroid K} := by rfl
/-- Löwner's minimum `μ(n) = min_{K ∈ 𝓚ⁿ} μ(K)` over all convex bodies `K ⊆ ℝⁿ`. -/
noncomputable def loewnerMinBarycentricSections (n : ℕ) : ENat :=
  sInf (barycentricSectionCount '' {K : Set (EuclideanSpace ℝ (Fin n)) | IsConvexBody K})
/-- Definitional unfolding of `loewnerMinBarycentricSections`. -/
theorem loewnerMinBarycentricSections_def (n : ℕ) :
    loewnerMinBarycentricSections n =
      sInf (barycentricSectionCount '' {K : Set (EuclideanSpace ℝ (Fin n)) | IsConvexBody K}) := by
  rfl
/-- The Barker–Larman question: whether two convex bodies `K, L ⊆ ℝⁿ` containing a convex body `M`
in their interiors must coincide whenever `vol_{n-1}(K ∩ H) = vol_{n-1}(L ∩ H)` holds for every
supporting hyperplane `H` of `M`. -/
def BarkerLarmanQuestion (n : ℕ) : Prop :=
  ∀ K L M : Set (EuclideanSpace ℝ (Fin n)),
    IsConvexBody K → IsConvexBody L → IsConvexBody M →
    M ⊆ interior K → M ⊆ interior L →
    (∀ H, IsSupportingHyperplane M H → sectionVolume (K ∩ H) = sectionVolume (L ∩ H)) → K = L
/-- Definitional unfolding of `BarkerLarmanQuestion`. -/
theorem barkerLarmanQuestion_def (n : ℕ) :
    BarkerLarmanQuestion n =
      (∀ K L M : Set (EuclideanSpace ℝ (Fin n)),
        IsConvexBody K → IsConvexBody L → IsConvexBody M →
        M ⊆ interior K → M ⊆ interior L →
        (∀ H, IsSupportingHyperplane M H → sectionVolume (K ∩ H) = sectionVolume (L ∩ H)) →
        K = L) := by rfl

end Centroids

/-! ### Orthogonal projection, `C^1` sphere functions, and Riemannian gradient -/

section SphereCalculus

variable {n : ℕ}

/-- Orthogonal projection `P_{x^⊥}(y) = y - ⟪x, y⟫ • x` onto `x^⊥` (when `‖x‖ = 1`). -/
noncomputable def orthProj {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := y - ⟪x, y⟫ • x
/-- Definitional unfolding of `orthProj`. -/
theorem orthProj_def (x y : EuclideanSpace ℝ (Fin n)) : orthProj x y = y - ⟪x, y⟫ • x := by rfl
/-- `orthProj x 0 = 0`. -/
@[simp]
theorem orthProj_zero_right (x : EuclideanSpace ℝ (Fin n)) : orthProj x 0 = 0 := by simp [orthProj]
/-- Projecting a unit vector onto its own orthogonal complement yields `0`. -/
@[simp]
theorem orthProj_self {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) : orthProj x x = 0 := by
  simp [orthProj, hx]
/-- For `‖x‖ = 1`, `orthProj x y` is orthogonal to `x`. -/
@[simp]
theorem inner_orthProj_right {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) : ⟪x, orthProj x y⟫ = 0 := by
  rw [orthProj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]; ring
/-- For `‖x‖ = 1`, `orthProj x y` has zero inner product with `x` on the right. -/
@[simp]
theorem inner_orthProj_left {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) : ⟪orthProj x y, x⟫ = 0 := by
  rw [real_inner_comm, inner_orthProj_right hx]
/-- Negating the direction `x` leaves `orthProj x y` unchanged. -/
@[simp]
theorem orthProj_neg_left (x y : EuclideanSpace ℝ (Fin n)) :
    orthProj (-x) y = orthProj x y := by simp [orthProj]
/-- `orthProj x` commutes with negation in the second argument. -/
@[simp]
theorem orthProj_neg_right (x y : EuclideanSpace ℝ (Fin n)) :
    orthProj x (-y) = -orthProj x y := by rw [orthProj, orthProj, inner_neg_right, neg_smul]; abel
/-- `orthProj x` is additive in its second argument. -/
theorem orthProj_add (x y z : EuclideanSpace ℝ (Fin n)) :
    orthProj x (y + z) = orthProj x y + orthProj x z := by
  rw [orthProj, orthProj, orthProj, inner_add_right, add_smul]; abel
/-- `orthProj x` preserves subtraction in its second argument. -/
theorem orthProj_sub (x y z : EuclideanSpace ℝ (Fin n)) :
    orthProj x (y - z) = orthProj x y - orthProj x z := by
  rw [sub_eq_add_neg, orthProj_add, orthProj_neg_right, sub_eq_add_neg]
/-- `orthProj x` is `ℝ`-homogeneous in its second argument. -/
theorem orthProj_smul (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    orthProj x (c • y) = c • orthProj x y := by
  rw [orthProj, orthProj, inner_smul_right, mul_smul, smul_sub]
/-- Orthogonal decomposition `y = ⟪x, y⟫ • x + orthProj x y`. -/
theorem eq_inner_smul_add_orthProj (x y : EuclideanSpace ℝ (Fin n)) :
    y = ⟪x, y⟫ • x + orthProj x y := by simp [orthProj]
/-- Idempotence of `orthProj x` when `‖x‖ = 1`. -/
@[simp]
theorem orthProj_idem {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) : orthProj x (orthProj x y) = orthProj x y := by
  rw [orthProj, inner_orthProj_right hx, zero_smul, sub_zero]
/-- For `‖x‖ = 1`, `orthProj x y = 0` if and only if `y` is a scalar multiple of `x`. -/
theorem orthProj_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    {y : EuclideanSpace ℝ (Fin n)} : orthProj x y = 0 ↔ ∃ c : ℝ, y = c • x :=
  ⟨fun h ↦ ⟨⟪x, y⟫, sub_eq_zero.mp h⟩,
    fun ⟨c, hy⟩ ↦ by rw [hy, orthProj_smul, orthProj_self hx, smul_zero]⟩
/-- Pythagorean identity `‖orthProj x y‖² = ‖y‖² - ⟪x, y⟫²` for `‖x‖ = 1`. -/
theorem norm_orthProj_sq {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) : ‖orthProj x y‖ ^ 2 = ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [orthProj, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hx, one_pow, real_inner_comm y x]; ring
/-- Projection identity `⟪orthProj x y, z⟫ = ⟪orthProj x y, orthProj x z⟫` for `‖x‖ = 1`. -/
theorem inner_orthProj_eq {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y z : EuclideanSpace ℝ (Fin n)) : ⟪orthProj x y, z⟫ = ⟪orthProj x y, orthProj x z⟫ := by
  rw [orthProj_def x z, inner_sub_right, inner_smul_right, inner_orthProj_left hx, mul_zero,
    sub_zero]

/-- `f : S^{n-1} → ℝ` is `C^1` if it extends to a `C^1` function on an open neighborhood in `ℝⁿ`. -/
def IsSphereC1 {n : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ sphere 0 1 ⊆ U ∧ ContDiffOn ℝ 1 g U ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g x = f x
/-- Definitional unfolding of `IsSphereC1`. -/
theorem isSphereC1_def (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsSphereC1 f = ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ sphere 0 1 ⊆ U ∧ ContDiffOn ℝ 1 g U ∧
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g x = f x := by rfl

/-- Degree-zero radial extension of `f : S^{n-1} → ℝ` to `ℝⁿ` (`0` at the origin). -/
noncomputable def radialSphereExtend {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @dite _ (y = 0) (Classical.dec _) (fun _ ↦ 0) fun hy ↦
    f ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩

private theorem radialSphereExtend_of_ne_zero (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    radialSphereExtend f y = f ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ := by
  unfold radialSphereExtend; split_ifs with h
  · exact absurd h hy
  · rfl

/-- At `0`, `radialSphereExtend f` evaluates to `0`. -/
@[simp]
theorem radialSphereExtend_zero (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    radialSphereExtend f 0 = 0 := by
  unfold radialSphereExtend; split_ifs with h
  · rfl
  · exact absurd rfl h
/-- On `S^{n-1}`, `radialSphereExtend f` agrees with `f`. -/
@[simp]
theorem radialSphereExtend_coe (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : radialSphereExtend f x = f x := by
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_ne : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
  rw [radialSphereExtend_of_ne_zero f hx_ne]; congr 1; apply Subtype.ext; simp [hx_norm]

/-- The Riemannian gradient `∇(f|_{S^{n-1}})(x) = P_{x^⊥}[∇(radialSphereExtend f)(x)]` on
`S^{n-1}`. -/
noncomputable def sphereGradient {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n) :=
  orthProj x (gradient (radialSphereExtend f) x)
/-- Definitional unfolding of `sphereGradient`. -/
theorem sphereGradient_def (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereGradient f x = orthProj x (gradient (radialSphereExtend f) x) := by rfl
/-- `sphereGradient f x` is tangent to `S^{n-1}` at `x` (`⟪x, sphereGradient f x⟫ = 0`). -/
@[simp]
theorem inner_sphereGradient_right (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), sphereGradient f x⟫ = 0 :=
  inner_orthProj_right (mem_sphere_zero_iff_norm.mp x.2) _

private theorem contDiffOn_radialNormalize :
    ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) ({0}ᶜ) :=
  ((contDiffOn_id.norm ℝ fun _ hy ↦ hy).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul contDiffOn_id

/-- If `IsSphereC1 f`, then `radialSphereExtend f` is `C^1` on `ℝⁿ \ {0}`. -/
theorem IsSphereC1.contDiffOn_radialSphereExtend
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : IsSphereC1 f) :
    ContDiffOn ℝ 1 (radialSphereExtend f) ({0}ᶜ) := by
  obtain ⟨U, g, _, hSU, hg_c1, hgf⟩ := hf
  have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) ({0}ᶜ) U :=
    fun y hy ↦ hSU <| by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  refine (hg_c1.comp contDiffOn_radialNormalize hmaps).congr fun y hy ↦ ?_
  rw [radialSphereExtend_of_ne_zero f hy]; exact (hgf _).symm

/-- If `IsSphereC1 f`, then `sphereGradient f : S^{n-1} → ℝⁿ` is continuous. -/
theorem IsSphereC1.continuous_sphereGradient
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : IsSphereC1 f) :
    Continuous (sphereGradient f) := by
  have hc_fderiv : ContinuousOn (fderiv ℝ (radialSphereExtend f)) ({0}ᶜ) :=
    hf.contDiffOn_radialSphereExtend.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
  have hc_grad : ContinuousOn (gradient (radialSphereExtend f)) ({0}ᶜ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hc_fderiv
  have hc_grad_sphere : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      gradient (radialSphereExtend f) x) :=
    hc_grad.comp_continuous continuous_subtype_val fun x h0 ↦ by
      rw [mem_singleton_iff] at h0
      have hx_norm := mem_sphere_zero_iff_norm.mp x.2; simp [h0] at hx_norm
  have hc_orth : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      orthProj p.1 p.2) := by
    change Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.2 - ⟪p.1, p.2⟫ • p.1
    fun_prop
  exact hc_orth.comp (continuous_subtype_val.prodMk hc_grad_sphere)

private theorem hasFDerivAt_radialNormalize {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y)
      (ContinuousLinearMap.id ℝ _ - (innerSL ℝ x).smulRight x) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / 2) (‖x‖ ^ 2) := by
    simpa [hx] using Real.hasDerivAt_sqrt one_ne_zero
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (innerSL ℝ x) x := by
    have hcomp := hsqrt.comp_hasFDerivAt x hsq
    have hfun : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    have hclm : (1 / 2 : ℝ) • (2 • innerSL ℝ x) = innerSL ℝ x := by ext v; simp
    rwa [hfun, hclm] at hcomp
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹) (-innerSL ℝ x) x := by
    have hcomp :=
      (hasFDerivAt_inv (𝕜 := ℝ) (x := ‖x‖) (by rw [hx]; exact one_ne_zero)).comp x hnorm
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (-(‖x‖ ^ 2)⁻¹)).comp (innerSL ℝ x) =
        -innerSL ℝ x := by ext v; simp [hx]
    simpa [Function.comp_def, hclm] using hcomp
  convert! hinv.smul (hasFDerivAt_id x) using 1
  ext v; simp [hx, sub_eq_add_neg]

/-- For any ambient function `g : ℝⁿ → ℝ` differentiable at `x ∈ S^{n-1}` extending `f`,
`sphereGradient f x = orthProj x (gradient g x)`. -/
theorem sphereGradient_eq_orthProj_gradient
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hg : DifferentiableAt ℝ g x) (hgf : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g z = f z) :
    sphereGradient f x = orthProj x (gradient g x) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := x
  have hx_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ ‖y‖⁻¹ • y
  have hνx : ν x₀ = x₀ := by simp [ν, hx_norm]
  have hg' : HasFDerivAt g (InnerProductSpace.toDual ℝ _ (gradient g x₀)) (ν x₀) := by
    rw [hνx]; exact hg.hasGradientAt.hasFDerivAt
  have hcomp := hg'.comp x₀ (hasFDerivAt_radialNormalize hx_norm)
  have hclm : ((InnerProductSpace.toDual ℝ _ (gradient g x₀)).comp
        (ContinuousLinearMap.id ℝ _ - (innerSL ℝ x₀).smulRight x₀)) =
      InnerProductSpace.toDual ℝ _ (orthProj x₀ (gradient g x₀)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    change ⟪gradient g x₀, orthProj x₀ v⟫ = ⟪orthProj x₀ (gradient g x₀), v⟫
    rw [real_inner_comm (orthProj x₀ v) (gradient g x₀), inner_orthProj_eq hx_norm,
      real_inner_comm, ← inner_orthProj_eq hx_norm]
  rw [hclm] at hcomp
  have hev : radialSphereExtend f =ᶠ[𝓝 x₀] (g ∘ ν) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx_ne] with y hy
    rw [radialSphereExtend_of_ne_zero f hy]; exact (hgf _).symm
  have hgrad : gradient (radialSphereExtend f) x₀ = orthProj x₀ (gradient g x₀) := by
    have hg_at := hcomp.hasGradientAt.congr_of_eventuallyEq hev
    rw [(InnerProductSpace.toDual ℝ _).symm_apply_apply] at hg_at
    exact hg_at.gradient
  rw [sphereGradient, hgrad, orthProj_idem hx_norm]

/-- A critical point of `f : S^{n-1} → ℝ` is `x ∈ S^{n-1}` with `sphereGradient f x = 0`. -/
def IsSphereCriticalPoint {n : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Prop := sphereGradient f x = 0
/-- Definitional unfolding of `IsSphereCriticalPoint`. -/
theorem isSphereCriticalPoint_def (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsSphereCriticalPoint f x = (sphereGradient f x = 0) := by rfl
/-- Characterization of `IsSphereCriticalPoint`. -/
@[simp, grind =]
theorem isSphereCriticalPoint_iff {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    IsSphereCriticalPoint f x ↔ sphereGradient f x = 0 := by rfl
/-- For any extension `g` differentiable at `x ∈ S^{n-1}`, `IsSphereCriticalPoint f x` iff
`gradient g x` is parallel to `x`. -/
theorem isSphereCriticalPoint_iff_exists_smul
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hg : DifferentiableAt ℝ g x) (hgf : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g z = f z) :
    IsSphereCriticalPoint f x ↔ ∃ c : ℝ, gradient g x = c • (x : EuclideanSpace ℝ (Fin n)) := by
  rw [isSphereCriticalPoint_iff, sphereGradient_eq_orthProj_gradient hg hgf,
    orthProj_eq_zero_iff (mem_sphere_zero_iff_norm.mp x.2)]

private theorem gradient_comp_neg (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : gradient (fun z ↦ h (-z)) y = -gradient h (-y) := by
  by_cases hd : DifferentiableAt ℝ h (-y)
  · have hfd := hd.hasGradientAt.hasFDerivAt.comp y (hasFDerivAt_id y).neg
    have hclm : ((InnerProductSpace.toDual ℝ _ (gradient h (-y))).comp
        (-ContinuousLinearMap.id ℝ _)) = InnerProductSpace.toDual ℝ _ (-gradient h (-y)) := by
      ext v; simp
    rw [hclm] at hfd
    have hg_at := hfd.hasGradientAt
    rw [(InnerProductSpace.toDual ℝ _).symm_apply_apply] at hg_at
    exact hg_at.gradient
  · have hd' : ¬ DifferentiableAt ℝ (fun z ↦ h (-z)) y := fun hdy ↦ hd <| by
      have hdy' : DifferentiableAt ℝ (fun z ↦ h (-z)) (-(-y)) := by simpa only [neg_neg] using hdy
      simpa [Function.comp_def] using hdy'.comp (-y) differentiableAt_id.neg
    rw [gradient_eq_zero_of_not_differentiableAt hd,
      gradient_eq_zero_of_not_differentiableAt hd', neg_zero]

/-- For an even function `f : S^{n-1} → ℝ`, `sphereGradient f (-x) = -sphereGradient f x`. -/
theorem sphereGradient_neg_of_even {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (-z) = f z)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereGradient f (-x) = -sphereGradient f x := by
  have heven : (fun y ↦ radialSphereExtend f (-y)) = radialSphereExtend f := by
    ext y; by_cases hy : y = 0
    · simp [hy]
    · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      rw [radialSphereExtend_of_ne_zero f hny, radialSphereExtend_of_ne_zero f hy]
      let z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
      have hneg_eq : (⟨‖-y‖⁻¹ • -y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hny)]⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = -z := by
        apply Subtype.ext; simp [z, norm_neg, smul_neg]
      rw [hneg_eq]; exact hf z
  have hgrad : gradient (radialSphereExtend f) (-x) = -gradient (radialSphereExtend f) x := by
    have h := gradient_comp_neg (radialSphereExtend f) (-x); rw [heven, neg_neg] at h; exact h
  change orthProj (-x : EuclideanSpace ℝ (Fin n))
      (gradient (radialSphereExtend f) (-x : EuclideanSpace ℝ (Fin n))) = -sphereGradient f x
  rw [hgrad, orthProj_neg_left, orthProj_neg_right, sphereGradient]

/-- For an even function `f : S^{n-1} → ℝ`, critical points come in antipodal pairs `{x, -x}`. -/
theorem IsSphereCriticalPoint.neg_of_even {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (-z) = f z)
    {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hx : IsSphereCriticalPoint f x) :
    IsSphereCriticalPoint f (-x) := by
  rw [isSphereCriticalPoint_iff, sphereGradient_neg_of_even hf, hx, neg_zero]

end SphereCalculus

/-! ### Schneider's `C^1` support-function theorem for strictly convex bodies -/

section Schneider

variable {n : ℕ} {L : Set (EuclideanSpace ℝ (Fin n))}

/-- For a strictly convex body `L` and `u ≠ 0`, `∂L ∩ hyperplane (supportFun L u) u` consists of a
unique contact point. -/
theorem IsStrictlyConvexBody.existsUnique_mem_frontier_inter_hyperplane
    (hL : IsStrictlyConvexBody L) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∃! p, p ∈ frontier L ∩ hyperplane (supportFun L u) u :=
  hL.2 _ (isSupportingHyperplane_hyperplane_supportFun hL.isConvexBody hu)

/-- For `L ⊆ ℝⁿ` and `u ≠ 0`, `supportContactPoint L u` selects a contact point in
`∂L ∩ hyperplane (supportFun L u) u` when nonempty, and `0` otherwise. -/
noncomputable def supportContactPoint {n : ℕ} (L : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (u ≠ 0 ∧ (frontier L ∩ hyperplane (supportFun L u) u).Nonempty)
    (Classical.dec _) (fun h ↦ h.2.some) (fun _ ↦ 0)
/-- At `u = 0`, `supportContactPoint L 0 = 0`. -/
@[simp]
theorem supportContactPoint_zero (L : Set (EuclideanSpace ℝ (Fin n))) :
    supportContactPoint L 0 = 0 := by
  unfold supportContactPoint; split_ifs with h
  · exact absurd rfl h.1
  · rfl
/-- For any convex body `L` and `u ≠ 0`, `supportContactPoint L u` belongs to
`∂L ∩ hyperplane (supportFun L u) u`. -/
theorem supportContactPoint_mem_of_isConvexBody (hL : IsConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    supportContactPoint L u ∈ frontier L ∩ hyperplane (supportFun L u) u := by
  obtain ⟨y, hyF, hy_eq⟩ := exists_mem_frontier_inner_eq_supportFun hL hu
  unfold supportContactPoint; split_ifs with h
  · exact h.2.some_mem
  · exact absurd ⟨hu, ⟨y, hyF, mem_hyperplane_iff.mpr hy_eq⟩⟩ h
/-- For any convex body `L` and `u ≠ 0`, `supportContactPoint L u ∈ L`. -/
theorem supportContactPoint_mem_self_of_isConvexBody (hL : IsConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) : supportContactPoint L u ∈ L :=
  hL.isClosed.frontier_subset (supportContactPoint_mem_of_isConvexBody hL hu).1
/-- For any convex body `L` and `u ≠ 0`, `⟪u, supportContactPoint L u⟫ = supportFun L u`. -/
theorem inner_supportContactPoint_of_isConvexBody (hL : IsConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ⟪u, supportContactPoint L u⟫ = supportFun L u :=
  mem_hyperplane_iff.mp (supportContactPoint_mem_of_isConvexBody hL hu).2
/-- For a strictly convex body `L` and `u ≠ 0`, any point in
`∂L ∩ hyperplane (supportFun L u) u` equals `supportContactPoint L u`. -/
theorem IsStrictlyConvexBody.eq_supportContactPoint_of_mem (hL : IsStrictlyConvexBody L)
    {u p : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hp : p ∈ frontier L ∩ hyperplane (supportFun L u) u) : p = supportContactPoint L u :=
  (hL.existsUnique_mem_frontier_inter_hyperplane hu).unique hp
    (supportContactPoint_mem_of_isConvexBody hL.isConvexBody hu)

/-- For a strictly convex body `L`, `supportContactPoint L` is continuous on `ℝⁿ \ {0}`. -/
theorem IsStrictlyConvexBody.continuousOn_supportContactPoint (hL : IsStrictlyConvexBody L) :
    ContinuousOn (supportContactPoint L) ({0}ᶜ) := fun u hu ↦ by
  have hu_ne : u ≠ 0 := hu
  refine ContinuousAt.continuousWithinAt <|
    hL.isConvexBody.isCompact.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [isOpen_compl_singleton.mem_nhds hu_ne] with v hv
    exact supportContactPoint_mem_self_of_isConvexBody hL.isConvexBody hv
  · intro p hpL hp_cl
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hL.isConvexBody.isBounded
    have hp_ge : supportFun L u ≤ ⟪u, p⟫ := le_of_forall_pos_le_add fun ε hε ↦ by
      let S : Set (EuclideanSpace ℝ (Fin n)) := {q | supportFun L u - ε ≤ ⟪u, q⟫}
      have hS_closed : IsClosed S :=
        isClosed_le continuous_const (continuous_const.inner continuous_id)
      let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ supportFun L v - ‖u - v‖ * max M 0
      have hφ_cont : ContinuousAt φ u :=
        ((continuous_supportFun hL.isConvexBody).sub
          ((continuous_const.sub continuous_id).norm.mul continuous_const)).continuousAt
      have hev_φ : ∀ᶠ v in 𝓝 u, supportFun L u - ε < φ v :=
        hφ_cont.eventually (isOpen_Ioi.mem_nhds (by simp [φ, hε]))
      have hev_S : ∀ᶠ v in 𝓝 u, supportContactPoint L v ∈ S := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hu_ne, hev_φ] with v hv hv_φ
        have hv_ne : v ≠ 0 := hv
        have hv_mem := supportContactPoint_mem_self_of_isConvexBody hL.isConvexBody hv_ne
        have hv_eq := inner_supportContactPoint_of_isConvexBody hL.isConvexBody hv_ne
        have hsub : ⟪v - u, supportContactPoint L v⟫ ≤ ‖u - v‖ * max M 0 :=
          calc ⟪v - u, supportContactPoint L v⟫
              ≤ ‖v - u‖ * ‖supportContactPoint L v‖ := real_inner_le_norm _ _
            _ = ‖u - v‖ * ‖supportContactPoint L v‖ := by rw [norm_sub_rev]
            _ ≤ ‖u - v‖ * max M 0 :=
              mul_le_mul_of_nonneg_left ((hM _ hv_mem).trans (le_max_left M 0)) (norm_nonneg _)
        have hsplit : ⟪v - u, supportContactPoint L v⟫ =
            ⟪v, supportContactPoint L v⟫ - ⟪u, supportContactPoint L v⟫ := inner_sub_left v u _
        exact hv_φ.le.trans (by linarith)
      have hpS : p ∈ S := hS_closed.mem_of_mapClusterPt hp_cl hev_S
      linarith [show supportFun L u - ε ≤ ⟪u, p⟫ from hpS]
    have hp_eq : ⟪u, p⟫ = supportFun L u := by
      refine le_antisymm ?_ hp_ge
      rw [real_inner_comm]
      exact inner_le_supportFun hL.isConvexBody.isBounded hpL u
    have hsupp := isSupportingHyperplane_hyperplane_supportFun hL.isConvexBody hu_ne
    have hp_mem : p ∈ frontier L ∩ hyperplane (supportFun L u) u :=
      (inter_eq_frontier_inter_of_isSupportingHyperplane hsupp hL.isConvexBody.isClosed) ▸
        ⟨hpL, mem_hyperplane_iff.mpr hp_eq⟩
    exact hL.eq_supportContactPoint_of_mem hu_ne hp_mem

/-- For a strictly convex body `L` and `u ≠ 0`, `supportFun L` has Euclidean gradient
`supportContactPoint L u` at `u`. -/
theorem IsStrictlyConvexBody.hasGradientAt_supportFun (hL : IsStrictlyConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    HasGradientAt (supportFun L) (supportContactPoint L u) u := by
  rw [hasGradientAt_iff_tendsto]
  have hcont : ContinuousAt (supportContactPoint L) u :=
    (hL.continuousOn_supportContactPoint u hu).continuousAt (isOpen_compl_singleton.mem_nhds hu)
  have htend : Tendsto (fun v ↦ ‖supportContactPoint L v - supportContactPoint L u‖)
      (𝓝 u) (𝓝 0) := by
    simpa using (hcont.sub (continuousAt_const (y := supportContactPoint L u))).norm.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htend
  filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv
  have hv_ne : v ≠ 0 := hv
  let pu := supportContactPoint L u
  let pv := supportContactPoint L v
  have hpu_mem : pu ∈ L := supportContactPoint_mem_self_of_isConvexBody hL.isConvexBody hu
  have hpv_mem : pv ∈ L := supportContactPoint_mem_self_of_isConvexBody hL.isConvexBody hv_ne
  have hpu_eq : ⟪u, pu⟫ = supportFun L u :=
    inner_supportContactPoint_of_isConvexBody hL.isConvexBody hu
  have hpv_eq : ⟪v, pv⟫ = supportFun L v :=
    inner_supportContactPoint_of_isConvexBody hL.isConvexBody hv_ne
  have hlow : 0 ≤ supportFun L v - supportFun L u - ⟪pu, v - u⟫ := by
    have hle := inner_le_supportFun hL.isConvexBody.isBounded hpu_mem v
    have hip : ⟪pu, v - u⟫ = ⟪pu, v⟫ - ⟪u, pu⟫ := by
      rw [inner_sub_right, real_inner_comm pu u]
    linarith
  have hupp : supportFun L v - supportFun L u - ⟪pu, v - u⟫ ≤ ‖pv - pu‖ * ‖v - u‖ := by
    have hle := inner_le_supportFun hL.isConvexBody.isBounded hpv_mem u
    have hip : ⟪v, pv⟫ - ⟪pv, u⟫ - ⟪pu, v - u⟫ = ⟪pv - pu, v - u⟫ := by
      have hv_pv : ⟪v, pv⟫ = ⟪pv, v⟫ := real_inner_comm _ _
      rw [hv_pv, ← inner_sub_right, ← inner_sub_left]
    calc supportFun L v - supportFun L u - ⟪pu, v - u⟫
        ≤ ⟪v, pv⟫ - ⟪pv, u⟫ - ⟪pu, v - u⟫ := by linarith
      _ = ⟪pv - pu, v - u⟫ := hip
      _ ≤ ‖pv - pu‖ * ‖v - u‖ := real_inner_le_norm _ _
  rw [Real.norm_of_nonneg hlow]
  by_cases hvu : v = u
  · subst hvu; simp [pu]
  · have hn_ne : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvu)
    calc ‖v - u‖⁻¹ * (supportFun L v - supportFun L u - ⟪pu, v - u⟫)
        ≤ ‖v - u‖⁻¹ * (‖pv - pu‖ * ‖v - u‖) :=
          mul_le_mul_of_nonneg_left hupp (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖pv - pu‖ := by rw [mul_comm ‖pv - pu‖, inv_mul_cancel_left₀ hn_ne]

/-- Schneider's theorem: for a strictly convex body `L ⊆ ℝⁿ`, `supportFun L` is `C^1` on
`ℝⁿ \ {0}`. -/
theorem IsStrictlyConvexBody.contDiffOn_supportFun (hL : IsStrictlyConvexBody L) :
    ContDiffOn ℝ 1 (supportFun L) ({0}ᶜ) := by
  rw [isOpen_compl_singleton.contDiffOn_iff]; intro u hu; rw [contDiffAt_one_iff]
  exact ⟨fun v ↦ InnerProductSpace.toDual ℝ _ (supportContactPoint L v), {0}ᶜ,
    isOpen_compl_singleton.mem_nhds hu,
    (InnerProductSpace.toDual ℝ _).continuous.comp_continuousOn hL.continuousOn_supportContactPoint,
    fun _ hv ↦ (hL.hasGradientAt_supportFun hv).hasFDerivAt⟩
/-- For a strictly convex body `L ⊆ ℝⁿ`, the restriction of `supportFun L` to `S^{n-1}` is `C^1`. -/
theorem IsStrictlyConvexBody.isSphereC1_supportFun (hL : IsStrictlyConvexBody L) :
    IsSphereC1 (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ supportFun L x) := by
  refine ⟨{0}ᶜ, supportFun L, isOpen_compl_singleton, fun y hy h0 ↦ ?_,
    hL.contDiffOn_supportFun, fun _ ↦ rfl⟩
  rw [mem_singleton_iff] at h0; have hy1 := mem_sphere_zero_iff_norm.mp hy; simp [h0] at hy1
/-- For a strictly convex body `L` and `u ≠ 0`, `gradient (supportFun L) u` equals
`supportContactPoint L u`. -/
theorem IsStrictlyConvexBody.gradient_supportFun_eq (hL : IsStrictlyConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    gradient (supportFun L) u = supportContactPoint L u := (hL.hasGradientAt_supportFun hu).gradient
/-- For a strictly convex body `L` and `u ≠ 0`, `gradient (supportFun L) u` lies in
`∂L ∩ hyperplane (supportFun L u) u`. -/
theorem IsStrictlyConvexBody.gradient_supportFun_mem (hL : IsStrictlyConvexBody L)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    gradient (supportFun L) u ∈ frontier L ∩ hyperplane (supportFun L u) u := by
  rw [hL.gradient_supportFun_eq hu]
  exact supportContactPoint_mem_of_isConvexBody hL.isConvexBody hu
/-- Uniqueness of the boundary contact point: for a strictly convex body `L` and `u ≠ 0`, any
`p ∈ ∂L ∩ hyperplane (supportFun L u) u` equals `gradient (supportFun L) u`. -/
theorem IsStrictlyConvexBody.eq_gradient_supportFun_of_mem (hL : IsStrictlyConvexBody L)
    {u p : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hp : p ∈ frontier L ∩ hyperplane (supportFun L u) u) : p = gradient (supportFun L) u := by
  rw [hL.gradient_supportFun_eq hu]; exact hL.eq_supportContactPoint_of_mem hu hp

/-- Orthogonal decomposition of the Euclidean gradient of `supportFun L` at `x ∈ S^{n-1}` into its
radial component `supportFun L x • x` and spherical gradient component. -/
theorem IsStrictlyConvexBody.gradient_supportFun_eq_add_sphereGradient
    (hL : IsStrictlyConvexBody L) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    gradient (supportFun L) x =
      supportFun L x • (x : EuclideanSpace ℝ (Fin n)) +
        sphereGradient (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ supportFun L z) x := by
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_ne : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
  have hinner : ⟪(x : EuclideanSpace ℝ (Fin n)), gradient (supportFun L) x⟫ = supportFun L x :=
    mem_hyperplane_iff.mp (hL.gradient_supportFun_mem hx_ne).2
  have hsphere :
      sphereGradient (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ supportFun L z) x =
        orthProj x (gradient (supportFun L) x) :=
    sphereGradient_eq_orthProj_gradient (hL.hasGradientAt_supportFun hx_ne).differentiableAt
      (fun _ ↦ rfl)
  rw [hsphere, ← hinner]; exact eq_inner_smul_add_orthProj x (gradient (supportFun L) x)

end Schneider

end Papers.arxiv_2511_22393
