module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Tkachenko, Haitao Wang,
   "Computing Maximum Cliques in Unit Disk Graphs", arXiv:2506.21926,
   https://arxiv.org/abs/2506.21926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Independent
public import Papers.arxiv_2506_21926.Defs
public import Papers.arxiv_2506_21926.Subroutines

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Convex-Position Planar Setup, Normalization, and Hull Ordering

Foundational convex-position geometry for Section 4 of Anastasiia
Tkachenko and Haitao Wang, *"Computing Maximum Cliques in Unit Disk Graphs"*
(`arXiv:2506.21926`).

## Main definitions

* `IsInConvexPosition`: planar convex position modeled canonically via Mathlib's
  `ConvexIndependent ℝ` (every point is an extreme point of the convex hull, implying no three
  points are collinear).
* `mkPoint`, `chordSlope`, `planarRotate`, `planarReflectY`: elementary Euclidean plane
  coordinates, chord slopes, counterclockwise rotations, and horizontal reflection.
* `ConvexSweepSetup`: normalized planar convex-position point set $P \subseteq D_{p^*}$ with
  $p^*$ strictly leftmost and all $x$- and $y$-coordinates pairwise distinct.
* `ConvexSweepSetup.rightmost`, `ConvexSweepSetup.upperHull`, `ConvexSweepSetup.lowerHull`,
  `ConvexSweepSetup.upperPt`, `ConvexSweepSetup.highestIdx`: upper/lower hull partition
  $P_u = \{p_0, \dots, p_{t-1}\}$ ($p_0 = p^*$, $p_{t-1} = \hat{p}$), $P_l = P \setminus P_u$,
  and highest upper-hull index $h$.

## Main results

* `IsInConvexPosition.orient2D_ne_zero`: no three distinct points in convex position are collinear.
* `exists_planarRotate_normalized`: every finite planar convex-position set $P$ with $p^* \in P$
  can be isometrically rotated so $p^*$ is strictly leftmost with distinct $x$- and $y$-coordinates.
* `ConvexSweepSetup.upperHull_slope_gt`, `ConvexSweepSetup.lowerHull_slope_lt`: strict slope
  monotonicity along the upper and lower hulls.
* `ConvexSweepSetup.yCoord_upperPt_lt_of_le_highest`,
  `ConvexSweepSetup.yCoord_upperPt_gt_of_highest_le`,
  `ConvexSweepSetup.yCoord_lt_upperPt_of_mem_lowerHull`: unimodality of $y(p_i)$ and lower-hull
  vertical separation on $[1, h]$.
-/

public section

namespace Papers.arxiv_2506_21926

/-! ### Planar points, convex position, rotations, and reflections -/

/-- A finite planar point set $P \subset \mathbb{R}^2$ is in **convex position** if no point lies
in the convex hull of the remaining points (`ConvexIndependent ℝ`). -/
def IsInConvexPosition (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ConvexIndependent ℝ
    (Subtype.val : ↥(P : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))

/-- Characterization of `IsInConvexPosition` via exclusion from the convex hull of the remaining
points. -/
theorem isInConvexPosition_iff_notMem_convexHull_sdiff
    {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsInConvexPosition P ↔
      ∀ x ∈ (P : Set (EuclideanSpace ℝ (Fin 2))),
        x ∉ convexHull ℝ ((P : Set (EuclideanSpace ℝ (Fin 2))) \ {x}) :=
  convexIndependent_set_iff_notMem_convexHull_sdiff

/-- Convex position is hereditary under subsets. -/
theorem IsInConvexPosition.subset {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsInConvexPosition Q) (hPQ : P ⊆ Q) : IsInConvexPosition P := by
  rw [isInConvexPosition_iff_notMem_convexHull_sdiff] at hQ ⊢
  intro x hx hxHull
  exact hQ x (hPQ hx)
    (convexHull_mono (Set.sdiff_subset_sdiff_left (Finset.coe_subset.mpr hPQ)) hxHull)

/-- Construct a point $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def mkPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- $x$-coordinate of `mkPoint x y`. -/
@[simp]
theorem xCoord_mkPoint (x y : ℝ) : xCoord (mkPoint x y) = x := by
  unfold mkPoint; rfl

/-- $y$-coordinate of `mkPoint x y`. -/
@[simp]
theorem yCoord_mkPoint (x y : ℝ) : yCoord (mkPoint x y) = y := by
  unfold mkPoint; rfl

/-- Coordinate extensionality in `EuclideanSpace ℝ (Fin 2)`. -/
theorem point_ext {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : xCoord p = xCoord q) (hy : yCoord p = yCoord q) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

private lemma xCoord_add (a b : EuclideanSpace ℝ (Fin 2)) :
    xCoord (a + b) = xCoord a + xCoord b := rfl

private lemma yCoord_add (a b : EuclideanSpace ℝ (Fin 2)) :
    yCoord (a + b) = yCoord a + yCoord b := rfl

private lemma xCoord_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    xCoord (c • a) = c * xCoord a := rfl

private lemma yCoord_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    yCoord (c • a) = c * yCoord a := rfl

/-- Slope $(y(q) - y(p)) / (x(q) - x(p))$ of the chord from $p$ to $q$. -/
@[expose] noncomputable def chordSlope (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (yCoord q - yCoord p) / (xCoord q - xCoord p)

/-- Counterclockwise rotation by angle $\theta$ around the origin in $\mathbb{R}^2$. -/
noncomputable def planarRotate (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPoint (Real.cos θ * xCoord p - Real.sin θ * yCoord p)
    (Real.sin θ * xCoord p + Real.cos θ * yCoord p)

/-- $x$-coordinate under `planarRotate θ`. -/
@[simp]
theorem xCoord_planarRotate (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    xCoord (planarRotate θ p) = Real.cos θ * xCoord p - Real.sin θ * yCoord p := by
  simp [planarRotate]

/-- $y$-coordinate under `planarRotate θ`. -/
@[simp]
theorem yCoord_planarRotate (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    yCoord (planarRotate θ p) = Real.sin θ * xCoord p + Real.cos θ * yCoord p := by
  simp [planarRotate]

/-- Reflection across the $x$-axis $(x, y) \mapsto (x, -y)$. -/
def planarReflectY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (xCoord p) (-yCoord p)

/-- $x$-coordinate under `planarReflectY`. -/
@[simp]
theorem xCoord_planarReflectY (p : EuclideanSpace ℝ (Fin 2)) :
    xCoord (planarReflectY p) = xCoord p := by
  simp [planarReflectY]

/-- $y$-coordinate under `planarReflectY`. -/
@[simp]
theorem yCoord_planarReflectY (p : EuclideanSpace ℝ (Fin 2)) :
    yCoord (planarReflectY p) = -yCoord p := by
  simp [planarReflectY]

/-- `planarReflectY` is an involution. -/
@[simp]
theorem planarReflectY_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY (planarReflectY p) = p :=
  point_ext (by simp) (by simp)

/-- `planarRotate (-θ)` is left inverse to `planarRotate θ`. -/
@[simp]
theorem planarRotate_neg_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate (-θ) (planarRotate θ p) = p := by
  apply point_ext
  · simp only [xCoord_planarRotate, yCoord_planarRotate, Real.cos_neg, Real.sin_neg]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination xCoord p * hcs
  · simp only [xCoord_planarRotate, yCoord_planarRotate, Real.cos_neg, Real.sin_neg]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination yCoord p * hcs

/-- `planarRotate (-θ)` is right inverse to `planarRotate θ`. -/
@[simp]
theorem planarRotate_apply_neg (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ (planarRotate (-θ) p) = p := by
  simpa using planarRotate_neg_apply (-θ) p

/-- Counterclockwise rotation `planarRotate θ` is an isometry of $\mathbb{R}^2$. -/
theorem isometry_planarRotate (θ : ℝ) : Isometry (planarRotate θ) := by
  rw [isometry_iff_dist_eq]
  intro p q
  have hsq : dist (planarRotate θ p) (planarRotate θ q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    simp only [xCoord_planarRotate, yCoord_planarRotate]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc
      (Real.cos θ * xCoord p - Real.sin θ * yCoord p -
          (Real.cos θ * xCoord q - Real.sin θ * yCoord q)) ^ 2 +
        (Real.sin θ * xCoord p + Real.cos θ * yCoord p -
          (Real.sin θ * xCoord q + Real.cos θ * yCoord q)) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
            ((xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2) := by ring
      _ = (xCoord p - xCoord q) ^ 2 + (yCoord p - yCoord q) ^ 2 := by rw [hcs, one_mul]
  nlinarith [dist_nonneg (x := planarRotate θ p) (y := planarRotate θ q),
    dist_nonneg (x := p) (y := q)]

/-- Reflection across the $x$-axis is an isometry of $\mathbb{R}^2$. -/
theorem isometry_planarReflectY : Isometry planarReflectY := by
  rw [isometry_iff_dist_eq]
  intro p q
  have hsq : dist (planarReflectY p) (planarReflectY q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coords, dist_sq_eq_coords]
    simp only [xCoord_planarReflectY, yCoord_planarReflectY]
    ring
  nlinarith [dist_nonneg (x := planarReflectY p) (y := planarReflectY q),
    dist_nonneg (x := p) (y := q)]

private noncomputable def planarRotateLinearMap (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := planarRotate θ
  map_add' a b := point_ext
    (by simp only [xCoord_planarRotate, xCoord_add, yCoord_add]; ring)
    (by simp only [yCoord_planarRotate, xCoord_add, yCoord_add]; ring)
  map_smul' c a := point_ext
    (by simp only [RingHom.id_apply, xCoord_planarRotate, xCoord_smul, yCoord_smul]; ring)
    (by simp only [RingHom.id_apply, yCoord_planarRotate, xCoord_smul, yCoord_smul]; ring)

private noncomputable def planarRotateLinearEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.ofLinearMap (planarRotateLinearMap θ) (planarRotateLinearMap (-θ))
    (LinearMap.ext (planarRotate_apply_neg θ))
    (LinearMap.ext (planarRotate_neg_apply θ))

private def planarReflectYLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := planarReflectY
  map_add' a b := point_ext
    (by simp only [xCoord_planarReflectY, xCoord_add])
    (by simp only [yCoord_planarReflectY, yCoord_add]; ring)
  map_smul' c a := point_ext
    (by simp only [RingHom.id_apply, xCoord_planarReflectY, xCoord_smul])
    (by simp only [RingHom.id_apply, yCoord_planarReflectY, yCoord_smul]; ring)

private def planarReflectYLinearEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.ofLinearMap planarReflectYLinearMap planarReflectYLinearMap
    (LinearMap.ext planarReflectY_involutive)
    (LinearMap.ext planarReflectY_involutive)

private lemma isInConvexPosition_image_linearEquiv [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInConvexPosition P) :
    IsInConvexPosition (P.image e) := by
  rw [isInConvexPosition_iff_notMem_convexHull_sdiff] at hP ⊢
  intro y hy hyHull
  rw [Finset.coe_image] at hy hyHull
  rcases hy with ⟨x, hxP, rfl⟩
  have hdiff : (e '' (P : Set _)) \ {e x} = e '' ((P : Set _) \ {x}) := by
    rw [Set.image_sdiff e.injective, Set.image_singleton]
  have himg : ⇑e '' ((P : Set _) \ {x}) = ⇑e.toLinearMap '' ((P : Set _) \ {x}) := rfl
  rw [hdiff, himg, ← e.toLinearMap.image_convexHull] at hyHull
  rcases hyHull with ⟨z, hzHull, hzeq⟩
  exact hP x hxP (e.injective hzeq ▸ hzHull)

/-- Planar rotation preserves `IsInConvexPosition`. -/
theorem IsInConvexPosition.image_planarRotate [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (θ : ℝ) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInConvexPosition P) :
    IsInConvexPosition (P.image (planarRotate θ)) :=
  isInConvexPosition_image_linearEquiv (planarRotateLinearEquiv θ) hP

/-- Reflection across the $x$-axis preserves `IsInConvexPosition`. -/
theorem IsInConvexPosition.image_planarReflectY [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInConvexPosition P) :
    IsInConvexPosition (P.image planarReflectY) :=
  isInConvexPosition_image_linearEquiv planarReflectYLinearEquiv hP

/-- In a convex-position point set $P$, no three distinct points are collinear
(`orient2D a b c ≠ 0`). -/
theorem IsInConvexPosition.orient2D_ne_zero {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInConvexPosition P) {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient2D a b c ≠ 0 := by
  intro hzero
  rw [isInConvexPosition_iff_notMem_convexHull_sdiff] at hP
  have hmid : ∀ u v w : EuclideanSpace ℝ (Fin 2), u ∈ P → v ∈ P → w ∈ P →
      u ≠ v → w ≠ v → orient2D u w v = 0 →
      (xCoord u ≤ xCoord v ∧ xCoord v ≤ xCoord w ∧ xCoord u < xCoord w) ∨
      (yCoord u ≤ yCoord v ∧ yCoord v ≤ yCoord w ∧ yCoord u < yCoord w) → False := by
    intro u v w hu hv hw huv hwv ho hord
    have hv_hull : v ∈ convexHull ℝ ({u, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rcases hord with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
      · set s := (xCoord v - xCoord u) / (xCoord w - xCoord u)
        have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
        have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hveq : (1 - s) • u + s • w = v := by
          apply point_ext
          · rw [xCoord_add, xCoord_smul, xCoord_smul]
            dsimp only [s]; have hne : xCoord w - xCoord u ≠ 0 := by linarith
            field_simp [hne]; ring
          · rw [yCoord_add, yCoord_smul, yCoord_smul]
            dsimp only [s]; simp only [orient2D_eq] at ho
            have hne : xCoord w - xCoord u ≠ 0 := by linarith
            field_simp [hne]; linarith
        rw [← hveq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by linarith) hs0 (by ring)
      · set s := (yCoord v - yCoord u) / (yCoord w - yCoord u)
        have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
        have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hveq : (1 - s) • u + s • w = v := by
          apply point_ext
          · rw [xCoord_add, xCoord_smul, xCoord_smul]
            dsimp only [s]; simp only [orient2D_eq] at ho
            have hne : yCoord w - yCoord u ≠ 0 := by linarith
            field_simp [hne]; linarith
          · rw [yCoord_add, yCoord_smul, yCoord_smul]
            dsimp only [s]; have hne : yCoord w - yCoord u ≠ 0 := by linarith
            field_simp [hne]; ring
        rw [← hveq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by linarith) hs0 (by ring)
    have hsub : ({u, w} : Set _) ⊆ (P : Set _) \ {v} := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact ⟨hu, huv⟩
      · exact ⟨hw, hwv⟩
    exact hP v hv (convexHull_mono hsub hv_hull)
  have ho_perm : ∀ p q r, orient2D p q r = 0 →
      orient2D p r q = 0 ∧ orient2D q p r = 0 ∧ orient2D q r p = 0 ∧
      orient2D r p q = 0 ∧ orient2D r q p = 0 := by
    intro p q r h
    simp only [orient2D_eq] at h ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hps := ho_perm a b c hzero
  by_cases hxall : xCoord a = xCoord b ∧ xCoord b = xCoord c
  · have hyab : yCoord a ≠ yCoord b := fun hy ↦ hab (point_ext hxall.1 hy)
    have hyac : yCoord a ≠ yCoord c := fun hy ↦ hac (point_ext (hxall.1.trans hxall.2) hy)
    have hybc : yCoord b ≠ yCoord c := fun hy ↦ hbc (point_ext hxall.2 hy)
    rcases lt_or_gt_of_ne hyab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hybc with h2 | h2
    · exact hmid a b c ha hb hc hab hbc.symm hps.1 (Or.inr ⟨h1.le, h2.le, h1.trans h2⟩)
    · rcases lt_or_gt_of_ne hyac with h3 | h3
      · exact hmid a c b ha hc hb hac hbc hzero (Or.inr ⟨h3.le, h2.le, h1⟩)
      · exact hmid c a b hc ha hb hac.symm hab.symm hps.2.2.2.2 (Or.inr ⟨h3.le, h1.le, h2⟩)
    · rcases lt_or_gt_of_ne hyac with h3 | h3
      · exact hmid b a c hb ha hc hab.symm hac.symm hps.2.2.1 (Or.inr ⟨h1.le, h3.le, h2⟩)
      · exact hmid b c a hb hc ha hbc hac hps.2.1 (Or.inr ⟨h2.le, h3.le, h1⟩)
    · exact hmid c b a hc hb ha hbc.symm hab hps.2.2.2.1 (Or.inr ⟨h2.le, h1.le, h2.trans h1⟩)
  · push Not at hxall
    rcases le_total (xCoord a) (xCoord b) with h1 | h1 <;>
      rcases le_total (xCoord b) (xCoord c) with h2 | h2
    · have hlt : xCoord a < xCoord c := by
        by_contra hge
        exact hxall (by linarith) (by linarith)
      exact hmid a b c ha hb hc hab hbc.symm hps.1 (Or.inl ⟨h1, h2, hlt⟩)
    · rcases le_total (xCoord a) (xCoord c) with h3 | h3
      · have hlt : xCoord a < xCoord b := by
          by_contra hge; exact hxall (by linarith) (by linarith)
        exact hmid a c b ha hc hb hac hbc hzero (Or.inl ⟨h3, h2, hlt⟩)
      · have hlt : xCoord c < xCoord b := by
          by_contra hge; exact hxall (by linarith) (by linarith)
        exact hmid c a b hc ha hb hac.symm hab.symm hps.2.2.2.2 (Or.inl ⟨h3, h1, hlt⟩)
    · rcases le_total (xCoord a) (xCoord c) with h3 | h3
      · have hlt : xCoord b < xCoord c := by
          by_contra hge; exact hxall (by linarith) (by linarith)
        exact hmid b a c hb ha hc hab.symm hac.symm hps.2.2.1 (Or.inl ⟨h1, h3, hlt⟩)
      · have hlt : xCoord b < xCoord a := by
          by_contra hge; exact hxall (by linarith) (by linarith)
        exact hmid b c a hb hc ha hbc hac hps.2.1 (Or.inl ⟨h2, h3, hlt⟩)
    · have hlt : xCoord c < xCoord a := by
        by_contra hge; exact hxall (by linarith) (by linarith)
      exact hmid c b a hc hb ha hbc.symm hab hps.2.2.2.1 (Or.inl ⟨h2, h1, hlt⟩)

private lemma linear_coord_eq_zero_at_most_one {dx dy θ₀ δ : ℝ} (hxy : dx ≠ 0 ∨ dy ≠ 0)
    (hδ : δ ≤ Real.pi / 4) :
    Set.Subsingleton
      {θ ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ) | Real.cos θ * dx - Real.sin θ * dy = 0} := by
  intro θ₁ h₁ θ₂ h₂
  by_contra hne
  have hsin_ne : Real.sin (θ₂ - θ₁) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
      have h2 : θ₂ - θ₁ < Real.pi := by linarith [h₁.1.1, h₂.1.2, Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    · have h1 : 0 < θ₁ - θ₂ := sub_pos.mpr hgt
      have h2 : θ₁ - θ₂ < Real.pi := by linarith [h₂.1.1, h₁.1.2, Real.pi_pos]
      have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
      have : Real.sin (θ₂ - θ₁) = -Real.sin (θ₁ - θ₂) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
  have hdet : Real.sin (θ₂ - θ₁) =
      Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁ := Real.sin_sub θ₂ θ₁
  have hdx : Real.sin (θ₂ - θ₁) * dx = 0 := by
    rw [hdet]
    linear_combination Real.sin θ₂ * h₁.2 - Real.sin θ₁ * h₂.2
  have hdy : Real.sin (θ₂ - θ₁) * dy = 0 := by
    rw [hdet]
    linear_combination Real.cos θ₂ * h₁.2 - Real.cos θ₁ * h₂.2
  rcases hxy with hdx_ne | hdy_ne
  · exact hdx_ne ((mul_eq_zero.mp hdx).resolve_left hsin_ne)
  · exact hdy_ne ((mul_eq_zero.mp hdy).resolve_left hsin_ne)

/-- Any finite planar point set $P$ in convex position with a distinguished point $p^* \in P$ can
be rotated isometrically so that $p^*$ is strictly leftmost and no two points share an $x$- or
$y$-coordinate (Section 4.1, `main.tex:259`). -/
theorem exists_planarRotate_normalized
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    {pStar : EuclideanSpace ℝ (Fin 2)} (hpStar : pStar ∈ P) :
    ∃ θ : ℝ,
      (∀ q ∈ P, q ≠ pStar → xCoord (planarRotate θ pStar) < xCoord (planarRotate θ q)) ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → xCoord (planarRotate θ a) ≠ xCoord (planarRotate θ b)) ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → yCoord (planarRotate θ a) ≠ yCoord (planarRotate θ b)) := by
  classical
  have hθ₀ : ∃ θ₀ : ℝ, ∀ q ∈ P, q ≠ pStar →
      xCoord (planarRotate θ₀ pStar) < xCoord (planarRotate θ₀ q) := by
    by_cases hrest : (P.erase pStar).Nonempty
    · have hnotmem : pStar ∉ convexHull ℝ ((P.erase pStar : Finset _) : Set _) := by
        rw [isInConvexPosition_iff_notMem_convexHull_sdiff] at hconv
        have h := hconv pStar hpStar
        have heq : ((P.erase pStar : Finset _) : Set _) = (P : Set _) \ {pStar} := by
          ext q; simp [and_comm]
        rwa [heq]
      have hclosed :
          IsClosed (convexHull ℝ ((P.erase pStar : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2)))) :=
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Finset.finite_toSet (P.erase pStar))).isClosed
      obtain ⟨f, u, hfp, hfK⟩ :=
        geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnotmem
      let a : ℝ := f (mkPoint 1 0)
      let b : ℝ := f (mkPoint 0 1)
      have hf_eq : ∀ p : EuclideanSpace ℝ (Fin 2), f p = a * xCoord p + b * yCoord p := by
        intro p
        have hp_decomp : p = xCoord p • mkPoint 1 0 + yCoord p • mkPoint 0 1 := by
          apply point_ext
          · rw [xCoord_add, xCoord_smul, xCoord_smul, xCoord_mkPoint, xCoord_mkPoint]; ring
          · rw [yCoord_add, yCoord_smul, yCoord_smul, yCoord_mkPoint, yCoord_mkPoint]; ring
        conv_lhs => rw [hp_decomp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra hboth
        push Not at hboth
        obtain ⟨q₀, hq₀⟩ := hrest
        have hq₀K : q₀ ∈ convexHull ℝ ((P.erase pStar : Finset _) : Set _) :=
          subset_convexHull ℝ _ hq₀
        have h1 : f pStar = 0 := by rw [hf_eq, hboth.1, hboth.2]; ring
        have h2 : f q₀ = 0 := by rw [hf_eq, hboth.1, hboth.2]; ring
        linarith [hfK q₀ hq₀K]
      let z : ℂ := ⟨a, -b⟩
      have hz_ne : z ≠ 0 := by
        intro hz0
        have hre : a = 0 := by simpa [z] using congrArg Complex.re hz0
        have him : -b = 0 := by simpa [z] using congrArg Complex.im hz0
        rcases hab_ne with ha | hb
        · exact ha hre
        · exact hb (by linarith)
      let θ₀ : ℝ := Complex.arg z
      have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hcos : Real.cos θ₀ = a / ‖z‖ := by simpa [θ₀, z] using Complex.cos_arg hz_ne
      have hsin : Real.sin θ₀ = -b / ‖z‖ := by simpa [θ₀, z] using Complex.sin_arg z
      refine ⟨θ₀, fun q hq hqne ↦ ?_⟩
      have hqK : q ∈ convexHull ℝ ((P.erase pStar : Finset _) : Set _) :=
        subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hqne, hq⟩)
      have hfq : f pStar < f q := hfp.trans (hfK q hqK)
      have hrot : ∀ p : EuclideanSpace ℝ (Fin 2), xCoord (planarRotate θ₀ p) = f p / ‖z‖ := by
        intro p
        simp only [xCoord_planarRotate, hcos, hsin, hf_eq]
        field_simp [hrpos.ne']
        ring
      rw [hrot pStar, hrot q]
      exact div_lt_div_of_pos_right hfq hrpos
    · refine ⟨0, fun q hq hqne ↦ ?_⟩
      exact absurd ⟨q, Finset.mem_erase.mpr ⟨hqne, hq⟩⟩ hrest
  obtain ⟨θ₀, hθ₀_spec⟩ := hθ₀
  have hcont : ∀ p : EuclideanSpace ℝ (Fin 2),
      Continuous (fun θ : ℝ ↦ xCoord (planarRotate θ p)) := fun p ↦ by
    simp only [xCoord_planarRotate]
    exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
  have hopen : IsOpen {θ : ℝ | ∀ q ∈ P, q ≠ pStar →
      xCoord (planarRotate θ pStar) < xCoord (planarRotate θ q)} := by
    have heq : {θ : ℝ | ∀ q ∈ P, q ≠ pStar →
        xCoord (planarRotate θ pStar) < xCoord (planarRotate θ q)} =
        ⋂ q ∈ P.erase pStar,
          {θ : ℝ | xCoord (planarRotate θ pStar) < xCoord (planarRotate θ q)} := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase]
      exact ⟨fun h q hq ↦ h q hq.2 hq.1, fun h q hq hne ↦ h q ⟨hne, hq⟩⟩
    rw [heq]
    refine (P.erase pStar).finite_toSet.isOpen_biInter fun q _ ↦ ?_
    exact isOpen_lt (hcont pStar) (hcont q)
  obtain ⟨δ₀, hδ₀pos, hball⟩ := Metric.isOpen_iff.mp hopen θ₀ hθ₀_spec
  let δ : ℝ := min (δ₀ / 2) (Real.pi / 4)
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδle : δ ≤ Real.pi / 4 := min_le_right _ _
  have hIoo_sub : ∀ θ ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ),
      ∀ q ∈ P, q ≠ pStar → xCoord (planarRotate θ pStar) < xCoord (planarRotate θ q) := by
    intro θ hθ
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ1 : δ ≤ δ₀ / 2 := min_le_left _ _
    constructor <;> linarith [hθ.1, hθ.2]
  let pairs := (P ×ˢ P).filter fun ab ↦ ab.1 ≠ ab.2
  let badX : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → Set ℝ := fun ab ↦
    {θ ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ) |
      xCoord (planarRotate θ ab.1) = xCoord (planarRotate θ ab.2)}
  let badY : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → Set ℝ := fun ab ↦
    {θ ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ) |
      yCoord (planarRotate θ ab.1) = yCoord (planarRotate θ ab.2)}
  have hfinX : ∀ ab ∈ pairs, (badX ab).Finite := by
    intro ab hab
    have hne : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
    have hxy : xCoord ab.1 - xCoord ab.2 ≠ 0 ∨ yCoord ab.1 - yCoord ab.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (point_ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
    have hsub := linear_coord_eq_zero_at_most_one (θ₀ := θ₀) hxy hδle
    refine hsub.finite.subset fun θ hθ ↦ ⟨hθ.1, ?_⟩
    have heq := hθ.2
    simp only [xCoord_planarRotate] at heq
    linarith
  have hfinY : ∀ ab ∈ pairs, (badY ab).Finite := by
    intro ab hab
    have hne : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
    have hxy : yCoord ab.1 - yCoord ab.2 ≠ 0 ∨ -(xCoord ab.1 - xCoord ab.2) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (point_ext (by linarith) (sub_eq_zero.mp h.1))
    have hsub := linear_coord_eq_zero_at_most_one (θ₀ := θ₀) hxy hδle
    refine hsub.finite.subset fun θ hθ ↦ ⟨hθ.1, ?_⟩
    have heq := hθ.2
    simp only [yCoord_planarRotate] at heq
    linarith
  let bad : Set ℝ := (⋃ ab ∈ pairs, badX ab) ∪ (⋃ ab ∈ pairs, badY ab)
  have hbad_fin : bad.Finite :=
    (pairs.finite_toSet.biUnion hfinX).union (pairs.finite_toSet.biUnion hfinY)
  have hdiff_ne : (Set.Ioo (θ₀ - δ) (θ₀ + δ) \ bad).Nonempty :=
    ((Set.Ioo_infinite (by linarith : θ₀ - δ < θ₀ + δ)).sdiff hbad_fin).nonempty
  obtain ⟨θ, hθIoo, hθnotbad⟩ := hdiff_ne
  refine ⟨θ, hIoo_sub θ hθIoo, fun a ha b hb hab heq ↦ ?_, fun a ha b hb hab heq ↦ ?_⟩
  · apply hθnotbad
    left
    exact Set.mem_iUnion₂.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, hθIoo, heq⟩
  · apply hθnotbad
    right
    exact Set.mem_iUnion₂.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, hθIoo, heq⟩

/-! ### Normalized convex-position sweep setup (`ConvexSweepSetup`) -/

/-- Normalized geometric configuration for Section 4: a finite planar
convex-position point set $P \subseteq D_{p^*}$ with $p^* \in P$ strictly leftmost and all $x$-
and $y$-coordinates pairwise distinct. -/
structure ConvexSweepSetup where
  /-- The normalized finite point set $P \subseteq D_{p^*}$. -/
  pts : Finset (EuclideanSpace ℝ (Fin 2))
  /-- The given leftmost clique point $p^* \in P$. -/
  pStar : EuclideanSpace ℝ (Fin 2)
  /-- Membership $p^* \in P$. -/
  pStar_mem : pStar ∈ pts
  /-- All points of $P$ lie in the unit disk $D_{p^*}$. -/
  inDisk : ∀ p ∈ pts, dist p pStar ≤ 1
  /-- $P$ is in planar convex position (hence no three points are collinear). -/
  convexPos : IsInConvexPosition pts
  /-- $p^*$ is the unique leftmost point of $P$. -/
  leftmost : ∀ p ∈ pts, p ≠ pStar → xCoord pStar < xCoord p
  /-- All $x$-coordinates of points in $P$ are pairwise distinct. -/
  distinctX : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q → xCoord p ≠ xCoord q
  /-- All $y$-coordinates of points in $P$ are pairwise distinct. -/
  distinctY : ∀ p ∈ pts, ∀ q ∈ pts, p ≠ q → yCoord p ≠ yCoord q

/-- Reflection across the $x$-axis turns a `ConvexSweepSetup` into a reflected `ConvexSweepSetup`
preserving $x$-order and swapping upper and lower hulls. -/
noncomputable def ConvexSweepSetup.reflectY (cfg : ConvexSweepSetup) : ConvexSweepSetup where
  pts := by classical exact cfg.pts.image planarReflectY
  pStar := planarReflectY cfg.pStar
  pStar_mem := by classical exact Finset.mem_image_of_mem _ cfg.pStar_mem
  inDisk := by
    classical
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [isometry_planarReflectY.dist_eq]
    exact cfg.inDisk p hp
  convexPos := by
    classical
    exact cfg.convexPos.image_planarReflectY
  leftmost := by
    classical
    intro q hq hne
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpne : p ≠ cfg.pStar := fun h ↦ hne (congrArg planarReflectY h)
    simpa [xCoord_planarReflectY] using cfg.leftmost p hp hpne
  distinctX := by
    classical
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h ↦ hab (congrArg planarReflectY h)
    simpa [xCoord_planarReflectY] using cfg.distinctX p hp q hq hpq
  distinctY := by
    classical
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h ↦ hab (congrArg planarReflectY h)
    simp only [yCoord_planarReflectY, ne_eq, neg_inj]
    exact cfg.distinctY p hp q hq hpq

/-- Membership in `cfg.reflectY.pts`. -/
theorem ConvexSweepSetup.mem_reflectY_pts (cfg : ConvexSweepSetup)
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ cfg.reflectY.pts ↔ ∃ p ∈ cfg.pts, planarReflectY p = q := by
  classical
  simp [ConvexSweepSetup.reflectY]

/-- `cfg.reflectY.pts` has the same cardinality as `cfg.pts`. -/
theorem ConvexSweepSetup.reflectY_pts_card (cfg : ConvexSweepSetup) :
    cfg.reflectY.pts.card = cfg.pts.card := by
  classical
  simpa [ConvexSweepSetup.reflectY] using
    Finset.card_image_of_injective cfg.pts isometry_planarReflectY.injective

namespace ConvexSweepSetup

variable (cfg : ConvexSweepSetup)

/-- The unique rightmost point $\hat{p}$ of $P$. -/
noncomputable def rightmost : EuclideanSpace ℝ (Fin 2) :=
  (Finset.exists_max_image cfg.pts xCoord ⟨cfg.pStar, cfg.pStar_mem⟩).choose

/-- Membership $\hat{p} \in P$. -/
theorem rightmost_mem : cfg.rightmost ∈ cfg.pts :=
  (Finset.exists_max_image cfg.pts xCoord ⟨cfg.pStar, cfg.pStar_mem⟩).choose_spec.1

/-- Maximality of $x(\hat{p})$ over $P$. -/
theorem xCoord_le_rightmost {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cfg.pts) :
    xCoord p ≤ xCoord cfg.rightmost :=
  (Finset.exists_max_image cfg.pts xCoord ⟨cfg.pStar, cfg.pStar_mem⟩).choose_spec.2 p hp

/-- Minimality of $x(p^*)$ over $P$. -/
theorem xCoord_pStar_le {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cfg.pts) :
    xCoord cfg.pStar ≤ xCoord p := by
  by_cases h : p = cfg.pStar
  · subst h; exact le_rfl
  · exact (cfg.leftmost p hp h).le

/-- Strict maximality of $x(\hat{p})$ over $P \setminus \{\hat{p}\}$. -/
theorem xCoord_lt_rightmost {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cfg.pts)
    (hne : p ≠ cfg.rightmost) : xCoord p < xCoord cfg.rightmost :=
  lt_of_le_of_ne (cfg.xCoord_le_rightmost hp)
    (cfg.distinctX p hp cfg.rightmost cfg.rightmost_mem hne)

/-- The upper hull $P_u$: $\{p^*, \hat{p}\}$ together with all points of $P$ strictly above the
line through $p^*$ and $\hat{p}$. -/
noncomputable def upperHull : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact cfg.pts.filter fun p ↦
    p = cfg.pStar ∨ p = cfg.rightmost ∨ 0 < orient2D cfg.pStar cfg.rightmost p

/-- The lower hull $P_l = P \setminus P_u$. -/
noncomputable def lowerHull : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact cfg.pts \ cfg.upperHull

/-- Membership in `cfg.upperHull`. -/
theorem mem_upperHull_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cfg.upperHull ↔
      p ∈ cfg.pts ∧
        (p = cfg.pStar ∨ p = cfg.rightmost ∨ 0 < orient2D cfg.pStar cfg.rightmost p) := by
  classical
  simp [upperHull]

/-- Membership in `cfg.lowerHull`. -/
theorem mem_lowerHull_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cfg.lowerHull ↔ p ∈ cfg.pts ∧ p ∉ cfg.upperHull := by
  classical
  simp [lowerHull]

/-- $P_u \subseteq P$. -/
theorem upperHull_subset : cfg.upperHull ⊆ cfg.pts := by
  classical
  exact Finset.filter_subset _ _

/-- $P_l \subseteq P$. -/
theorem lowerHull_subset : cfg.lowerHull ⊆ cfg.pts := by
  classical
  exact Finset.sdiff_subset

/-- $p^* \in P_u$. -/
theorem pStar_mem_upperHull : cfg.pStar ∈ cfg.upperHull := by
  classical
  simp [upperHull, cfg.pStar_mem]

/-- $\hat{p} \in P_u$. -/
theorem rightmost_mem_upperHull : cfg.rightmost ∈ cfg.upperHull := by
  classical
  simp [upperHull, cfg.rightmost_mem]

/-- $P_u$ and $P_l$ are disjoint. -/
theorem disjoint_upperHull_lowerHull : Disjoint cfg.upperHull cfg.lowerHull := by
  classical
  exact disjoint_sdiff_self_right

/-- $P_u \cup P_l = P$. -/
theorem upperHull_union_lowerHull : cfg.upperHull ∪ cfg.lowerHull = cfg.pts := by
  classical
  exact Finset.union_sdiff_of_subset cfg.upperHull_subset

/-- Every point of $P_u$ satisfies $0 \le \mathrm{orient2D}(p^*, \hat{p}, p)$. -/
theorem orient2D_nonneg_of_mem_upperHull {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ cfg.upperHull) : 0 ≤ orient2D cfg.pStar cfg.rightmost p := by
  classical
  simp only [upperHull, Finset.mem_filter] at hp
  rcases hp.2 with rfl | rfl | hpos
  · rw [orient2D_eq]; linarith
  · rw [orient2D_eq]; linarith
  · exact hpos.le

/-- Every point of $P_l$ lies strictly below line $p^* \hat{p}$:
$\mathrm{orient2D}(p^*, \hat{p}, p) < 0$. -/
theorem orient2D_neg_of_mem_lowerHull {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ cfg.lowerHull) : orient2D cfg.pStar cfg.rightmost p < 0 := by
  classical
  simp only [lowerHull, Finset.mem_sdiff, upperHull, Finset.mem_filter] at hp
  have hpP : p ∈ cfg.pts := hp.1
  have hnot : ¬ (p = cfg.pStar ∨ p = cfg.rightmost ∨ 0 < orient2D cfg.pStar cfg.rightmost p) :=
    fun h ↦ hp.2 ⟨hpP, h⟩
  push Not at hnot
  rcases hnot with ⟨hne1, hne2, hle⟩
  have hne12 : cfg.pStar ≠ cfg.rightmost := by
    intro heq
    have hx1 : xCoord cfg.pStar < xCoord p := cfg.leftmost p hpP hne1
    have hx2 : xCoord p ≤ xCoord cfg.rightmost := cfg.xCoord_le_rightmost hpP
    rw [heq] at hx1
    linarith
  have hne0 := cfg.convexPos.orient2D_ne_zero cfg.pStar_mem cfg.rightmost_mem hpP hne12
    hne1.symm hne2.symm
  exact lt_of_le_of_ne hle hne0

/-- Every point of $P_l$ is distinct from $p^*$. -/
theorem ne_pStar_of_mem_lowerHull {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cfg.lowerHull) :
    p ≠ cfg.pStar := by
  intro h; subst h
  exact (Finset.disjoint_left.mp cfg.disjoint_upperHull_lowerHull) cfg.pStar_mem_upperHull hp

/-- Every point of $P_l$ has $x(p^*) < x(p) < x(\hat{p})$. -/
theorem xCoord_between_of_mem_lowerHull {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cfg.lowerHull) :
    xCoord cfg.pStar < xCoord p ∧ xCoord p < xCoord cfg.rightmost := by
  have hpP := cfg.lowerHull_subset hp
  have hne1 := cfg.ne_pStar_of_mem_lowerHull hp
  have hne2 : p ≠ cfg.rightmost := by
    intro h; subst h
    exact (Finset.disjoint_left.mp cfg.disjoint_upperHull_lowerHull)
      cfg.rightmost_mem_upperHull hp
  exact ⟨cfg.leftmost p hpP hne1, cfg.xCoord_lt_rightmost hpP hne2⟩

/-- Reflection across the $x$-axis sends $P_l$ into the upper hull of `cfg.reflectY`. -/
theorem planarReflectY_mem_upperHull_reflectY {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ cfg.lowerHull) : planarReflectY p ∈ cfg.reflectY.upperHull := by
  classical
  have hright : cfg.reflectY.rightmost = planarReflectY cfg.rightmost := by
    have hrm := cfg.reflectY.rightmost_mem
    rcases Finset.mem_image.mp hrm with ⟨r, hr, hreq⟩
    have hle1 : xCoord r ≤ xCoord cfg.rightmost := cfg.xCoord_le_rightmost hr
    have hle2 : xCoord (planarReflectY cfg.rightmost) ≤ xCoord cfg.reflectY.rightmost :=
      cfg.reflectY.xCoord_le_rightmost (Finset.mem_image_of_mem _ cfg.rightmost_mem)
    rw [← hreq] at hle2
    simp only [xCoord_planarReflectY] at hle2
    have hxeq : xCoord r = xCoord cfg.rightmost := le_antisymm hle1 hle2
    have hreq' : r = cfg.rightmost := by
      by_contra hne
      exact cfg.distinctX r hr cfg.rightmost cfg.rightmost_mem hne hxeq
    rw [← hreq, hreq']
  simp only [upperHull, Finset.mem_filter]
  refine ⟨Finset.mem_image_of_mem _ (cfg.lowerHull_subset hp), Or.inr (Or.inr ?_)⟩
  rw [hright]
  have hneg := cfg.orient2D_neg_of_mem_lowerHull hp
  have hflip : orient2D (planarReflectY cfg.pStar) (planarReflectY cfg.rightmost)
      (planarReflectY p) = -orient2D cfg.pStar cfg.rightmost p := by
    simp only [orient2D_eq, xCoord_planarReflectY, yCoord_planarReflectY]
    ring
  change 0 < orient2D (planarReflectY cfg.pStar) (planarReflectY cfg.rightmost) (planarReflectY p)
  linarith

/-! ### Convexity slope lemmas (cap/cup/cross-hull) -/

private lemma mem_convexHull_of_vertical_bracket {a b c d e : EuclideanSpace ℝ (Fin 2)}
    (hxab : xCoord a < xCoord b) (hxbc : xCoord b < xCoord c)
    (hxdb : xCoord d ≤ xCoord b) (hxbe : xCoord b ≤ xCoord e) (hxde : xCoord d < xCoord e)
    (hbracket :
      let s := (xCoord b - xCoord a) / (xCoord c - xCoord a)
      let t := (xCoord b - xCoord d) / (xCoord e - xCoord d)
      let yu := (1 - s) * yCoord a + s * yCoord c
      let yv := (1 - t) * yCoord d + t * yCoord e
      (yv ≤ yCoord b ∧ yCoord b ≤ yu) ∨ (yu ≤ yCoord b ∧ yCoord b ≤ yv)) :
    b ∈ convexHull ℝ ({a, c, d, e} : Set (EuclideanSpace ℝ (Fin 2))) := by
  set s := (xCoord b - xCoord a) / (xCoord c - xCoord a)
  set t := (xCoord b - xCoord d) / (xCoord e - xCoord d)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let u : EuclideanSpace ℝ (Fin 2) := (1 - s) • a + s • c
  let v : EuclideanSpace ℝ (Fin 2) := (1 - t) • d + t • e
  have hu_mem : u ∈ convexHull ℝ ({a, c, d, e} : Set _) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by linarith) hs0 (by ring)
  have hv_mem : v ∈ convexHull ℝ ({a, c, d, e} : Set _) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by linarith) ht0 (by ring)
  have hux : xCoord u = xCoord b := by
    rw [xCoord_add, xCoord_smul, xCoord_smul]
    dsimp only [s]
    have hne : xCoord c - xCoord a ≠ 0 := by linarith
    field_simp [hne]; ring
  have hvx : xCoord v = xCoord b := by
    rw [xCoord_add, xCoord_smul, xCoord_smul]
    dsimp only [t]
    have hne : xCoord e - xCoord d ≠ 0 := by linarith
    field_simp [hne]; ring
  have huy : yCoord u = (1 - s) * yCoord a + s * yCoord c := rfl
  have hvy : yCoord v = (1 - t) * yCoord d + t * yCoord e := rfl
  by_cases huv : yCoord u = yCoord v
  · have hby : yCoord b = yCoord u := by
      rcases hbracket with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hbu : b = u := point_ext hux.symm hby
    exact hbu ▸ hu_mem
  · rcases hbracket with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : yCoord v < yCoord u := lt_of_le_of_ne (h1.trans h2) (Ne.symm huv)
      set r := (yCoord b - yCoord v) / (yCoord u - yCoord v)
      have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have hr1 : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hb_eq : (1 - r) • v + r • u = b := by
        apply point_ext
        · rw [xCoord_add, xCoord_smul, xCoord_smul, hux, hvx]; ring
        · rw [yCoord_add, yCoord_smul, yCoord_smul]
          dsimp only [r]
          have hne : yCoord u - yCoord v ≠ 0 := by linarith
          field_simp [hne]; ring
      rw [← hb_eq]
      exact (convex_convexHull ℝ _) hv_mem hu_mem (by linarith) hr0 (by ring)
    · have hlt : yCoord u < yCoord v := lt_of_le_of_ne (h1.trans h2) huv
      set r := (yCoord b - yCoord u) / (yCoord v - yCoord u)
      have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have hr1 : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hb_eq : (1 - r) • u + r • v = b := by
        apply point_ext
        · rw [xCoord_add, xCoord_smul, xCoord_smul, hux, hvx]; ring
        · rw [yCoord_add, yCoord_smul, yCoord_smul]
          dsimp only [r]
          have hne : yCoord v - yCoord u ≠ 0 := by linarith
          field_simp [hne]; ring
      rw [← hb_eq]
      exact (convex_convexHull ℝ _) hu_mem hv_mem (by linarith) hr0 (by ring)

private lemma notMem_convexHull_of_sdiff {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ cfg.pts)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ⊆ (cfg.pts : Set _) \ {b}) :
    b ∉ convexHull ℝ S := by
  have hci := isInConvexPosition_iff_notMem_convexHull_sdiff.mp cfg.convexPos b hb
  exact fun hbS ↦ hci (convexHull_mono hS hbS)

/-- Upper hull is a strict cap: slopes strictly decrease from left to right. -/
theorem upperHull_slope_gt {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ cfg.upperHull) (hb : b ∈ cfg.upperHull) (hc : c ∈ cfg.upperHull)
    (hxab : xCoord a < xCoord b) (hxbc : xCoord b < xCoord c) :
    chordSlope b c < chordSlope a b := by
  classical
  have haP := cfg.upperHull_subset ha
  have hbP := cfg.upperHull_subset hb
  have hcP := cfg.upperHull_subset hc
  have hb_ne1 : b ≠ cfg.pStar := by
    intro h; subst h; linarith [cfg.xCoord_pStar_le haP]
  have hb_ne2 : b ≠ cfg.rightmost := by
    intro h; subst h; linarith [cfg.xCoord_le_rightmost hcP]
  have hb_above : 0 < orient2D cfg.pStar cfg.rightmost b := by
    simp only [upperHull, Finset.mem_filter] at hb
    rcases hb.2 with h1 | h2 | h3
    · exact absurd h1 hb_ne1
    · exact absurd h2 hb_ne2
    · exact h3
  have hba : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hxab
  have hbc : b ≠ c := fun h ↦ by subst h; exact lt_irrefl _ hxbc
  by_contra hle
  push Not at hle
  have hab_pos : 0 < xCoord b - xCoord a := by linarith
  have hbc_pos : 0 < xCoord c - xCoord b := by linarith
  have hca_pos : 0 < xCoord c - xCoord a := by linarith
  have hpr_pos : 0 < xCoord cfg.rightmost - xCoord cfg.pStar := by
    linarith [cfg.xCoord_pStar_le haP, cfg.xCoord_le_rightmost hcP]
  have hy_ac : yCoord b ≤ (1 - (xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord a +
      ((xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord c := by
    simp only [chordSlope] at hle
    rw [div_le_div_iff₀ hab_pos hbc_pos] at hle
    have hmul : yCoord b * (xCoord c - xCoord a) ≤
        (xCoord c - xCoord b) * yCoord a + (xCoord b - xCoord a) * yCoord c := by nlinarith
    have hdiv := (le_div_iff₀ hca_pos).mpr hmul
    have hrhs : ((xCoord c - xCoord b) * yCoord a + (xCoord b - xCoord a) * yCoord c) /
        (xCoord c - xCoord a) =
        (1 - (xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord a +
        ((xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord c := by
      field_simp [hca_pos.ne']; ring
    linarith
  have hy_pr : (1 - (xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
      yCoord cfg.pStar +
      ((xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
      yCoord cfg.rightmost ≤ yCoord b := by
    rw [orient2D_eq] at hb_above
    have hmul : (xCoord cfg.rightmost - xCoord b) * yCoord cfg.pStar +
        (xCoord b - xCoord cfg.pStar) * yCoord cfg.rightmost ≤
        yCoord b * (xCoord cfg.rightmost - xCoord cfg.pStar) := by nlinarith
    have hdiv := (div_le_iff₀ hpr_pos).mpr hmul
    have hlhs : ((xCoord cfg.rightmost - xCoord b) * yCoord cfg.pStar +
        (xCoord b - xCoord cfg.pStar) * yCoord cfg.rightmost) /
        (xCoord cfg.rightmost - xCoord cfg.pStar) =
        (1 - (xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
          yCoord cfg.pStar +
        ((xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
          yCoord cfg.rightmost := by
      field_simp [hpr_pos.ne']; ring
    linarith
  have hmem := mem_convexHull_of_vertical_bracket hxab hxbc
    (cfg.xCoord_pStar_le hbP) (cfg.xCoord_le_rightmost hbP) (sub_pos.mp hpr_pos)
    (Or.inl ⟨hy_pr, hy_ac⟩)
  have hsub : ({a, c, cfg.pStar, cfg.rightmost} : Set _) ⊆ (cfg.pts : Set _) \ {b} := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨haP, hba⟩
    · exact ⟨hcP, hbc.symm⟩
    · exact ⟨cfg.pStar_mem, hb_ne1.symm⟩
    · exact ⟨cfg.rightmost_mem, hb_ne2.symm⟩
  exact cfg.notMem_convexHull_of_sdiff hbP hsub hmem

/-- Every lower-hull point $b \in P_l$ lies strictly below any chord $\overline{ac}$ with
$a, c \in P$ and $x(a) < x(b) < x(c)$, so slopes strictly increase across $b$. -/
theorem lowerHull_slope_lt {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ cfg.pts) (hb : b ∈ cfg.lowerHull) (hc : c ∈ cfg.pts)
    (hxab : xCoord a < xCoord b) (hxbc : xCoord b < xCoord c) :
    chordSlope a b < chordSlope b c := by
  have hbP := cfg.lowerHull_subset hb
  have hb_below : orient2D cfg.pStar cfg.rightmost b < 0 := cfg.orient2D_neg_of_mem_lowerHull hb
  have hb_bet := cfg.xCoord_between_of_mem_lowerHull hb
  have hba : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hxab
  have hbc : b ≠ c := fun h ↦ by subst h; exact lt_irrefl _ hxbc
  have hb_ne1 : b ≠ cfg.pStar := cfg.ne_pStar_of_mem_lowerHull hb
  have hb_ne2 : b ≠ cfg.rightmost := by
    intro h; subst h; exact lt_irrefl _ hb_bet.2
  by_contra hle
  push Not at hle
  have hab_pos : 0 < xCoord b - xCoord a := by linarith
  have hbc_pos : 0 < xCoord c - xCoord b := by linarith
  have hca_pos : 0 < xCoord c - xCoord a := by linarith
  have hpr_pos : 0 < xCoord cfg.rightmost - xCoord cfg.pStar := by linarith [hb_bet.1, hb_bet.2]
  have hy_ac : (1 - (xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord a +
      ((xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord c ≤ yCoord b := by
    simp only [chordSlope] at hle
    rw [div_le_div_iff₀ hbc_pos hab_pos] at hle
    have hmul : (xCoord c - xCoord b) * yCoord a + (xCoord b - xCoord a) * yCoord c ≤
        yCoord b * (xCoord c - xCoord a) := by nlinarith
    have hdiv := (div_le_iff₀ hca_pos).mpr hmul
    have hlhs : ((xCoord c - xCoord b) * yCoord a + (xCoord b - xCoord a) * yCoord c) /
        (xCoord c - xCoord a) =
        (1 - (xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord a +
        ((xCoord b - xCoord a) / (xCoord c - xCoord a)) * yCoord c := by
      field_simp [hca_pos.ne']; ring
    linarith
  have hy_pr : yCoord b ≤
      (1 - (xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
        yCoord cfg.pStar +
      ((xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
        yCoord cfg.rightmost := by
    rw [orient2D_eq] at hb_below
    have hmul : yCoord b * (xCoord cfg.rightmost - xCoord cfg.pStar) ≤
        (xCoord cfg.rightmost - xCoord b) * yCoord cfg.pStar +
        (xCoord b - xCoord cfg.pStar) * yCoord cfg.rightmost := by nlinarith
    have hdiv := (le_div_iff₀ hpr_pos).mpr hmul
    have hrhs : ((xCoord cfg.rightmost - xCoord b) * yCoord cfg.pStar +
        (xCoord b - xCoord cfg.pStar) * yCoord cfg.rightmost) /
        (xCoord cfg.rightmost - xCoord cfg.pStar) =
        (1 - (xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
          yCoord cfg.pStar +
        ((xCoord b - xCoord cfg.pStar) / (xCoord cfg.rightmost - xCoord cfg.pStar)) *
          yCoord cfg.rightmost := by
      field_simp [hpr_pos.ne']; ring
    linarith
  have hmem := mem_convexHull_of_vertical_bracket hxab hxbc
    hb_bet.1.le hb_bet.2.le (sub_pos.mp hpr_pos) (Or.inr ⟨hy_ac, hy_pr⟩)
  have hsub : ({a, c, cfg.pStar, cfg.rightmost} : Set _) ⊆ (cfg.pts : Set _) \ {b} := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨ha, hba⟩
    · exact ⟨hc, hbc.symm⟩
    · exact ⟨cfg.pStar_mem, hb_ne1.symm⟩
    · exact ⟨cfg.rightmost_mem, hb_ne2.symm⟩
  exact cfg.notMem_convexHull_of_sdiff hbP hsub hmem

/-! ### Left-to-right ordering of $P_u$ and highest point $p_h$ -/

/-- Number of upper-hull points $t = |P_u|$. -/
noncomputable def upperCard : ℕ := cfg.upperHull.card

/-- $1 \le t$ since $p^* \in P_u$. -/
theorem one_le_upperCard : 1 ≤ cfg.upperCard :=
  Finset.card_pos.mpr ⟨cfg.pStar, cfg.pStar_mem_upperHull⟩

/-- $t \le |P|$. -/
theorem upperCard_le_card : cfg.upperCard ≤ cfg.pts.card :=
  Finset.card_le_card cfg.upperHull_subset

private lemma card_upperHull_xCoords (cfg : ConvexSweepSetup) :
    (by classical exact (cfg.upperHull.image xCoord).card) = cfg.upperCard := by
  classical
  refine Finset.card_image_of_injOn fun a ha b hb hxeq ↦ ?_
  by_contra hne
  exact cfg.distinctX a (cfg.upperHull_subset ha) b (cfg.upperHull_subset hb) hne hxeq

private noncomputable def upperXEmb (cfg : ConvexSweepSetup) : Fin cfg.upperCard ↪o ℝ := by
  classical
  exact (cfg.upperHull.image xCoord).orderEmbOfFin (card_upperHull_xCoords cfg)

private lemma exists_upperPt_at (cfg : ConvexSweepSetup) (i : Fin cfg.upperCard) :
    ∃ p ∈ cfg.upperHull, xCoord p = upperXEmb cfg i := by
  classical
  have hmem : upperXEmb cfg i ∈ cfg.upperHull.image xCoord :=
    Finset.orderEmbOfFin_mem _ _ i
  exact Finset.mem_image.mp hmem

/-- The $i$-th point $p_i$ of $P_u$ (0-indexed: $0 \le i < t$, with $p_0 = p^*$ and
$p_{t-1} = \hat{p}$). -/
noncomputable def upperPt (i : Fin cfg.upperCard) : EuclideanSpace ℝ (Fin 2) :=
  (exists_upperPt_at cfg i).choose

/-- Every `upperPt i` belongs to `cfg.upperHull`. -/
theorem upperPt_mem (i : Fin cfg.upperCard) : cfg.upperPt i ∈ cfg.upperHull :=
  (exists_upperPt_at cfg i).choose_spec.1

private lemma xCoord_upperPt_eq (cfg : ConvexSweepSetup) (i : Fin cfg.upperCard) :
    xCoord (cfg.upperPt i) = upperXEmb cfg i :=
  (exists_upperPt_at cfg i).choose_spec.2

/-- Every point of `cfg.upperHull` equals `cfg.upperPt i` for some `i`. -/
theorem exists_upperPt_eq {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cfg.upperHull) :
    ∃ i : Fin cfg.upperCard, cfg.upperPt i = p := by
  classical
  have hxmem : xCoord p ∈ ((cfg.upperHull.image xCoord : Finset ℝ) : Set ℝ) :=
    Finset.mem_image_of_mem xCoord hp
  rw [← Finset.range_orderEmbOfFin (cfg.upperHull.image xCoord) (card_upperHull_xCoords cfg)]
    at hxmem
  rcases hxmem with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hxeq : xCoord (cfg.upperPt i) = xCoord p := (xCoord_upperPt_eq cfg i).trans hi
  by_contra hne
  exact cfg.distinctX (cfg.upperPt i) (cfg.upperHull_subset (cfg.upperPt_mem i)) p
    (cfg.upperHull_subset hp) hne hxeq

/-- `upperPt` is strictly increasing in $x$-coordinate. -/
theorem xCoord_upperPt_strictMono :
    StrictMono (fun i : Fin cfg.upperCard ↦ xCoord (cfg.upperPt i)) := by
  intro i j hij
  dsimp only
  rw [xCoord_upperPt_eq cfg i, xCoord_upperPt_eq cfg j]
  exact (upperXEmb cfg).strictMono hij

/-- Injectivity of `upperPt`. -/
theorem upperPt_injective : Function.Injective cfg.upperPt :=
  fun _ _ h ↦ cfg.xCoord_upperPt_strictMono.injective (congrArg xCoord h)

/-- $p_0 = p^*$. -/
theorem upperPt_zero : cfg.upperPt ⟨0, cfg.one_le_upperCard⟩ = cfg.pStar := by
  obtain ⟨i, hi⟩ := cfg.exists_upperPt_eq cfg.pStar_mem_upperHull
  by_cases hi0 : i = ⟨0, cfg.one_le_upperCard⟩
  · rwa [← hi0]
  · have hlt : (⟨0, cfg.one_le_upperCard⟩ : Fin cfg.upperCard) < i :=
      Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
    have hx1 := cfg.xCoord_upperPt_strictMono hlt
    dsimp only at hx1
    rw [hi] at hx1
    linarith [cfg.xCoord_pStar_le
      (cfg.upperHull_subset (cfg.upperPt_mem ⟨0, cfg.one_le_upperCard⟩))]

/-- The index $h \in \mathrm{Fin}\, t$ of the upper-hull point with maximum $y$-coordinate. -/
noncomputable def highestIdx : Fin cfg.upperCard :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin cfg.upperCard))
    (fun i ↦ yCoord (cfg.upperPt i)) ⟨⟨0, cfg.one_le_upperCard⟩, Finset.mem_univ _⟩).choose

/-- Maximality of $y(p_h)$ over all upper-hull points. -/
theorem yCoord_le_highest (i : Fin cfg.upperCard) :
    yCoord (cfg.upperPt i) ≤ yCoord (cfg.upperPt cfg.highestIdx) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin cfg.upperCard))
    (fun i ↦ yCoord (cfg.upperPt i))
    ⟨⟨0, cfg.one_le_upperCard⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)

/-- Strict maximality of $y(p_h)$ over all other upper-hull points. -/
theorem yCoord_lt_highest {i : Fin cfg.upperCard} (hne : i ≠ cfg.highestIdx) :
    yCoord (cfg.upperPt i) < yCoord (cfg.upperPt cfg.highestIdx) :=
  lt_of_le_of_ne (cfg.yCoord_le_highest i)
    (cfg.distinctY _ (cfg.upperHull_subset (cfg.upperPt_mem i)) _
      (cfg.upperHull_subset (cfg.upperPt_mem cfg.highestIdx))
      (fun h ↦ hne (cfg.upperPt_injective h)))

/-- On $[0, h]$, $y(p_i)$ strictly increases. -/
theorem yCoord_upperPt_lt_of_le_highest {i j : Fin cfg.upperCard}
    (hij : i < j) (hjh : j ≤ cfg.highestIdx) :
    yCoord (cfg.upperPt i) < yCoord (cfg.upperPt j) := by
  by_cases hjeq : j = cfg.highestIdx
  · subst hjeq
    exact cfg.yCoord_lt_highest hij.ne
  · have hjh' : j < cfg.highestIdx := lt_of_le_of_ne hjh hjeq
    have hslope := cfg.upperHull_slope_gt (cfg.upperPt_mem i) (cfg.upperPt_mem j)
      (cfg.upperPt_mem cfg.highestIdx) (cfg.xCoord_upperPt_strictMono hij)
      (cfg.xCoord_upperPt_strictMono hjh')
    have hpos_jh : 0 < chordSlope (cfg.upperPt j) (cfg.upperPt cfg.highestIdx) :=
      div_pos (sub_pos.mpr (cfg.yCoord_lt_highest hjeq))
        (sub_pos.mpr (cfg.xCoord_upperPt_strictMono hjh'))
    have hpos_ij : 0 < chordSlope (cfg.upperPt i) (cfg.upperPt j) := hpos_jh.trans hslope
    have hxij : 0 < xCoord (cfg.upperPt j) - xCoord (cfg.upperPt i) :=
      sub_pos.mpr (cfg.xCoord_upperPt_strictMono hij)
    simp only [chordSlope] at hpos_ij
    exact sub_pos.mp ((div_pos_iff_of_pos_right hxij).mp hpos_ij)

/-- On $[h, t)$, $y(p_i)$ strictly decreases. -/
theorem yCoord_upperPt_gt_of_highest_le {i j : Fin cfg.upperCard}
    (hhi : cfg.highestIdx ≤ i) (hij : i < j) :
    yCoord (cfg.upperPt j) < yCoord (cfg.upperPt i) := by
  by_cases hieq : i = cfg.highestIdx
  · subst hieq
    exact cfg.yCoord_lt_highest hij.ne'
  · have hhi' : cfg.highestIdx < i := lt_of_le_of_ne hhi (Ne.symm hieq)
    have hslope := cfg.upperHull_slope_gt (cfg.upperPt_mem cfg.highestIdx) (cfg.upperPt_mem i)
      (cfg.upperPt_mem j) (cfg.xCoord_upperPt_strictMono hhi')
      (cfg.xCoord_upperPt_strictMono hij)
    have hneg_hi : chordSlope (cfg.upperPt cfg.highestIdx) (cfg.upperPt i) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (cfg.yCoord_lt_highest hieq))
        (sub_pos.mpr (cfg.xCoord_upperPt_strictMono hhi'))
    have hneg_ij : chordSlope (cfg.upperPt i) (cfg.upperPt j) < 0 := hslope.trans hneg_hi
    have hxij : 0 < xCoord (cfg.upperPt j) - xCoord (cfg.upperPt i) :=
      sub_pos.mpr (cfg.xCoord_upperPt_strictMono hij)
    simp only [chordSlope] at hneg_ij
    have hnum : yCoord (cfg.upperPt j) - yCoord (cfg.upperPt i) < 0 := by
      simpa using (div_lt_iff₀ hxij).mp hneg_ij
    exact sub_neg.mp hnum

/-- For $0 < i \le h$ and any $p \in P_l$ with $x(p) < x(p_i)$, we have $y(p) < y(p_i)$. -/
theorem yCoord_lt_upperPt_of_mem_lowerHull {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ cfg.lowerHull) {i : Fin cfg.upperCard}
    (hi0 : 0 < i.1) (hih : i ≤ cfg.highestIdx) (hxp : xCoord p < xCoord (cfg.upperPt i)) :
    yCoord p < yCoord (cfg.upperPt i) := by
  have hp_bet := cfg.xCoord_between_of_mem_lowerHull hp
  have hp_below := cfg.orient2D_neg_of_mem_lowerHull hp
  have hi_above := cfg.orient2D_nonneg_of_mem_upperHull (cfg.upperPt_mem i)
  have hpr_pos : 0 < xCoord cfg.rightmost - xCoord cfg.pStar := by linarith [hp_bet.1, hp_bet.2]
  rw [orient2D_eq] at hp_below hi_above
  by_cases hm : yCoord cfg.pStar ≤ yCoord cfg.rightmost
  · nlinarith
  · push Not at hm
    have hyp : yCoord p < yCoord cfg.pStar := by nlinarith
    have hyi : yCoord cfg.pStar < yCoord (cfg.upperPt i) := by
      rw [← cfg.upperPt_zero]
      exact cfg.yCoord_upperPt_lt_of_le_highest (Fin.mk_lt_mk.mpr hi0) hih
    linarith

end ConvexSweepSetup

end Papers.arxiv_2506_21926
