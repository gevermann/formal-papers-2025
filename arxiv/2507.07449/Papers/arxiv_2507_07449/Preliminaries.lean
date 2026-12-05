module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "A sequence of compact
   metric spaces and an isometric embedding into the Gromov-Hausdorff space", arXiv:2507.07449,
   https://arxiv.org/abs/2507.07449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_07449/README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Preliminaries for Isometric Embeddings into the Gromov–Hausdorff Space

This module formalizes Sections 1 and 2 of Takuma Byakuno's preprint *A sequence of compact metric
spaces and an isometric embedding into the Gromov-Hausdorff space* (`arXiv:2507.07449`), providing
the basic metric, scaling, diameter, and ordinal-sum preliminaries used in the main construction:

- Scaled compact metric spaces (`ScaledSpace`), their metric and compactness instances, and
  diameter scaling (`diam_scaledSpace`).
- The diameter function (`ghDiam`) on `GromovHausdorff.GHSpace`, its basic properties, and the
  diameter-level subsets `ghSphere` and `ghBall`.
- Section 1 scaling and one-point distance identities:
  - `ghDist_punit_eq_half_diam`: $d_{\mathrm{GH}}(X, \mathbf{1}) = \frac{1}{2} \mathrm{diam}(X)$,
  - `abs_diam_sub_le_two_mul_ghDist` and `abs_ghDiam_sub_le_two_mul_dist`: $2$-Lipschitzness of
    the diameter function on `GromovHausdorff.GHSpace`,
  - `ghDist_scaledSpace`: $d_{\mathrm{GH}}(tX, tY) = t\, d_{\mathrm{GH}}(X, Y)$,
  - `ghDist_scaledSpace_self`: $d_{\mathrm{GH}}(tX, sX) = \frac{1}{2} |t - s|\, \mathrm{diam}(X)$.
- Section 2 metric-axiom properties of `GromovHausdorff.ghDist`
  (`ghDist_le_half_max_diam`, `ghDist_nonneg_le_max_diam`, `ghDist_symm`, `ghDist_triangle`,
  `ghDist_eq_zero_iff_isometryEquiv`).
- The well-ordered index type `SumIndex` ($0 < 1 < 2 < \cdots < \omega < \omega + 1$), finite
  supremum sums (`finSupSum`, `finSupSum_eq_tsum`), the auxiliary spacing function `rPrime`, and
  cumulative distance sums `cumSum` with strict monotonicity, gap lower bounds, and convergence
  to the $\omega$-level sum.

## Main declarations

- `Papers.arxiv_2507_07449.ScaledSpace`, `Papers.arxiv_2507_07449.diam_scaledSpace`
- `Papers.arxiv_2507_07449.ghDiam`, `Papers.arxiv_2507_07449.ghSphere`,
  `Papers.arxiv_2507_07449.ghBall`
- `Papers.arxiv_2507_07449.ghDist_punit_eq_half_diam`,
  `Papers.arxiv_2507_07449.abs_diam_sub_le_two_mul_ghDist`,
  `Papers.arxiv_2507_07449.abs_ghDiam_sub_le_two_mul_dist`,
  `Papers.arxiv_2507_07449.ghDist_scaledSpace`,
  `Papers.arxiv_2507_07449.ghDist_scaledSpace_self`
- `Papers.arxiv_2507_07449.ghDist_le_half_max_diam`,
  `Papers.arxiv_2507_07449.ghDist_nonneg_le_max_diam`,
  `Papers.arxiv_2507_07449.ghDist_symm`, `Papers.arxiv_2507_07449.ghDist_triangle`,
  `Papers.arxiv_2507_07449.ghDist_eq_zero_iff_isometryEquiv`
- `Papers.arxiv_2507_07449.SumIndex`, `Papers.arxiv_2507_07449.rPrime`,
  `Papers.arxiv_2507_07449.finSupSum`, `Papers.arxiv_2507_07449.finSupSum_eq_tsum`,
  `Papers.arxiv_2507_07449.cumSum`, `Papers.arxiv_2507_07449.cumSum_strictMono`,
  `Papers.arxiv_2507_07449.cumSum_sub_eq_three_mul_tsum`,
  `Papers.arxiv_2507_07449.cumSum_gap_ge_three_mul`,
  `Papers.arxiv_2507_07449.tendsto_cumSum_nat`

## Source correspondence

In `CP_GHBs2GHBs.tex` (`arXiv:2507.07449`):
- Section 1 (scaling and diameter identities `(1)`–`(3)`, $2$-Lipschitzness of $\mathrm{diam}$,
  and $\mathcal{B}_s$, $\mathcal{B}_{\le s}$): `ScaledSpace`, `ghDiam`,
  `ghDist_punit_eq_half_diam`, `abs_diam_sub_le_two_mul_ghDist`,
  `abs_ghDiam_sub_le_two_mul_dist`, `ghDist_scaledSpace`, `ghDist_scaledSpace_self`, `ghSphere`,
  `ghBall`.
- Section 2 (correspondence distortion, Gromov–Hausdorff distance properties `(1)`–`(4)`, and
  ordered index sums up to $\omega + 1$): `ghDist_le_half_max_diam`, `ghDist_nonneg_le_max_diam`,
  `ghDist_symm`, `ghDist_triangle`, `ghDist_eq_zero_iff_isometryEquiv`, `SumIndex`, `rPrime`,
  `finSupSum`, `finSupSum_eq_tsum`, `cumSum`.

## Formalization Notes

None in the sections formalized by this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_07449

open Filter Function GromovHausdorff Metric Set
open scoped ENNReal Topology

/-! ### Scaled Metric Spaces -/

section ScaledSpace

universe u v

/-- Rescaling of a space `X` by a scalar `t : ℝ`, carrying points of `X` with rescaled metric
`t * dist x y` whenever `Fact (0 < t)`. -/
@[ext]
structure ScaledSpace (t : ℝ) (X : Type u) where
  /-- The underlying point in `X`. -/
  val : X

/-- Nonemptiness of `ScaledSpace t X` inherited from `X`. -/
instance instNonempty {t : ℝ} {X : Type u} [Nonempty X] : Nonempty (ScaledSpace t X) :=
  ‹Nonempty X›.map ScaledSpace.mk

/-- Metric space structure on `ScaledSpace t X` with distance `(x, y) ↦ t * dist x.val y.val`
for `0 < t`. -/
instance instMetricSpace {t : ℝ} {X : Type u} [MetricSpace X] [Fact (0 < t)] :
    MetricSpace (ScaledSpace t X) where
  dist x y := t * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    have ht : 0 < t := Fact.out
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) ht.le
  eq_of_dist_eq_zero {x y} hxy := by
    have ht : 0 < t := Fact.out
    rcases mul_eq_zero.1 hxy with ht0 | hd0
    · exact (ht.ne' ht0).elim
    · exact ScaledSpace.ext (eq_of_dist_eq_zero hd0)

/-- Distance formula on `ScaledSpace t X`. -/
@[simp, grind =]
theorem dist_eq {t : ℝ} {X : Type u} [MetricSpace X] [Fact (0 < t)]
    (x y : ScaledSpace t X) :
    dist x y = t * dist x.val y.val :=
  rfl

/-- Compactness of `ScaledSpace t X` when `X` is a compact metric space and `0 < t`. -/
instance instCompactSpace {t : ℝ} {X : Type u} [MetricSpace X] [CompactSpace X] [Fact (0 < t)] :
    CompactSpace (ScaledSpace t X) := by
  have ht : 0 < t := Fact.out
  have hcont : Continuous (ScaledSpace.mk : X → ScaledSpace t X) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / t, div_pos hε ht, fun y hy ↦ ?_⟩
    rw [dist_eq]
    exact (mul_lt_mul_of_pos_left hy ht).trans_eq (mul_div_cancel₀ ε ht.ne')
  rw [← isCompact_univ_iff,
    show (univ : Set (ScaledSpace t X)) = ScaledSpace.mk '' univ from
      (image_univ_of_surjective fun x ↦ ⟨x.val, rfl⟩).symm]
  exact isCompact_univ.image hcont

/-- The diameter of `ScaledSpace t X` scales `Metric.diam (univ : Set X)` by `t`. -/
@[simp, grind =]
theorem diam_scaledSpace {t : ℝ} {X : Type u} [MetricSpace X] [CompactSpace X] [Fact (0 < t)] :
    Metric.diam (univ : Set (ScaledSpace t X)) = t * Metric.diam (univ : Set X) := by
  have ht : 0 < t := Fact.out
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (mul_nonneg ht.le diam_nonneg) fun x _ y _ ↦ ?_
    rw [dist_eq]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x.val) (mem_univ y.val)) ht.le
  · have hbound : ∀ x ∈ (univ : Set X), ∀ y ∈ (univ : Set X),
        dist x y ≤ Metric.diam (univ : Set (ScaledSpace t X)) / t := fun x _ y _ ↦ by
      rw [le_div_iff₀ ht, mul_comm, ← dist_eq (t := t) ⟨x⟩ ⟨y⟩]
      exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    have hdiv := diam_le_of_forall_dist_le (div_nonneg diam_nonneg ht.le) hbound
    exact (mul_le_mul_of_nonneg_left hdiv ht.le).trans_eq (mul_div_cancel₀ _ ht.ne')

end ScaledSpace

/-! ### Diameter on `GHSpace` and Level Subsets -/

section Diameter

universe u v w

/-- Diameter of an equivalence class in `GromovHausdorff.GHSpace`, measured on its canonical
representative. -/
noncomputable def ghDiam (p : GHSpace) : ℝ :=
  Metric.diam (univ : Set p.Rep)

/-- Definitional formula for `ghDiam`. -/
lemma ghDiam_def (p : GHSpace) : ghDiam p = Metric.diam (univ : Set p.Rep) :=
  rfl

/-- `ghDiam` is nonnegative for every point in `GromovHausdorff.GHSpace`. -/
lemma ghDiam_nonneg (p : GHSpace) : 0 ≤ ghDiam p :=
  diam_nonneg

private lemma isometryEquiv_diam_univ {X : Type u} [MetricSpace X] {Y : Type v} [MetricSpace Y]
    (e : X ≃ᵢ Y) : Metric.diam (univ : Set X) = Metric.diam (univ : Set Y) := by
  rw [← e.isometry.diam_range, e.range_eq_univ]

/-- The `ghDiam` of `toGHSpace X` equals the metric diameter of `X`. -/
@[simp, grind =]
theorem ghDiam_toGHSpace (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDiam (toGHSpace X) = Metric.diam (univ : Set X) := by
  have heq : toGHSpace (toGHSpace X).Rep = toGHSpace X := GHSpace.toGHSpace_rep _
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 heq
  exact isometryEquiv_diam_univ e

/-- The diameter of the one-point Gromov–Hausdorff class `toGHSpace PUnit` is `0`. -/
theorem ghDiam_punit : ghDiam (toGHSpace PUnit) = 0 := by
  rw [ghDiam_toGHSpace, diam_subsingleton subsingleton_univ]

/-- The Gromov–Hausdorff sphere $\mathcal{B}_s$ consisting of compact metric spaces of diameter
exactly `s`. -/
def ghSphere (s : ℝ) : Set GHSpace :=
  {p | ghDiam p = s}

/-- Definitional formula for `ghSphere`. -/
lemma ghSphere_def (s : ℝ) : ghSphere s = {p | ghDiam p = s} :=
  rfl

/-- Membership characterization for `ghSphere`. -/
@[simp, grind =]
lemma mem_ghSphere_iff {s : ℝ} {p : GHSpace} : p ∈ ghSphere s ↔ ghDiam p = s :=
  Iff.rfl

/-- The Gromov–Hausdorff ball $\mathcal{B}_{\le s}$ consisting of compact metric spaces of
diameter at most `s`. -/
def ghBall (s : ℝ) : Set GHSpace :=
  {p | ghDiam p ≤ s}

/-- Definitional formula for `ghBall`. -/
lemma ghBall_def (s : ℝ) : ghBall s = {p | ghDiam p ≤ s} :=
  rfl

/-- Membership characterization for `ghBall`. -/
@[simp, grind =]
lemma mem_ghBall_iff {s : ℝ} {p : GHSpace} : p ∈ ghBall s ↔ ghDiam p ≤ s :=
  Iff.rfl

/-- The one-point space belongs to `ghBall s` whenever `0 ≤ s`. -/
lemma punit_mem_ghBall {s : ℝ} (hs : 0 ≤ s) : toGHSpace PUnit ∈ ghBall s := by
  simpa only [mem_ghBall_iff, ghDiam_punit] using hs
end Diameter

/-! ### Section 1–2 Gromov–Hausdorff Identities and Metric Axioms -/

section GHProperties

universe u v w

private lemma correspondenceEDistortion_univ_punit {X : Type u} [MetricSpace X] :
    correspondenceEDistortion (univ : Set (X × PUnit.{1})) = Metric.ediam (univ : Set X) := by
  rw [correspondenceEDistortion_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p _ ↦ iSup₂_le fun q _ ↦ ?_
    rw [Subsingleton.elim p.2 q.2, dist_self, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg, ← edist_dist]
    exact edist_le_ediam_of_mem (mem_univ p.1) (mem_univ q.1)
  · refine ediam_le fun x _ y _ ↦ ?_
    let p₀ : X × PUnit.{1} := (x, PUnit.unit)
    let q₀ : X × PUnit.{1} := (y, PUnit.unit)
    have hle : edist (dist p₀.1 q₀.1) (dist p₀.2 q₀.2) ≤
        ⨆ q ∈ (univ : Set (X × PUnit.{1})), edist (dist p₀.1 q.1) (dist p₀.2 q.2) :=
      le_iSup₂ (f := fun q (_ : q ∈ (univ : Set (X × PUnit.{1}))) ↦
        edist (dist p₀.1 q.1) (dist p₀.2 q.2)) q₀ (mem_univ _)
    refine le_trans ?_ (le_iSup₂_of_le p₀ (mem_univ _) hle)
    simp [p₀, q₀, dist_self, edist_dist, abs_of_nonneg dist_nonneg]

/-- The Gromov–Hausdorff distance from a nonempty compact metric space `X` to the one-point space
`PUnit` equals half the diameter of `X`. -/
theorem ghDist_punit_eq_half_diam (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDist X PUnit.{v + 1} = (1 / 2) * Metric.diam (univ : Set X) := by
  have he : ghDist X PUnit.{v + 1} = ghDist X PUnit.{1} := by
    let e : PUnit.{v + 1} ≃ᵢ PUnit.{1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    simp only [ghDist, toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨e⟩]
  rw [he, ghDist_eq_half_sInf_correspondenceDistortion]
  congr 1
  set S := correspondenceDistortion '' {R : Set (X × PUnit.{1}) | IsMetricCorrespondence R}
  have hS_eq : S = {Metric.diam (univ : Set X)} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨R, hR, rfl⟩
      rw [mem_singleton_iff, correspondenceDistortion_def]
      have hR_eq : R = univ := by
        ext ⟨x, u⟩
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        obtain ⟨v, hxv⟩ := (isMetricCorrespondence_iff.1 hR).1 x
        rwa [Subsingleton.elim u v]
      rw [hR_eq, correspondenceEDistortion_univ_punit, Metric.diam]
    · rintro d hd
      rw [mem_singleton_iff] at hd
      subst hd
      refine ⟨univ, isMetricCorrespondence_univ, ?_⟩
      rw [correspondenceDistortion_def, correspondenceEDistortion_univ_punit, Metric.diam]
  rw [hS_eq, csInf_singleton]

/-- Symmetry of `GromovHausdorff.ghDist`. -/
theorem ghDist_symm (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y = ghDist Y X := by
  simp only [ghDist, dist_comm]

/-- Triangle inequality for `GromovHausdorff.ghDist`. -/
theorem ghDist_triangle (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (Z : Type w) [MetricSpace Z] [CompactSpace Z] [Nonempty Z] :
    ghDist X Z ≤ ghDist X Y + ghDist Y Z := by
  simp only [ghDist]
  exact dist_triangle _ _ _

/-- Two nonempty compact metric spaces have Gromov–Hausdorff distance `0` if and only if they are
isometrically equivalent. -/
theorem ghDist_eq_zero_iff_isometryEquiv (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) := by
  rw [ghDist, dist_eq_zero, toGHSpace_eq_toGHSpace_iff_isometryEquiv]

/-- The $2$-Lipschitz inequality for diameters under Gromov–Hausdorff distance:
$|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le 2\, d_{\mathrm{GH}}(X, Y)$. -/
theorem abs_diam_sub_le_two_mul_ghDist (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    |Metric.diam (univ : Set X) - Metric.diam (univ : Set Y)| ≤ 2 * ghDist X Y := by
  have h1 : Metric.diam (univ : Set X) - Metric.diam (univ : Set Y) ≤ 2 * ghDist X Y := by
    have htri := ghDist_triangle X Y PUnit.{1}
    rw [ghDist_punit_eq_half_diam X, ghDist_punit_eq_half_diam Y] at htri
    linarith
  have h2 : Metric.diam (univ : Set Y) - Metric.diam (univ : Set X) ≤ 2 * ghDist X Y := by
    have htri := ghDist_triangle Y X PUnit.{1}
    rw [ghDist_punit_eq_half_diam Y, ghDist_punit_eq_half_diam X, ghDist_symm Y X] at htri
    linarith
  exact abs_le.2 ⟨by linarith, h1⟩

/-- The diameter function `ghDiam` is $2$-Lipschitz on `GromovHausdorff.GHSpace`. -/
theorem abs_ghDiam_sub_le_two_mul_dist (p q : GHSpace) :
    |ghDiam p - ghDiam q| ≤ 2 * dist p q := by
  simpa only [ghDiam_def, dist_ghDist] using abs_diam_sub_le_two_mul_ghDist p.Rep q.Rep

private lemma ghDist_scaledSpace_le {t : ℝ} [Fact (0 < t)]
    (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist (ScaledSpace t X) (ScaledSpace t Y) ≤ t * ghDist X Y := by
  have ht : 0 < t := Fact.out
  set SX := correspondenceDistortion '' {R : Set (X × Y) | IsMetricCorrespondence R}
  have hSX_ne : SX.Nonempty := ⟨_, univ, isMetricCorrespondence_univ, rfl⟩
  have hle : 2 * ghDist (ScaledSpace t X) (ScaledSpace t Y) ≤ t * sInf SX := by
    rw [← div_le_iff₀' ht]
    refine le_csInf hSX_ne fun d ⟨R, hR, hd⟩ ↦ ?_
    rw [← hd, div_le_iff₀' ht]
    let R' : Set (ScaledSpace t X × ScaledSpace t Y) := {p | (p.1.val, p.2.val) ∈ R}
    have hR' : IsMetricCorrespondence R' := by
      refine isMetricCorrespondence_iff.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨y, hy⟩ := (isMetricCorrespondence_iff.1 hR).1 x.val
        exact ⟨⟨y⟩, hy⟩
      · obtain ⟨x, hx⟩ := (isMetricCorrespondence_iff.1 hR).2 y.val
        exact ⟨⟨x⟩, hx⟩
    have hfin := correspondenceEDistortion_ne_top R
    have hgh := ghDist_le_of_isMetricCorrespondence hR'
      (r := (t * correspondenceDistortion R) / 2) fun p hp q hq ↦ by
        rw [dist_eq, dist_eq, ← mul_sub, abs_mul, abs_of_pos ht]
        have hsub := abs_dist_sub_le_correspondenceDistortion hfin hp hq
        linarith [mul_le_mul_of_nonneg_left hsub ht.le]
    linarith
  have hghXY := ghDist_eq_half_sInf_correspondenceDistortion (X := X) (Y := Y)
  have h2XY : sInf SX = 2 * ghDist X Y := by linarith
  rw [h2XY] at hle
  linarith

/-- Scaling both spaces by `t > 0` scales the Gromov–Hausdorff distance by `t`. -/
theorem ghDist_scaledSpace {t : ℝ} [Fact (0 < t)]
    (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist (ScaledSpace t X) (ScaledSpace t Y) = t * ghDist X Y := by
  have ht : 0 < t := Fact.out
  refine le_antisymm (ghDist_scaledSpace_le X Y) ?_
  have _ : Fact (0 < t⁻¹) := ⟨inv_pos.2 ht⟩
  have hinv := ghDist_scaledSpace_le (t := t⁻¹) (ScaledSpace t X) (ScaledSpace t Y)
  let eX : ScaledSpace t⁻¹ (ScaledSpace t X) ≃ᵢ X :=
    { toFun := fun x ↦ x.val.val
      invFun := fun x ↦ ⟨⟨x⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        simp only [dist_eq]
        rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] }
  let eY : ScaledSpace t⁻¹ (ScaledSpace t Y) ≃ᵢ Y :=
    { toFun := fun y ↦ y.val.val
      invFun := fun y ↦ ⟨⟨y⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        simp only [dist_eq]
        rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] }
  have hEq : ghDist (ScaledSpace t⁻¹ (ScaledSpace t X)) (ScaledSpace t⁻¹ (ScaledSpace t Y)) =
      ghDist X Y := by
    simp only [ghDist,
      (toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨eX⟩),
      (toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨eY⟩)]
  rw [hEq] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv ht.le
  rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul

/-- The Gromov–Hausdorff distance between two positive rescalings `tX` and `sX` of a nonempty
compact metric space `X` equals $\frac{1}{2} |t - s|\, \mathrm{diam}(X)$. -/
theorem ghDist_scaledSpace_self {t s : ℝ} [Fact (0 < t)] [Fact (0 < s)]
    (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDist (ScaledSpace t X) (ScaledSpace s X) =
      (1 / 2) * |t - s| * Metric.diam (univ : Set X) := by
  refine le_antisymm ?_ ?_
  · let R : Set (ScaledSpace t X × ScaledSpace s X) := {p | p.1.val = p.2.val}
    have hR : IsMetricCorrespondence R :=
      isMetricCorrespondence_iff.2 ⟨fun x ↦ ⟨⟨x.val⟩, rfl⟩, fun y ↦ ⟨⟨y.val⟩, rfl⟩⟩
    refine ghDist_le_of_isMetricCorrespondence hR fun p hp q hq ↦ ?_
    have hp' : p.1.val = p.2.val := hp
    have hq' : q.1.val = q.2.val := hq
    rw [dist_eq, dist_eq, hp', hq', ← sub_mul, abs_mul,
      abs_of_nonneg (dist_nonneg (x := p.2.val) (y := q.2.val))]
    have hdle := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p.2.val) (mem_univ q.2.val)
    have hmul := mul_le_mul_of_nonneg_left hdle (abs_nonneg (t - s))
    linarith
  · have htri := abs_diam_sub_le_two_mul_ghDist (ScaledSpace t X) (ScaledSpace s X)
    rw [diam_scaledSpace, diam_scaledSpace, ← sub_mul, abs_mul,
      abs_of_nonneg (diam_nonneg (s := (univ : Set X)))] at htri
    linarith

/-- Diameter bound on `GromovHausdorff.ghDist`:
$d_{\mathrm{GH}}(X, Y) \le \frac{1}{2} \max(\mathrm{diam}(X), \mathrm{diam}(Y))$. -/
theorem ghDist_le_half_max_diam (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y ≤ (1 / 2) * max (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y)) := by
  refine ghDist_le_of_isMetricCorrespondence isMetricCorrespondence_univ fun p _ q _ ↦ ?_
  have hx0 : 0 ≤ dist p.1 q.1 := dist_nonneg
  have hy0 : 0 ≤ dist p.2 q.2 := dist_nonneg
  have hx := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p.1) (mem_univ q.1)
  have hy := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p.2) (mem_univ q.2)
  exact abs_le.2
    ⟨by linarith [le_max_right (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y))],
      by linarith [le_max_left (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y))]⟩

/-- Nonnegativity and diameter upper bound for `GromovHausdorff.ghDist`. -/
theorem ghDist_nonneg_le_max_diam (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    0 ≤ ghDist X Y ∧
      ghDist X Y ≤ max (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y)) := by
  refine ⟨by rw [ghDist]; exact dist_nonneg, ?_⟩
  have h := ghDist_le_half_max_diam X Y
  have hmax : 0 ≤ max (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y)) :=
    le_max_of_le_left diam_nonneg
  linarith

end GHProperties

/-! ### Ordered Ordinal Index `SumIndex` and Cumulative Sums -/

section SumIndex

/-- Well-ordered index type $0 < 1 < 2 < \cdots < \omega < \omega + 1$ used to index the
components of $\mathfrak{S}_r(X)$. Here `.nat n` represents $n + 1$. -/
inductive SumIndex : Type
  | zero : SumIndex
  | nat : ℕ → SumIndex
  | omega : SumIndex
  | omegaSucc : SumIndex
  deriving DecidableEq

/-- `SumIndex` is countable. -/
instance instCountableSumIndex : Countable SumIndex := by
  let g : SumIndex → ℕ × ℕ
    | .zero => (0, 0)
    | .nat n => (1, n)
    | .omega => (2, 0)
    | .omegaSucc => (3, 0)
  have hg : Injective g := by
    intro a b hab
    cases a <;> cases b <;> dsimp only [g] at hab <;> first | rfl | cases hab
    exact rfl
  exact hg.countable

/-- Default element of `SumIndex`, equal to `.zero`. -/
instance instInhabitedSumIndex : Inhabited SumIndex :=
  ⟨.zero⟩

/-- Order-preserving injection of `SumIndex` into `ℕ ×ₗ ℕ`. -/
def sumIndexRank : SumIndex → ℕ ×ₗ ℕ
  | .zero => toLex (0, 0)
  | .nat n => toLex (1, n)
  | .omega => toLex (2, 0)
  | .omegaSucc => toLex (3, 0)

/-- Injectivity of `sumIndexRank`. -/
lemma sumIndexRank_injective : Injective sumIndexRank := by
  intro a b hab
  cases a <;> cases b <;> dsimp only [sumIndexRank] at hab <;> first | rfl | cases hab
  exact rfl

/-- Linear order on `SumIndex` realizing `zero < nat 0 < nat 1 < ... < omega < omegaSucc`. -/
instance instLinearOrderSumIndex : LinearOrder SumIndex :=
  LinearOrder.lift' sumIndexRank sumIndexRank_injective

/-- Definitional characterization of `≤` on `SumIndex` via `sumIndexRank`. -/
lemma sumIndex_le_iff {a b : SumIndex} : a ≤ b ↔ sumIndexRank a ≤ sumIndexRank b :=
  Iff.rfl

/-- Definitional characterization of `<` on `SumIndex` via `sumIndexRank`. -/
lemma sumIndex_lt_iff {a b : SumIndex} : a < b ↔ sumIndexRank a < sumIndexRank b :=
  Iff.rfl

/-- `SumIndex` has bottom element `.zero` and top element `.omegaSucc`. -/
instance instBoundedOrderSumIndex : BoundedOrder SumIndex where
  top := .omegaSucc
  le_top a := by
    rw [sumIndex_le_iff, Prod.Lex.le_iff]
    cases a
    · exact Or.inl (by norm_num [sumIndexRank])
    · exact Or.inl (by norm_num [sumIndexRank])
    · exact Or.inl (by norm_num [sumIndexRank])
    · exact Or.inr ⟨rfl, le_rfl⟩
  bot := .zero
  bot_le a := by
    rw [sumIndex_le_iff, Prod.Lex.le_iff]
    cases a
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (by norm_num [sumIndexRank])
    · exact Or.inl (by norm_num [sumIndexRank])
    · exact Or.inl (by norm_num [sumIndexRank])

@[simp]
lemma bot_eq_zero : (⊥ : SumIndex) = .zero :=
  rfl

@[simp]
lemma top_eq_omegaSucc : (⊤ : SumIndex) = .omegaSucc :=
  rfl

@[simp]
lemma zero_lt_nat (n : ℕ) : SumIndex.zero < SumIndex.nat n := by
  simp only [sumIndex_lt_iff, sumIndexRank, Prod.Lex.lt_iff]
  exact Or.inl zero_lt_one

@[simp]
lemma nat_lt_nat_iff {m n : ℕ} : SumIndex.nat m < SumIndex.nat n ↔ m < n := by
  change toLex (1, m) < toLex (1, n) ↔ m < n
  rw [Prod.Lex.lt_iff]
  simp

@[simp]
lemma nat_le_nat_iff {m n : ℕ} : SumIndex.nat m ≤ SumIndex.nat n ↔ m ≤ n := by
  change toLex (1, m) ≤ toLex (1, n) ↔ m ≤ n
  rw [Prod.Lex.le_iff]
  simp

@[simp]
lemma nat_lt_omega (n : ℕ) : SumIndex.nat n < SumIndex.omega := by
  simp only [sumIndex_lt_iff, sumIndexRank, Prod.Lex.lt_iff]
  exact Or.inl one_lt_two

@[simp]
lemma zero_lt_omega : SumIndex.zero < SumIndex.omega := by
  simp only [sumIndex_lt_iff, sumIndexRank, Prod.Lex.lt_iff]
  exact Or.inl zero_lt_two

@[simp]
lemma omega_lt_omegaSucc : SumIndex.omega < SumIndex.omegaSucc := by
  simp only [sumIndex_lt_iff, sumIndexRank, Prod.Lex.lt_iff]
  exact Or.inl (by norm_num)

/-- The auxiliary spacing weights $r'_\lambda$ on `SumIndex`:
$r'_0 = 2c$, $r'_{n+1} = r_n + r_{n+1}$, $r'_\omega = 8c$, and $r'_{\omega + 1} = 0$. -/
def rPrime (r : ℕ → ℝ) (c : ℝ) : SumIndex → ℝ
  | .zero => 2 * c
  | .nat n => r n + r (n + 1)
  | .omega => 8 * c
  | .omegaSucc => 0

@[simp]
lemma rPrime_zero (r : ℕ → ℝ) (c : ℝ) : rPrime r c .zero = 2 * c :=
  rfl

@[simp]
lemma rPrime_nat (r : ℕ → ℝ) (c : ℝ) (n : ℕ) : rPrime r c (.nat n) = r n + r (n + 1) :=
  rfl

@[simp]
lemma rPrime_omega (r : ℕ → ℝ) (c : ℝ) : rPrime r c .omega = 8 * c :=
  rfl

@[simp]
lemma rPrime_omegaSucc (r : ℕ → ℝ) (c : ℝ) : rPrime r c .omegaSucc = 0 :=
  rfl

/-- Finite-supremum sum $\sup \{ \sum_{\lambda \in P} f(\lambda) \mid P \text{ finite} \}$ of a
real-valued family `f : SumIndex → ℝ`. -/
noncomputable def finSupSum (f : SumIndex → ℝ) : ℝ :=
  ⨆ P : Finset SumIndex, ∑ i ∈ P, f i

/-- Definitional equality for `finSupSum`. -/
lemma finSupSum_def (f : SumIndex → ℝ) :
    finSupSum f = ⨆ P : Finset SumIndex, ∑ i ∈ P, f i :=
  rfl

/-- For a nonnegative summable family `f : SumIndex → ℝ`, the finite-supremum sum `finSupSum f`
equals the topological sum `∑' i, f i`. -/
theorem finSupSum_eq_tsum {f : SumIndex → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : Summable f) :
    finSupSum f = ∑' i, f i := by
  rw [finSupSum_def]
  have hbdd : BddAbove (range fun P : Finset SumIndex ↦ ∑ i ∈ P, f i) :=
    ⟨∑' i, f i, by
      rintro _ ⟨P, rfl⟩
      exact hf_sum.sum_le_tsum P fun i _ ↦ hf_nn i⟩
  have htend := tendsto_atTop_ciSup (Finset.sum_mono_set_of_nonneg hf_nn) hbdd
  exact tendsto_nhds_unique htend hf_sum.hasSum

/-- Cumulative distance function $3 \sum_{0 \le \lambda < \alpha} r'_\lambda$ on `SumIndex`
when $c = \sum_{n=0}^\infty r(n)$. -/
noncomputable def cumSum (r : ℕ → ℝ) : SumIndex → ℝ
  | .zero => 0
  | .nat k => 6 * (∑' n, r n) + 3 * ∑ j ∈ Finset.range k, (r j + r (j + 1))
  | .omega => 12 * (∑' n, r n) - 3 * r 0
  | .omegaSucc => 36 * (∑' n, r n) - 3 * r 0

@[simp]
lemma cumSum_zero (r : ℕ → ℝ) : cumSum r .zero = 0 :=
  rfl

@[simp]
lemma cumSum_nat_zero (r : ℕ → ℝ) : cumSum r (.nat 0) = 6 * (∑' n, r n) := by
  simp [cumSum]

/-- Successor step for `cumSum` on `.nat` indices. -/
lemma cumSum_nat_succ (r : ℕ → ℝ) (k : ℕ) :
    cumSum r (.nat (k + 1)) = cumSum r (.nat k) + 3 * (r k + r (k + 1)) := by
  simp only [cumSum, Finset.sum_range_succ, mul_add]
  ring

@[simp]
lemma cumSum_omega (r : ℕ → ℝ) : cumSum r .omega = 12 * (∑' n, r n) - 3 * r 0 :=
  rfl

@[simp]
lemma cumSum_omegaSucc (r : ℕ → ℝ) : cumSum r .omegaSucc = 36 * (∑' n, r n) - 3 * r 0 :=
  rfl

private lemma sum_rPrime_nat_eq (r : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (r j + r (j + 1)) =
      2 * (∑ j ∈ Finset.range k, r j) - r 0 + r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma sum_rPrime_nat_lt_two_mul_tsum {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_sum : Summable r) (k : ℕ) :
    ∑ j ∈ Finset.range k, (r j + r (j + 1)) < 2 * (∑' n, r n) - r 0 := by
  have hr_nn : ∀ n, 0 ≤ r n := fun n ↦ (hr_pos n).le
  rw [sum_rPrime_nat_eq]
  have hsplit := hr_sum.sum_add_tsum_nat_add (k + 1)
  have hsum_succ : ∑ i ∈ Finset.range (k + 1), r i = ∑ i ∈ Finset.range k, r i + r k :=
    Finset.sum_range_succ r k
  have hpos_tail : 0 < ∑' i, r (i + (k + 1)) := by
    have hs : Summable fun i ↦ r (i + (k + 1)) := (summable_nat_add_iff (k + 1)).2 hr_sum
    exact hs.tsum_pos (fun i ↦ hr_nn _) 0 (hr_pos (0 + (k + 1)))
  have hle : ∑ i ∈ Finset.range k, r i ≤ ∑' n, r n :=
    hr_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ hr_nn _
  linarith

/-- For a positive summable sequence `r : ℕ → ℝ`, `cumSum r` is strictly monotone on `SumIndex`. -/
theorem cumSum_strictMono {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r) :
    StrictMono (cumSum r) := by
  have hr_nn : ∀ n, 0 ≤ r n := fun n ↦ (hr_pos n).le
  have htsum_pos : 0 < ∑' n, r n := hr_sum.tsum_pos hr_nn 0 (hr_pos 0)
  have hr0_le : r 0 ≤ ∑' n, r n := hr_sum.le_tsum 0 fun _ _ ↦ hr_nn _
  have hnat_mono : StrictMono (fun k : ℕ ↦ cumSum r (.nat k)) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [cumSum_nat_succ]
    linarith [hr_pos k, hr_pos (k + 1)]
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => exact (lt_irrefl _ hab).elim
    | nat k =>
      rw [cumSum_zero]
      have h0 : cumSum r (.nat 0) ≤ cumSum r (.nat k) :=
        hnat_mono.monotone (Nat.zero_le k)
      rw [cumSum_nat_zero] at h0
      linarith
    | omega =>
      rw [cumSum_zero, cumSum_omega]
      linarith
    | omegaSucc =>
      rw [cumSum_zero, cumSum_omegaSucc]
      linarith
  | nat m =>
    cases b with
    | zero => exact (not_lt_of_ge (bot_le : .zero ≤ SumIndex.nat m) hab).elim
    | nat n =>
      exact hnat_mono (nat_lt_nat_iff.1 hab)
    | omega =>
      rw [cumSum, cumSum_omega]
      have hlt := sum_rPrime_nat_lt_two_mul_tsum hr_pos hr_sum m
      linarith
    | omegaSucc =>
      rw [cumSum, cumSum_omegaSucc]
      have hlt := sum_rPrime_nat_lt_two_mul_tsum hr_pos hr_sum m
      linarith
  | omega =>
    cases b with
    | zero => exact (not_lt_of_ge (bot_le : .zero ≤ SumIndex.omega) hab).elim
    | nat n => exact (not_lt_of_ge (nat_lt_omega n).le hab).elim
    | omega => exact (lt_irrefl _ hab).elim
    | omegaSucc =>
      rw [cumSum_omega, cumSum_omegaSucc]
      linarith
  | omegaSucc =>
    exact (not_lt_of_ge (le_top : b ≤ .omegaSucc) hab).elim

/-- Every value of `cumSum r` is bounded above by `cumSum r .omegaSucc`. -/
lemma cumSum_le_omegaSucc {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (α : SumIndex) : cumSum r α ≤ cumSum r .omegaSucc :=
  (cumSum_strictMono hr_pos hr_sum).monotone le_top

/-- Convergence of the finite-index cumulative sums `cumSum r (.nat n)` to `cumSum r .omega`. -/
theorem tendsto_cumSum_nat {r : ℕ → ℝ} (hr_sum : Summable r) :
    Tendsto (fun n ↦ cumSum r (.nat n)) atTop (𝓝 (cumSum r .omega)) := by
  have hr_shift : Summable (fun n ↦ r (n + 1)) := (summable_nat_add_iff 1).2 hr_sum
  have h1 : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, r j) atTop (𝓝 (∑' j, r j)) :=
    hr_sum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, r (j + 1)) atTop
      (𝓝 (∑' j, r (j + 1))) :=
    hr_shift.hasSum.tendsto_sum_nat
  have hsum_eq : (∑' j, r (j + 1)) = (∑' j, r j) - r 0 := by
    have h0 := hr_sum.tsum_eq_zero_add
    linarith
  have hsum_fin : (fun n ↦ cumSum r (.nat n)) =
      fun n ↦ 6 * (∑' m, r m) +
        3 * ((∑ j ∈ Finset.range n, r j) + ∑ j ∈ Finset.range n, r (j + 1)) := by
    ext n
    simp only [cumSum, Finset.sum_add_distrib]
  have hlim : Tendsto (fun n ↦ cumSum r (.nat n)) atTop
      (𝓝 (6 * (∑' n, r n) + 3 * ((∑' j, r j) + ((∑' j, r j) - r 0)))) := by
    rw [hsum_fin]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (h1.add (hsum_eq ▸ h2)))
  have hval : 6 * (∑' n, r n) + 3 * ((∑' j, r j) + ((∑' j, r j) - r 0)) =
      cumSum r .omega := by
    rw [cumSum_omega]
    ring
  rwa [hval] at hlim

private lemma hasSum_rPrime_Ico_nat {r : ℕ → ℝ} (hr_sum : Summable r) (k : ℕ) :
    HasSum (fun x : Ico (SumIndex.nat k) SumIndex.omega ↦
        rPrime r (∑' n, r n) x.1)
      (2 * (∑' n, r n) - r 0 - ∑ j ∈ Finset.range k, (r j + r (j + 1))) := by
  have hshift0 : HasSum (fun i : ℕ ↦ r (i + k)) (∑' n, r n - ∑ j ∈ Finset.range k, r j) :=
    (hasSum_nat_add_iff' k).2 hr_sum.hasSum
  have hr_shift : Summable (fun n ↦ r (n + 1)) := (summable_nat_add_iff 1).2 hr_sum
  have h01 : ∑' j, r (j + 1) = (∑' n, r n) - r 0 := by
    have h0 := hr_sum.tsum_eq_zero_add
    linarith
  have hshift1 : HasSum (fun i : ℕ ↦ r (i + k + 1))
      ((∑' n, r n) - r 0 - ∑ j ∈ Finset.range k, r (j + 1)) := by
    have h := (hasSum_nat_add_iff' k).2 hr_shift.hasSum
    rw [h01] at h
    exact h.congr_fun fun _ ↦ rfl
  have hnat_sum : HasSum (fun i : ℕ ↦ rPrime r (∑' n, r n) (.nat (i + k)))
      (2 * (∑' n, r n) - r 0 - ∑ j ∈ Finset.range k, (r j + r (j + 1))) := by
    have hadd := hshift0.add hshift1
    have heq : (fun i : ℕ ↦ r (i + k) + r (i + k + 1)) =
        fun i : ℕ ↦ rPrime r (∑' n, r n) (.nat (i + k)) := by
      ext i; rfl
    have hsum_eq : (∑' n, r n - ∑ j ∈ Finset.range k, r j) +
        (∑' n, r n - r 0 - ∑ j ∈ Finset.range k, r (j + 1)) =
        2 * (∑' n, r n) - r 0 - ∑ j ∈ Finset.range k, (r j + r (j + 1)) := by
      rw [Finset.sum_add_distrib]
      ring
    rwa [heq, hsum_eq] at hadd
  let e : ℕ ≃ Ico (SumIndex.nat k) SumIndex.omega :=
    { toFun := fun i ↦ ⟨.nat (i + k), ⟨nat_le_nat_iff.2 (Nat.le_add_left k i), nat_lt_omega _⟩⟩
      invFun := fun x ↦ match x with
        | ⟨.nat m, hm⟩ => m - k
        | ⟨.zero, hm⟩ => False.elim ((not_le_of_gt (zero_lt_nat k)) hm.1)
        | ⟨.omega, hm⟩ => False.elim (lt_irrefl _ hm.2)
        | ⟨.omegaSucc, hm⟩ => False.elim ((not_lt_of_ge omega_lt_omegaSucc.le) hm.2)
      left_inv := fun i ↦ by simp
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | zero => exact False.elim ((not_le_of_gt (zero_lt_nat k)) hx.1)
        | nat m =>
          have hkm : k ≤ m := nat_le_nat_iff.1 hx.1
          simp [Nat.sub_add_cancel hkm]
        | omega => exact False.elim (lt_irrefl _ hx.2)
        | omegaSucc => exact False.elim ((not_lt_of_ge omega_lt_omegaSucc.le) hx.2) }
  exact (e.hasSum_iff).1 hnat_sum

private lemma tsum_Ico_eq_add_tsum_Ico {α β γ : SumIndex} {f : SumIndex → ℝ}
    (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (h1 : Summable fun x : Ico α β ↦ f x.1)
    (h2 : Summable fun x : Ico β γ ↦ f x.1) :
    ∑' x : Ico α γ, f x.1 = (∑' x : Ico α β, f x.1) + ∑' x : Ico β γ, f x.1 := by
  have hunion : Ico α γ = Ico α β ∪ Ico β γ := (Ico_union_Ico_eq_Ico hαβ hβγ).symm
  have hdisj : Disjoint (Ico α β) (Ico β γ) := Ico_disjoint_Ico_same
  have heq : (∑' x : Ico α γ, f x.1) = ∑' x : (Ico α β ∪ Ico β γ : Set SumIndex), f x.1 := by
    rw [hunion]
  rw [heq]
  exact h1.tsum_union_of_disjoint hdisj h2

private lemma summable_Ico_union {α β γ : SumIndex} {f : SumIndex → ℝ}
    (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (h1 : Summable fun x : Ico α β ↦ f x.1)
    (h2 : Summable fun x : Ico β γ ↦ f x.1) :
    Summable fun x : Ico α γ ↦ f x.1 := by
  have hunion : Ico α γ = Ico α β ∪ Ico β γ := (Ico_union_Ico_eq_Ico hαβ hβγ).symm
  have hdisj : Disjoint (Ico α β) (Ico β γ) := Ico_disjoint_Ico_same
  rw [hunion]
  exact (h1.hasSum.add_disjoint hdisj h2.hasSum).summable

private lemma tsum_Ico_singleton_eq {α β : SumIndex} (f : SumIndex → ℝ)
    (huniq : Ico α β = {α}) : ∑' x : Ico α β, f x.1 = f α := by
  rw [huniq]
  exact tsum_singleton α f

private lemma tsum_Ico_rPrime_zero_to_nat {r : ℕ → ℝ} (c : ℝ) (k : ℕ) :
    ∑' x : Ico SumIndex.zero (.nat k), rPrime r c x.1 =
      2 * c + ∑ j ∈ Finset.range k, (r j + r (j + 1)) := by
  let e : Option (Fin k) ≃ Ico SumIndex.zero (.nat k) :=
    { toFun := fun
        | none => ⟨.zero, ⟨le_rfl, zero_lt_nat k⟩⟩
        | some j => ⟨.nat j.1, ⟨bot_le, nat_lt_nat_iff.2 j.2⟩⟩
      invFun := fun x ↦ match x with
        | ⟨.zero, _⟩ => none
        | ⟨.nat m, hm⟩ => some ⟨m, nat_lt_nat_iff.1 hm.2⟩
        | ⟨.omega, hm⟩ => False.elim ((not_lt_of_ge (nat_lt_omega k).le) hm.2)
        | ⟨.omegaSucc, hm⟩ =>
          False.elim ((not_lt_of_ge ((nat_lt_omega k).trans omega_lt_omegaSucc).le) hm.2)
      left_inv := fun
        | none => rfl
        | some j => rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | zero => rfl
        | nat m => rfl
        | omega => exact False.elim ((not_lt_of_ge (nat_lt_omega k).le) hx.2)
        | omegaSucc =>
          exact False.elim ((not_lt_of_ge ((nat_lt_omega k).trans omega_lt_omegaSucc).le) hx.2) }
  rw [← e.tsum_eq (fun x ↦ rPrime r c x.1), tsum_fintype, Fintype.sum_option]
  change rPrime r c .zero + ∑ i : Fin k, rPrime r c (.nat i.1) =
      2 * c + ∑ j ∈ Finset.range k, (r j + r (j + 1))
  rw [rPrime_zero, Fin.sum_univ_eq_sum_range (fun j ↦ rPrime r c (.nat j))]
  rfl

private lemma ico_zero_nat_zero_eq :
    (Ico SumIndex.zero (.nat 0) : Set SumIndex) = {SumIndex.zero} := by
  ext x
  cases x with
  | zero => simp [mem_Ico]
  | nat m => simp [mem_Ico]
  | omega =>
    simp only [mem_Ico, mem_singleton_iff, reduceCtorEq, iff_false, not_and]
    intro _; exact not_lt_of_ge (nat_lt_omega 0).le
  | omegaSucc =>
    simp only [mem_Ico, mem_singleton_iff, reduceCtorEq, iff_false, not_and]
    intro _; exact not_lt_of_ge ((nat_lt_omega 0).trans omega_lt_omegaSucc).le

private lemma ico_omega_omegaSucc_eq :
    (Ico SumIndex.omega SumIndex.omegaSucc : Set SumIndex) = {SumIndex.omega} := by
  ext x
  cases x with
  | zero =>
    simp only [mem_Ico, mem_singleton_iff, reduceCtorEq, iff_false, not_and]
    intro h; exact (not_le_of_gt zero_lt_omega h).elim
  | nat m =>
    simp only [mem_Ico, mem_singleton_iff, reduceCtorEq, iff_false, not_and]
    intro h; exact (not_le_of_gt (nat_lt_omega m) h).elim
  | omega => simp [mem_Ico]
  | omegaSucc => simp [mem_Ico]

private lemma summable_Ico_zero_nat_zero {r : ℕ → ℝ} :
    Summable (fun x : Ico SumIndex.zero (.nat 0) ↦ rPrime r (∑' n, r n) x.1) := by
  have hfin : (Ico SumIndex.zero (.nat 0)).Finite := by
    rw [ico_zero_nat_zero_eq]; exact Set.finite_singleton _
  exact hfin.summable (fun x ↦ rPrime r (∑' n, r n) x)

private lemma summable_Ico_omega_omegaSucc {r : ℕ → ℝ} :
    Summable (fun x : Ico SumIndex.omega SumIndex.omegaSucc ↦ rPrime r (∑' n, r n) x.1) := by
  have hfin : (Ico SumIndex.omega SumIndex.omegaSucc).Finite := by
    rw [ico_omega_omegaSucc_eq]; exact Set.finite_singleton _
  exact hfin.summable (fun x ↦ rPrime r (∑' n, r n) x)

private lemma summable_Ico_zero {r : ℕ → ℝ} (hr_sum : Summable r) (γ : SumIndex) :
    Summable (fun x : Ico SumIndex.zero γ ↦ rPrime r (∑' n, r n) x.1) := by
  cases γ with
  | zero =>
    have _ : IsEmpty (Ico SumIndex.zero SumIndex.zero) := by rw [Ico_self]; infer_instance
    exact summable_empty
  | nat k =>
    have hfin : (Ico SumIndex.zero (.nat k)).Finite := by
      have hsub : Ico SumIndex.zero (.nat k) ⊆
          insert SumIndex.zero ((fun j : Fin k ↦ SumIndex.nat j.1) '' univ) := by
        intro x hx
        cases x with
        | zero => simp
        | nat m =>
          simp only [mem_Ico, nat_lt_nat_iff] at hx
          exact mem_insert_of_mem _ ⟨⟨m, hx.2⟩, mem_univ _, rfl⟩
        | omega => exact False.elim ((not_lt_of_ge (nat_lt_omega k).le) hx.2)
        | omegaSucc =>
          exact False.elim
            ((not_lt_of_ge ((nat_lt_omega k).trans omega_lt_omegaSucc).le) hx.2)
      exact ((Set.finite_univ.image _).insert _).subset hsub
    exact hfin.summable (fun x ↦ rPrime r (∑' n, r n) x)
  | omega =>
    exact summable_Ico_union (zero_lt_nat 0).le (nat_lt_omega 0).le
      summable_Ico_zero_nat_zero (hasSum_rPrime_Ico_nat hr_sum 0).summable
  | omegaSucc =>
    exact summable_Ico_union zero_lt_omega.le omega_lt_omegaSucc.le
      (summable_Ico_union (zero_lt_nat 0).le (nat_lt_omega 0).le
        summable_Ico_zero_nat_zero (hasSum_rPrime_Ico_nat hr_sum 0).summable)
      summable_Ico_omega_omegaSucc

private lemma tsum_Ico_zero_omega_eq {r : ℕ → ℝ} (hr_sum : Summable r) :
    3 * ∑' (x : Ico SumIndex.zero SumIndex.omega), rPrime r (∑' n, r n) x.1 =
      cumSum r .omega := by
  have h2 := (hasSum_rPrime_Ico_nat hr_sum 0).summable
  rw [tsum_Ico_eq_add_tsum_Ico (zero_lt_nat 0).le (nat_lt_omega 0).le
      summable_Ico_zero_nat_zero h2,
    tsum_Ico_singleton_eq _ ico_zero_nat_zero_eq, (hasSum_rPrime_Ico_nat hr_sum 0).tsum_eq]
  simp only [rPrime_zero, Finset.range_zero, Finset.sum_empty, sub_zero, cumSum_omega]
  ring

private lemma tsum_Ico_zero_eq_cumSum {r : ℕ → ℝ} (hr_sum : Summable r) (γ : SumIndex) :
    3 * ∑' (x : Ico SumIndex.zero γ), rPrime r (∑' n, r n) x.1 = cumSum r γ := by
  cases γ with
  | zero =>
    have _ : IsEmpty (Ico SumIndex.zero SumIndex.zero) := by rw [Ico_self]; infer_instance
    simp only [tsum_empty, mul_zero, cumSum_zero]
  | nat k =>
    rw [tsum_Ico_rPrime_zero_to_nat, cumSum]
    ring
  | omega =>
    exact tsum_Ico_zero_omega_eq hr_sum
  | omegaSucc =>
    rw [tsum_Ico_eq_add_tsum_Ico zero_lt_omega.le omega_lt_omegaSucc.le
        (summable_Ico_zero hr_sum .omega) summable_Ico_omega_omegaSucc,
      tsum_Ico_singleton_eq _ ico_omega_omegaSucc_eq, mul_add, tsum_Ico_zero_omega_eq hr_sum,
      cumSum_omega, cumSum_omegaSucc, rPrime_omega]
    ring

/-- Difference formula: for `α ≤ β` in `SumIndex`, `cumSum r β - cumSum r α` equals three times
the sum of `rPrime r (∑' n, r n)` over the half-open interval `Ico α β`. -/
theorem cumSum_sub_eq_three_mul_tsum {r : ℕ → ℝ} (hr_sum : Summable r)
    {α β : SumIndex} (hαβ : α ≤ β) :
    cumSum r β - cumSum r α =
      3 * ∑' (x : Ico α β), rPrime r (∑' n, r n) x.1 := by
  have h1 : Summable (fun x : Ico SumIndex.zero α ↦ rPrime r (∑' n, r n) x.1) :=
    summable_Ico_zero hr_sum α
  have h0β : Summable (fun x : Ico SumIndex.zero β ↦ rPrime r (∑' n, r n) x.1) :=
    summable_Ico_zero hr_sum β
  have h2 : Summable (fun x : Ico α β ↦ rPrime r (∑' n, r n) x.1) := by
    have hinj : Injective (Set.inclusion (Ico_subset_Ico_left (bot_le : SumIndex.zero ≤ α) :
        Ico α β ⊆ Ico SumIndex.zero β)) := Set.inclusion_injective _
    exact h0β.comp_injective hinj
  have hadd := tsum_Ico_eq_add_tsum_Ico (bot_le : SumIndex.zero ≤ α) hαβ h1 h2
  change ∑' (x : Ico SumIndex.zero β), rPrime r (∑' n, r n) x.1 =
      (∑' (x : Ico SumIndex.zero α), rPrime r (∑' n, r n) x.1) +
        ∑' (x : Ico α β), rPrime r (∑' n, r n) x.1 at hadd
  have hα := tsum_Ico_zero_eq_cumSum hr_sum α
  have hβ := tsum_Ico_zero_eq_cumSum hr_sum β
  linarith

/-- Gap lower bound: for any `α ≠ .nat k`, the cumulative sums at `.nat k` and `α` are separated
by at least `3 * r k`. -/
theorem cumSum_gap_ge_three_mul {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_sum : Summable r)
    (k : ℕ) {α : SumIndex} (hα : α ≠ .nat k) :
    3 * r k ≤ |cumSum r (.nat k) - cumSum r α| := by
  have hmono := cumSum_strictMono hr_pos hr_sum
  have hr_nn : ∀ n, 0 ≤ r n := fun n ↦ (hr_pos n).le
  have hrk_le : r k ≤ ∑' n, r n := hr_sum.le_tsum k fun _ _ ↦ hr_nn _
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · rw [abs_of_pos (sub_pos.2 (hmono hlt))]
    cases α with
    | zero =>
      rw [cumSum_zero, sub_zero]
      have h0 : cumSum r (.nat 0) ≤ cumSum r (.nat k) :=
        hmono.monotone (by rw [nat_le_nat_iff]; exact Nat.zero_le k)
      rw [cumSum_nat_zero] at h0
      linarith [hr_pos k]
    | nat m =>
      have hm : m < k := nat_lt_nat_iff.1 hlt
      obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hm
      have hle : cumSum r (.nat m) ≤ cumSum r (.nat (m + p)) :=
        hmono.monotone (by rw [nat_le_nat_iff]; exact Nat.le_add_right m p)
      have hk_eq : k = m + p + 1 := by omega
      rw [hk_eq, cumSum_nat_succ]
      linarith [hr_pos (m + p)]
    | omega => exact (not_lt_of_ge (nat_lt_omega k).le hlt).elim
    | omegaSucc => exact (not_lt_of_ge (le_top : SumIndex.nat k ≤ .omegaSucc) hlt).elim
  · rw [abs_of_neg (sub_neg.2 (hmono hgt)), neg_sub]
    have hsucc_le : cumSum r (.nat (k + 1)) ≤ cumSum r α := by
      refine hmono.monotone ?_
      cases α with
      | zero => exact (not_lt_of_ge (zero_lt_nat k).le hgt).elim
      | nat m => exact nat_le_nat_iff.2 (nat_lt_nat_iff.1 hgt)
      | omega => exact (nat_lt_omega (k + 1)).le
      | omegaSucc => exact le_top
    rw [cumSum_nat_succ] at hsucc_le
    linarith [hr_pos (k + 1)]

end SumIndex

end Papers.arxiv_2507_07449
