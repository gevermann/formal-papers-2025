module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Admissibility Geometry, BIM Blocks, and Green Kernel Matrices (`arXiv:2502.03886`)

This module formalizes the geometric admissibility criteria, finite point-cloud barycenters and
diameter/distance estimators, Woodbury outer-product inverse formula, Boundary Integral Method
(BIM) double-integral operator blocks, smooth Green kernel interaction matrices, and planar
rectangle / central-subset benchmark geometry from Sections 1, 2.1, and 3.1 of Vladislav A.
Yastrebov and Camille Noûs, *Adaptive Cross Approximation with a Geometrical Pivot Choice:
ACA-GP Method* (`arXiv:2502.03886v1`).

## Main declarations

* **Woodbury outer-product identity (`Matrix`)**:
  `add_mul_transpose_inv_eq_sub`, `isUnit_add_mul_transpose_of_isUnit`.
* **Setwise and finite point-cloud admissibility (`EuclideanGeometry`)**:
  `setPairDist`, `IsAdmissibleSets`,
  `cloudBarycenter`, `cloudBarycenter_eq_smul_sum`,
  `sum_sub_cloudBarycenter_eq_zero`,
  `sum_inner_sub_cloudBarycenter_eq_zero`, `radialDiam`,
  `cloudDiam`, `cloudDiam_le_radialDiam`,
  `cloudDist`, `IsAdmissibleClouds`,
  `relaxedHalfSumDist`, `relaxedMinDiamDist`,
  `norm_barycenter_sub_max_radialDiam_le_relaxedHalfSumDist`,
  `relaxedHalfSumDist_le_cloudDist`,
  `isAdmissibleClouds_of_relaxedHalfSumDist`,
  `min_le_mul_relaxedMinDiamDist_iff`,
  `isAdmissibleClouds_of_barycenter_bound_of_radialDiam_eq`.
* **BIM double-integral blocks and Green kernel matrices (`Matrix`)**:
  `bimBlock`, `abs_bimBlock_apply_le`, `greenKernel`,
  `greenMatrix`, `greenMatrix_transpose`, `ne_of_cloudDist_pos`,
  `greenMatrix_apply_pos`, `greenMatrix_apply_le_inv_cloudDist`.
* **Planar rectangle geometry and central-subset rule of thumb (`EuclideanGeometry`)**:
  `planarRect`, `diam_planarRect`,
  `diam_planarRect_aspectRatio`, `planarRigidMotion`,
  `diam_image_planarRigidMotion_planarRect`,
  `diskAreaRatio_central`, `centralFraction_exact_disk_iff`,
  `centralFraction_doubled_ruleOfThumb`,
  `centralFraction_benchmark_ten_fourHundred`.

## Source correspondence

* `arxiv_article.tex`, Section 1 (`\label{introduction}`, lines 166–169): Woodbury matrix identity
  specialized to rank-`k` outer-product updates `A + U * Vᵀ` (`C = I_{k × k}`):
  `add_mul_transpose_inv_eq_sub`, `isUnit_add_mul_transpose_of_isUnit`.
* `arxiv_article.tex`, Section 2.1 (`\label{sec:methods}`, lines
  204–225) and Section 3.1 (`\label{sec:results}`, lines 696–702): setwise distance and
  admissibility (`setPairDist`, `IsAdmissibleSets`), finite
  point-cloud barycenters (`cloudBarycenter`), radial and pairwise cloud
  diameters (`radialDiam`, `cloudDiam`), exact and relaxed
  inter-cloud distances (`cloudDist`, `relaxedHalfSumDist`,
  `relaxedMinDiamDist`), and reduced barycenter admissibility criteria
  (`isAdmissibleClouds_of_relaxedHalfSumDist`,
  `min_le_mul_relaxedMinDiamDist_iff`,
  `isAdmissibleClouds_of_barycenter_bound_of_radialDiam_eq`).
* `arxiv_article.tex`, Section 2.1 (line 228), Section 2.2 (line 255), and Section 3.1 (lines
  703–706): discrete BIM double-integral block entries (`bimBlock`,
  `abs_bimBlock_apply_le`) and point-cloud Green kernel interaction matrices
  (`greenKernel`, `greenMatrix`, `greenMatrix_apply_pos`,
  `greenMatrix_apply_le_inv_cloudDist`).
* `arxiv_article.tex`, Section 3.1 (`\label{sec:results}`, lines 689–695, 712–716): diameter and
  rigid-motion invariance of `a × b` planar rectangles (`planarRect`,
  `diam_planarRect`, `diam_planarRect_aspectRatio`,
  `planarRigidMotion`,
  `diam_image_planarRigidMotion_planarRect`) and central-subset radius selection
  for circular domains (`diskAreaRatio_central`,
  `centralFraction_exact_disk_iff`,
  `centralFraction_doubled_ruleOfThumb`,
  `centralFraction_benchmark_ten_fourHundred`).

## Formalization Notes

* **Section 2.1, unnumbered display (lines 212–214)**: The prose describes subtracting the half-sum
  of subdomain diameters from the center-to-center distance `‖x̄ - ȳ‖`, whereas the displayed chain
  writes `dist(X, Y) ≤ dist'(X, Y) = ‖x̄ - ȳ‖ - (diam(X) - diam(Y)) / 2 ≤ ‖x̄ - ȳ‖ - min{diam(X),
  diam(Y)}`. With radial diameters `radialDiam`, the triangle inequality yields the reverse lower
  bound `‖x̄ - ȳ‖ - max{diam(X), diam(Y)} ≤ ‖x̄ - ȳ‖ - (diam(X) + diam(Y)) / 2 ≤ dist(X, Y)`
  (`norm_barycenter_sub_max_radialDiam_le_relaxedHalfSumDist`,
  `relaxedHalfSumDist_le_cloudDist`), which is precisely the direction needed for
  a relaxed lower bound `dist'(X, Y) ≤ dist(X, Y)` to imply exact admissibility when `η ≥ 0`
  (`isAdmissibleClouds_of_relaxedHalfSumDist`). For equal radial diameters
  `radialDiam x = radialDiam y` (as in Section 3's congruent rectangular clouds), the half-sum and
  minimum-diameter expressions coincide, so the reduced barycenter criterion implies exact
  admissibility unconditionally
  (`isAdmissibleClouds_of_barycenter_bound_of_radialDiam_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix

open scoped InnerProductSpace

/-! ### 1. Woodbury Identity for ACA Outer-Product Perturbations -/


section WoodburyACA

variable {n k R : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [CommRing R]

/-- Specializes the Woodbury matrix identity to rank-`k` outer-product perturbations `A + U * Vᵀ`
(with middle factor `C = 1`): whenever `A` and `1 + Vᵀ * A⁻¹ * U` are units,
`(A + U * Vᵀ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᵀ * A⁻¹ * U)⁻¹ * Vᵀ * A⁻¹`. -/
theorem add_mul_transpose_inv_eq_sub (A : Matrix n n R) (U V : Matrix n k R)
    (hA : IsUnit A) (hUV : IsUnit (1 + Vᵀ * A⁻¹ * U)) :
    (A + U * Vᵀ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᵀ * A⁻¹ * U)⁻¹ * Vᵀ * A⁻¹ := by
  have hCap : IsUnit ((1 : Matrix k k R)⁻¹ + Vᵀ * A⁻¹ * U) := by
    simpa only [inv_one] using hUV
  simpa only [Matrix.mul_one, inv_one] using
    Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix k k R) Vᵀ hA isUnit_one hCap

/-- Under the Woodbury hypotheses `IsUnit A` and `IsUnit (1 + Vᵀ * A⁻¹ * U)`, the outer-product
perturbation `A + U * Vᵀ` is a unit in `Matrix n n R`. -/
theorem isUnit_add_mul_transpose_of_isUnit (A : Matrix n n R) (U V : Matrix n k R)
    (hA : IsUnit A) (hUV : IsUnit (1 + Vᵀ * A⁻¹ * U)) :
    IsUnit (A + U * Vᵀ) := by
  obtain ⟨iA⟩ := hA.nonempty_invertible
  let iOne : Invertible (1 : Matrix k k R) := invertibleOne
  have hCap : IsUnit (⅟(1 : Matrix k k R) + Vᵀ * ⅟A * U) := by
    simpa only [invOf_one, Matrix.invOf_eq_nonsing_inv] using hUV
  obtain ⟨iCap⟩ := hCap.nonempty_invertible
  let iPert : Invertible (A + U * (1 : Matrix k k R) * Vᵀ) :=
    Matrix.invertibleAddMulMul A U (1 : Matrix k k R) Vᵀ
  simpa only [Matrix.mul_one] using isUnit_of_invertible (A + U * (1 : Matrix k k R) * Vᵀ)

end WoodburyACA


/-! ### 2. Setwise and Finite Point-Cloud Admissibility, Barycenters, and Distances -/


section SetAdmissibility

variable {E : Type*} [PseudoMetricSpace E]

/-- Minimal pairwise distance $\inf_{x \in X, y \in Y} d(x, y)$ between two subsets $X, Y$ of a
pseudometric space $E$, defined via the infimum `sInf (Set.image2 dist X Y)`. -/
noncomputable def setPairDist (X Y : Set E) : ℝ :=
  sInf (Set.image2 dist X Y)

/-- Definitional unfolding of `setPairDist`. -/
lemma setPairDist_def (X Y : Set E) :
    setPairDist X Y = sInf (Set.image2 dist X Y) := rfl

@[simp, grind =]
lemma setPairDist_singleton (x y : E) :
    setPairDist ({x} : Set E) ({y} : Set E) = dist x y := by
  simp [setPairDist_def]

/-- For nonempty subsets $X, Y \subseteq E$, the pairwise set distance `setPairDist X Y` is
nonnegative. -/
theorem setPairDist_nonneg {X Y : Set E} (hX : X.Nonempty) (hY : Y.Nonempty) :
    0 ≤ setPairDist X Y :=
  le_csInf (hX.image2 hY) (by rintro _ ⟨x, _, y, _, rfl⟩; exact dist_nonneg)

/-- Every pairwise distance `dist x y` with $x \in X$ and $y \in Y$ upper-bounds
`setPairDist X Y`. -/
theorem setPairDist_le_dist {X Y : Set E} {x y : E} (hx : x ∈ X) (hy : y ∈ Y) :
    setPairDist X Y ≤ dist x y := by
  have hbdd : BddBelow (Set.image2 dist X Y) :=
    ⟨0, by rintro _ ⟨x', _, y', _, rfl⟩; exact dist_nonneg⟩
  exact csInf_le hbdd (Set.mem_image2_of_mem hx hy)

/-- Greatest-lower-bound characterization of `setPairDist X Y` for nonempty subsets
$X, Y \subseteq E$: `c ≤ setPairDist X Y` if and only if `c ≤ dist x y` for all $x \in X$ and
$y \in Y$. -/
theorem le_setPairDist_iff {X Y : Set E} {c : ℝ} (hX : X.Nonempty) (hY : Y.Nonempty) :
    c ≤ setPairDist X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, c ≤ dist x y := by
  have hbdd : BddBelow (Set.image2 dist X Y) :=
    ⟨0, by rintro _ ⟨x', _, y', _, rfl⟩; exact dist_nonneg⟩
  rw [setPairDist_def, le_csInf_iff hbdd (hX.image2 hY), Set.forall_mem_image2]

/-- Geometric $\eta$-admissibility condition $\min(\mathrm{diam}(X), \mathrm{diam}(Y)) \le
\eta \, \mathrm{dist}(X, Y)$ for two subsets $X, Y$ of a pseudometric space $E$. -/
def IsAdmissibleSets (η : ℝ) (X Y : Set E) : Prop :=
  min (Metric.diam X) (Metric.diam Y) ≤ η * setPairDist X Y

/-- Definitional unfolding of `IsAdmissibleSets`. -/
lemma isAdmissibleSets_def (η : ℝ) (X Y : Set E) :
    IsAdmissibleSets η X Y = (min (Metric.diam X) (Metric.diam Y) ≤ η * setPairDist X Y) := rfl

@[simp, grind =]
lemma isAdmissibleSets_iff {η : ℝ} {X Y : Set E} :
    IsAdmissibleSets η X Y ↔ min (Metric.diam X) (Metric.diam Y) ≤ η * setPairDist X Y := Iff.rfl

end SetAdmissibility

section SingleCloud

variable {N : Type*} {d : ℕ} [Fintype N]

/-- Barycenter $\bar{x} = |N|^{-1} \sum_{i \in N} x_i$ of an $N$-indexed finite point cloud in
`EuclideanSpace ℝ (Fin d)`, defined as `Finset.univ.centroid ℝ x`. -/
noncomputable def cloudBarycenter (x : N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Finset.univ.centroid ℝ x

/-- Definitional unfolding of `cloudBarycenter`. -/
lemma cloudBarycenter_def (x : N → EuclideanSpace ℝ (Fin d)) :
    cloudBarycenter x = Finset.univ.centroid ℝ x := rfl

section NonemptySingleCloud

variable [Nonempty N]

/-- Expresses `cloudBarycenter x` on a nonempty finite index type `N` as the arithmetic mean
`(|N| : ℝ)⁻¹ • ∑ i : N, x i`. -/
theorem cloudBarycenter_eq_smul_sum (x : N → EuclideanSpace ℝ (Fin d)) :
    cloudBarycenter x = (Fintype.card N : ℝ)⁻¹ • ∑ i : N, x i := by
  rw [cloudBarycenter_def, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
  simp [Finset.centroidWeights, Finset.smul_sum]

@[simp, grind =]
lemma cloudBarycenter_const (p : EuclideanSpace ℝ (Fin d)) :
    cloudBarycenter (Function.const N p) = p := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [cloudBarycenter_eq_smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcard]

/-- Centered displacements `x i - cloudBarycenter x` of a nonempty finite point cloud sum to `0`. -/
theorem sum_sub_cloudBarycenter_eq_zero (x : N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : N, (x i - cloudBarycenter x) = 0 := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, cloudBarycenter_eq_smul_sum,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- Inner products of centered displacements `x i - cloudBarycenter x` against any fixed vector
`v` sum to `0`. -/
theorem sum_inner_sub_cloudBarycenter_eq_zero (x : N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : N, ⟪x i - cloudBarycenter x, v⟫_ℝ = 0 := by
  rw [← sum_inner, sum_sub_cloudBarycenter_eq_zero, inner_zero_left]

/-- Radial diameter estimator $2 \max_{i \in N} \|x_i - \bar{x}\|$ of a nonempty finite point
cloud `x`, equal to twice the distance from `cloudBarycenter x` to the farthest cloud point. -/
noncomputable def radialDiam (x : N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖x i - cloudBarycenter x‖)

/-- Definitional unfolding of `radialDiam`. -/
lemma radialDiam_def (x : N → EuclideanSpace ℝ (Fin d)) :
    radialDiam x = 2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖x i - cloudBarycenter x‖) :=
  rfl

@[simp, grind =]
lemma radialDiam_const (p : EuclideanSpace ℝ (Fin d)) :
    radialDiam (Function.const N p) = 0 := by
  simp [radialDiam_def]

/-- The radial diameter `radialDiam x` of any nonempty finite point cloud is nonnegative. -/
theorem radialDiam_nonneg (x : N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialDiam x := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖x i - cloudBarycenter x‖) :=
    (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖x i - cloudBarycenter x‖) (Finset.mem_univ i₀))
  linarith [radialDiam_def x]

/-- Every point `x i` of a nonempty finite cloud lies within `radialDiam x / 2` of
`cloudBarycenter x`. -/
theorem norm_sub_cloudBarycenter_le_half_radialDiam (x : N → EuclideanSpace ℝ (Fin d)) (i : N) :
    ‖x i - cloudBarycenter x‖ ≤ radialDiam x / 2 := by
  have hle : ‖x i - cloudBarycenter x‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖x k - cloudBarycenter x‖) :=
    Finset.le_sup' (fun k ↦ ‖x k - cloudBarycenter x‖) (Finset.mem_univ i)
  linarith [radialDiam_def x]

/-- Any two points `x i` and `x i'` of a nonempty finite cloud satisfy
`‖x i - x i'‖ ≤ radialDiam x`. -/
theorem norm_sub_le_radialDiam (x : N → EuclideanSpace ℝ (Fin d)) (i i' : N) :
    ‖x i - x i'‖ ≤ radialDiam x := by
  calc ‖x i - x i'‖
      = ‖(x i - cloudBarycenter x) - (x i' - cloudBarycenter x)‖ := by congr 1; abel
    _ ≤ ‖x i - cloudBarycenter x‖ + ‖x i' - cloudBarycenter x‖ := norm_sub_le _ _
    _ ≤ radialDiam x / 2 + radialDiam x / 2 :=
        add_le_add (norm_sub_cloudBarycenter_le_half_radialDiam x i)
          (norm_sub_cloudBarycenter_le_half_radialDiam x i')
    _ = radialDiam x := add_halves (radialDiam x)

/-- Exact pairwise diameter $\max_{(i, i') \in N \times N} \|x_i - x_{i'}\|$ of a nonempty finite
point cloud `x`. -/
noncomputable def cloudDiam (x : N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    (fun p ↦ ‖x p.1 - x p.2‖)

/-- Definitional unfolding of `cloudDiam`. -/
lemma cloudDiam_def (x : N → EuclideanSpace ℝ (Fin d)) :
    cloudDiam x =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        (fun p ↦ ‖x p.1 - x p.2‖) := rfl

@[simp, grind =]
lemma cloudDiam_const (p : EuclideanSpace ℝ (Fin d)) :
    cloudDiam (Function.const N p) = 0 := by
  simp [cloudDiam_def]

/-- Any two points `x i` and `x i'` of a nonempty finite cloud satisfy
`‖x i - x i'‖ ≤ cloudDiam x`. -/
theorem norm_sub_le_cloudDiam (x : N → EuclideanSpace ℝ (Fin d)) (i i' : N) :
    ‖x i - x i'‖ ≤ cloudDiam x := by
  rw [cloudDiam_def]
  exact Finset.le_sup' (f := fun p : N × N ↦ ‖x p.1 - x p.2‖) (b := (i, i'))
    (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ i'⟩)

/-- The pairwise diameter `cloudDiam x` of any nonempty finite point cloud is nonnegative. -/
theorem cloudDiam_nonneg (x : N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ cloudDiam x := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  exact (norm_nonneg _).trans (norm_sub_le_cloudDiam x i₀ i₀)

/-- The exact pairwise diameter `cloudDiam x` never exceeds the radial diameter estimator
`radialDiam x`. -/
theorem cloudDiam_le_radialDiam (x : N → EuclideanSpace ℝ (Fin d)) :
    cloudDiam x ≤ radialDiam x := by
  rw [cloudDiam_def, Finset.sup'_le_iff]
  rintro ⟨i, i'⟩ -
  exact norm_sub_le_radialDiam x i i'

end NonemptySingleCloud

end SingleCloud

section TwoClouds

variable {N M : Type*} {d : ℕ} [Fintype N] [Fintype M]

/-- Minimum-diameter relaxed inter-cloud distance estimator
$\|\bar{x} - \bar{y}\| - \min(\mathrm{diam}_X, \mathrm{diam}_Y)$. -/
noncomputable def relaxedMinDiamDist (diamX diamY : ℝ)
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖cloudBarycenter x - cloudBarycenter y‖ - min diamX diamY

/-- Definitional unfolding of `relaxedMinDiamDist`. -/
lemma relaxedMinDiamDist_def (diamX diamY : ℝ)
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    relaxedMinDiamDist diamX diamY x y =
      ‖cloudBarycenter x - cloudBarycenter y‖ - min diamX diamY := rfl

/-- Algebraic reduction of the minimum-diameter relaxed admissibility inequality: for `0 < 1 + η`,
`min diamX diamY ≤ η * (‖x̄ - ȳ‖ - min diamX diamY)` holds if and only if
`min diamX diamY ≤ (η / (1 + η)) * ‖x̄ - ȳ‖`. -/
theorem min_le_mul_relaxedMinDiamDist_iff {η diamX diamY : ℝ}
    {x : N → EuclideanSpace ℝ (Fin d)} {y : M → EuclideanSpace ℝ (Fin d)} (hη : 0 < 1 + η) :
    min diamX diamY ≤ η * relaxedMinDiamDist diamX diamY x y ↔
      min diamX diamY ≤ (η / (1 + η)) * ‖cloudBarycenter x - cloudBarycenter y‖ := by
  rw [relaxedMinDiamDist_def, div_mul_eq_mul_div, le_div_iff₀ hη]
  constructor <;> intro h <;> linarith

section NonemptyTwoClouds

variable [Nonempty N] [Nonempty M]

@[simp, grind =]
lemma relaxedMinDiamDist_const (diamX diamY : ℝ) (p q : EuclideanSpace ℝ (Fin d)) :
    relaxedMinDiamDist diamX diamY (Function.const N p) (Function.const M q) =
      ‖p - q‖ - min diamX diamY := by
  simp [relaxedMinDiamDist_def]

/-- Exact inter-cloud Euclidean distance $\min_{i \in N, j \in M} \|x_i - y_j\|$ between two
nonempty finite point clouds `x` and `y`. -/
noncomputable def cloudDist (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
    (fun p ↦ ‖x p.1 - y p.2‖)

/-- Definitional unfolding of `cloudDist`. -/
lemma cloudDist_def (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    cloudDist x y =
      (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
        (fun p ↦ ‖x p.1 - y p.2‖) := rfl

@[simp, grind =]
lemma cloudDist_const (p q : EuclideanSpace ℝ (Fin d)) :
    cloudDist (Function.const N p) (Function.const M q) = ‖p - q‖ := by
  simp [cloudDist_def]

/-- Greatest-lower-bound characterization of `cloudDist x y`: `c ≤ cloudDist x y` holds if and
only if `c ≤ ‖x i - y j‖` for all `i : N` and `j : M`. -/
theorem le_cloudDist_iff {x : N → EuclideanSpace ℝ (Fin d)}
    {y : M → EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    c ≤ cloudDist x y ↔ ∀ i : N, ∀ j : M, c ≤ ‖x i - y j‖ := by
  rw [cloudDist_def, Finset.le_inf'_iff]
  constructor
  · intro h i j
    exact h (i, j) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · rintro h ⟨i, j⟩ -
    exact h i j

/-- The exact inter-cloud distance `cloudDist x y` is nonnegative. -/
theorem cloudDist_nonneg (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ cloudDist x y :=
  le_cloudDist_iff.mpr fun i j ↦ norm_nonneg (x i - y j)

/-- Every pairwise distance `‖x i - y j‖` upper-bounds `cloudDist x y`. -/
theorem cloudDist_le_norm_sub (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) (i : N) (j : M) :
    cloudDist x y ≤ ‖x i - y j‖ := by
  rw [cloudDist_def]
  exact Finset.inf'_le (f := fun p : N × M ↦ ‖x p.1 - y p.2‖) (b := (i, j))
    (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)

/-- On nonempty finite point clouds, `cloudDist x y` is attained at some pair `(i, j) : N × M`. -/
theorem exists_norm_sub_eq_cloudDist (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) :
    ∃ (i : N) (j : M), ‖x i - y j‖ = cloudDist x y := by
  rw [cloudDist_def]
  obtain ⟨⟨i, j⟩, -, hij⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun p : N × M ↦ ‖x p.1 - y p.2‖)
  exact ⟨i, j, hij.symm⟩

/-- Symmetry of the inter-cloud distance: `cloudDist x y = cloudDist y x`. -/
theorem cloudDist_symm (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) :
    cloudDist x y = cloudDist y x := by
  apply le_antisymm
  · exact le_cloudDist_iff.mpr fun j i ↦ by
      simpa only [norm_sub_rev] using cloudDist_le_norm_sub x y i j
  · exact le_cloudDist_iff.mpr fun i j ↦ by
      simpa only [norm_sub_rev] using cloudDist_le_norm_sub y x j i

/-- Point-cloud $\eta$-admissibility condition $\min(\mathrm{diam}_X, \mathrm{diam}_Y) \le
\eta \, \mathrm{cloudDist}(x, y)$ with respect to precomputed diameter measures `diamX`, `diamY`. -/
def IsAdmissibleClouds (η diamX diamY : ℝ)
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : Prop :=
  min diamX diamY ≤ η * cloudDist x y

/-- Definitional unfolding of `IsAdmissibleClouds`. -/
lemma isAdmissibleClouds_def (η diamX diamY : ℝ)
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleClouds η diamX diamY x y = (min diamX diamY ≤ η * cloudDist x y) := rfl

@[simp, grind =]
lemma isAdmissibleClouds_iff {η diamX diamY : ℝ}
    {x : N → EuclideanSpace ℝ (Fin d)} {y : M → EuclideanSpace ℝ (Fin d)} :
    IsAdmissibleClouds η diamX diamY x y ↔ min diamX diamY ≤ η * cloudDist x y := Iff.rfl

/-- Half-sum relaxed inter-cloud distance estimator
$\|\bar{x} - \bar{y}\| - (\mathrm{radialDiam}(x) + \mathrm{radialDiam}(y)) / 2$. -/
noncomputable def relaxedHalfSumDist
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖cloudBarycenter x - cloudBarycenter y‖ - (radialDiam x + radialDiam y) / 2

/-- Definitional unfolding of `relaxedHalfSumDist`. -/
lemma relaxedHalfSumDist_def
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    relaxedHalfSumDist x y =
      ‖cloudBarycenter x - cloudBarycenter y‖ - (radialDiam x + radialDiam y) / 2 := rfl

@[simp, grind =]
lemma relaxedHalfSumDist_const (p q : EuclideanSpace ℝ (Fin d)) :
    relaxedHalfSumDist (Function.const N p) (Function.const M q) = ‖p - q‖ := by
  simp [relaxedHalfSumDist_def]

/-- Subtracting the maximum radial diameter lower-bounds `relaxedHalfSumDist x y`:
`‖x̄ - ȳ‖ - max (radialDiam x) (radialDiam y) ≤ relaxedHalfSumDist x y`. -/
theorem norm_barycenter_sub_max_radialDiam_le_relaxedHalfSumDist
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    ‖cloudBarycenter x - cloudBarycenter y‖ - max (radialDiam x) (radialDiam y) ≤
      relaxedHalfSumDist x y := by
  rw [relaxedHalfSumDist_def]
  linarith [le_max_left (radialDiam x) (radialDiam y), le_max_right (radialDiam x) (radialDiam y)]

/-- Sharp triangle-inequality lower bound: the half-sum barycenter distance estimator
`relaxedHalfSumDist x y` never exceeds the exact inter-cloud distance `cloudDist x y`. -/
theorem relaxedHalfSumDist_le_cloudDist
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    relaxedHalfSumDist x y ≤ cloudDist x y := by
  rw [le_cloudDist_iff, relaxedHalfSumDist_def]
  intro i j
  have htri : ‖cloudBarycenter x - cloudBarycenter y‖ ≤
      ‖x i - cloudBarycenter x‖ + ‖x i - y j‖ + ‖y j - cloudBarycenter y‖ := by
    calc ‖cloudBarycenter x - cloudBarycenter y‖
        = ‖(cloudBarycenter x - x i) + (x i - y j) + (y j - cloudBarycenter y)‖ := by
            congr 1; abel
      _ ≤ ‖cloudBarycenter x - x i‖ + ‖x i - y j‖ + ‖y j - cloudBarycenter y‖ :=
            norm_add₃_le
      _ = ‖x i - cloudBarycenter x‖ + ‖x i - y j‖ + ‖y j - cloudBarycenter y‖ := by
            rw [norm_sub_rev (cloudBarycenter x) (x i)]
  have hx : ‖x i - cloudBarycenter x‖ ≤ radialDiam x / 2 :=
    norm_sub_cloudBarycenter_le_half_radialDiam x i
  have hy : ‖y j - cloudBarycenter y‖ ≤ radialDiam y / 2 :=
    norm_sub_cloudBarycenter_le_half_radialDiam y j
  linarith

/-- For `0 ≤ η`, satisfying the relaxed admissibility inequality against `relaxedHalfSumDist x y`
implies exact cloud admissibility `IsAdmissibleClouds η diamX diamY x y`. -/
theorem isAdmissibleClouds_of_relaxedHalfSumDist {η diamX diamY : ℝ}
    {x : N → EuclideanSpace ℝ (Fin d)} {y : M → EuclideanSpace ℝ (Fin d)}
    (hη : 0 ≤ η) (h : min diamX diamY ≤ η * relaxedHalfSumDist x y) :
    IsAdmissibleClouds η diamX diamY x y := by
  rw [isAdmissibleClouds_iff]
  exact h.trans (mul_le_mul_of_nonneg_left (relaxedHalfSumDist_le_cloudDist x y) hη)

/-- When two nonempty finite point clouds have equal radial diameters `radialDiam x = radialDiam y`
and `0 ≤ η`, the reduced barycenter bound
`min (radialDiam x) (radialDiam y) ≤ (η / (1 + η)) * ‖x̄ - ȳ‖` implies exact cloud admissibility
`IsAdmissibleClouds η (radialDiam x) (radialDiam y) x y`. -/
theorem isAdmissibleClouds_of_barycenter_bound_of_radialDiam_eq {η : ℝ}
    {x : N → EuclideanSpace ℝ (Fin d)} {y : M → EuclideanSpace ℝ (Fin d)}
    (hη : 0 ≤ η) (heq : radialDiam x = radialDiam y)
    (h : min (radialDiam x) (radialDiam y) ≤
      (η / (1 + η)) * ‖cloudBarycenter x - cloudBarycenter y‖) :
    IsAdmissibleClouds η (radialDiam x) (radialDiam y) x y := by
  have h1η : 0 < 1 + η := by linarith
  have hmin : min (radialDiam x) (radialDiam y) ≤
      η * relaxedMinDiamDist (radialDiam x) (radialDiam y) x y :=
    (min_le_mul_relaxedMinDiamDist_iff h1η).mpr h
  have hrel : relaxedMinDiamDist (radialDiam x) (radialDiam y) x y = relaxedHalfSumDist x y := by
    rw [relaxedMinDiamDist_def, relaxedHalfSumDist_def, heq, min_self]
    ring
  rw [hrel] at hmin
  exact isAdmissibleClouds_of_relaxedHalfSumDist hη hmin

end NonemptyTwoClouds

end TwoClouds


/-! ### 3. BIM Double-Integral Blocks and Green Kernel Matrices -/


section BimBlock

variable {X₀ Y₀ N M : Type*} [MeasurableSpace X₀] [MeasurableSpace Y₀]

/-- Discrete Boundary Integral Method (BIM) operator block whose `(i, j)` entry is the iterated set
integral $\int_{X_i} \int_{Y_j} \kappa(p, q)\, d\nu(q)\, d\mu(p)$. -/
noncomputable def bimBlock (μ : MeasureTheory.Measure X₀) (ν : MeasureTheory.Measure Y₀)
    (κ : X₀ → Y₀ → ℝ) (X : N → Set X₀) (Y : M → Set Y₀) : Matrix N M ℝ :=
  Matrix.of fun i j ↦ ∫ p in X i, ∫ q in Y j, κ p q ∂ν ∂μ

/-- Definitional unfolding of `bimBlock`. -/
lemma bimBlock_def (μ : MeasureTheory.Measure X₀) (ν : MeasureTheory.Measure Y₀)
    (κ : X₀ → Y₀ → ℝ) (X : N → Set X₀) (Y : M → Set Y₀) :
    bimBlock μ ν κ X Y = Matrix.of fun i j ↦ ∫ p in X i, ∫ q in Y j, κ p q ∂ν ∂μ := rfl

@[simp, grind =]
lemma bimBlock_apply (μ : MeasureTheory.Measure X₀) (ν : MeasureTheory.Measure Y₀)
    (κ : X₀ → Y₀ → ℝ) (X : N → Set X₀) (Y : M → Set Y₀) (i : N) (j : M) :
    bimBlock μ ν κ X Y i j = ∫ p in X i, ∫ q in Y j, κ p q ∂ν ∂μ := rfl

/-- Pointwise magnitude bound for a BIM double-integral entry: if `μ (X i) < ⊤`, `ν (Y j) < ⊤`,
and `|κ p q| ≤ C` on `X i ×ˢ Y j`, then
`|bimBlock μ ν κ X Y i j| ≤ C * μ.real (X i) * ν.real (Y j)`. -/
theorem abs_bimBlock_apply_le {μ : MeasureTheory.Measure X₀} {ν : MeasureTheory.Measure Y₀}
    {κ : X₀ → Y₀ → ℝ} {X : N → Set X₀} {Y : M → Set Y₀} {i : N} {j : M} {C : ℝ}
    (hX : μ (X i) < ⊤) (hY : ν (Y j) < ⊤)
    (hκ : ∀ p ∈ X i, ∀ q ∈ Y j, |κ p q| ≤ C) :
    |bimBlock μ ν κ X Y i j| ≤ C * μ.real (X i) * ν.real (Y j) := by
  rw [bimBlock_apply, ← Real.norm_eq_abs]
  calc ‖∫ p in X i, ∫ q in Y j, κ p q ∂ν ∂μ‖
      ≤ (C * ν.real (Y j)) * μ.real (X i) := by
          refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hX fun p hp ↦ ?_
          exact MeasureTheory.norm_setIntegral_le_of_norm_le_const hY fun q hq ↦ by
            simpa only [Real.norm_eq_abs] using hκ p hp q hq
    _ = C * μ.real (X i) * ν.real (Y j) := by ring

end BimBlock

section GreenMatrix

/-- Smooth Euclidean Green interaction kernel $\kappa(p, q) = \|p - q\|^{-1}$ on
`EuclideanSpace ℝ (Fin d)` (taking value `0` on the diagonal `p = q` by `0⁻¹ = 0`). -/
noncomputable def greenKernel {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p - q‖⁻¹

/-- Definitional unfolding of `greenKernel`. -/
lemma greenKernel_def {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    greenKernel p q = ‖p - q‖⁻¹ := rfl

@[simp, grind =]
lemma greenKernel_self {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    greenKernel p p = 0 := by
  simp [greenKernel_def]

/-- Symmetry of the Euclidean Green kernel: `greenKernel p q = greenKernel q p`. -/
theorem greenKernel_symm {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    greenKernel p q = greenKernel q p := by
  rw [greenKernel_def, greenKernel_def, norm_sub_rev]

/-- Point-cloud Green kernel interaction matrix with entries `greenKernel (x i) (y j) =
‖x i - y j‖⁻¹`. -/
noncomputable def greenMatrix {d : ℕ} {N M : Type*}
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : Matrix N M ℝ :=
  Matrix.of fun i j ↦ greenKernel (x i) (y j)

/-- Definitional unfolding of `greenMatrix`. -/
lemma greenMatrix_def {d : ℕ} {N M : Type*}
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    greenMatrix x y = Matrix.of fun i j ↦ greenKernel (x i) (y j) := rfl

@[simp, grind =]
lemma greenMatrix_apply {d : ℕ} {N M : Type*}
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) (i : N) (j : M) :
    greenMatrix x y i j = greenKernel (x i) (y j) := rfl

/-- Transposing `greenMatrix x y` swaps the source and target point clouds. -/
theorem greenMatrix_transpose {d : ℕ} {N M : Type*}
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    (greenMatrix x y)ᵀ = greenMatrix y x := by
  ext j i
  simp [greenKernel_symm]

section SeparatedGreenMatrix

variable {d : ℕ} {N M : Type*} [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]

/-- Positive inter-cloud distance `0 < cloudDist x y` guarantees `x i ≠ y j` for all `i` and `j`,
preventing singular diagonal evaluations of the Green kernel. -/
theorem ne_of_cloudDist_pos {x : N → EuclideanSpace ℝ (Fin d)}
    {y : M → EuclideanSpace ℝ (Fin d)} (hdist : 0 < cloudDist x y)
    (i : N) (j : M) :
    x i ≠ y j := by
  intro heq
  have hle := cloudDist_le_norm_sub x y i j
  simp [heq] at hle
  linarith

/-- When `0 < cloudDist x y`, every entry of `greenMatrix x y` is strictly positive. -/
theorem greenMatrix_apply_pos {x : N → EuclideanSpace ℝ (Fin d)}
    {y : M → EuclideanSpace ℝ (Fin d)} (hdist : 0 < cloudDist x y)
    (i : N) (j : M) :
    0 < greenMatrix x y i j := by
  rw [greenMatrix_apply, greenKernel_def, inv_pos, norm_sub_pos_iff]
  exact ne_of_cloudDist_pos hdist i j

/-- When `0 < cloudDist x y`, every entry of `greenMatrix x y` is bounded above by
`(cloudDist x y)⁻¹`. -/
theorem greenMatrix_apply_le_inv_cloudDist {x : N → EuclideanSpace ℝ (Fin d)}
    {y : M → EuclideanSpace ℝ (Fin d)} (hdist : 0 < cloudDist x y)
    (i : N) (j : M) :
    greenMatrix x y i j ≤ (cloudDist x y)⁻¹ := by
  rw [greenMatrix_apply, greenKernel_def]
  exact inv_anti₀ hdist (cloudDist_le_norm_sub x y i j)

end SeparatedGreenMatrix

end GreenMatrix


/-! ### 4. Planar Rectangle Diameter, Rigid Motions, and Central-Subset Rule of Thumb -/


section PlanarRect

/-- Origin-centered axis-aligned planar rectangle $[-a/2, a/2] \times [-b/2, b/2]$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarRect (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| ≤ a / 2 ∧ |p 1| ≤ b / 2}

/-- Definitional unfolding of `planarRect`. -/
lemma planarRect_def (a b : ℝ) :
    planarRect a b = {p | |p 0| ≤ a / 2 ∧ |p 1| ≤ b / 2} := rfl

@[simp, grind =]
lemma mem_planarRect_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarRect a b ↔ |p 0| ≤ a / 2 ∧ |p 1| ≤ b / 2 := Iff.rfl

private lemma norm_fin_two_eq_sqrt (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_planarRect_le_sqrt {a b : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planarRect a b) (hq : q ∈ planarRect a b) :
    dist p q ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [dist_eq_norm, norm_fin_two_eq_sqrt]
  have h0 : |p 0 - q 0| ≤ a := by
    calc |p 0 - q 0| ≤ |p 0| + |q 0| := abs_sub _ _
      _ ≤ a / 2 + a / 2 := add_le_add hp.1 hq.1
      _ = a := add_halves a
  have h1 : |p 1 - q 1| ≤ b := by
    calc |p 1 - q 1| ≤ |p 1| + |q 1| := abs_sub _ _
      _ ≤ b / 2 + b / 2 := add_le_add hp.2 hq.2
      _ = b := add_halves b
  have hsq0 : (p 0 - q 0) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (p 0 - q 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsq1 : (p 1 - q 1) ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs (p 1 - q 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact Real.sqrt_le_sqrt (by simpa using add_le_add hsq0 hsq1)

/-- For `0 ≤ a` and `0 ≤ b`, the Euclidean diameter of the axis-aligned rectangle `planarRect a b`
is the diagonal length $\sqrt{a^2 + b^2}$. -/
theorem diam_planarRect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Metric.diam (planarRect a b) = Real.sqrt (a ^ 2 + b ^ 2) := by
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun p hp q hq ↦
      dist_planarRect_le_sqrt hp hq
  · have hbdd : Bornology.IsBounded (planarRect a b) :=
      Metric.isBounded_iff.mpr ⟨Real.sqrt (a ^ 2 + b ^ 2), fun p hp q hq ↦
        dist_planarRect_le_sqrt hp hq⟩
    let pPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a / 2, b / 2]
    let pNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-a / 2, -b / 2]
    have hpPos : pPos ∈ planarRect a b := by
      simp [pPos, abs_of_nonneg (div_nonneg ha zero_le_two),
        abs_of_nonneg (div_nonneg hb zero_le_two)]
    have hpNeg : pNeg ∈ planarRect a b := by
      simp [pNeg, neg_div, abs_of_nonneg (div_nonneg ha zero_le_two),
        abs_of_nonneg (div_nonneg hb zero_le_two)]
    have hdist : dist pPos pNeg = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [dist_eq_norm, norm_fin_two_eq_sqrt]
      congr 1
      simp [pPos, pNeg]
      ring
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hbdd hpPos hpNeg

/-- Aspect-ratio form of the planar rectangle diameter: for `0 ≤ a` and `0 < b` with aspect ratio
$\xi = a / b$, `Metric.diam (planarRect a b) = b * Real.sqrt (1 + (a / b) ^ 2)`. -/
theorem diam_planarRect_aspectRatio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Metric.diam (planarRect a b) = b * Real.sqrt (1 + (a / b) ^ 2) := by
  rw [diam_planarRect ha hb.le]
  have hcalc : a ^ 2 + b ^ 2 = b ^ 2 * (1 + (a / b) ^ 2) := by
    field_simp [hb.ne']
    ring
  rw [hcalc, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]

/-- Planar Euclidean rigid motion `EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)` given by
counterclockwise rotation by angle `θ` followed by translation by `t`. -/
noncomputable def planarRigidMotion (θ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun p :=
    WithLp.toLp 2 ![Real.cos θ * p 0 - Real.sin θ * p 1,
      Real.sin θ * p 0 + Real.cos θ * p 1] + t
  invFun q :=
    WithLp.toLp 2 ![Real.cos θ * (q - t) 0 + Real.sin θ * (q - t) 1,
      -Real.sin θ * (q - t) 0 + Real.cos θ * (q - t) 1]
  left_inv p := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_right]
      linear_combination (p.ofLp 0) * Real.cos_sq_add_sin_sq θ
    · simp only [Fin.mk_one, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_right]
      linear_combination (p.ofLp 1) * Real.cos_sq_add_sin_sq θ
  right_inv q := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (q.ofLp 0 - t.ofLp 0) * Real.cos_sq_add_sin_sq θ
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (q.ofLp 1 - t.ofLp 1) * Real.cos_sq_add_sin_sq θ
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, norm_fin_two_eq_sqrt, norm_fin_two_eq_sqrt]
    congr 1
    simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Definitional unfolding of the underlying map of `planarRigidMotion`. -/
lemma planarRigidMotion_def (θ : ℝ) (t p : EuclideanSpace ℝ (Fin 2)) :
    planarRigidMotion θ t p =
      WithLp.toLp 2 ![Real.cos θ * p 0 - Real.sin θ * p 1,
        Real.sin θ * p 0 + Real.cos θ * p 1] + t := rfl

@[simp, grind =]
lemma planarRigidMotion_apply_zero (θ : ℝ) (t p : EuclideanSpace ℝ (Fin 2)) :
    planarRigidMotion θ t p 0 = Real.cos θ * p 0 - Real.sin θ * p 1 + t 0 := rfl

@[simp, grind =]
lemma planarRigidMotion_apply_one (θ : ℝ) (t p : EuclideanSpace ℝ (Fin 2)) :
    planarRigidMotion θ t p 1 = Real.sin θ * p 0 + Real.cos θ * p 1 + t 1 := rfl

@[simp, grind =]
lemma planarRigidMotion_origin (θ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    planarRigidMotion θ t 0 = t := by
  ext i
  fin_cases i <;> simp

/-- Rotating `planarRect a b` by any angle `θ` and translating by `t` preserves its Euclidean
diameter $\sqrt{a^2 + b^2}$ for `0 ≤ a` and `0 ≤ b`. -/
theorem diam_image_planarRigidMotion_planarRect (θ : ℝ) (t : EuclideanSpace ℝ (Fin 2))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Metric.diam (planarRigidMotion θ t '' planarRect a b) = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [(planarRigidMotion θ t).diam_image, diam_planarRect ha hb]

end PlanarRect

section CentralFractionRuleOfThumb

/-- Ratio of the area $\pi (\varepsilon_r D)^2$ of a central disk of radius $\varepsilon_r D$ to
the area $\pi (D / 2)^2$ of an ambient circular domain of diameter $D \neq 0$, equal to
$4 \varepsilon_r^2$. -/
theorem diskAreaRatio_central {D ε_r : ℝ} (hD : D ≠ 0) :
    (Real.pi * (ε_r * D) ^ 2) / (Real.pi * (D / 2) ^ 2) = 4 * ε_r ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hD, hpi]
  ring

/-- Non-conservative circular-domain area-balance equation: for `0 ≤ ε_r`, `0 ≤ k_max`, and
`0 < cardY`, `4 * ε_r ^ 2 = k_max / cardY` holds if and only if
`ε_r = (1 / 2) * Real.sqrt (k_max / cardY)`. -/
theorem centralFraction_exact_disk_iff {ε_r k_max cardY : ℝ}
    (hε : 0 ≤ ε_r) (hk : 0 ≤ k_max) (hY : 0 < cardY) :
    4 * ε_r ^ 2 = k_max / cardY ↔ ε_r = (1 / 2) * Real.sqrt (k_max / cardY) := by
  have hquot : 0 ≤ k_max / cardY := div_nonneg hk hY.le
  have hrhs : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (k_max / cardY) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  constructor
  · intro h
    have hsq : ε_r ^ 2 = ((1 / 2) * Real.sqrt (k_max / cardY)) ^ 2 := by
      calc ε_r ^ 2 = (4 * ε_r ^ 2) / 4 := by ring
        _ = (k_max / cardY) / 4 := by rw [h]
        _ = (1 / 2) ^ 2 * (Real.sqrt (k_max / cardY)) ^ 2 := by
            rw [Real.sq_sqrt hquot]
            ring
        _ = ((1 / 2) * Real.sqrt (k_max / cardY)) ^ 2 := (mul_pow _ _ 2).symm
    exact (sq_eq_sq₀ hε hrhs).mp hsq
  · intro h
    rw [h, mul_pow, Real.sq_sqrt hquot]
    ring

/-- Doubling the exact circular-domain central fraction `(1 / 2) * Real.sqrt (k_max / cardY)`
yields the conservative rule-of-thumb threshold `Real.sqrt (k_max / cardY)`. -/
theorem centralFraction_doubled_ruleOfThumb (k_max cardY : ℝ) :
    2 * ((1 / 2) * Real.sqrt (k_max / cardY)) = Real.sqrt (k_max / cardY) := by
  ring

/-- Numerical benchmark bound for maximal rank `10` on a `400`-point cloud:
`0.15 = 3 / 20 < Real.sqrt (10 / 400)`. -/
theorem centralFraction_benchmark_ten_fourHundred :
    (3 / 20 : ℝ) < Real.sqrt (10 / 400) := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

end CentralFractionRuleOfThumb


end Papers.arxiv_2502_03886
