module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayin Lu, Ying Jiang, Yumeng He, Yin Yang,
   Chenfanfu Jiang, "VoroLight: Learning Voronoi Surface Meshes via Sphere Intersection",
   arXiv:2512.12984 (v1), https://arxiv.org/abs/2512.12984. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Triangle

/-!
# VoroLight Loss Formulations and Geometric Properties

Formalization of the shape supervision losses, surface regularization losses, sphere refinement
losses, volumetric centroidal Voronoi tessellation (CVT) loss, and three-stage training loss
compositions for *VoroLight*, together with smoothness, symmetry, isoperimetric sharpness, and
discrete harmonic rigidity results.

## Main declarations

* **Shape losses**: `implicitLevelSetLoss`, `chamferLoss`, `silhouetteMaskLoss`,
  `normalMapClampedCos`, `normalMapPartition`, `normalMapWeight`, `normalMapLoss`, `smoothL1`,
  `shadingLoss`, with nonnegativity, zero-locus characterizations, symmetry (`chamferLoss_comm`),
  weight normalization (`sum_normalMapWeight_eq_one`, `sum_normalMapWeight_le_one`), and
  `ContDiff ℝ 1` differentiability (`contDiff_implicitLevelSetLoss`, `contDiff_smoothL1`).
* **Surface regularization losses**: `normalConsistencyLoss`, `meanFaceArea`,
  `areaUniformityLoss`, `isoperimetricRatio`, `circularityLoss`, `centroidAlignmentLoss`, and
  `laplacianSmoothnessLoss`.
* **Sharp geometric theorems**:
  - `triangle_isoperimetric_ineq` and `triangle_isoperimetricRatio_le`: for every non-degenerate
    Euclidean triangle in `ℝ³` with side lengths `a, b, c`, perimeter `P`, and area `A`,
    `12 * √3 * A ≤ P ^ 2` (equivalently `isoperimetricRatio A P ≤ π / (3 * √3)`), with equality
    if and only if `a = b ∧ b = c`.
  - `triangleMesh_circularityLoss_ge` and `triangleMesh_circularityLoss_eq_iff`: on any nonempty
    triangulated mesh, `circularityLoss` satisfies `(1 - π / (3 * √3)) ^ 2 ≤ circularityLoss A P`,
    with equality if and only if every triangle is equilateral, realized explicitly by
    `equilateralTriangle_attains_circularity_bound`.
  - `laplacianSmoothnessLoss_eq_zero_const_of_connected`: discrete harmonic maximum principle on
    connected positive-degree graphs.
* **Sphere, CVT, and stage losses**: `powerDistance`, `faceOffsetPoint`,
  `sphereIntersectionLoss`, `sphereExclusionLoss`, `stageIISphereLoss`, `cvtLoss`, `StageWeights`,
  `surfaceRegLoss`, `stageILoss`, `stageIILoss`, `stageIIILoss`, and
  `stageILoss_implicit_zero_rigidity`.

## Source correspondence

* `sec/X_suppl_losses.tex`:
  - Section 1 (Shape Losses): `implicitLevelSetLoss`, `chamferLoss`, `silhouetteMaskLoss`,
    `normalMapClampedCos`, `normalMapPartition`, `normalMapWeight`, `normalMapLoss`, `smoothL1`,
    `shadingLoss`.
  - Section 2 (Surface Regularization Losses, `\label{eq:loss_normal}`–`\label{eq:loss_lap}`):
    `normalConsistencyLoss`, `meanFaceArea`, `areaUniformityLoss`, `isoperimetricRatio`,
    `circularityLoss`, `centroidAlignmentLoss`, `laplacianSmoothnessLoss`.
  - Section 3 (Volumetric Loss): `cvtLoss`.
* `sec/3_method.tex` (`\label{tab:losses_per_stage}`,
  `\label{eq:face_intersections}`–`\label{eq:exclusion_loss}`) and
  `sec/X_suppl_method.tex`:
  `powerDistance`, `faceOffsetPoint`, `sphereIntersectionLoss`, `sphereExclusionLoss`,
  `stageIISphereLoss`, `StageWeights`, `surfaceRegLoss`, `stageILoss`, `stageIILoss`,
  `stageIIILoss`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2512_12984

/-! ### Private Algebraic and Analytic Helpers -/

private lemma inv_card_mul_sum_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hf i)

private lemma inv_card_mul_sum_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) : (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i = 0 ↔ ∀ i, f i = 0 := by
  rw [mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf i]
  simp only [Finset.mem_univ, forall_true_left]

private lemma average_norm_sq_div_nonneg {ι : Type*} [Fintype ι]
    (u v : ι → EuclideanSpace ℝ (Fin 3)) {ABar : ℝ} (hABar : 0 ≤ ABar) :
    0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖u i - v i‖ ^ 2 / ABar :=
  inv_card_mul_sum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) hABar

private lemma average_norm_sq_div_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (u v : ι → EuclideanSpace ℝ (Fin 3)) {ABar : ℝ} (hABar : 0 < ABar) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖u i - v i‖ ^ 2 / ABar = 0 ↔ ∀ i, u i = v i := by
  rw [inv_card_mul_sum_eq_zero_iff fun _ ↦ div_nonneg (sq_nonneg _) hABar.le]
  refine forall_congr' fun i ↦ ?_
  rw [div_eq_zero_iff, or_iff_left hABar.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

private lemma one_sub_inner_nonneg {u w : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    0 ≤ 1 - ⟪u, w⟫ := by
  have h : 1 - ⟪u, w⟫ = (1 / 2 : ℝ) * ‖u - w‖ ^ 2 := by rw [norm_sub_sq_real, hu, hw]; ring
  rw [h]; positivity

private lemma one_sub_inner_eq_zero_iff {u w : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : 1 - ⟪u, w⟫ = 0 ↔ u = w := by
  have h : 1 - ⟪u, w⟫ = (1 / 2 : ℝ) * ‖u - w‖ ^ 2 := by rw [norm_sub_sq_real, hu, hw]; ring
  rw [h, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

private lemma sum_pos_of_exists_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hex : ∃ a ∈ s, 0 < f a) : 0 < ∑ a ∈ s, f a := by
  obtain ⟨a, ha, hpos⟩ := hex; linarith [Finset.single_le_sum hf ha]

/-! ### 1. Shape Losses -/

section ImplicitLoss
variable {ι : Type*} [Fintype ι]
  (d : EuclideanSpace ℝ (Fin 3) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 3)) (h₀ : ℝ)

/-- Implicit shape level-set loss `L_d = (1 / |ι|) ∑ i, d(x_i)^2 / h₀^2`. -/
noncomputable def implicitLevelSetLoss : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, (d (x i)) ^ 2 / h₀ ^ 2
lemma implicitLevelSetLoss_def : implicitLevelSetLoss d x h₀ =
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (d (x i)) ^ 2 / h₀ ^ 2 := rfl
/-- The implicit shape level-set loss is always nonnegative. -/
theorem implicitLevelSetLoss_nonneg : 0 ≤ implicitLevelSetLoss d x h₀ :=
  inv_card_mul_sum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- For a nonempty sample set and `h₀ ≠ 0`, `implicitLevelSetLoss d x h₀ = 0` iff
`∀ i, d (x i) = 0`. -/
@[simp, grind =]
theorem implicitLevelSetLoss_eq_zero_iff [Nonempty ι] {h₀ : ℝ} (hh₀ : h₀ ≠ 0) :
    implicitLevelSetLoss d x h₀ = 0 ↔ ∀ i, d (x i) = 0 := by
  rw [implicitLevelSetLoss_def,
    inv_card_mul_sum_eq_zero_iff fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall_congr' fun i ↦ ?_
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hh₀), sq_eq_zero_iff]
/-- If `d` is `C¹`, then `implicitLevelSetLoss d · h₀` is `C¹` in the sample configuration. -/
theorem contDiff_implicitLevelSetLoss {d : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : ContDiff ℝ 1 d) :
    ContDiff ℝ 1 (fun x : ι → EuclideanSpace ℝ (Fin 3) ↦ implicitLevelSetLoss d x h₀) := by
  simp only [implicitLevelSetLoss_def]
  refine ContDiff.const_smul (Fintype.card ι : ℝ)⁻¹ (ContDiff.sum fun i _ ↦ ?_)
  exact ((hd.comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin 3)) i).contDiff).pow 2).div_const (h₀ ^ 2)
end ImplicitLoss

section ChamferLoss
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (x : ι → EuclideanSpace ℝ (Fin 3)) (y : κ → EuclideanSpace ℝ (Fin 3))

private lemma oneWayChamfer_nonneg [Nonempty κ] :
    0 ≤ (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x i - y j‖ ^ 2) :=
  inv_card_mul_sum_nonneg fun _ ↦ Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _

private lemma oneWayChamfer_eq_zero_iff [Nonempty ι] [Nonempty κ] :
    (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x i - y j‖ ^ 2) = 0 ↔
      Set.range x ⊆ Set.range y := by
  rw [inv_card_mul_sum_eq_zero_iff fun _ ↦ Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _]
  refine ⟨?_, fun h i ↦ ?_⟩
  · rintro h z ⟨i, rfl⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ‖x i - y j‖ ^ 2)
    exact ⟨j, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hj.symm.trans (h i))))).symm⟩
  · obtain ⟨j, hj⟩ := h (Set.mem_range_self i)
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j)).trans_eq
      (by rw [hj, sub_self, norm_zero, sq_eq_zero_iff])) (Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)

variable [Nonempty ι] [Nonempty κ]

/-- Bidirectional squared Chamfer distance between nonempty finite point clouds in `ℝ³`. -/
noncomputable def chamferLoss : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x i - y j‖ ^ 2) +
  (Fintype.card κ : ℝ)⁻¹ * ∑ j, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖y j - x i‖ ^ 2)
lemma chamferLoss_def : chamferLoss x y =
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x i - y j‖ ^ 2) +
    (Fintype.card κ : ℝ)⁻¹ * ∑ j, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖y j - x i‖ ^ 2) :=
  rfl
/-- The bidirectional Chamfer distance is nonnegative. -/
theorem chamferLoss_nonneg : 0 ≤ chamferLoss x y :=
  add_nonneg (oneWayChamfer_nonneg x y) (oneWayChamfer_nonneg y x)
/-- The bidirectional Chamfer distance is symmetric in its two point clouds. -/
theorem chamferLoss_comm : chamferLoss x y = chamferLoss y x := add_comm _ _
/-- The bidirectional Chamfer distance vanishes iff `Set.range x = Set.range y`. -/
@[simp, grind =]
theorem chamferLoss_eq_zero_iff : chamferLoss x y = 0 ↔ Set.range x = Set.range y := by
  rw [chamferLoss_def, add_eq_zero_iff_of_nonneg (oneWayChamfer_nonneg x y)
    (oneWayChamfer_nonneg y x), oneWayChamfer_eq_zero_iff, oneWayChamfer_eq_zero_iff,
    Set.Subset.antisymm_iff]
end ChamferLoss

section SilhouetteLoss
variable {V P : Type*} [Fintype V] [Fintype P] (mTgt mRnd : V → P → ℝ)

/-- Multi-view silhouette mask mean squared error loss. -/
noncomputable def silhouetteMaskLoss : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v, (Fintype.card P : ℝ)⁻¹ * ∑ p, (mTgt v p - mRnd v p) ^ 2
lemma silhouetteMaskLoss_def : silhouetteMaskLoss mTgt mRnd =
    (Fintype.card V : ℝ)⁻¹ * ∑ v, (Fintype.card P : ℝ)⁻¹ * ∑ p, (mTgt v p - mRnd v p) ^ 2 := rfl
/-- The silhouette mask MSE loss is nonnegative. -/
theorem silhouetteMaskLoss_nonneg : 0 ≤ silhouetteMaskLoss mTgt mRnd :=
  inv_card_mul_sum_nonneg fun _ ↦ inv_card_mul_sum_nonneg fun _ ↦ sq_nonneg _
/-- For nonempty view and pixel sets, `silhouetteMaskLoss mTgt mRnd = 0` iff `mTgt = mRnd`. -/
@[simp, grind =]
theorem silhouetteMaskLoss_eq_zero_iff [Nonempty V] [Nonempty P] :
    silhouetteMaskLoss mTgt mRnd = 0 ↔ mTgt = mRnd := by
  rw [silhouetteMaskLoss_def,
    inv_card_mul_sum_eq_zero_iff fun _ ↦ inv_card_mul_sum_nonneg fun _ ↦ sq_nonneg _]
  simp only [inv_card_mul_sum_eq_zero_iff fun _ ↦ sq_nonneg _, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ funext fun v ↦ funext fun p ↦ h v p, fun h v p ↦ congrFun (congrFun h v) p⟩
end SilhouetteLoss

/-- Clamped view-normal cosine `c̃ = c` if `c ≤ -0.1` else `0`. -/
noncomputable def normalMapClampedCos (c : ℝ) : ℝ := if c ≤ -(1 / 10 : ℝ) then c else 0
lemma normalMapClampedCos_def (c : ℝ) :
    normalMapClampedCos c = if c ≤ -(1 / 10 : ℝ) then c else 0 := rfl

section NormalMapWeights
variable {P : Type*} [Fintype P] (c : P → ℝ)

/-- Per-view normal map partition function `Z = ∑ p, exp(|c̃(p)|)` summed over all pixels. -/
noncomputable def normalMapPartition : ℝ := ∑ p, Real.exp |normalMapClampedCos (c p)|
lemma normalMapPartition_def :
    normalMapPartition c = ∑ p, Real.exp |normalMapClampedCos (c p)| := rfl
/-- For a nonempty pixel grid, `normalMapPartition c` is strictly positive. -/
theorem normalMapPartition_pos [Nonempty P] : 0 < normalMapPartition c :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
/-- Per-pixel normal map weight `w(p) = exp(|c̃(p)|) / Z`. -/
noncomputable def normalMapWeight (p : P) : ℝ :=
  Real.exp |normalMapClampedCos (c p)| / normalMapPartition c
lemma normalMapWeight_def (p : P) :
    normalMapWeight c p = Real.exp |normalMapClampedCos (c p)| / normalMapPartition c := rfl
/-- Normal map pixel weights are nonnegative. -/
theorem normalMapWeight_nonneg (p : P) : 0 ≤ normalMapWeight c p :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
/-- For a nonempty pixel grid, every pixel has strictly positive normal map weight. -/
theorem normalMapWeight_pos [Nonempty P] (p : P) : 0 < normalMapWeight c p :=
  div_pos (Real.exp_pos _) (normalMapPartition_pos c)
/-- On a nonempty pixel grid, normal map weights sum to `1` over all pixels. -/
@[simp]
theorem sum_normalMapWeight_eq_one [Nonempty P] : ∑ p, normalMapWeight c p = 1 := by
  simp only [normalMapWeight_def, ← Finset.sum_div, ← normalMapPartition_def]
  exact div_self (normalMapPartition_pos c).ne'
/-- On any pixel subset `Ω`, the sum of normal map weights is at most `1`. -/
theorem sum_normalMapWeight_le_one (Ω : Finset P) : ∑ p ∈ Ω, normalMapWeight c p ≤ 1 := by
  by_cases hP : Nonempty P
  · exact (Finset.sum_le_univ_sum_of_nonneg fun p ↦ normalMapWeight_nonneg c p).trans_eq
      (sum_normalMapWeight_eq_one c)
  · have hemp : Ω = ∅ := Finset.eq_empty_of_forall_notMem fun p _ ↦ hP ⟨p⟩
    rw [hemp, Finset.sum_empty]; norm_num
end NormalMapWeights

section NormalMapLoss
variable {V P : Type*} [Fintype V] [Fintype P]
  (Ω : V → Finset P) (nTgt nRnd : V → P → EuclideanSpace ℝ (Fin 3))
  (d : V → EuclideanSpace ℝ (Fin 3))

/-- Multi-view front-facing surface normal map loss weighted by `normalMapWeight`. -/
noncomputable def normalMapLoss : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ p ∈ Ω v,
    (1 - ⟪nTgt v p, nRnd v p⟫) * normalMapWeight (fun q ↦ ⟪nTgt v q, d v⟫) p
lemma normalMapLoss_def : normalMapLoss Ω nTgt nRnd d =
    (Fintype.card V : ℝ)⁻¹ * ∑ v, ∑ p ∈ Ω v,
      (1 - ⟪nTgt v p, nRnd v p⟫) * normalMapWeight (fun q ↦ ⟪nTgt v q, d v⟫) p := rfl
/-- For unit normals on front-facing pixels, `normalMapLoss` is nonnegative. -/
theorem normalMapLoss_nonneg
    (hnTgt : ∀ v, ∀ p ∈ Ω v, ‖nTgt v p‖ = 1) (hnRnd : ∀ v, ∀ p ∈ Ω v, ‖nRnd v p‖ = 1) :
    0 ≤ normalMapLoss Ω nTgt nRnd d :=
  inv_card_mul_sum_nonneg fun v ↦ Finset.sum_nonneg fun p hp ↦
    mul_nonneg (one_sub_inner_nonneg (hnTgt v p hp) (hnRnd v p hp)) (normalMapWeight_nonneg _ p)
/-- For nonempty view and pixel grids and unit normals on front-facing pixels, `normalMapLoss`
vanishes iff rendered and target normals coincide on all front-facing pixels. -/
theorem normalMapLoss_eq_zero_iff [Nonempty V] [Nonempty P]
    (hnTgt : ∀ v, ∀ p ∈ Ω v, ‖nTgt v p‖ = 1) (hnRnd : ∀ v, ∀ p ∈ Ω v, ‖nRnd v p‖ = 1) :
    normalMapLoss Ω nTgt nRnd d = 0 ↔ ∀ v, ∀ p ∈ Ω v, nTgt v p = nRnd v p := by
  have hnonneg : ∀ v, 0 ≤ ∑ p ∈ Ω v,
      (1 - ⟪nTgt v p, nRnd v p⟫) * normalMapWeight (fun q ↦ ⟪nTgt v q, d v⟫) p :=
    fun v ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (one_sub_inner_nonneg (hnTgt v p hp) (hnRnd v p hp)) (normalMapWeight_nonneg _ p)
  rw [normalMapLoss_def, inv_card_mul_sum_eq_zero_iff hnonneg]
  refine forall_congr' fun v ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦
    mul_nonneg (one_sub_inner_nonneg (hnTgt v p hp) (hnRnd v p hp)) (normalMapWeight_nonneg _ p)]
  refine forall₂_congr fun p hp ↦ ?_
  rw [mul_eq_zero, or_iff_left (normalMapWeight_pos _ p).ne',
    one_sub_inner_eq_zero_iff (hnTgt v p hp) (hnRnd v p hp)]
end NormalMapLoss

/-- Scalar SmoothL1 (Huber) penalty with transition threshold `β > 0`. -/
noncomputable def smoothL1 (β x : ℝ) : ℝ :=
  if |x| < β then (1 / 2 : ℝ) * x ^ 2 / β else |x| - β / 2
lemma smoothL1_def (β x : ℝ) :
    smoothL1 β x = if |x| < β then (1 / 2 : ℝ) * x ^ 2 / β else |x| - β / 2 := rfl
/-- For `0 < β`, `smoothL1 β x` is nonnegative for all `x : ℝ`. -/
theorem smoothL1_nonneg {β : ℝ} (hβ : 0 < β) (x : ℝ) : 0 ≤ smoothL1 β x := by
  rw [smoothL1_def]; split_ifs with hx <;> [positivity; linarith [not_lt.mp hx]]
/-- For `0 < β`, `smoothL1 β x = 0` iff `x = 0`. -/
@[simp, grind =]
theorem smoothL1_eq_zero_iff {β : ℝ} (hβ : 0 < β) (x : ℝ) : smoothL1 β x = 0 ↔ x = 0 := by
  rw [smoothL1_def]; split_ifs with hx
  · rw [div_eq_zero_iff, or_iff_left hβ.ne', mul_eq_zero, or_iff_right (by norm_num),
      sq_eq_zero_iff]
  · exact iff_of_false (by linarith [not_lt.mp hx] : (0 : ℝ) < |x| - β / 2).ne'
      (abs_pos.mp (lt_of_lt_of_le hβ (not_lt.mp hx)))
/-- `smoothL1 β` is an even function of `x`. -/
@[simp]
theorem smoothL1_even (β x : ℝ) : smoothL1 β (-x) = smoothL1 β x := by
  simp only [smoothL1_def, abs_neg, neg_sq]

private lemma smoothL1_eq_quad_of_abs_le {β x : ℝ} (hβ : 0 < β) (hx : |x| ≤ β) :
    smoothL1 β x = (1 / 2 : ℝ) * x ^ 2 / β := by
  rw [smoothL1_def]; split_ifs with hlt
  · rfl
  · have habs : |x| = β := le_antisymm hx (not_lt.mp hlt)
    have hxsq : x ^ 2 = β ^ 2 := by rw [← sq_abs, habs]
    rw [habs, hxsq]; field_simp [hβ.ne']; ring

private lemma smoothL1_eq_pos_lin {β x : ℝ} (hβ : 0 < β) (hx : β ≤ x) :
    smoothL1 β x = x - β / 2 := by
  rw [smoothL1_def, abs_of_nonneg (hβ.le.trans hx)]; split_ifs <;> linarith

private lemma smoothL1_eq_neg_lin {β x : ℝ} (hβ : 0 < β) (hx : x ≤ -β) :
    smoothL1 β x = -x - β / 2 := by
  rw [← smoothL1_even, smoothL1_eq_pos_lin hβ (by linarith)]

private lemma hasDerivAt_quad_aux (β x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 / β) (x / β) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
    (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
  convert h1.const_mul ((1 / 2 : ℝ) / β) using 1 <;> [ext y; skip] <;> ring

private lemma hasDerivAt_smoothL1_pos_boundary {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (smoothL1 β) 1 β := by
  have hL : HasDerivWithinAt (smoothL1 β) 1 (Set.Iic β) β := by
    have h0 : HasDerivWithinAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 / β) 1 (Set.Iic β) β := by
      simpa [div_self hβ.ne'] using (hasDerivAt_quad_aux β β).hasDerivWithinAt
    have hev : (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 / β) =ᶠ[nhdsWithin β (Set.Iic β)]
        smoothL1 β := by
      filter_upwards [Ioc_mem_nhdsLE (by linarith : -β < β)] with y hy
      exact (smoothL1_eq_quad_of_abs_le hβ (abs_le.mpr ⟨hy.1.le, hy.2⟩)).symm
    exact h0.congr_of_eventuallyEq hev.symm
      (smoothL1_eq_quad_of_abs_le hβ (abs_le.mpr ⟨by linarith, le_rfl⟩))
  have hR : HasDerivWithinAt (smoothL1 β) 1 (Set.Ici β) β :=
    (((hasDerivAt_id β).sub_const (β / 2)).hasDerivWithinAt).congr
      (fun _ hy ↦ smoothL1_eq_pos_lin hβ hy) (smoothL1_eq_pos_lin hβ le_rfl)
  exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hL.union hR)

/-- Pointwise derivative of `smoothL1 β` for `0 < β`. -/
theorem hasDerivAt_smoothL1 {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (smoothL1 β) (max (-1) (min (x / β) 1)) x := by
  rcases lt_trichotomy x (-β) with hlt_neg | h_eq_neg | hgt_neg
  · rw [min_eq_left (by rw [div_le_one hβ]; linarith),
      max_eq_left (by rw [div_le_iff₀' hβ]; linarith)]
    refine ((hasDerivAt_id x).neg.sub_const (β / 2)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds hlt_neg] with y hy; exact smoothL1_eq_neg_lin hβ hy
  · subst x; rw [neg_div, div_self hβ.ne', min_eq_left (by norm_num), max_self]
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) (-β) := (hasDerivAt_id (-β)).neg
    have hcomp := HasDerivAt.comp (-β)
      (by simpa [neg_neg] using hasDerivAt_smoothL1_pos_boundary hβ) hneg
    have hfn : (smoothL1 β ∘ fun y : ℝ ↦ -y) = smoothL1 β := funext (smoothL1_even β)
    simpa [hfn] using hcomp
  · rcases lt_trichotomy x β with hlt_pos | h_eq_pos | hgt_pos
    · rw [min_eq_left ((div_le_one hβ).mpr hlt_pos.le),
        max_eq_right ((le_div_iff₀ hβ).mpr (by linarith))]
      refine (hasDerivAt_quad_aux β x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt_neg hlt_pos] with y hy
      exact smoothL1_eq_quad_of_abs_le hβ (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    · subst x; rw [div_self hβ.ne', min_self, max_eq_right (by norm_num)]
      exact hasDerivAt_smoothL1_pos_boundary hβ
    · rw [min_eq_right ((one_le_div hβ).mpr hgt_pos.le), max_eq_right (by norm_num)]
      refine ((hasDerivAt_id x).sub_const (β / 2)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ge_nhds hgt_pos] with y hy; exact smoothL1_eq_pos_lin hβ hy

/-- For `0 < β`, `smoothL1 β` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_smoothL1 {β : ℝ} (hβ : 0 < β) : ContDiff ℝ 1 (smoothL1 β) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothL1 hβ x).differentiableAt, ?_⟩
  rw [show deriv (smoothL1 β) = fun x ↦ max (-1) (min (x / β) 1) from
    funext fun x ↦ (hasDerivAt_smoothL1 hβ x).deriv]
  fun_prop

section ShadingLoss
variable {V P : Type*} (validViews : Finset V) (sampledPixels : V → Finset P)
  (shader : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
  (pos normal viewDir : V → P → EuclideanSpace ℝ (Fin 3))
  (cTgt : V → P → Fin 3 → ℝ) (β : ℝ)

/-- Multi-view neural deferred shading loss over valid views, sampled pixels, and RGB channels. -/
noncomputable def shadingLoss : ℝ :=
  (validViews.card : ℝ)⁻¹ * ∑ v ∈ validViews, ((sampledPixels v).card : ℝ)⁻¹ *
    ∑ p ∈ sampledPixels v, (3 : ℝ)⁻¹ * ∑ c : Fin 3,
      smoothL1 β (shader (pos v p) (normal v p) (viewDir v p) c - cTgt v p c)
lemma shadingLoss_def : shadingLoss validViews sampledPixels shader pos normal viewDir cTgt β =
    (validViews.card : ℝ)⁻¹ * ∑ v ∈ validViews, ((sampledPixels v).card : ℝ)⁻¹ *
      ∑ p ∈ sampledPixels v, (3 : ℝ)⁻¹ * ∑ c : Fin 3,
        smoothL1 β (shader (pos v p) (normal v p) (viewDir v p) c - cTgt v p c) := rfl
/-- For `0 < β`, the multi-view shading loss is nonnegative. -/
theorem shadingLoss_nonneg (hβ : 0 < β) :
    0 ≤ shadingLoss validViews sampledPixels shader pos normal viewDir cTgt β :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ smoothL1_nonneg hβ _)))
/-- For `0 < β` and nonempty sampled pixel sets on valid views, `shadingLoss` vanishes iff the
shader matches `cTgt` on every sampled pixel of every valid view. -/
theorem shadingLoss_eq_zero_iff (hβ : 0 < β)
    (hsamp : ∀ v ∈ validViews, (sampledPixels v).Nonempty) :
    shadingLoss validViews sampledPixels shader pos normal viewDir cTgt β = 0 ↔
      ∀ v ∈ validViews, ∀ p ∈ sampledPixels v,
        shader (pos v p) (normal v p) (viewDir v p) = cTgt v p := by
  by_cases hviews : validViews.Nonempty
  · have hpx : ∀ v, 0 ≤ ((sampledPixels v).card : ℝ)⁻¹ * ∑ p ∈ sampledPixels v,
        (3 : ℝ)⁻¹ * ∑ c : Fin 3,
          smoothL1 β (shader (pos v p) (normal v p) (viewDir v p) c - cTgt v p c) :=
      fun v ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ smoothL1_nonneg hβ _))
    rw [shadingLoss_def, mul_eq_zero,
      or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr hviews.card_pos.ne')),
      Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hpx v]
    refine forall₂_congr fun v hv ↦ ?_
    rw [mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr (hsamp v hv).card_pos.ne')),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ smoothL1_nonneg hβ _)]
    refine forall₂_congr fun p _ ↦ ?_
    rw [mul_eq_zero, or_iff_right (by norm_num),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ smoothL1_nonneg hβ _]
    simp only [Finset.mem_univ, forall_true_left, smoothL1_eq_zero_iff hβ, sub_eq_zero]
    exact ⟨fun hc ↦ funext hc, fun hp c ↦ congrFun hp c⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hviews; simp [shadingLoss_def, hviews]
end ShadingLoss

/-! ### 2. Surface Regularization Losses -/

section NormalConsistency
variable {F : Type*} [Fintype F] (n nBar : F → EuclideanSpace ℝ (Fin 3))

/-- Normal consistency regularizer `L_normal = (1 / |F|) ∑ f, (1 - ⟪n_f, nBar_f⟫)^2`. -/
noncomputable def normalConsistencyLoss : ℝ :=
  (Fintype.card F : ℝ)⁻¹ * ∑ f, (1 - ⟪n f, nBar f⟫) ^ 2
lemma normalConsistencyLoss_def :
    normalConsistencyLoss n nBar = (Fintype.card F : ℝ)⁻¹ * ∑ f, (1 - ⟪n f, nBar f⟫) ^ 2 := rfl
/-- The normal consistency loss is nonnegative. -/
theorem normalConsistencyLoss_nonneg : 0 ≤ normalConsistencyLoss n nBar :=
  inv_card_mul_sum_nonneg fun _ ↦ sq_nonneg _
/-- For unit normals, `normalConsistencyLoss` is bounded above by `4`. -/
theorem normalConsistencyLoss_le_four (hn : ∀ f, ‖n f‖ = 1) (hnBar : ∀ f, ‖nBar f‖ = 1) :
    normalConsistencyLoss n nBar ≤ 4 := by
  by_cases hF : Nonempty F
  · have hterm : ∀ f : F, (1 - ⟪n f, nBar f⟫) ^ 2 ≤ 4 := fun f ↦ by
      have hcs : |⟪n f, nBar f⟫| ≤ 1 := by
        simpa [hn f, hnBar f] using abs_real_inner_le_norm (n f) (nBar f)
      have h1 : 0 ≤ 1 - ⟪n f, nBar f⟫ := sub_nonneg.mpr (abs_le.mp hcs).2
      have h2 : 1 - ⟪n f, nBar f⟫ ≤ 2 := by linarith [(abs_le.mp hcs).1]
      nlinarith
    calc normalConsistencyLoss n nBar ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _f : F, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hterm f)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 4 := by simp [Finset.sum_const, Fintype.card_ne_zero]
  · simp [normalConsistencyLoss_def, Finset.eq_empty_of_forall_notMem fun f _ ↦ hF ⟨f⟩]
/-- For unit normals on a nonempty face set, `normalConsistencyLoss n nBar = 0` iff
`∀ f, n f = nBar f`. -/
@[simp, grind =]
theorem normalConsistencyLoss_eq_zero_iff [Nonempty F]
    (hn : ∀ f, ‖n f‖ = 1) (hnBar : ∀ f, ‖nBar f‖ = 1) :
    normalConsistencyLoss n nBar = 0 ↔ ∀ f, n f = nBar f := by
  rw [normalConsistencyLoss_def, inv_card_mul_sum_eq_zero_iff fun _ ↦ sq_nonneg _]
  refine forall_congr' fun f ↦ ?_
  rw [sq_eq_zero_iff, one_sub_inner_eq_zero_iff (hn f) (hnBar f)]
end NormalConsistency

section FaceArea
variable {F : Type*} [Fintype F] (A : F → ℝ)

/-- Mean face area `Ā = (1 / |F|) ∑ f, A_f`. -/
noncomputable def meanFaceArea : ℝ := (Fintype.card F : ℝ)⁻¹ * ∑ f, A f
lemma meanFaceArea_def : meanFaceArea A = (Fintype.card F : ℝ)⁻¹ * ∑ f, A f := rfl
/-- If all face areas are nonnegative, `meanFaceArea A` is nonnegative. -/
theorem meanFaceArea_nonneg {A : F → ℝ} (hA : ∀ f, 0 ≤ A f) : 0 ≤ meanFaceArea A :=
  inv_card_mul_sum_nonneg hA
/-- Area uniformity regularizer `L_area = (1 / |F|) ∑ f, (A_f - Ā)^2 / Ā`. -/
noncomputable def areaUniformityLoss : ℝ :=
  (Fintype.card F : ℝ)⁻¹ * ∑ f, (A f - meanFaceArea A) ^ 2 / meanFaceArea A
lemma areaUniformityLoss_def : areaUniformityLoss A =
    (Fintype.card F : ℝ)⁻¹ * ∑ f, (A f - meanFaceArea A) ^ 2 / meanFaceArea A := rfl
/-- For nonnegative face areas, `areaUniformityLoss A` is nonnegative (including `Ā = 0`). -/
theorem areaUniformityLoss_nonneg {A : F → ℝ} (hA : ∀ f, 0 ≤ A f) : 0 ≤ areaUniformityLoss A :=
  inv_card_mul_sum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (meanFaceArea_nonneg hA)
/-- When `0 < meanFaceArea A`, `areaUniformityLoss A = 0` iff `∀ f, A f = meanFaceArea A`. -/
@[simp, grind =]
theorem areaUniformityLoss_eq_zero_iff {A : F → ℝ} (hAbar : 0 < meanFaceArea A) :
    areaUniformityLoss A = 0 ↔ ∀ f, A f = meanFaceArea A := by
  have hne : Nonempty F := by
    by_contra h
    simp [meanFaceArea_def, Finset.eq_empty_of_forall_notMem fun f _ ↦ h ⟨f⟩] at hAbar
  rw [areaUniformityLoss_def,
    inv_card_mul_sum_eq_zero_iff fun _ ↦ div_nonneg (sq_nonneg _) hAbar.le]
  refine forall_congr' fun f ↦ ?_
  rw [div_eq_zero_iff, or_iff_left hAbar.ne', sq_eq_zero_iff, sub_eq_zero]
end FaceArea

/-- Isoperimetric ratio `σ = 4π A / P^2` of a planar face with area `A` and perimeter `P`. -/
noncomputable def isoperimetricRatio (A P : ℝ) : ℝ := 4 * Real.pi * A / P ^ 2
lemma isoperimetricRatio_def (A P : ℝ) : isoperimetricRatio A P = 4 * Real.pi * A / P ^ 2 := rfl

section Circularity
variable {F : Type*} [Fintype F] (A P : F → ℝ)

/-- Face circularity regularizer `L_circ = (1 / |F|) ∑ f, (1 - σ_f)^2`. -/
noncomputable def circularityLoss : ℝ :=
  (Fintype.card F : ℝ)⁻¹ * ∑ f, (1 - isoperimetricRatio (A f) (P f)) ^ 2
lemma circularityLoss_def : circularityLoss A P =
    (Fintype.card F : ℝ)⁻¹ * ∑ f, (1 - isoperimetricRatio (A f) (P f)) ^ 2 := rfl
/-- The face circularity loss is nonnegative. -/
theorem circularityLoss_nonneg : 0 ≤ circularityLoss A P :=
  inv_card_mul_sum_nonneg fun _ ↦ sq_nonneg _
/-- For a nonempty face set, `circularityLoss A P = 0` iff
`∀ f, isoperimetricRatio (A f) (P f) = 1`. -/
@[simp, grind =]
theorem circularityLoss_eq_zero_iff [Nonempty F] :
    circularityLoss A P = 0 ↔ ∀ f, isoperimetricRatio (A f) (P f) = 1 := by
  rw [circularityLoss_def, inv_card_mul_sum_eq_zero_iff fun _ ↦ sq_nonneg _]
  refine forall_congr' fun f ↦ ?_; rw [sq_eq_zero_iff, sub_eq_zero, eq_comm]
end Circularity

/-- Cross product in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
lemma cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := rfl

/-- Lagrange's identity in `ℝ³`: `‖u ×₃ v‖^2 = ‖u‖^2 ‖v‖^2 - ⟪u, v⟫^2`. -/
theorem norm_sq_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, cross3_def]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  change (crossProduct u.ofLp v.ofLp 0) ^ 2 + (crossProduct u.ofLp v.ofLp 1) ^ 2 +
      (crossProduct u.ofLp v.ofLp 2) ^ 2 = _
  have h0 : crossProduct u.ofLp v.ofLp 0 = u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1 := rfl
  have h1 : crossProduct u.ofLp v.ofLp 1 = u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2 := rfl
  have h2 : crossProduct u.ofLp v.ofLp 2 = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := rfl
  rw [h0, h1, h2]; ring

section Triangle3D
variable (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3))

/-- Euclidean area `(1 / 2) ‖(p₁ - p₀) ×₃ (p₂ - p₀)‖` of a triangle `(p₀, p₁, p₂)` in `ℝ³`. -/
noncomputable def triangleArea3D : ℝ := (1 / 2 : ℝ) * ‖cross3 (p₁ - p₀) (p₂ - p₀)‖
lemma triangleArea3D_def :
    triangleArea3D p₀ p₁ p₂ = (1 / 2 : ℝ) * ‖cross3 (p₁ - p₀) (p₂ - p₀)‖ := rfl
/-- Euclidean perimeter `‖p₁ - p₀‖ + ‖p₂ - p₁‖ + ‖p₀ - p₂‖` of a triangle `(p₀, p₁, p₂)` in `ℝ³`. -/
noncomputable def trianglePerimeter3D : ℝ := ‖p₁ - p₀‖ + ‖p₂ - p₁‖ + ‖p₀ - p₂‖
lemma trianglePerimeter3D_def :
    trianglePerimeter3D p₀ p₁ p₂ = ‖p₁ - p₀‖ + ‖p₂ - p₁‖ + ‖p₀ - p₂‖ := rfl

/-- Heron's formula for a triangle `(p₀, p₁, p₂)` in `ℝ³`. -/
theorem triangleArea3D_heron :
    4 * triangleArea3D p₀ p₁ p₂ =
      Real.sqrt ((‖p₁ - p₀‖ + ‖p₂ - p₁‖ + ‖p₀ - p₂‖) *
        (‖p₂ - p₁‖ + ‖p₀ - p₂‖ - ‖p₁ - p₀‖) * (‖p₀ - p₂‖ + ‖p₁ - p₀‖ - ‖p₂ - p₁‖) *
        (‖p₁ - p₀‖ + ‖p₂ - p₁‖ - ‖p₀ - p₂‖)) := by
  set u := p₁ - p₀; set v := p₂ - p₀
  have hvu : v - u = p₂ - p₁ := by simp only [u, v]; abel
  have hnegv : -v = p₀ - p₂ := by simp only [v]; abel
  have hinner : 2 * ⟪u, v⟫ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2 := by
    rw [norm_sub_rev v u, norm_sub_sq_real u v]; ring
  have hsq : (4 * triangleArea3D p₀ p₁ p₂) ^ 2 =
      (‖p₁ - p₀‖ + ‖p₂ - p₁‖ + ‖p₀ - p₂‖) * (‖p₂ - p₁‖ + ‖p₀ - p₂‖ - ‖p₁ - p₀‖) *
      (‖p₀ - p₂‖ + ‖p₁ - p₀‖ - ‖p₂ - p₁‖) * (‖p₁ - p₀‖ + ‖p₂ - p₁‖ - ‖p₀ - p₂‖) := by
    rw [← hvu, ← hnegv, norm_neg, triangleArea3D_def]
    have h4c : (4 * ((1 / 2 : ℝ) * ‖cross3 u v‖)) ^ 2 =
        4 * ‖u‖ ^ 2 * ‖v‖ ^ 2 - (2 * ⟪u, v⟫) ^ 2 := by linear_combination 4 * norm_sq_cross3 u v
    rw [h4c, hinner]; ring
  rw [← hsq, Real.sqrt_sq (by rw [triangleArea3D_def]; positivity)]
end Triangle3D

private lemma cubic_am_gm_ineq {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 * x * y * z ≤ (x + y + z) ^ 3 ∧ (27 * x * y * z = (x + y + z) ^ 3 ↔ x = y ∧ y = z) := by
  have hid : (x + y + z) ^ 3 - 27 * x * y * z =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) +
      3 * (z * (x - y) ^ 2 + x * (y - z) ^ 2 + y * (z - x) ^ 2) := by ring
  have h1 : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    positivity
  have h2 : 0 ≤ 3 * (z * (x - y) ^ 2 + x * (y - z) ^ 2 + y * (z - x) ^ 2) := by positivity
  refine ⟨sub_nonneg.mp (hid ▸ add_nonneg h1 h2), ?_⟩
  rw [eq_comm, ← sub_eq_zero, hid, add_eq_zero_iff_of_nonneg h1 h2]
  refine ⟨?_, by rintro ⟨rfl, rfl⟩; simp⟩
  rintro ⟨_, hterms⟩
  rw [mul_eq_zero, or_iff_right (by norm_num),
    add_eq_zero_iff_of_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hterms
  rcases hterms with ⟨⟨hxy, hyz⟩, _⟩
  rw [mul_eq_zero, or_iff_right hz.ne', sq_eq_zero_iff, sub_eq_zero] at hxy
  rw [mul_eq_zero, or_iff_right hx.ne', sq_eq_zero_iff, sub_eq_zero] at hyz
  exact ⟨hxy, hyz⟩

/-- Algebraic triangle isoperimetric inequality via Heron's formula: for strictly positive side
lengths satisfying the strict triangle inequalities, `12 * √3 * A ≤ P ^ 2`, with equality iff
`a = b ∧ b = c`. -/
theorem heron_isoperimetric_ineq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    let P := a + b + c
    let A := (1 / 4 : ℝ) * Real.sqrt (P * (b + c - a) * (c + a - b) * (a + b - c))
    12 * Real.sqrt 3 * A ≤ P ^ 2 ∧ (12 * Real.sqrt 3 * A = P ^ 2 ↔ a = b ∧ b = c) := by
  intro P A
  set x := (b + c - a) / 2; set y := (c + a - b) / 2; set z := (a + b - c) / 2
  have hx : 0 < x := by simp only [x]; linarith
  have hy : 0 < y := by simp only [y]; linarith
  have hz : 0 < z := by simp only [z]; linarith
  have hP : P = 2 * (x + y + z) := by simp only [P, x, y, z]; ring
  have hrad : P * (b + c - a) * (c + a - b) * (a + b - c) = 16 * (x + y + z) * x * y * z := by
    simp only [P, x, y, z]; ring
  have hL_nonneg : 0 ≤ 12 * Real.sqrt 3 * A := by simp only [A]; positivity
  have hAsq : (12 * Real.sqrt 3 * A) ^ 2 = 432 * (x + y + z) * x * y * z := by
    have hsqrt_sq : (Real.sqrt (P * (b + c - a) * (c + a - b) * (a + b - c))) ^ 2 =
        16 * (x + y + z) * x * y * z := by rw [hrad, Real.sq_sqrt (by positivity)]
    have hA_eq : (12 * Real.sqrt 3 * A) ^ 2 = 144 * (Real.sqrt 3) ^ 2 * ((1 / 16 : ℝ) *
        (Real.sqrt (P * (b + c - a) * (c + a - b) * (a + b - c))) ^ 2) := by simp only [A]; ring
    rw [hA_eq, Real.sq_sqrt (by norm_num), hsqrt_sq]; ring
  have hP4 : (P ^ 2) ^ 2 = 16 * (x + y + z) ^ 4 := by rw [hP]; ring
  obtain ⟨hamgm, hamgm_eq⟩ := cubic_am_gm_ineq hx hy hz
  have hxyz_pos : 0 < x + y + z := by linarith
  have hsq_le : (12 * Real.sqrt 3 * A) ^ 2 ≤ (P ^ 2) ^ 2 := by rw [hAsq, hP4]; nlinarith
  have hsq_eq : (12 * Real.sqrt 3 * A) ^ 2 = (P ^ 2) ^ 2 ↔ a = b ∧ b = c := by
    rw [hAsq, hP4]
    have h16 : (16 : ℝ) * (x + y + z) ≠ 0 := by positivity
    have h1 : 432 * (x + y + z) * x * y * z = 16 * (x + y + z) ^ 4 ↔
        27 * x * y * z = (x + y + z) ^ 3 :=
      ⟨fun h ↦ mul_left_cancel₀ h16 (by linarith),
       fun h ↦ by linear_combination 16 * (x + y + z) * h⟩
    rw [h1, hamgm_eq]; simp only [x, y, z]
    constructor <;> rintro ⟨hxy, hyz⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨by nlinarith [sq_nonneg (P ^ 2 - 12 * Real.sqrt 3 * A)], ?_⟩
  rw [← hsq_eq]; exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩

private lemma triangle_sides_pos_of_affineIndependent {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (haff : AffineIndependent ℝ ![p₀, p₁, p₂]) :
    0 < ‖p₁ - p₀‖ ∧ 0 < ‖p₂ - p₁‖ ∧ 0 < ‖p₀ - p₂‖ ∧
    ‖p₀ - p₂‖ < ‖p₁ - p₀‖ + ‖p₂ - p₁‖ ∧
    ‖p₁ - p₀‖ < ‖p₂ - p₁‖ + ‖p₀ - p₂‖ ∧ ‖p₂ - p₁‖ < ‖p₀ - p₂‖ + ‖p₁ - p₀‖ := by
  have ha : 0 < ‖p₁ - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (haff.injective.ne (by decide : (0 : Fin 3) ≠ 1)).symm)
  have hb : 0 < ‖p₂ - p₁‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (haff.injective.ne (by decide : (1 : Fin 3) ≠ 2)).symm)
  have hc : 0 < ‖p₀ - p₂‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (haff.injective.ne (by decide : (2 : Fin 3) ≠ 0)).symm)
  have haff' := (affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0).mp haff
  have hlinF : LinearIndependent ℝ ![(p₁ - p₀).ofLp, (p₂ - p₀).ofLp] := by
    rw [Fintype.linearIndependent_iff]; intro c hsum i
    let c' : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then c 0 else c 1
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by ext ⟨k, hk⟩; fin_cases k <;> simp at hk ⊢
    have hsum' : ∑ x : {x : Fin 3 // x ≠ 0},
        c' x • (![p₀, p₁, p₂] x.1 -ᵥ ![p₀, p₁, p₂] 0) = 0 := by
      rw [huniv, Finset.sum_pair (by decide)]
      apply WithLp.ofLp_injective; simpa [c', Fin.sum_univ_two, vsub_eq_sub] using hsum
    have hc' := Fintype.linearIndependent_iff.mp haff' c' hsum'
    fin_cases i <;> [exact hc' ⟨1, by decide⟩; exact hc' ⟨2, by decide⟩]
  have hcross : crossProduct (p₁ - p₀).ofLp (p₂ - p₀).ofLp ≠ 0 :=
    crossProduct_ne_zero_iff_linearIndependent.mpr hlinF
  have harea : 0 < triangleArea3D p₀ p₁ p₂ :=
    mul_pos (by norm_num) (norm_pos_iff.mpr fun h0 ↦ hcross (congrArg WithLp.ofLp h0))
  have hprod : 0 < (‖p₁ - p₀‖ + ‖p₂ - p₁‖ + ‖p₀ - p₂‖) *
      (‖p₂ - p₁‖ + ‖p₀ - p₂‖ - ‖p₁ - p₀‖) * (‖p₀ - p₂‖ + ‖p₁ - p₀‖ - ‖p₂ - p₁‖) *
      (‖p₁ - p₀‖ + ‖p₂ - p₁‖ - ‖p₀ - p₂‖) := by
    have h4A : 0 < 4 * triangleArea3D p₀ p₁ p₂ := by positivity
    rw [triangleArea3D_heron] at h4A; exact Real.sqrt_pos.mp h4A
  have htri : ∀ u v w : EuclideanSpace ℝ (Fin 3), 0 ≤ ‖v - u‖ + ‖w - v‖ - ‖u - w‖ :=
    fun u v w ↦ by rw [norm_sub_rev u w]; linarith [norm_sub_le_norm_sub_add_norm_sub w v u]
  refine ⟨ha, hb, hc,
    sub_pos.mp (lt_of_le_of_ne (htri p₀ p₁ p₂) fun h0 ↦ by rw [← h0] at hprod; simp at hprod),
    sub_pos.mp (lt_of_le_of_ne (htri p₁ p₂ p₀) fun h0 ↦ by rw [← h0] at hprod; simp at hprod),
    sub_pos.mp (lt_of_le_of_ne (htri p₂ p₀ p₁) fun h0 ↦ by rw [← h0] at hprod; simp at hprod)⟩

/-- Sharp triangle isoperimetric inequality in `ℝ³`: for any non-degenerate Euclidean triangle
`(p₀, p₁, p₂)`, `12 * √3 * A ≤ P ^ 2`, with equality iff the triangle is equilateral. -/
theorem triangle_isoperimetric_ineq {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (haff : AffineIndependent ℝ ![p₀, p₁, p₂]) :
    12 * Real.sqrt 3 * triangleArea3D p₀ p₁ p₂ ≤ (trianglePerimeter3D p₀ p₁ p₂) ^ 2 ∧
      (12 * Real.sqrt 3 * triangleArea3D p₀ p₁ p₂ = (trianglePerimeter3D p₀ p₁ p₂) ^ 2 ↔
        ‖p₁ - p₀‖ = ‖p₂ - p₁‖ ∧ ‖p₂ - p₁‖ = ‖p₀ - p₂‖) := by
  obtain ⟨ha, hb, hc, hab, hbc, hca⟩ := triangle_sides_pos_of_affineIndependent haff
  have hA : triangleArea3D p₀ p₁ p₂ = (1 / 4 : ℝ) * Real.sqrt ((‖p₁ - p₀‖ + ‖p₂ - p₁‖ + ‖p₀ - p₂‖) *
      (‖p₂ - p₁‖ + ‖p₀ - p₂‖ - ‖p₁ - p₀‖) * (‖p₀ - p₂‖ + ‖p₁ - p₀‖ - ‖p₂ - p₁‖) *
      (‖p₁ - p₀‖ + ‖p₂ - p₁‖ - ‖p₀ - p₂‖)) := by linarith [triangleArea3D_heron p₀ p₁ p₂]
  rw [trianglePerimeter3D_def, hA]; exact heron_isoperimetric_ineq ha hb hc hab hbc hca

/-- Sharp isoperimetric ratio bound for any non-degenerate triangle in `ℝ³`:
`isoperimetricRatio A P ≤ π / (3 * √3)`, with equality iff the triangle is equilateral. -/
theorem triangle_isoperimetricRatio_le {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (haff : AffineIndependent ℝ ![p₀, p₁, p₂]) :
    isoperimetricRatio (triangleArea3D p₀ p₁ p₂) (trianglePerimeter3D p₀ p₁ p₂) ≤
      Real.pi / (3 * Real.sqrt 3) ∧
      (isoperimetricRatio (triangleArea3D p₀ p₁ p₂) (trianglePerimeter3D p₀ p₁ p₂) =
        Real.pi / (3 * Real.sqrt 3) ↔ ‖p₁ - p₀‖ = ‖p₂ - p₁‖ ∧ ‖p₂ - p₁‖ = ‖p₀ - p₂‖) := by
  obtain ⟨_, _, _, _⟩ := triangle_sides_pos_of_affineIndependent haff
  have hP : 0 < trianglePerimeter3D p₀ p₁ p₂ := by rw [trianglePerimeter3D_def]; positivity
  have hP2 : 0 < (trianglePerimeter3D p₀ p₁ p₂) ^ 2 := sq_pos_of_pos hP
  have h3s3 : 0 < 3 * Real.sqrt 3 := by positivity
  obtain ⟨hineq, heq⟩ := triangle_isoperimetric_ineq haff
  rw [isoperimetricRatio_def, div_le_div_iff₀ hP2 h3s3, div_eq_div_iff hP2.ne' h3s3.ne']
  have hmul : 4 * Real.pi * triangleArea3D p₀ p₁ p₂ * (3 * Real.sqrt 3) =
      Real.pi * (12 * Real.sqrt 3 * triangleArea3D p₀ p₁ p₂) := by ring
  rw [hmul, mul_le_mul_iff_right₀ Real.pi_pos, mul_eq_mul_left_iff, or_iff_left Real.pi_pos.ne']
  exact ⟨hineq, heq⟩

/-- The equilateral triangle isoperimetric ratio `π / (3 * √3)` is strictly less than `1`. -/
theorem pi_div_three_sqrt_three_lt_one : Real.pi / (3 * Real.sqrt 3) < 1 := by
  rw [div_lt_one (by positivity)]
  exact Real.pi_lt_four.trans (by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])

private lemma tri_affineIndependent {F : Type*} (tri : F → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (htri : ∀ f, AffineIndependent ℝ (tri f)) (f : F) :
    AffineIndependent ℝ ![tri f 0, tri f 1, tri f 2] :=
  (show ![tri f 0, tri f 1, tri f 2] = tri f from by ext i j; fin_cases i <;> rfl) ▸ htri f

/-- On any nonempty triangulated mesh in `ℝ³`, the face circularity loss is bounded below by
the strictly positive equilateral triangle threshold `(1 - π / (3 * √3)) ^ 2`. -/
theorem triangleMesh_circularityLoss_ge {F : Type*} [Fintype F] [Nonempty F]
    (tri : F → Fin 3 → EuclideanSpace ℝ (Fin 3)) (htri : ∀ f, AffineIndependent ℝ (tri f)) :
    let A := fun f ↦ triangleArea3D (tri f 0) (tri f 1) (tri f 2)
    let P := fun f ↦ trianglePerimeter3D (tri f 0) (tri f 1) (tri f 2)
    (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2 ≤ circularityLoss A P := by
  intro A P
  have hpos : 0 < 1 - Real.pi / (3 * Real.sqrt 3) := sub_pos.mpr pi_div_three_sqrt_three_lt_one
  have hterm : ∀ f : F, (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2 ≤
      (1 - isoperimetricRatio (A f) (P f)) ^ 2 := fun f ↦ by
    have hle := (triangle_isoperimetricRatio_le (tri_affineIndependent tri htri f)).1; nlinarith
  calc
    (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2
        = (Fintype.card F : ℝ)⁻¹ * ∑ _f : F, (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2 := by
      simp [Finset.sum_const, Fintype.card_ne_zero]
    _ ≤ circularityLoss A P :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hterm f)
        (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- On any nonempty triangulated mesh in `ℝ³`, `circularityLoss` attains its minimum value
`(1 - π / (3 * √3)) ^ 2` iff every triangle in the mesh is equilateral. -/
theorem triangleMesh_circularityLoss_eq_iff {F : Type*} [Fintype F] [Nonempty F]
    (tri : F → Fin 3 → EuclideanSpace ℝ (Fin 3)) (htri : ∀ f, AffineIndependent ℝ (tri f)) :
    let A := fun f ↦ triangleArea3D (tri f 0) (tri f 1) (tri f 2)
    let P := fun f ↦ trianglePerimeter3D (tri f 0) (tri f 1) (tri f 2)
    circularityLoss A P = (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2 ↔
      ∀ f, ‖tri f 1 - tri f 0‖ = ‖tri f 2 - tri f 1‖ ∧
           ‖tri f 2 - tri f 1‖ = ‖tri f 0 - tri f 2‖ := by
  intro A P
  have hpos : 0 < 1 - Real.pi / (3 * Real.sqrt 3) := sub_pos.mpr pi_div_three_sqrt_three_lt_one
  have hdiff_nonneg : ∀ f : F, 0 ≤
      (1 - isoperimetricRatio (A f) (P f)) ^ 2 - (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2 :=
    fun f ↦ by have hle := (triangle_isoperimetricRatio_le (tri_affineIndependent tri htri f)).1
               nlinarith
  have hrewrite : circularityLoss A P - (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2 =
      (Fintype.card F : ℝ)⁻¹ * ∑ f,
        ((1 - isoperimetricRatio (A f) (P f)) ^ 2 - (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2) := by
    rw [circularityLoss_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card F : ℝ) ≠ 0)]
  rw [← sub_eq_zero, hrewrite, inv_card_mul_sum_eq_zero_iff hdiff_nonneg]
  refine forall_congr' fun f ↦ ?_
  rw [sub_eq_zero, ← (triangle_isoperimetricRatio_le (tri_affineIndependent tri htri f)).2]
  have hle := (triangle_isoperimetricRatio_le (tri_affineIndependent tri htri f)).1
  refine ⟨fun hsq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have h2 : (1 - isoperimetricRatio (A f) (P f) - (1 - Real.pi / (3 * Real.sqrt 3))) *
      (1 - isoperimetricRatio (A f) (P f) + (1 - Real.pi / (3 * Real.sqrt 3))) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with hsub | hadd <;> linarith

private lemma norm_sub_eq_one_of_coords {p q : EuclideanSpace ℝ (Fin 3)}
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = 1) : ‖p - q‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using h

private lemma affineIndependent_three_of_vsub {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ a b : ℝ, a • (p₁ - p₀) + b • (p₂ - p₀) = 0 → a = 0 ∧ b = 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0,
    Fintype.linearIndependent_iff]
  intro c hs i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by ext ⟨k, hk⟩; fin_cases k <;> simp at hk ⊢
  have hsub : ∀ x : {x : Fin 3 // x ≠ 0}, ![p₀, p₁, p₂] x.1 -ᵥ ![p₀, p₁, p₂] 0 =
      if x.1 = 1 then p₁ - p₀ else p₂ - p₀ := by
    rintro ⟨k, hk⟩; fin_cases k <;> [exact False.elim (hk rfl); rfl; rfl]
  simp_rw [hsub] at hs; rw [huniv, Finset.sum_pair (by decide)] at hs
  obtain ⟨hc1, hc2⟩ := h _ _ hs
  rcases i with ⟨k, hk⟩; fin_cases k <;> [exact False.elim (hk rfl); exact hc1; exact hc2]

/-- Explicit non-degenerate equilateral triangle witness in `ℝ³` attaining the exact minimum
circularity loss `(1 - π / (3 * √3)) ^ 2`. -/
theorem equilateralTriangle_attains_circularity_bound :
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2, 0]
    let tri : Unit → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ ![p₀, p₁, p₂]
    (∀ f, AffineIndependent ℝ (tri f)) ∧
      circularityLoss (fun f ↦ triangleArea3D (tri f 0) (tri f 1) (tri f 2))
        (fun f ↦ trianglePerimeter3D (tri f 0) (tri f 1) (tri f 2)) =
        (1 - Real.pi / (3 * Real.sqrt 3)) ^ 2 := by
  intro p₀ p₁ p₂ tri
  have hp₀ : p₀ 0 = 0 ∧ p₀ 1 = 0 ∧ p₀ 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hp₁ : p₁ 0 = 1 ∧ p₁ 1 = 0 ∧ p₁ 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hp₂ : p₂ 0 = 1 / 2 ∧ p₂ 1 = Real.sqrt 3 / 2 ∧ p₂ 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : ‖p₁ - p₀‖ = 1 :=
    norm_sub_eq_one_of_coords (by rw [hp₁.1, hp₁.2.1, hp₁.2.2, hp₀.1, hp₀.2.1, hp₀.2.2]; norm_num)
  have hb : ‖p₂ - p₁‖ = 1 :=
    norm_sub_eq_one_of_coords (by rw [hp₂.1, hp₂.2.1, hp₂.2.2, hp₁.1, hp₁.2.1, hp₁.2.2]; nlinarith)
  have hc : ‖p₀ - p₂‖ = 1 :=
    norm_sub_eq_one_of_coords (by rw [hp₀.1, hp₀.2.1, hp₀.2.2, hp₂.1, hp₂.2.1, hp₂.2.2]; nlinarith)
  have haff : ∀ f : Unit, AffineIndependent ℝ (tri f) := fun _ ↦
    affineIndependent_three_of_vsub fun a b hab ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        hp₀.1, hp₀.2.1, hp₁.1, hp₁.2.1, hp₂.1, hp₂.2.1] at h0 h1
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hb0 : b = 0 :=
        (mul_eq_zero.mp (by linarith : b * (Real.sqrt 3 / 2) = 0)).resolve_right (by positivity)
      exact ⟨by linarith, hb0⟩
  exact ⟨haff, (triangleMesh_circularityLoss_eq_iff tri haff).mpr fun _ ↦
    ⟨ha.trans hb.symm, hb.trans hc.symm⟩⟩

section CentroidAndLaplacian
variable {F V : Type*} [Fintype F] [Fintype V]
  (c cBar : F → EuclideanSpace ℝ (Fin 3)) (v vBar : V → EuclideanSpace ℝ (Fin 3)) (ABar : ℝ)

/-- Face centroid alignment regularizer `L_centroid = (1 / |F|) ∑ f, ‖c_f - cBar_f‖^2 / ABar`. -/
noncomputable def centroidAlignmentLoss : ℝ :=
  (Fintype.card F : ℝ)⁻¹ * ∑ f, ‖c f - cBar f‖ ^ 2 / ABar
lemma centroidAlignmentLoss_def : centroidAlignmentLoss c cBar ABar =
    (Fintype.card F : ℝ)⁻¹ * ∑ f, ‖c f - cBar f‖ ^ 2 / ABar := rfl
/-- For `0 ≤ ABar`, `centroidAlignmentLoss` is nonnegative. -/
theorem centroidAlignmentLoss_nonneg {ABar : ℝ} (hABar : 0 ≤ ABar) :
    0 ≤ centroidAlignmentLoss c cBar ABar := average_norm_sq_div_nonneg c cBar hABar
/-- For a nonempty face set and `0 < ABar`, `centroidAlignmentLoss` vanishes iff
`∀ f, c f = cBar f`. -/
@[simp, grind =]
theorem centroidAlignmentLoss_eq_zero_iff [Nonempty F] {ABar : ℝ} (hABar : 0 < ABar) :
    centroidAlignmentLoss c cBar ABar = 0 ↔ ∀ f, c f = cBar f :=
  average_norm_sq_div_eq_zero_iff c cBar hABar

/-- Vertex Laplacian smoothness regularizer `L_lap = (1 / |V|) ∑ i, ‖v_i - vBar_i‖^2 / ABar`. -/
noncomputable def laplacianSmoothnessLoss : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i, ‖v i - vBar i‖ ^ 2 / ABar
lemma laplacianSmoothnessLoss_def : laplacianSmoothnessLoss v vBar ABar =
    (Fintype.card V : ℝ)⁻¹ * ∑ i, ‖v i - vBar i‖ ^ 2 / ABar := rfl
/-- For `0 ≤ ABar`, `laplacianSmoothnessLoss` is nonnegative. -/
theorem laplacianSmoothnessLoss_nonneg {ABar : ℝ} (hABar : 0 ≤ ABar) :
    0 ≤ laplacianSmoothnessLoss v vBar ABar := average_norm_sq_div_nonneg v vBar hABar
/-- For a nonempty vertex set and `0 < ABar`, `laplacianSmoothnessLoss` vanishes iff
`∀ i, v i = vBar i`. -/
@[simp, grind =]
theorem laplacianSmoothnessLoss_eq_zero_iff [Nonempty V] {ABar : ℝ} (hABar : 0 < ABar) :
    laplacianSmoothnessLoss v vBar ABar = 0 ↔ ∀ i, v i = vBar i :=
  average_norm_sq_div_eq_zero_iff v vBar hABar
end CentroidAndLaplacian

/-- Discrete harmonic maximum principle on connected meshes: if `G` is a finite connected
simple graph with positive vertex degrees and `v` has zero Laplacian smoothness loss against the
uniform neighbor average with `0 < ABar`, then `v` is constant on `V`. -/
theorem laplacianSmoothnessLoss_eq_zero_const_of_connected
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ i, 0 < G.degree i)
    (v : V → EuclideanSpace ℝ (Fin 3)) {ABar : ℝ} (hABar : 0 < ABar)
    (hlap : laplacianSmoothnessLoss v
      (fun i ↦ (G.degree i : ℝ)⁻¹ • ∑ j ∈ G.neighborFinset i, v j) ABar = 0) :
    ∀ i j, v i = v j := by
  have := hconn.nonempty
  have hv := (laplacianSmoothnessLoss_eq_zero_iff v _ hABar).mp hlap
  suffices hcoord : ∀ k : Fin 3, ∀ i j : V, v i k = v j k from
    fun i j ↦ PiLp.ext fun k ↦ hcoord k i j
  intro k; let f : V → ℝ := fun i ↦ v i k
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hstep : ∀ i : V, f i = f i₀ → ∀ j ∈ G.neighborFinset i, f j = f i₀ := by
    intro i hi j hj
    have havg : f i = (G.degree i : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset i, f u := by
      simpa [f, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul] using
        congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) (hv i)
    have hsum_diff : ∑ u ∈ G.neighborFinset i, (f i - f u) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
        havg, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg i).ne'), one_mul, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      sub_nonneg.mpr (hi ▸ hi₀ u (Finset.mem_univ u))] at hsum_diff
    linarith [hsum_diff j hj]
  have hwalk : ∀ {a b : V}, G.Walk a b → f a = f i₀ → f b = f i₀ := by
    intro a b w; induction w with
    | nil => exact id
    | @cons u w' _ hadj _ ih =>
      intro hu; exact ih (hstep u hu w' ((G.mem_neighborFinset u w').mpr hadj))
  have hall : ∀ j : V, f j = f i₀ := fun j ↦ by obtain ⟨w⟩ := hconn i₀ j; exact hwalk w rfl
  exact fun i j ↦ (hall i).trans (hall j).symm

/-! ### 3. Stage II Sphere Refinement Losses -/

/-- Power distance `g(p, c, r) = ‖p - c‖^2 - r^2` of point `p` to sphere `(c, r)`. -/
noncomputable def powerDistance (p c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : ℝ := ‖p - c‖ ^ 2 - r ^ 2
lemma powerDistance_def (p c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    powerDistance p c r = ‖p - c‖ ^ 2 - r ^ 2 := rfl

/-- Symmetric pair of face offset points `c ± δ • n` along the face normal. -/
noncomputable def faceOffsetPoint (c n : EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (posSign : Bool) : EuclideanSpace ℝ (Fin 3) := if posSign then c + δ • n else c - δ • n
lemma faceOffsetPoint_def (c n : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (posSign : Bool) :
    faceOffsetPoint c n δ posSign = if posSign then c + δ • n else c - δ • n := rfl

/-- Safety margin `m = 10⁻¹³` for the Stage II non-incident sphere exclusion loss. -/
noncomputable def sphereExclusionMargin : ℝ := (10 : ℝ)⁻¹ ^ 13
lemma sphereExclusionMargin_def : sphereExclusionMargin = (10 : ℝ)⁻¹ ^ 13 := rfl

section SphereLosses
variable {F V : Type*} [Fintype F]
  (incident : F → Finset V) (cFace nFace : F → EuclideanSpace ℝ (Fin 3)) (δ : F → ℝ)
  (cVert : V → EuclideanSpace ℝ (Fin 3)) (rVert : V → ℝ)

/-- Stage II incident sphere intersection loss `L_int`. -/
noncomputable def sphereIntersectionLoss : ℝ :=
  (2 * ((∑ f, (incident f).card : ℕ) : ℝ))⁻¹ * ∑ f, ∑ v ∈ incident f, ∑ b : Bool,
    (powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b) (cVert v) (rVert v)) ^ 2
lemma sphereIntersectionLoss_def :
    sphereIntersectionLoss incident cFace nFace δ cVert rVert =
      (2 * ((∑ f, (incident f).card : ℕ) : ℝ))⁻¹ * ∑ f, ∑ v ∈ incident f, ∑ b : Bool,
        (powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b)
          (cVert v) (rVert v)) ^ 2 := rfl
/-- The Stage II sphere intersection loss is nonnegative. -/
theorem sphereIntersectionLoss_nonneg :
    0 ≤ sphereIntersectionLoss incident cFace nFace δ cVert rVert :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- When `0 < ∑ f, (incident f).card`, `sphereIntersectionLoss` vanishes iff every sphere incident
to face `f` passes through both `p_f^{(1)}` and `p_f^{(2)}`. -/
theorem sphereIntersectionLoss_eq_zero_iff (hpairs : 0 < ∑ f, (incident f).card) :
    sphereIntersectionLoss incident cFace nFace δ cVert rVert = 0 ↔
      ∀ f, ∀ v ∈ incident f, ∀ b : Bool,
        powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b)
          (cVert v) (rVert v) = 0 := by
  have hne : (2 * ((∑ f, (incident f).card : ℕ) : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hpairs.ne'))
  rw [sphereIntersectionLoss_def, mul_eq_zero, or_iff_right hne, Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall_congr' fun f ↦ ?_; simp only [Finset.mem_univ, forall_true_left]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun v _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

variable (verts : Finset V)

/-- Count `N_viol` of non-incident `(f, v, b)` triples violating `g(p_f^{(b)}, c_v, r_v) ≥ m`. -/
noncomputable def sphereExclusionViolations : ℕ := by
  classical
  exact ∑ f, ∑ v ∈ verts, if v ∈ incident f then 0 else
    (Finset.univ.filter fun b : Bool ↦
      powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b) (cVert v) (rVert v) <
        sphereExclusionMargin).card

/-- Stage II non-incident sphere exclusion loss `L_excl`. -/
noncomputable def sphereExclusionLoss : ℝ := by
  classical
  exact (sphereExclusionViolations incident cFace nFace δ cVert rVert verts : ℝ)⁻¹ *
    ∑ f, ∑ v ∈ verts, if v ∈ incident f then 0 else ∑ b : Bool,
      (max 0 (sphereExclusionMargin -
        powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b)
          (cVert v) (rVert v))) ^ 2

lemma sphereExclusionLoss_def :
    sphereExclusionLoss incident cFace nFace δ cVert rVert verts = by
      classical
      exact (sphereExclusionViolations incident cFace nFace δ cVert rVert verts : ℝ)⁻¹ *
        ∑ f, ∑ v ∈ verts, if v ∈ incident f then 0 else ∑ b : Bool,
          (max 0 (sphereExclusionMargin -
            powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b)
              (cVert v) (rVert v))) ^ 2 := by
  classical
  rfl

/-- The Stage II sphere exclusion loss is nonnegative. -/
theorem sphereExclusionLoss_nonneg :
    0 ≤ sphereExclusionLoss incident cFace nFace δ cVert rVert verts := by
  classical
  rw [sphereExclusionLoss_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

/-- `sphereExclusionLoss` vanishes iff every non-incident sphere satisfies
`m ≤ g(p_f^{(b)}, c_v, r_v)` for both face intersection points. -/
theorem sphereExclusionLoss_eq_zero_iff :
    sphereExclusionLoss incident cFace nFace δ cVert rVert verts = 0 ↔
      ∀ f, ∀ v ∈ verts, v ∉ incident f → ∀ b : Bool,
        sphereExclusionMargin ≤
          powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b)
            (cVert v) (rVert v) := by
  classical
  let g := fun f v b ↦
    powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b) (cVert v) (rVert v)
  have hviol : sphereExclusionViolations incident cFace nFace δ cVert rVert verts =
      ∑ f, ∑ v ∈ verts, if v ∈ incident f then 0 else
        (Finset.univ.filter fun b : Bool ↦ g f v b < sphereExclusionMargin).card := rfl
  by_cases hz : sphereExclusionViolations incident cFace nFace δ cVert rVert verts = 0
  · refine iff_of_true (by rw [sphereExclusionLoss_def, hz, Nat.cast_zero, inv_zero, zero_mul])
      fun f v hvV hv b ↦ not_lt.mp fun hlt ↦ ?_
    have h0 := Finset.sum_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff.mp (hviol ▸ hz) f (Finset.mem_univ f))) v hvV
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hv h)] at h0
    exact Finset.notMem_empty b ((Finset.card_eq_zero.mp h0) ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩)
  · have hex : ∃ f₀, ∃ v₀ ∈ verts, ∃ b₀, v₀ ∉ incident f₀ ∧ g f₀ v₀ b₀ < sphereExclusionMargin := by
      by_contra hnone; push Not at hnone; apply hz; rw [hviol, Finset.sum_eq_zero]
      intro f _; rw [Finset.sum_eq_zero]; intro v hvV; split_ifs with hv
      · rfl
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun b _ ↦ not_lt.mpr (hnone f v hvV b hv)
    obtain ⟨f₀, v₀, hv₀V, b₀, hv₀, hb₀⟩ := hex
    have hsub : 0 < sphereExclusionMargin - g f₀ v₀ b₀ := sub_pos.mpr hb₀
    have hpos : 0 < sphereExclusionLoss incident cFace nFace δ cVert rVert verts := by
      rw [sphereExclusionLoss_def]
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)))
        (sum_pos_of_exists_pos (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity) ⟨f₀, Finset.mem_univ f₀,
          sum_pos_of_exists_pos (fun _ _ ↦ by split_ifs <;> positivity) ⟨v₀, hv₀V, ?_⟩⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hv₀ h)]
      exact sum_pos_of_exists_pos (fun _ _ ↦ sq_nonneg _)
        ⟨b₀, Finset.mem_univ b₀, by rw [max_eq_right hsub.le]; exact sq_pos_of_pos hsub⟩
    exact iff_of_false hpos.ne' fun hall ↦ not_le.mpr hb₀ (hall f₀ v₀ hv₀V hv₀ b₀)

/-- Combined Stage II sphere loss `L_sphere = L_int + L_excl`. -/
noncomputable def stageIISphereLoss : ℝ :=
  sphereIntersectionLoss incident cFace nFace δ cVert rVert +
  sphereExclusionLoss incident cFace nFace δ cVert rVert verts
lemma stageIISphereLoss_def :
    stageIISphereLoss incident cFace nFace δ cVert rVert verts =
      sphereIntersectionLoss incident cFace nFace δ cVert rVert +
      sphereExclusionLoss incident cFace nFace δ cVert rVert verts := rfl
/-- The combined Stage II sphere loss is nonnegative. -/
theorem stageIISphereLoss_nonneg :
    0 ≤ stageIISphereLoss incident cFace nFace δ cVert rVert verts :=
  add_nonneg (sphereIntersectionLoss_nonneg incident cFace nFace δ cVert rVert)
    (sphereExclusionLoss_nonneg incident cFace nFace δ cVert rVert verts)
/-- When `0 < ∑ f, (incident f).card`, `stageIISphereLoss` vanishes iff all incident spheres pass
through both face intersection points and all non-incident spheres satisfy
`m ≤ g(p_f^{(b)}, c_v, r_v)`. -/
theorem stageIISphereLoss_eq_zero_iff (hpairs : 0 < ∑ f, (incident f).card) :
    stageIISphereLoss incident cFace nFace δ cVert rVert verts = 0 ↔
      (∀ f, ∀ v ∈ incident f, ∀ b : Bool,
        powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b)
          (cVert v) (rVert v) = 0) ∧
      (∀ f, ∀ v ∈ verts, v ∉ incident f → ∀ b : Bool,
        sphereExclusionMargin ≤
          powerDistance (faceOffsetPoint (cFace f) (nFace f) (δ f) b)
            (cVert v) (rVert v)) := by
  rw [stageIISphereLoss_def, add_eq_zero_iff_of_nonneg
    (sphereIntersectionLoss_nonneg incident cFace nFace δ cVert rVert)
    (sphereExclusionLoss_nonneg incident cFace nFace δ cVert rVert verts),
    sphereIntersectionLoss_eq_zero_iff incident cFace nFace δ cVert rVert hpairs,
    sphereExclusionLoss_eq_zero_iff incident cFace nFace δ cVert rVert verts]
end SphereLosses

/-! ### 4. Volumetric CVT Loss and Three-Stage Loss Compositions -/

section CvtLoss
variable {I : Type*} [Fintype I] (p cBar : I → EuclideanSpace ℝ (Fin 3)) (ABar : ℝ)

/-- Volumetric CVT regularizer `L_CVT = (1 / |I|) ∑ i, ‖p_i - cBar_i‖^2 / ABar`. -/
noncomputable def cvtLoss : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖p i - cBar i‖ ^ 2 / ABar
lemma cvtLoss_def : cvtLoss p cBar ABar =
    (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖p i - cBar i‖ ^ 2 / ABar := rfl
/-- For `0 ≤ ABar`, the volumetric CVT loss is nonnegative. -/
theorem cvtLoss_nonneg {ABar : ℝ} (hABar : 0 ≤ ABar) : 0 ≤ cvtLoss p cBar ABar :=
  average_norm_sq_div_nonneg p cBar hABar
/-- For a nonempty interior generator set and `0 < ABar`, `cvtLoss` vanishes iff
`∀ i, p i = cBar i`. -/
@[simp, grind =]
theorem cvtLoss_eq_zero_iff [Nonempty I] {ABar : ℝ} (hABar : 0 < ABar) :
    cvtLoss p cBar ABar = 0 ↔ ∀ i, p i = cBar i := average_norm_sq_div_eq_zero_iff p cBar hABar
end CvtLoss

/-- Loss weights across the three optimization stages of VoroLight. -/
@[ext]
structure StageWeights where
  /-- Weight on `L_shape`. -/
  wShape : ℝ
  /-- Weight on `L_area`. -/
  wArea : ℝ
  /-- Weight on `L_normal`. -/
  wNormal : ℝ
  /-- Weight on `L_lap`. -/
  wLap : ℝ
  /-- Weight on `L_centroid`. -/
  wCentroid : ℝ
  /-- Weight on `L_circ`. -/
  wCirc : ℝ
  /-- Weight on `L_sphere`. -/
  wSphere : ℝ
  /-- Weight on `L_CVT`. -/
  wCvt : ℝ

/-- Predicate asserting that all loss weights are nonnegative. -/
def StageWeights.Nonneg (w : StageWeights) : Prop :=
  0 ≤ w.wShape ∧ 0 ≤ w.wArea ∧ 0 ≤ w.wNormal ∧ 0 ≤ w.wLap ∧
    0 ≤ w.wCentroid ∧ 0 ≤ w.wCirc ∧ 0 ≤ w.wSphere ∧ 0 ≤ w.wCvt

/-- Predicate asserting that all loss weights are strictly positive. -/
def StageWeights.Pos (w : StageWeights) : Prop :=
  0 < w.wShape ∧ 0 < w.wArea ∧ 0 < w.wNormal ∧ 0 < w.wLap ∧
    0 < w.wCentroid ∧ 0 < w.wCirc ∧ 0 < w.wSphere ∧ 0 < w.wCvt

/-- Strictly positive stage weights are nonnegative. -/
theorem StageWeights.Pos.nonneg {w : StageWeights} (hw : w.Pos) : w.Nonneg :=
  ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.1.le, hw.2.2.2.2.1.le, hw.2.2.2.2.2.1.le,
    hw.2.2.2.2.2.2.1.le, hw.2.2.2.2.2.2.2.le⟩

/-- Canonical unit-weight configuration witnessing non-vacuity of `StageWeights.Pos`. -/
def defaultStageWeights : StageWeights := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
/-- `defaultStageWeights` has strictly positive weights. -/
theorem defaultStageWeights_pos : defaultStageWeights.Pos := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [defaultStageWeights]
/-- `defaultStageWeights` has nonnegative weights. -/
theorem defaultStageWeights_nonneg : defaultStageWeights.Nonneg := defaultStageWeights_pos.nonneg

section StageLosses
variable (w : StageWeights) (lShape lArea lNormal lLap lCentroid lCirc lSphere lCvt : ℝ)

/-- Weighted surface regularization loss `L_reg`. -/
noncomputable def surfaceRegLoss : ℝ :=
  w.wArea * lArea + w.wNormal * lNormal + w.wLap * lLap + w.wCentroid * lCentroid + w.wCirc * lCirc
lemma surfaceRegLoss_def : surfaceRegLoss w lArea lNormal lLap lCentroid lCirc =
    w.wArea * lArea + w.wNormal * lNormal + w.wLap * lLap +
      w.wCentroid * lCentroid + w.wCirc * lCirc := rfl

/-- Stage I total loss `L_I = w_shape L_shape + L_reg`. -/
noncomputable def stageILoss : ℝ :=
  w.wShape * lShape + surfaceRegLoss w lArea lNormal lLap lCentroid lCirc
lemma stageILoss_def : stageILoss w lShape lArea lNormal lLap lCentroid lCirc =
    w.wShape * lShape + surfaceRegLoss w lArea lNormal lLap lCentroid lCirc := rfl

/-- Stage II total loss `L_II = w_shape L_shape + L_reg + w_sphere L_sphere`. -/
noncomputable def stageIILoss : ℝ :=
  stageILoss w lShape lArea lNormal lLap lCentroid lCirc + w.wSphere * lSphere
lemma stageIILoss_def : stageIILoss w lShape lArea lNormal lLap lCentroid lCirc lSphere =
    stageILoss w lShape lArea lNormal lLap lCentroid lCirc + w.wSphere * lSphere := rfl

/-- Stage III volumetric loss `L_III = w_CVT L_CVT`. -/
noncomputable def stageIIILoss : ℝ := w.wCvt * lCvt
lemma stageIIILoss_def : stageIIILoss w lCvt = w.wCvt * lCvt := rfl
end StageLosses

section StageProperties
variable {w : StageWeights} {lShape lArea lNormal lLap lCentroid lCirc lSphere lCvt : ℝ}

/-- Under nonnegative weights and nonnegative component losses, `surfaceRegLoss` is nonnegative. -/
theorem surfaceRegLoss_nonneg (hw : w.Nonneg)
    (h1 : 0 ≤ lArea) (h2 : 0 ≤ lNormal) (h3 : 0 ≤ lLap) (h4 : 0 ≤ lCentroid) (h5 : 0 ≤ lCirc) :
    0 ≤ surfaceRegLoss w lArea lNormal lLap lCentroid lCirc := by
  rcases hw with ⟨_, hw1, hw2, hw3, hw4, hw5, _, _⟩; rw [surfaceRegLoss_def]; positivity

/-- Under nonnegative weights and nonnegative component losses, `stageILoss` is nonnegative. -/
theorem stageILoss_nonneg (hw : w.Nonneg) (h0 : 0 ≤ lShape)
    (h1 : 0 ≤ lArea) (h2 : 0 ≤ lNormal) (h3 : 0 ≤ lLap) (h4 : 0 ≤ lCentroid) (h5 : 0 ≤ lCirc) :
    0 ≤ stageILoss w lShape lArea lNormal lLap lCentroid lCirc :=
  add_nonneg (mul_nonneg hw.1 h0) (surfaceRegLoss_nonneg hw h1 h2 h3 h4 h5)

/-- Under nonnegative weights and nonnegative component losses, `stageIILoss` is nonnegative. -/
theorem stageIILoss_nonneg (hw : w.Nonneg) (h0 : 0 ≤ lShape) (h1 : 0 ≤ lArea)
    (h2 : 0 ≤ lNormal) (h3 : 0 ≤ lLap) (h4 : 0 ≤ lCentroid) (h5 : 0 ≤ lCirc) (h6 : 0 ≤ lSphere) :
    0 ≤ stageIILoss w lShape lArea lNormal lLap lCentroid lCirc lSphere :=
  add_nonneg (stageILoss_nonneg hw h0 h1 h2 h3 h4 h5) (mul_nonneg hw.2.2.2.2.2.2.1 h6)

/-- Under nonnegative weights and nonnegative CVT loss, `stageIIILoss` is nonnegative. -/
theorem stageIIILoss_nonneg (hw : w.Nonneg) (hCvt : 0 ≤ lCvt) : 0 ≤ stageIIILoss w lCvt :=
  mul_nonneg hw.2.2.2.2.2.2.2 hCvt

/-- Under strictly positive weights and nonnegative component losses, `surfaceRegLoss` vanishes iff
all five surface regularization terms vanish. -/
theorem surfaceRegLoss_eq_zero_iff (hw : w.Pos)
    (h1 : 0 ≤ lArea) (h2 : 0 ≤ lNormal) (h3 : 0 ≤ lLap) (h4 : 0 ≤ lCentroid) (h5 : 0 ≤ lCirc) :
    surfaceRegLoss w lArea lNormal lLap lCentroid lCirc = 0 ↔
      lArea = 0 ∧ lNormal = 0 ∧ lLap = 0 ∧ lCentroid = 0 ∧ lCirc = 0 := by
  rcases hw with ⟨_, hw1, hw2, hw3, hw4, hw5, _, _⟩
  rw [surfaceRegLoss_def, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp only [mul_eq_zero, hw1.ne', hw2.ne', hw3.ne', hw4.ne', hw5.ne', false_or, and_assoc]

/-- Under strictly positive weights and nonnegative component losses, `stageILoss` vanishes iff
`lShape` and all five surface regularization terms vanish. -/
theorem stageILoss_eq_zero_iff (hw : w.Pos) (h0 : 0 ≤ lShape)
    (h1 : 0 ≤ lArea) (h2 : 0 ≤ lNormal) (h3 : 0 ≤ lLap) (h4 : 0 ≤ lCentroid) (h5 : 0 ≤ lCirc) :
    stageILoss w lShape lArea lNormal lLap lCentroid lCirc = 0 ↔
      lShape = 0 ∧ lArea = 0 ∧ lNormal = 0 ∧ lLap = 0 ∧ lCentroid = 0 ∧ lCirc = 0 := by
  rw [stageILoss_def, add_eq_zero_iff_of_nonneg (mul_nonneg hw.1.le h0)
    (surfaceRegLoss_nonneg hw.nonneg h1 h2 h3 h4 h5),
    mul_eq_zero, or_iff_right hw.1.ne', surfaceRegLoss_eq_zero_iff hw h1 h2 h3 h4 h5]

/-- Under strictly positive weights and nonnegative component losses, `stageIILoss` vanishes iff
`lShape`, all five surface regularization terms, and `lSphere` vanish. -/
theorem stageIILoss_eq_zero_iff (hw : w.Pos) (h0 : 0 ≤ lShape) (h1 : 0 ≤ lArea)
    (h2 : 0 ≤ lNormal) (h3 : 0 ≤ lLap) (h4 : 0 ≤ lCentroid) (h5 : 0 ≤ lCirc) (h6 : 0 ≤ lSphere) :
    stageIILoss w lShape lArea lNormal lLap lCentroid lCirc lSphere = 0 ↔
      lShape = 0 ∧ lArea = 0 ∧ lNormal = 0 ∧ lLap = 0 ∧
        lCentroid = 0 ∧ lCirc = 0 ∧ lSphere = 0 := by
  rw [stageIILoss_def, add_eq_zero_iff_of_nonneg (stageILoss_nonneg hw.nonneg h0 h1 h2 h3 h4 h5)
    (mul_nonneg hw.2.2.2.2.2.2.1.le h6),
    stageILoss_eq_zero_iff hw h0 h1 h2 h3 h4 h5, mul_eq_zero,
    or_iff_right hw.2.2.2.2.2.2.1.ne']
  simp only [and_assoc]

/-- Under strictly positive weights, `stageIIILoss` vanishes iff `lCvt = 0`. -/
theorem stageIIILoss_eq_zero_iff (hw : w.Pos) : stageIIILoss w lCvt = 0 ↔ lCvt = 0 := by
  rw [stageIIILoss_def, mul_eq_zero, or_iff_right hw.2.2.2.2.2.2.2.ne']
end StageProperties

/-- End-to-end Stage I geometric rigidity on a connected positive-degree surface mesh. -/
theorem stageILoss_implicit_zero_rigidity
    {ι F V : Type*} [Fintype ι] [Nonempty ι] [Fintype F] [Nonempty F] [Fintype V]
    {w : StageWeights} (hw : w.Pos)
    (d : EuclideanSpace ℝ (Fin 3) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 3))
    {h₀ : ℝ} (hh₀ : h₀ ≠ 0)
    (A P : F → ℝ) (hA : ∀ f, 0 ≤ A f) (hAbar : 0 < meanFaceArea A)
    (n nBar : F → EuclideanSpace ℝ (Fin 3)) (hn : ∀ f, ‖n f‖ = 1) (hnBar : ∀ f, ‖nBar f‖ = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : ∀ i, 0 < G.degree i)
    (v : V → EuclideanSpace ℝ (Fin 3)) (c cBar : F → EuclideanSpace ℝ (Fin 3))
    (hstage : stageILoss w
      (implicitLevelSetLoss d x h₀) (areaUniformityLoss A) (normalConsistencyLoss n nBar)
      (laplacianSmoothnessLoss v
        (fun i ↦ (G.degree i : ℝ)⁻¹ • ∑ j ∈ G.neighborFinset i, v j) (meanFaceArea A))
      (centroidAlignmentLoss c cBar (meanFaceArea A)) (circularityLoss A P) = 0) :
    (∀ i, d (x i) = 0) ∧ (∀ f, A f = meanFaceArea A) ∧ (∀ f, n f = nBar f) ∧
    (∀ i j, v i = v j) ∧ (∀ f, c f = cBar f) := by
  have hd := (stageILoss_eq_zero_iff hw (implicitLevelSetLoss_nonneg d x h₀)
    (areaUniformityLoss_nonneg hA) (normalConsistencyLoss_nonneg n nBar)
    (laplacianSmoothnessLoss_nonneg v _ hAbar.le)
    (centroidAlignmentLoss_nonneg c cBar hAbar.le) (circularityLoss_nonneg A P)).mp hstage
  exact ⟨(implicitLevelSetLoss_eq_zero_iff d x hh₀).mp hd.1,
    (areaUniformityLoss_eq_zero_iff hAbar).mp hd.2.1,
    (normalConsistencyLoss_eq_zero_iff n nBar hn hnBar).mp hd.2.2.1,
    laplacianSmoothnessLoss_eq_zero_const_of_connected G hconn hdeg v hAbar hd.2.2.2.1,
    (centroidAlignmentLoss_eq_zero_iff c cBar hAbar).mp hd.2.2.2.2.1⟩

end Papers.arxiv_2512_12984
