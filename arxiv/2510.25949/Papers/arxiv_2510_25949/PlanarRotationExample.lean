module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahin Koçak, "Fractals as Sculptures",
   arXiv:2510.25949, https://arxiv.org/abs/2510.25949. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.FractalCurve.Mass
public import Papers.arxiv_2510_25949.MaxwellEllipse

/-!
# Planar Contracting-Rotation IFS Example on $\mathbb{R}^2$

This module formalizes Example 1 (`lines 160–207`) of Şahin Koçak, *Fractals as Sculptures*
(`FractalsAsSculptures.tex`, `arXiv:2510.25949`) on the canonical
Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

1. **Planar Contraction Pair**: $f_1$ is the counterclockwise rotation by angle $\pi / 6$ around
   $(0, 0)$ with scaling ratio $1 / 2$ (`Papers.arxiv_2510_25949.planarRotationMapOne`), and
   $f_2$ is the clockwise rotation by angle $\pi / 6$ around $(1, 0)$ with scaling ratio $3 / 5$
   (`Papers.arxiv_2510_25949.planarRotationMapTwo`). Both are verified to be
   `Dynamics.IsContractingSimilarity` and hence strict contractions forming a finite hyperbolic
   IFS `Papers.arxiv_2510_25949.planarRotationIFS` with contraction factor $3 / 5$.
2. **Non-Invariance of the Unit Disk**: the closed unit disk
   `Papers.arxiv_2510_25949.planarUnitDisk` centered at $(0, 0)$ fails forward invariance under
   $f_2$ (witnessed by $(0, 1) \in D$ with $f_2(0, 1) \notin D$), so
   `Dynamics.hutchinsonOp` satisfies $\mathcal{H}_F(D) \not\le D$ (and at set level
   `Dynamics.setHutchinsonOp` fails forward inclusion).
3. **Invariant Algebraic & Maxwell Ellipse**: the algebraic ellipse
   `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet` defined by
   $\frac{(x - 1/2)^2}{4} + \frac{y^2}{15/4} \le 1$ coincides exactly with the $2$-foci Maxwell
   ellipse `Papers.arxiv_2510_25949.maxwellEllipse` around foci $(0, 0)$ and $(1, 0)$ of radius
   $4 = \frac{1 + 3/5}{1 - 3/5} \cdot 1$, yielding a nonempty compact set
   `Papers.arxiv_2510_25949.planarAlgebraicEllipse` with $\mathcal{H}_F(B) \le B$,
   $F(B) \subseteq B$, $\mathcal{H}_F^{[2]}(B) \le \mathcal{H}_F(B) \le B$, and
   $\bigcap_{n \ge 0} \mathcal{H}_F^{[n]}(B) = G$ (where $G$ is the attractor).
4. **Singleton Convergence & Attractor Non-Degeneracy**: the Hutchinson iterates starting from
   the singleton $\{(1, 1)\}$ converge in the Hausdorff metric to $G$, while $\{(1, 1)\}$ itself
   is not forward-invariant; moreover both fixed points $(0, 0)$ and $(1, 0)$ lie in $G$, so $G$
   is nontrivial.

## Main declarations

- `Papers.arxiv_2510_25949.planarRotationFocus`,
  `Papers.arxiv_2510_25949.planarRotationFoci`,
  `Papers.arxiv_2510_25949.planarRotationRatios`,
  `Papers.arxiv_2510_25949.planarRotationMapOne`,
  `Papers.arxiv_2510_25949.planarRotationMapTwo`,
  `Papers.arxiv_2510_25949.planarRotationIFS`:
  canonical Euclidean-plane IFS data and contraction verifications.
- `Papers.arxiv_2510_25949.planarUnitDisk`,
  `Papers.arxiv_2510_25949.planarRotationMapTwo_not_mapsTo_unitDisk`,
  `Papers.arxiv_2510_25949.not_hutchinsonOp_planarUnitDisk_le`,
  `Papers.arxiv_2510_25949.not_setHutchinsonOp_planarUnitDisk_subset`,
  `Papers.arxiv_2510_25949.not_setHutchinsonOp_unitOpenBall_subset`:
  explicit non-invariance of the closed and open unit disks around $(0, 0)$.
- `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet`,
  `Papers.arxiv_2510_25949.mem_planarAlgebraicEllipseSet_iff_mem_maxwellEllipse`,
  `Papers.arxiv_2510_25949.maxwellInvariantRadius_planarRotation`,
  `Papers.arxiv_2510_25949.planarAlgebraicEllipse`,
  `Papers.arxiv_2510_25949.hutchinsonOp_planarAlgebraicEllipse_le`,
  `Papers.arxiv_2510_25949.setHutchinsonOp_planarAlgebraicEllipse_subset`,
  `Papers.arxiv_2510_25949.iterate_two_hutchinsonOp_planarAlgebraicEllipse_le`,
  `Papers.arxiv_2510_25949.setHutchinsonOp_iterate_two_planarAlgebraicEllipse_subset`,
  `Papers.arxiv_2510_25949.iInter_iterate_hutchinsonOp_planarAlgebraicEllipse_eq_attractor`:
  algebraic/Maxwell equivalence, first- and second-iterate nesting, and nested intersection
  convergence to the attractor.
- `Papers.arxiv_2510_25949.planarSingletonSeed`,
  `Papers.arxiv_2510_25949.tendsto_iterate_hutchinsonOp_planarSingletonSeed`,
  `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_planarSingletonSeed`,
  `Papers.arxiv_2510_25949.not_hutchinsonOp_planarSingletonSeed_le`,
  `Papers.arxiv_2510_25949.nontrivial_attractor_planarRotationIFS`,
  `Papers.arxiv_2510_25949.nonvacuity_sculpture_planarRotationIFS`:
  singleton Hausdorff convergence, negative invariance contrast, attractor nontriviality, and
  joint sculpture non-vacuity.

## Source correspondence

- Example 1 (`lines 160–207`), unit disk non-invariance (`lines 164–168`):
  `Papers.arxiv_2510_25949.planarUnitDisk`,
  `Papers.arxiv_2510_25949.planarRotationMapTwo_not_mapsTo_unitDisk`,
  `Papers.arxiv_2510_25949.not_hutchinsonOp_planarUnitDisk_le`,
  `Papers.arxiv_2510_25949.not_setHutchinsonOp_planarUnitDisk_subset`,
  `Papers.arxiv_2510_25949.not_setHutchinsonOp_unitOpenBall_subset`.
- Example 1 (`lines 169–175`), invariant ellipse and second iteration:
  `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet`,
  `Papers.arxiv_2510_25949.mem_planarAlgebraicEllipseSet_iff_mem_maxwellEllipse`,
  `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet_eq_maxwellEllipse`,
  `Papers.arxiv_2510_25949.maxwellInvariantRadius_planarRotation`,
  `Papers.arxiv_2510_25949.planarAlgebraicEllipse`,
  `Papers.arxiv_2510_25949.planarAlgebraicEllipse_eq_invariantMaxwellCompacts`,
  `Papers.arxiv_2510_25949.hutchinsonOp_planarAlgebraicEllipse_le`,
  `Papers.arxiv_2510_25949.setHutchinsonOp_planarAlgebraicEllipse_subset`,
  `Papers.arxiv_2510_25949.iterate_two_hutchinsonOp_planarAlgebraicEllipse_le`,
  `Papers.arxiv_2510_25949.setHutchinsonOp_iterate_two_planarAlgebraicEllipse_subset`,
  `Papers.arxiv_2510_25949.iInter_iterate_hutchinsonOp_planarAlgebraicEllipse_eq_attractor`.
- Example 1 (`lines 174–176`), Hutchinson–Barnsley singleton iteration and sculpture witness:
  `Papers.arxiv_2510_25949.planarSingletonSeed`,
  `Papers.arxiv_2510_25949.tendsto_iterate_hutchinsonOp_planarSingletonSeed`,
  `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_planarSingletonSeed`,
  `Papers.arxiv_2510_25949.nonvacuity_sculpture_planarRotationIFS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25949

open Dynamics Filter Function Metric PaperLib Set TopologicalSpace
open scoped NNReal Topology

/-! ### Planar contracting similarities and IFS setup -/

section Setup

/-- The second focal point $(1, 0) \in \mathbb{R}^2$. -/
def planarRotationFocus : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional equality for `Papers.arxiv_2510_25949.planarRotationFocus`. -/
lemma planarRotationFocus_def : planarRotationFocus = WithLp.toLp 2 ![1, 0] := by
  rfl

@[simp, grind =]
lemma planarRotationFocus_apply_zero : planarRotationFocus 0 = 1 := by
  rfl

@[simp, grind =]
lemma planarRotationFocus_apply_one : planarRotationFocus 1 = 0 := by
  rfl

/-- The two focal points $(0, 0)$ and $(1, 0)$ in $\mathbb{R}^2$. -/
def planarRotationFoci : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, planarRotationFocus]

/-- Definitional equality for `Papers.arxiv_2510_25949.planarRotationFoci`. -/
lemma planarRotationFoci_def : planarRotationFoci = ![0, planarRotationFocus] := by
  rfl

@[simp, grind =]
lemma planarRotationFoci_zero : planarRotationFoci 0 = 0 := by
  rfl

@[simp, grind =]
lemma planarRotationFoci_one : planarRotationFoci 1 = planarRotationFocus := by
  rfl

/-- Contraction ratios $1 / 2$ and $3 / 5$ for the two planar branches. -/
noncomputable def planarRotationRatios : Fin 2 → ℝ≥0 :=
  ![1 / 2, 3 / 5]

/-- Definitional equality for `Papers.arxiv_2510_25949.planarRotationRatios`. -/
lemma planarRotationRatios_def : planarRotationRatios = ![1 / 2, 3 / 5] := by
  rfl

@[simp, grind =]
lemma planarRotationRatios_zero : planarRotationRatios 0 = 1 / 2 := by
  rfl

@[simp, grind =]
lemma planarRotationRatios_one : planarRotationRatios 1 = 3 / 5 := by
  rfl

/-- Counterclockwise rotation by angle $\pi / 6$ around $(0, 0)$ scaled by contraction ratio
$1 / 2$. -/
noncomputable def planarRotationMapOne (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  FractalCurveCalculus.similarityMap2D (1 / 2) (Real.pi / 6) p

/-- Definitional equality for `Papers.arxiv_2510_25949.planarRotationMapOne`. -/
lemma planarRotationMapOne_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMapOne p = FractalCurveCalculus.similarityMap2D (1 / 2) (Real.pi / 6) p := by
  rfl

@[simp, grind =]
lemma planarRotationMapOne_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMapOne p 0 = (√3 * p 0 - p 1) / 4 := by
  rw [planarRotationMapOne_def, FractalCurveCalculus.similarityMap2D_apply_zero,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

@[simp, grind =]
lemma planarRotationMapOne_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMapOne p 1 = (p 0 + √3 * p 1) / 4 := by
  rw [planarRotationMapOne_def, FractalCurveCalculus.similarityMap2D_apply_one,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

/-- Clockwise rotation by angle $\pi / 6$ around $(1, 0)$ scaled by contraction ratio $3 / 5$. -/
noncomputable def planarRotationMapTwo (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarRotationFocus +
    FractalCurveCalculus.similarityMap2D (3 / 5) (-(Real.pi / 6)) (p - planarRotationFocus)

/-- Definitional equality for `Papers.arxiv_2510_25949.planarRotationMapTwo`. -/
lemma planarRotationMapTwo_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMapTwo p =
      planarRotationFocus +
        FractalCurveCalculus.similarityMap2D (3 / 5) (-(Real.pi / 6)) (p -
          planarRotationFocus) := by
  rfl

@[simp, grind =]
lemma planarRotationMapTwo_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMapTwo p 0 = 1 + 3 * (√3 * (p 0 - 1) + p 1) / 10 := by
  rw [planarRotationMapTwo_def, PiLp.add_apply,
    FractalCurveCalculus.similarityMap2D_apply_zero, PiLp.sub_apply, PiLp.sub_apply,
    planarRotationFocus_apply_zero, planarRotationFocus_apply_one, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

@[simp, grind =]
lemma planarRotationMapTwo_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMapTwo p 1 = 3 * (-(p 0 - 1) + √3 * p 1) / 10 := by
  rw [planarRotationMapTwo_def, PiLp.add_apply,
    FractalCurveCalculus.similarityMap2D_apply_one, PiLp.sub_apply, PiLp.sub_apply,
    planarRotationFocus_apply_zero, planarRotationFocus_apply_one, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

/-- The two-map planar IFS consisting of `Papers.arxiv_2510_25949.planarRotationMapOne` and
`Papers.arxiv_2510_25949.planarRotationMapTwo`. -/
noncomputable def planarRotationIFS :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![planarRotationMapOne, planarRotationMapTwo]

/-- Definitional equality for `Papers.arxiv_2510_25949.planarRotationIFS`. -/
lemma planarRotationIFS_def :
    planarRotationIFS = ![planarRotationMapOne, planarRotationMapTwo] := by
  rfl

@[simp, grind =]
lemma planarRotationIFS_zero : planarRotationIFS 0 = planarRotationMapOne := by
  rfl

@[simp, grind =]
lemma planarRotationIFS_one : planarRotationIFS 1 = planarRotationMapTwo := by
  rfl

/-- The origin $(0, 0)$ is a fixed point of `Papers.arxiv_2510_25949.planarRotationMapOne`. -/
@[simp]
theorem planarRotationMapOne_zero : planarRotationMapOne 0 = 0 := by
  rw [planarRotationMapOne_def, FractalCurveCalculus.similarityMap2D_zero]

/-- The point $(1, 0)$ is a fixed point of `Papers.arxiv_2510_25949.planarRotationMapTwo`. -/
@[simp]
theorem planarRotationMapTwo_focus :
    planarRotationMapTwo planarRotationFocus = planarRotationFocus := by
  rw [planarRotationMapTwo_def, sub_self, FractalCurveCalculus.similarityMap2D_zero, add_zero]

private lemma similarityMap2D_sub (s θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    FractalCurveCalculus.similarityMap2D s θ x - FractalCurveCalculus.similarityMap2D s θ y =
      FractalCurveCalculus.similarityMap2D s θ (x - y) := by
  have h : FractalCurveCalculus.similarityMap2D s θ (x - y + y) =
      FractalCurveCalculus.similarityMap2D s θ (x - y) +
        FractalCurveCalculus.similarityMap2D s θ y :=
    FractalCurveCalculus.similarityMap2D_add s θ (x - y) y
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h.symm).symm

/-- `Papers.arxiv_2510_25949.planarRotationMapOne` is a contracting similarity on
`EuclideanSpace ℝ (Fin 2)` with ratio $1 / 2$. -/
theorem isContractingSimilarity_planarRotationMapOne :
    IsContractingSimilarity (1 / 2) planarRotationMapOne := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, planarRotationMapOne_def, planarRotationMapOne_def,
    similarityMap2D_sub, FractalCurveCalculus.norm_similarityMap2D,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- `Papers.arxiv_2510_25949.planarRotationMapTwo` is a contracting similarity on
`EuclideanSpace ℝ (Fin 2)` with ratio $3 / 5$. -/
theorem isContractingSimilarity_planarRotationMapTwo :
    IsContractingSimilarity (3 / 5) planarRotationMapTwo := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, planarRotationMapTwo_def, planarRotationMapTwo_def]
  have hsub : (planarRotationFocus +
      FractalCurveCalculus.similarityMap2D (3 / 5) (-(Real.pi / 6)) (x - planarRotationFocus)) -
      (planarRotationFocus +
        FractalCurveCalculus.similarityMap2D (3 / 5) (-(Real.pi / 6))
          (y - planarRotationFocus)) =
      FractalCurveCalculus.similarityMap2D (3 / 5) (-(Real.pi / 6)) (x - y) := by
    rw [add_sub_add_left_eq_sub, similarityMap2D_sub, sub_sub_sub_cancel_right]
  rw [hsub, FractalCurveCalculus.norm_similarityMap2D,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]

private lemma toNNReal_one_half : Real.toNNReal (1 / 2) = (1 / 2 : ℝ≥0) := by
  ext
  norm_num

private lemma toNNReal_three_fifths : Real.toNNReal (3 / 5) = (3 / 5 : ℝ≥0) := by
  ext
  norm_num

/-- `Papers.arxiv_2510_25949.planarRotationMapOne` is a strict contraction with factor
$1 / 2$. -/
theorem contractingWith_planarRotationMapOne :
    ContractingWith (1 / 2) planarRotationMapOne := by
  simpa only [toNNReal_one_half] using
    isContractingSimilarity_planarRotationMapOne.contractingWith

/-- `Papers.arxiv_2510_25949.planarRotationMapTwo` is a strict contraction with factor
$3 / 5$. -/
theorem contractingWith_planarRotationMapTwo :
    ContractingWith (3 / 5) planarRotationMapTwo := by
  simpa only [toNNReal_three_fifths] using
    isContractingSimilarity_planarRotationMapTwo.contractingWith

/-- Each branch of `Papers.arxiv_2510_25949.planarRotationIFS` is a strict contraction with
ratio `Papers.arxiv_2510_25949.planarRotationRatios i`. -/
theorem contractingWith_planarRotationIFS (i : Fin 2) :
    ContractingWith (planarRotationRatios i) (planarRotationIFS i) := by
  fin_cases i
  · exact contractingWith_planarRotationMapOne
  · exact contractingWith_planarRotationMapTwo

/-- `Papers.arxiv_2510_25949.planarRotationIFS` is hyperbolic with contraction factor $3 / 5$. -/
theorem isHyperbolicIFSWith_planarRotationIFS :
    IsHyperbolicIFSWith (3 / 5) planarRotationIFS := by
  refine ⟨by norm_num, fun i ↦ ?_⟩
  fin_cases i
  · exact contractingWith_planarRotationMapOne.2.weaken (NNReal.coe_le_coe.mp (by norm_num))
  · exact contractingWith_planarRotationMapTwo.2

/-- `Papers.arxiv_2510_25949.planarRotationIFS` is a hyperbolic IFS on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isHyperbolicIFS_planarRotationIFS :
    IsHyperbolicIFS planarRotationIFS :=
  isHyperbolicIFSWith_planarRotationIFS.isHyperbolicIFS

end Setup

/-! ### Non-invariance of the closed unit disk -/

section UnitDiskCounterexample

/-- The closed unit disk centered at $(0, 0)$ in $\mathbb{R}^2$, bundled in
`TopologicalSpace.NonemptyCompacts`. -/
noncomputable def planarUnitDisk : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⟨closedBall 0 1, isCompact_closedBall 0 1⟩, ⟨0, mem_closedBall_self zero_le_one⟩⟩

/-- Definitional equality for `Papers.arxiv_2510_25949.planarUnitDisk`. -/
lemma planarUnitDisk_def :
    planarUnitDisk =
      ⟨⟨closedBall 0 1, isCompact_closedBall 0 1⟩, ⟨0, mem_closedBall_self zero_le_one⟩⟩ := by
  rfl

@[simp, norm_cast, grind =]
lemma coe_planarUnitDisk :
    (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) = closedBall 0 1 := by
  rfl

/-- The second branch $f_2$ does not map the closed unit disk
`Papers.arxiv_2510_25949.planarUnitDisk` into itself, witnessed by the boundary point
$(0, 1)$. -/
theorem planarRotationMapTwo_not_mapsTo_unitDisk :
    ¬ MapsTo planarRotationMapTwo (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
      (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hmap
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp₀_mem : p₀ ∈ (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_planarUnitDisk, mem_closedBall, dist_zero_right]
    have hsq : ‖p₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [p₀]
    nlinarith [norm_nonneg p₀]
  have himg := hmap hp₀_mem
  rw [coe_planarUnitDisk, mem_closedBall, dist_zero_right] at himg
  have himg_sq : ‖planarRotationMapTwo p₀‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (planarRotationMapTwo p₀)]
  have hnorm_sq : ‖planarRotationMapTwo p₀‖ ^ 2 = (232 - 60 * √3) / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, planarRotationMapTwo_apply_zero,
      planarRotationMapTwo_apply_one]
    have h0 : p₀ 0 = 0 := rfl
    have h1 : p₀ 1 = 1 := rfl
    rw [h0, h1]
    have hsqrt : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination 18 / 100 * hsqrt
  have hsqrt_bound : 5 * √3 < 11 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- The closed unit disk around $(0, 0)$ is not mapped into itself by the Hutchinson operator
`Dynamics.hutchinsonOp` of `Papers.arxiv_2510_25949.planarRotationIFS`. -/
theorem not_hutchinsonOp_planarUnitDisk_le :
    ¬ (hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous
        planarUnitDisk ≤ planarUnitDisk) := by
  intro hle
  apply planarRotationMapTwo_not_mapsTo_unitDisk
  intro x hx
  exact hle (image_subset_hutchinsonOp planarRotationIFS
    isHyperbolicIFS_planarRotationIFS.continuous planarUnitDisk 1 (mem_image_of_mem _ hx))

/-- Set-level form: `Dynamics.setHutchinsonOp planarRotationIFS planarUnitDisk` is not contained
in `planarUnitDisk`. -/
theorem not_setHutchinsonOp_planarUnitDisk_subset :
    ¬ (setHutchinsonOp planarRotationIFS (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro hsub
  apply not_hutchinsonOp_planarUnitDisk_le
  simpa only [← SetLike.coe_subset_coe, coe_hutchinsonOp_eq_setHutchinsonOp] using hsub

/-- Set-level non-invariance for the open unit ball around $(0, 0)$:
`Dynamics.setHutchinsonOp planarRotationIFS (ball 0 1)` is not contained in `ball 0 1`. -/
theorem not_setHutchinsonOp_unitOpenBall_subset :
    ¬ (setHutchinsonOp planarRotationIFS (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hsub
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 9 / 10]
  have hp₁_mem : p₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball, dist_zero_right]
    have hsq : ‖p₁‖ ^ 2 = 81 / 100 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : p₁ 0 = 0 := rfl
      have h1 : p₁ 1 = 9 / 10 := rfl
      simp only [Real.norm_eq_abs, sq_abs, h0, h1]
      norm_num
    nlinarith [norm_nonneg p₁]
  have himg : planarRotationMapTwo p₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hsub (image_subset_setHutchinsonOp planarRotationIFS _ 1 (mem_image_of_mem _ hp₁_mem))
  rw [mem_ball, dist_zero_right] at himg
  have himg_sq : ‖planarRotationMapTwo p₁‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (planarRotationMapTwo p₁)]
  have hnorm_sq : ‖planarRotationMapTwo p₁‖ ^ 2 = (21916 - 6000 * √3) / 10000 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, planarRotationMapTwo_apply_zero,
      planarRotationMapTwo_apply_one]
    have h0 : p₁ 0 = 0 := rfl
    have h1 : p₁ 1 = 9 / 10 := rfl
    rw [h0, h1]
    have hsqrt : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination 1629 / 10000 * hsqrt
  have hsqrt_bound : 4 * √3 < 7 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

end UnitDiskCounterexample

/-! ### Invariant algebraic and Maxwell ellipse, nested iterations, and convergence -/

section EllipseAndConvergence

/-- The planar algebraic ellipse
$\{(x, y) \in \mathbb{R}^2 \mid \frac{(x - 1/2)^2}{4} + \frac{y^2}{15/4} \le 1\}$. -/
def planarAlgebraicEllipseSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | (p 0 - 1 / 2) ^ 2 / 4 + p 1 ^ 2 / (15 / 4) ≤ 1}

/-- Definitional equality for `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet`. -/
lemma planarAlgebraicEllipseSet_def :
    planarAlgebraicEllipseSet =
      {p : EuclideanSpace ℝ (Fin 2) | (p 0 - 1 / 2) ^ 2 / 4 + p 1 ^ 2 / (15 / 4) ≤ 1} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet`. -/
@[simp, grind =]
lemma mem_planarAlgebraicEllipseSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarAlgebraicEllipseSet ↔ (p 0 - 1 / 2) ^ 2 / 4 + p 1 ^ 2 / (15 / 4) ≤ 1 := by
  rfl

private lemma planar_ellipse_real_equiv (u y r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hr₁_sq : r₁ ^ 2 = (u + 1 / 2) ^ 2 + y ^ 2)
    (hr₂_sq : r₂ ^ 2 = (u - 1 / 2) ^ 2 + y ^ 2) :
    u ^ 2 / 4 + y ^ 2 / (15 / 4) ≤ 1 ↔ r₁ + r₂ ≤ 4 := by
  have hid : (16 - (r₁ ^ 2 + r₂ ^ 2)) ^ 2 - 4 * r₁ ^ 2 * r₂ ^ 2 =
      240 * (1 - (u ^ 2 / 4 + y ^ 2 / (15 / 4))) := by
    rw [hr₁_sq, hr₂_sq]
    ring
  have hsum_sq : r₁ ^ 2 + r₂ ^ 2 = 2 * (u ^ 2 + y ^ 2) + 1 / 2 := by
    rw [hr₁_sq, hr₂_sq]
    ring
  constructor
  · intro hell
    have hy0 : 0 ≤ y ^ 2 := sq_nonneg y
    have huy : u ^ 2 + y ^ 2 ≤ 4 := by linarith only [hell, hy0]
    have hrem_pos : 0 < 16 - (r₁ ^ 2 + r₂ ^ 2) := by linarith only [huy, hsum_sq]
    have h4_le : 4 * r₁ ^ 2 * r₂ ^ 2 ≤ (16 - (r₁ ^ 2 + r₂ ^ 2)) ^ 2 := by
      linarith only [hid, hell]
    have hdiff_nonneg :
        0 ≤ (16 - (r₁ ^ 2 + r₂ ^ 2) - 2 * r₁ * r₂) * (16 - (r₁ ^ 2 + r₂ ^ 2) + 2 * r₁ * r₂) := by
      have heq :
          (16 - (r₁ ^ 2 + r₂ ^ 2) - 2 * r₁ * r₂) * (16 - (r₁ ^ 2 + r₂ ^ 2) + 2 * r₁ * r₂) =
            (16 - (r₁ ^ 2 + r₂ ^ 2)) ^ 2 - 4 * r₁ ^ 2 * r₂ ^ 2 := by
        ring
      linarith only [h4_le, heq]
    have hprod0 : 0 ≤ 2 * r₁ * r₂ := mul_nonneg (mul_nonneg zero_le_two hr₁) hr₂
    have hplus_pos : 0 < 16 - (r₁ ^ 2 + r₂ ^ 2) + 2 * r₁ * r₂ := by linarith only [hrem_pos, hprod0]
    have htwo_le : 2 * r₁ * r₂ ≤ 16 - (r₁ ^ 2 + r₂ ^ 2) := by
      by_contra! hgt
      have hneg : 16 - (r₁ ^ 2 + r₂ ^ 2) - 2 * r₁ * r₂ < 0 := by linarith only [hgt]
      linarith only [hdiff_nonneg, mul_neg_of_neg_of_pos hneg hplus_pos]
    have hsum_sq_le : (r₁ + r₂) ^ 2 ≤ 16 := by
      have heq : (r₁ + r₂) ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ := by ring
      linarith only [htwo_le, heq]
    have h4diff : 0 ≤ (4 - (r₁ + r₂)) * (4 + (r₁ + r₂)) := by
      have heq : (4 - (r₁ + r₂)) * (4 + (r₁ + r₂)) = 16 - (r₁ + r₂) ^ 2 := by ring
      linarith only [hsum_sq_le, heq]
    by_contra! hgt
    have hneg : 4 - (r₁ + r₂) < 0 := by linarith only [hgt]
    have hpos : 0 < 4 + (r₁ + r₂) := by linarith only [hr₁, hr₂]
    linarith only [h4diff, mul_neg_of_neg_of_pos hneg hpos]
  · intro hmax
    have hsum0 : 0 ≤ r₁ + r₂ := add_nonneg hr₁ hr₂
    have hsum_sq_le : (r₁ + r₂) ^ 2 ≤ 16 := by
      have hmul : (r₁ + r₂) * (r₁ + r₂) ≤ 4 * 4 :=
        mul_le_mul hmax hmax hsum0 (by norm_num)
      linarith only [hmul, (by ring : (r₁ + r₂) ^ 2 = (r₁ + r₂) * (r₁ + r₂))]
    have htwo_le : 2 * r₁ * r₂ ≤ 16 - (r₁ ^ 2 + r₂ ^ 2) := by
      have heq : (r₁ + r₂) ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ := by ring
      linarith only [hsum_sq_le, heq]
    have hprod0 : 0 ≤ 2 * r₁ * r₂ := mul_nonneg (mul_nonneg zero_le_two hr₁) hr₂
    have hrem0 : 0 ≤ 16 - (r₁ ^ 2 + r₂ ^ 2) := hprod0.trans htwo_le
    have hsq_le : (2 * r₁ * r₂) ^ 2 ≤ (16 - (r₁ ^ 2 + r₂ ^ 2)) ^ 2 := by
      let lhs := 2 * r₁ * r₂
      let rhs := 16 - (r₁ ^ 2 + r₂ ^ 2)
      have hmul : lhs * lhs ≤ rhs * rhs :=
        mul_le_mul htwo_le htwo_le hprod0 hrem0
      linarith only [hmul, (by ring : lhs ^ 2 = lhs * lhs), (by ring : rhs ^ 2 = rhs * rhs)]
    have h4_le : 4 * r₁ ^ 2 * r₂ ^ 2 ≤ (16 - (r₁ ^ 2 + r₂ ^ 2)) ^ 2 := by
      linarith only [hsq_le, (by ring : (2 * r₁ * r₂) ^ 2 = 4 * r₁ ^ 2 * r₂ ^ 2)]
    linarith only [hid, h4_le]

/-- Exact equivalence between the Cartesian ellipse inequality and the $2$-foci Maxwell ellipse
$d(p, (0, 0)) + d(p, (1, 0)) \le 4$. -/
theorem mem_planarAlgebraicEllipseSet_iff_mem_maxwellEllipse (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarAlgebraicEllipseSet ↔ p ∈ maxwellEllipse planarRotationFoci 4 := by
  rw [mem_planarAlgebraicEllipseSet_iff, mem_maxwellEllipse_iff, Fin.sum_univ_two,
    planarRotationFoci_zero, planarRotationFoci_one]
  have hr₁_sq : dist p 0 ^ 2 = ((p 0 - 1 / 2) + 1 / 2) ^ 2 + p 1 ^ 2 := by
    rw [dist_zero_right, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hr₂_sq : dist p planarRotationFocus ^ 2 = ((p 0 - 1 / 2) - 1 / 2) ^ 2 + p 1 ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, planarRotationFocus_apply_zero,
      planarRotationFocus_apply_one, sub_zero]
    ring
  exact planar_ellipse_real_equiv (p 0 - 1 / 2) (p 1) (dist p 0) (dist p planarRotationFocus)
    dist_nonneg dist_nonneg hr₁_sq hr₂_sq

/-- Set equality between `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet` and
`Papers.arxiv_2510_25949.maxwellEllipse planarRotationFoci 4`. -/
theorem planarAlgebraicEllipseSet_eq_maxwellEllipse :
    planarAlgebraicEllipseSet = maxwellEllipse planarRotationFoci 4 :=
  Set.ext mem_planarAlgebraicEllipseSet_iff_mem_maxwellEllipse

/-- The invariant Maxwell radius for `Papers.arxiv_2510_25949.planarRotationRatios` and
`Papers.arxiv_2510_25949.planarRotationFoci` equals $4$. -/
theorem maxwellInvariantRadius_planarRotation :
    maxwellInvariantRadius planarRotationRatios planarRotationFoci = 4 := by
  rw [maxwellInvariantRadius_def]
  have hlam : ((Finset.univ.sup' Finset.univ_nonempty planarRotationRatios : ℝ≥0) : ℝ) = 3 / 5 := by
    have hsub : Finset.univ.sup' Finset.univ_nonempty planarRotationRatios = (3 / 5 : ℝ≥0) := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i
        · exact NNReal.coe_le_coe.mp (by simp; norm_num)
        · exact NNReal.coe_le_coe.mp (by simp)
      · simpa only [planarRotationRatios_one] using
          Finset.le_sup' planarRotationRatios (Finset.mem_univ (1 : Fin 2))
    rw [hsub]
    norm_num
  have hnorm : ‖planarRotationFocus‖ = 1 := by
    have hsq : ‖planarRotationFocus‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg planarRotationFocus]
  have hD : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ∑ j : Fin 2, dist (planarRotationFoci i) (planarRotationFoci j)) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [Fin.sum_univ_two, hnorm]
    · have h0 : (1 : ℝ) = ∑ j : Fin 2, dist (planarRotationFoci 0) (planarRotationFoci j) := by
        simp [Fin.sum_univ_two, hnorm]
      rw [h0]
      exact Finset.le_sup' (fun i ↦ ∑ j : Fin 2, dist (planarRotationFoci i) (planarRotationFoci j))
        (Finset.mem_univ (0 : Fin 2))
  rw [hlam, hD]
  norm_num

/-- The branch fixed points of `Papers.arxiv_2510_25949.planarRotationIFS` coincide with
`Papers.arxiv_2510_25949.planarRotationFoci`. -/
theorem fixedPoint_contractingWith_planarRotationIFS :
    (fun i : Fin 2 ↦ (contractingWith_planarRotationIFS i).fixedPoint (planarRotationIFS i)) =
      planarRotationFoci := by
  funext i
  fin_cases i
  · exact ((contractingWith_planarRotationIFS 0).fixedPoint_unique
      planarRotationMapOne_zero).symm
  · exact ((contractingWith_planarRotationIFS 1).fixedPoint_unique
      planarRotationMapTwo_focus).symm

/-- The algebraic ellipse $\frac{(x - 1/2)^2}{4} + \frac{y^2}{15/4} \le 1$, packaged in
`TopologicalSpace.NonemptyCompacts`. -/
def planarAlgebraicEllipse : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⟨planarAlgebraicEllipseSet,
      planarAlgebraicEllipseSet_eq_maxwellEllipse ▸ isCompact_maxwellEllipse planarRotationFoci 4⟩,
    ⟨0, by rw [mem_planarAlgebraicEllipseSet_iff]; simp only [PiLp.zero_apply]; norm_num⟩⟩

/-- Definitional equality for `Papers.arxiv_2510_25949.planarAlgebraicEllipse`. -/
lemma planarAlgebraicEllipse_def :
    planarAlgebraicEllipse =
      ⟨⟨planarAlgebraicEllipseSet,
          planarAlgebraicEllipseSet_eq_maxwellEllipse ▸
            isCompact_maxwellEllipse planarRotationFoci 4⟩,
        ⟨0, by rw [mem_planarAlgebraicEllipseSet_iff]; simp only [PiLp.zero_apply]; norm_num⟩⟩ := by
  rfl

@[simp, norm_cast, grind =]
lemma coe_planarAlgebraicEllipse :
    (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) = planarAlgebraicEllipseSet := by
  rfl

/-- `Papers.arxiv_2510_25949.planarAlgebraicEllipse` coincides identically with the general
invariant Maxwell ellipse
`Papers.arxiv_2510_25949.invariantMaxwellCompacts contractingWith_planarRotationIFS`. -/
theorem planarAlgebraicEllipse_eq_invariantMaxwellCompacts :
    planarAlgebraicEllipse = invariantMaxwellCompacts contractingWith_planarRotationIFS := by
  ext p
  rw [coe_planarAlgebraicEllipse, mem_planarAlgebraicEllipseSet_iff_mem_maxwellEllipse,
    coe_invariantMaxwellCompacts, fixedPoint_contractingWith_planarRotationIFS,
    maxwellInvariantRadius_planarRotation]

/-- Both branches of `Papers.arxiv_2510_25949.planarRotationIFS` map
`Papers.arxiv_2510_25949.planarAlgebraicEllipse` into itself. -/
theorem planarRotationIFS_mapsTo_planarAlgebraicEllipse (i : Fin 2) :
    MapsTo (planarRotationIFS i) (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2)))
      (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [planarAlgebraicEllipse_eq_invariantMaxwellCompacts]
  exact invariantMaxwellCompacts_mapsTo contractingWith_planarRotationIFS i

/-- First Hutchinson iteration invariance: $\mathcal{H}_F(B) \le B$ for the ellipse $B$. -/
theorem hutchinsonOp_planarAlgebraicEllipse_le :
    hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous
        planarAlgebraicEllipse ≤
      planarAlgebraicEllipse :=
  hutchinsonOp_le_of_mapsTo planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous
    planarRotationIFS_mapsTo_planarAlgebraicEllipse

/-- Set-level forward invariance: `setHutchinsonOp planarRotationIFS planarAlgebraicEllipseSet`
is contained in `planarAlgebraicEllipseSet`. -/
theorem setHutchinsonOp_planarAlgebraicEllipse_subset :
    setHutchinsonOp planarRotationIFS
        (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) := by
  exact setHutchinsonOp_subset_of_mapsTo planarRotationIFS_mapsTo_planarAlgebraicEllipse

/-- Second Hutchinson iteration nesting: $\mathcal{H}_F^{[2]}(B) \le \mathcal{H}_F(B) \le B$. -/
theorem iterate_two_hutchinsonOp_planarAlgebraicEllipse_le :
    (hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[2]
        planarAlgebraicEllipse ≤
      hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous
        planarAlgebraicEllipse ∧
      hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous
          planarAlgebraicEllipse ≤
        planarAlgebraicEllipse :=
  ⟨iterate_hutchinsonOp_succ_le isHyperbolicIFS_planarRotationIFS.continuous
      hutchinsonOp_planarAlgebraicEllipse_le 1,
    hutchinsonOp_planarAlgebraicEllipse_le⟩

/-- Set-level second Hutchinson iteration nesting:
`(setHutchinsonOp planarRotationIFS)^[2] B ⊆ setHutchinsonOp planarRotationIFS B ⊆ B` for the
algebraic ellipse $B$. -/
theorem setHutchinsonOp_iterate_two_planarAlgebraicEllipse_subset :
    (setHutchinsonOp planarRotationIFS)^[2]
        (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      setHutchinsonOp planarRotationIFS
        (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) ∧
      setHutchinsonOp planarRotationIFS
          (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨setHutchinsonOp_mono setHutchinsonOp_planarAlgebraicEllipse_subset,
    setHutchinsonOp_planarAlgebraicEllipse_subset⟩

/-- The sequence of Hutchinson iterates starting at
`Papers.arxiv_2510_25949.planarAlgebraicEllipse` is antitone. -/
theorem iterate_hutchinsonOp_planarAlgebraicEllipse_antitone :
    Antitone fun n : ℕ ↦
      (hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[n]
        planarAlgebraicEllipse :=
  antitone_iterate_hutchinsonOp isHyperbolicIFS_planarRotationIFS.continuous
    hutchinsonOp_planarAlgebraicEllipse_le

/-- The nested intersection of all Hutchinson iterates starting at
`Papers.arxiv_2510_25949.planarAlgebraicEllipse` equals the unique attractor of
`Papers.arxiv_2510_25949.planarRotationIFS`. -/
theorem iInter_iterate_hutchinsonOp_planarAlgebraicEllipse_eq_attractor :
    (⋂ n : ℕ,
      ((hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[n]
        planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2)))) =
      (isHyperbolicIFS_planarRotationIFS.attractor : Set (EuclideanSpace ℝ (Fin 2))) :=
  iInter_coe_iterate_hutchinsonOp_eq_attractor isHyperbolicIFS_planarRotationIFS
    hutchinsonOp_planarAlgebraicEllipse_le

end EllipseAndConvergence

/-! ### Singleton iteration and attractor non-degeneracy -/

section SingletonAndNontriviality

/-- The singleton seed $\{(1, 1)\} \in \mathcal{K}(\mathbb{R}^2)$. -/
def planarSingletonSeed : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1, 1]}

/-- Definitional equality for `Papers.arxiv_2510_25949.planarSingletonSeed`. -/
lemma planarSingletonSeed_def :
    planarSingletonSeed =
      ({WithLp.toLp 2 ![1, 1]} : NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) := by
  rfl

@[simp, norm_cast, grind =]
lemma coe_planarSingletonSeed :
    (planarSingletonSeed : Set (EuclideanSpace ℝ (Fin 2))) = {WithLp.toLp 2 ![1, 1]} := by
  rfl

/-- Hutchinson–Barnsley convergence from the singleton seed $\{(1, 1)\}$ to the attractor of
`Papers.arxiv_2510_25949.planarRotationIFS` in the Hausdorff metric. -/
theorem tendsto_iterate_hutchinsonOp_planarSingletonSeed :
    Tendsto
      (fun n : ℕ ↦
        (hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[n]
          planarSingletonSeed)
      atTop (𝓝 isHyperbolicIFS_planarRotationIFS.attractor) :=
  tendsto_iterate_hutchinsonOp isHyperbolicIFS_planarRotationIFS planarSingletonSeed

/-- Explicit Hausdorff-distance convergence of the Hutchinson iterates from the singleton seed
$\{(1, 1)\}$ to the attractor of `Papers.arxiv_2510_25949.planarRotationIFS`. -/
theorem tendsto_hausdorffDist_iterate_planarSingletonSeed :
    Tendsto
      (fun n : ℕ ↦
        Metric.hausdorffDist
          ((hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[n]
            planarSingletonSeed : Set (EuclideanSpace ℝ (Fin 2)))
          (isHyperbolicIFS_planarRotationIFS.attractor : Set (EuclideanSpace ℝ (Fin 2))))
      atTop (𝓝 0) :=
  tendsto_hausdorffDist_iterate_hutchinsonOp_attractor isHyperbolicIFS_planarRotationIFS
    planarSingletonSeed

/-- Negative invariance contrast: the singleton seed $\{(1, 1)\}$ is not invariant under
`Dynamics.hutchinsonOp planarRotationIFS`. -/
theorem not_hutchinsonOp_planarSingletonSeed_le :
    ¬ (hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous
        planarSingletonSeed ≤ planarSingletonSeed) := by
  intro hle
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hmem : planarRotationIFS 0 q ∈
      (planarSingletonSeed : Set (EuclideanSpace ℝ (Fin 2))) :=
    hle (image_subset_hutchinsonOp planarRotationIFS
      isHyperbolicIFS_planarRotationIFS.continuous planarSingletonSeed 0 (mem_image_of_mem _ rfl))
  rw [coe_planarSingletonSeed, mem_singleton_iff, planarRotationIFS_zero] at hmem
  have hcoord : planarRotationMapOne q 1 = q 1 := congrArg (fun x ↦ x 1) hmem
  simp only [planarRotationMapOne_apply_one, q, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hcoord
  have hsqrt : √3 = 3 := by linarith
  have hsqrt_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hsqrt] at hsqrt_sq
  norm_num at hsqrt_sq

/-- The origin $(0, 0)$ lies in the attractor of
`Papers.arxiv_2510_25949.planarRotationIFS`. -/
theorem zero_mem_attractor_planarRotationIFS :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (isHyperbolicIFS_planarRotationIFS.attractor : Set (EuclideanSpace ℝ (Fin 2))) :=
  mem_attractor_of_isFixedPt isHyperbolicIFS_planarRotationIFS (i := 0) planarRotationMapOne_zero

/-- The focal point $(1, 0)$ lies in the attractor of
`Papers.arxiv_2510_25949.planarRotationIFS`. -/
theorem planarRotationFocus_mem_attractor_planarRotationIFS :
    planarRotationFocus ∈
      (isHyperbolicIFS_planarRotationIFS.attractor : Set (EuclideanSpace ℝ (Fin 2))) :=
  mem_attractor_of_isFixedPt isHyperbolicIFS_planarRotationIFS (i := 1)
    planarRotationMapTwo_focus

/-- Intended-domain non-degeneracy check: the attractor of
`Papers.arxiv_2510_25949.planarRotationIFS` is nontrivial (it contains at least the two
distinct focal points $(0, 0)$ and $(1, 0)$). -/
theorem nontrivial_attractor_planarRotationIFS :
    (isHyperbolicIFS_planarRotationIFS.attractor : Set (EuclideanSpace ℝ (Fin 2))).Nontrivial := by
  refine ⟨0, zero_mem_attractor_planarRotationIFS, planarRotationFocus,
    planarRotationFocus_mem_attractor_planarRotationIFS, ?_⟩
  intro hzero
  have hcoord : (0 : EuclideanSpace ℝ (Fin 2)) 0 = planarRotationFocus 0 :=
    congrArg (fun x ↦ x 0) hzero
  simp only [PiLp.zero_apply, planarRotationFocus_apply_zero] at hcoord
  norm_num at hcoord

/-- Joint intended-domain non-vacuity witness for the nested Hutchinson sculpture construction on
`Papers.arxiv_2510_25949.planarRotationIFS` and
`Papers.arxiv_2510_25949.planarAlgebraicEllipse`. -/
theorem nonvacuity_sculpture_planarRotationIFS :
    (∀ i : Fin 2,
      MapsTo (planarRotationIFS i)
        (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2)))
        (planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous
          planarAlgebraicEllipse ≤
        planarAlgebraicEllipse ∧
      (∀ n : ℕ,
        ((hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[n + 1]
          planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ((hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[n]
          planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (⋂ n : ℕ,
        ((hutchinsonOp planarRotationIFS isHyperbolicIFS_planarRotationIFS.continuous)^[n]
          planarAlgebraicEllipse : Set (EuclideanSpace ℝ (Fin 2)))) =
        (isHyperbolicIFS_planarRotationIFS.attractor : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (isHyperbolicIFS_planarRotationIFS.attractor :
        Set (EuclideanSpace ℝ (Fin 2))).Nontrivial :=
  ⟨planarRotationIFS_mapsTo_planarAlgebraicEllipse,
    hutchinsonOp_planarAlgebraicEllipse_le,
    fun n ↦ iterate_hutchinsonOp_succ_le isHyperbolicIFS_planarRotationIFS.continuous
      hutchinsonOp_planarAlgebraicEllipse_le n,
    iInter_iterate_hutchinsonOp_planarAlgebraicEllipse_eq_attractor,
    nontrivial_attractor_planarRotationIFS⟩

end SingletonAndNontriviality

end Papers.arxiv_2510_25949
