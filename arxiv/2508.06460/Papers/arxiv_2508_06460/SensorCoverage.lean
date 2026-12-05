module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, Supratim Shit, "A Simple PTAS
   for Weighted $k$-means and Sensor Coverage", arXiv:2508.06460,
   https://arxiv.org/abs/2508.06460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2508_06460.WeightedKMeansPTAS
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensor Coverage Reduction, Refutation, and Fine-Grid PTAS

This module formalizes Section 4 (*"A Simple PTAS for Sensor Coverage Problem"*,
`main.tex:983-1048`) of Akash Pareek and Supratim Shit, *"A Simple PTAS for Weighted $k$-means
and Sensor Coverage"* (`arXiv:2508.06460`):

* **Continuous Voronoi coverage cost (`sensorVoronoiCell`, `sensorCoverageCost`)** and grid
  discretization (`cellWeight`, `cellCenterOfMass`, `cellMomentOfInertia`,
  `cellAlignedCoverageCost`).
* **Theorem `thm:deshpande` (`main.tex:1027-1029`, Deshpande 2014 Theorem 2)**:
  - `deshpande_cellAligned_eq`: exact identity for the cell-aligned coverage cost.
  - `deshpande_upper_bound`: unconditional upper bound `H(C) ≤ Δ^w(X, C) + ∑_i J_{G_i|x_i}`.
  - `deshpande_eq_of_cell_aligned`: exact equality when every cell `G_i` lies in a single Voronoi
    region `V_{σ(i)}`.
  - `deshpande_lower_bound`: converse bound `Δ^w(X, C) ≤ (1 + η) H(C) + (1 + 1 / η) ∑_i J_{G_i|x_i}`
    for every `η > 0`.
  - `counterexample_deshpande_strict_ineq`: strict inequality `5 / 48 < 11 / 48` on `Z = [0, 1]²`
    with `k = 2`, showing the literal equality in `thm:deshpande` fails when a cell straddles a
    Voronoi boundary.
* **Case-2 Refutation of Theorems `thm:ptassensor` and `thm:mainptassensor`**
  (`main.tex:653-656, 1039-1042`): `refutation_thm_ptassensor` proves for every `ε ∈ (0, 1)` and
  `M ≥ 1` that on the convex square `Z = [0, ε / 2]²` (contained in a single `ε × ε` grid cell)
  with uniform density `φ = 4 / ε²` and `k = 4` sensors, every Algorithm-1 candidate tuple (and
  every exact minimizer of `Δ^w(X, ·)`) incurs `H(C) = ε² / 24 > (1 + ε) · (ε² / 96) ≥
  (1 + ε) H(C^o)`.
* **Repaired Sensor Coverage PTAS**: `sensorCoverage_cellAligned_ptas` (exact `(1 + ε)`-PTAS for
  cell-aligned cost) and `sensorCoverage_ptas_repaired` (continuous `(1 + ε)`-PTAS whenever the
  discretization grid satisfies `∑_i J_{G_i|x_i} ≤ (ε² / 36) H(C^o)`), together with a non-vacuity
  witness on `[0, 1]²` (`sensorCoverage_ptas_repaired_nonvacuous`).
-/

public section

namespace Papers.arxiv_2508_06460

open Function MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

section GeneralSensorCoverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain-restricted Voronoi region `V_i` of sensor `C i` within `Z` (`main.tex:992`), using
lexicographic tie-breaking on squared Euclidean distance so that the regions form a pairwise
disjoint measurable convex partition of `Z`. -/
def sensorVoronoiCell (Z : Set E) {k : ℕ} (C : Fin k → E) (i : Fin k) : Set E :=
  {z ∈ Z | (∀ j : Fin k, ‖z - C i‖ ^ 2 ≤ ‖z - C j‖ ^ 2) ∧
    (∀ j : Fin k, j < i → ‖z - C i‖ ^ 2 < ‖z - C j‖ ^ 2)}

omit [InnerProductSpace ℝ E] in
/-- Every Voronoi cell is contained in `Z`. -/
theorem sensorVoronoiCell_subset (Z : Set E) {k : ℕ} (C : Fin k → E) (i : Fin k) :
    sensorVoronoiCell Z C i ⊆ Z :=
  fun _ hz ↦ hz.1

omit [InnerProductSpace ℝ E] in
/-- Distinct Voronoi cells are pairwise disjoint. -/
theorem pairwise_disjoint_sensorVoronoiCell (Z : Set E) {k : ℕ} (C : Fin k → E) :
    Pairwise (Disjoint on sensorVoronoiCell Z C) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro z hzi hzj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_lt_of_ge (hzi.2.1 j) (hzj.2.2 i hlt)
  · exact not_lt_of_ge (hzj.2.1 i) (hzi.2.2 j hgt)

omit [InnerProductSpace ℝ E] in
/-- For `k ≥ 1`, the Voronoi cells partition `Z`. -/
theorem iUnion_sensorVoronoiCell (Z : Set E) {k : ℕ} [NeZero k] (C : Fin k → E) :
    (⋃ i : Fin k, sensorVoronoiCell Z C i) = Z := by
  classical
  ext z
  simp only [Set.mem_iUnion, sensorVoronoiCell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hz, _⟩; exact hz
  · intro hz
    let M : Finset (Fin k) := Finset.univ.filter fun j ↦ ‖z - C j‖ ^ 2 = pointDistSq z C
    have hMne : M.Nonempty := by
      obtain ⟨j, hj⟩ := exists_eq_pointDistSq z C
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
    let i₀ : Fin k := M.min' hMne
    have hi₀_mem : i₀ ∈ M := Finset.min'_mem M hMne
    have hi₀_eq : ‖z - C i₀‖ ^ 2 = pointDistSq z C := (Finset.mem_filter.mp hi₀_mem).2
    refine ⟨i₀, hz, fun j ↦ hi₀_eq.symm ▸ pointDistSq_le z C j, fun j hji ↦ ?_⟩
    have hle : ‖z - C i₀‖ ^ 2 ≤ ‖z - C j‖ ^ 2 := hi₀_eq.symm ▸ pointDistSq_le z C j
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm.trans hi₀_eq⟩
    exact not_le_of_gt hji (Finset.min'_le M j hjM)

/-- Difference of squared distances in an inner product space is affine in `z`. -/
private theorem norm_sub_sq_sub_eq (z a b : E) :
    ‖z - a‖ ^ 2 - ‖z - b‖ ^ 2 = 2 * ⟪z, b - a⟫ + (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  ring

/-- Convexity of `sensorVoronoiCell` for convex `Z`. -/
theorem convex_sensorVoronoiCell {Z : Set E} (hZ : Convex ℝ Z) {k : ℕ}
    (C : Fin k → E) (i : Fin k) :
    Convex ℝ (sensorVoronoiCell Z C i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hZ hx.1 hy.1 ha hb hab, fun j ↦ ?_, fun j hji ↦ ?_⟩
  · have h1 : ‖x - C i‖ ^ 2 - ‖x - C j‖ ^ 2 ≤ 0 := sub_nonpos.mpr (hx.2.1 j)
    have h2 : ‖y - C i‖ ^ 2 - ‖y - C j‖ ^ 2 ≤ 0 := sub_nonpos.mpr (hy.2.1 j)
    rw [← sub_nonpos, norm_sub_sq_sub_eq, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    rw [norm_sub_sq_sub_eq] at h1 h2
    have hlin :
        2 * (a * ⟪x, C j - C i⟫ + b * ⟪y, C j - C i⟫) + (‖C i‖ ^ 2 - ‖C j‖ ^ 2) =
          a * (2 * ⟪x, C j - C i⟫ + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)) +
            b * (2 * ⟪y, C j - C i⟫ + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)) := by
      calc
        2 * (a * ⟪x, C j - C i⟫ + b * ⟪y, C j - C i⟫) + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)
            = 2 * (a * ⟪x, C j - C i⟫ + b * ⟪y, C j - C i⟫) +
                (a + b) * (‖C i‖ ^ 2 - ‖C j‖ ^ 2) := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hlin]
    nlinarith
  · have h1 : ‖x - C i‖ ^ 2 - ‖x - C j‖ ^ 2 < 0 := sub_neg.mpr (hx.2.2 j hji)
    have h2 : ‖y - C i‖ ^ 2 - ‖y - C j‖ ^ 2 < 0 := sub_neg.mpr (hy.2.2 j hji)
    rw [← sub_neg, norm_sub_sq_sub_eq, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    rw [norm_sub_sq_sub_eq] at h1 h2
    have hlin :
        2 * (a * ⟪x, C j - C i⟫ + b * ⟪y, C j - C i⟫) + (‖C i‖ ^ 2 - ‖C j‖ ^ 2) =
          a * (2 * ⟪x, C j - C i⟫ + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)) +
            b * (2 * ⟪y, C j - C i⟫ + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)) := by
      calc
        2 * (a * ⟪x, C j - C i⟫ + b * ⟪y, C j - C i⟫) + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)
            = 2 * (a * ⟪x, C j - C i⟫ + b * ⟪y, C j - C i⟫) +
                (a + b) * (‖C i‖ ^ 2 - ‖C j‖ ^ 2) := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith
    · have ha'' : a * (2 * ⟪x, C j - C i⟫ + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg ha' h1
      have hb' : b * (2 * ⟪y, C j - C i⟫ + (‖C i‖ ^ 2 - ‖C j‖ ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb h2.le
      linarith

omit [InnerProductSpace ℝ E] in
/-- Measurability of `sensorVoronoiCell` when `Z` is measurable. -/
theorem measurableSet_sensorVoronoiCell [MeasurableSpace E] [OpensMeasurableSpace E]
    {Z : Set E} (hZ : MeasurableSet Z) {k : ℕ} (C : Fin k → E) (i : Fin k) :
    MeasurableSet (sensorVoronoiCell Z C i) := by
  have heq : sensorVoronoiCell Z C i =
      Z ∩ (⋂ j : Fin k, {z : E | ‖z - C i‖ ^ 2 ≤ ‖z - C j‖ ^ 2}) ∩
        (⋂ (j : Fin k) (_ : j < i), {z : E | ‖z - C i‖ ^ 2 < ‖z - C j‖ ^ 2}) := by
    ext z
    simp only [sensorVoronoiCell, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  have hcont : ∀ c : E, Measurable (fun z : E ↦ ‖z - c‖ ^ 2) := fun c ↦
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  refine (hZ.inter (MeasurableSet.iInter fun j ↦
    measurableSet_le (hcont (C i)) (hcont (C j)))).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hcont (C i)) (hcont (C j)))

variable [MeasurableSpace E]

/-- Continuous sensor coverage cost (`main.tex:997`):
`H(C) = ∑_{i=1}^k ∫_{V_i} ‖z - c_i‖² φ(z) dμ`. -/
noncomputable def sensorCoverageCost (μ : Measure E) (Z : Set E) (φ : E → ℝ)
    {k : ℕ} (C : Fin k → E) : ℝ :=
  ∑ i : Fin k, ∫ z in sensorVoronoiCell Z C i, ‖z - C i‖ ^ 2 * φ z ∂μ

/-- Optimal continuous `k`-sensor coverage cost `H(C^o) = inf_C H(C)` (`main.tex:1001`). -/
noncomputable def optSensorCoverageCost (μ : Measure E) (Z : Set E) (φ : E → ℝ) (k : ℕ) : ℝ :=
  sInf (Set.range fun C : Fin k → E ↦ sensorCoverageCost μ Z φ C)

/-- Cell weight `w_i = ∫_{G_i} φ(z) dμ` (`main.tex:1008`). -/
noncomputable def cellWeight (μ : Measure E) (G : Set E) (φ : E → ℝ) : ℝ :=
  ∫ z in G, φ z ∂μ

/-- Cell center of mass `x_i = w_i⁻¹ • ∫_{G_i} φ(z) • z dμ` (`main.tex:1012`). -/
noncomputable def cellCenterOfMass (μ : Measure E) (G : Set E) (φ : E → ℝ) : E :=
  (cellWeight μ G φ)⁻¹ • ∫ z in G, φ z • z ∂μ

/-- Cell moment of inertia `J_{G_i|x_i} = ∫_{G_i} ‖z - x_i‖² φ(z) dμ` (`main.tex:1028`). -/
noncomputable def cellMomentOfInertia (μ : Measure E) (G : Set E) (φ : E → ℝ) : ℝ :=
  ∫ z in G, ‖z - cellCenterOfMass μ G φ‖ ^ 2 * φ z ∂μ

/-- Cell-aligned coverage cost: assigns each entire discretization cell `G_i` to the single sensor
minimizing `∫_{G_i} ‖z - c_j‖² φ(z) dμ`. -/
noncomputable def cellAlignedCoverageCost (μ : Measure E) {n : ℕ} (G : Fin n → Set E)
    (φ : E → ℝ) {k : ℕ} [NeZero k] (C : Fin k → E) : ℝ :=
  ∑ i : Fin n,
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin k ↦ ∫ z in G i, ‖z - C j‖ ^ 2 * φ z ∂μ

/-- Optimal cell-aligned coverage cost over all `k`-sensor placements. -/
noncomputable def optCellAlignedCoverageCost (μ : Measure E) {n : ℕ} (G : Fin n → Set E)
    (φ : E → ℝ) (k : ℕ) [NeZero k] : ℝ :=
  sInf (Set.range fun C : Fin k → E ↦ cellAlignedCoverageCost μ G φ C)

/-- Finite set `X` of cell centers of mass (`main.tex:1024`). -/
noncomputable def gridPoints {n : ℕ} (x : Fin n → E) : Finset E := by
  classical
  exact Finset.univ.image x

/-- Aggregated weight on `X = gridPoints x` summing weights of any cells sharing center `p`. -/
noncomputable def gridWeight (μ : Measure E) {n : ℕ} (G : Fin n → Set E) (φ : E → ℝ)
    (x : Fin n → E) (p : E) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ x i = p), cellWeight μ (G i) φ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- `gridWeight` is nonnegative when every cell weight is nonnegative. -/
theorem gridWeight_nonneg {μ : Measure E} {n : ℕ} {G : Fin n → Set E} {φ : E → ℝ}
    {x : Fin n → E} (hw : ∀ i : Fin n, 0 ≤ cellWeight μ (G i) φ) (p : E) :
    0 ≤ gridWeight μ G φ x p := by
  classical
  dsimp [gridWeight]
  exact Finset.sum_nonneg fun i _ ↦ hw i

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Total `weightedWeight` of `(gridPoints x, gridWeight μ G φ x)` equals `∑ i, cellWeight`. -/
theorem weightedWeight_gridPoints (μ : Measure E) {n : ℕ} (G : Fin n → Set E) (φ : E → ℝ)
    (x : Fin n → E) :
    weightedWeight (gridPoints x) (gridWeight μ G φ x) = ∑ i : Fin n, cellWeight μ (G i) φ := by
  classical
  rw [weightedWeight_eq_sum]
  dsimp [gridPoints, gridWeight]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)) _

omit [InnerProductSpace ℝ E] in
/-- `weightedCost` of `(gridPoints x, gridWeight μ G φ x)` equals the indexed cell-center cost
`∑ i, w_i * d(x_i, C)²`. -/
theorem weightedCost_gridPoints (μ : Measure E) {n : ℕ} (G : Fin n → Set E) (φ : E → ℝ)
    (x : Fin n → E) {k : ℕ} [NeZero k] (C : Fin k → E) :
    weightedCost (gridPoints x) (gridWeight μ G φ x) C =
      ∑ i : Fin n, cellWeight μ (G i) φ * pointDistSq (x i) C := by
  classical
  rw [weightedCost_eq_sum]
  dsimp [gridPoints, gridWeight]
  calc
    ∑ p ∈ Finset.univ.image x,
        (∑ i ∈ Finset.univ.filter (fun i ↦ x i = p), cellWeight μ (G i) φ) * pointDistSq p C
        = ∑ p ∈ Finset.univ.image x,
            ∑ i ∈ Finset.univ.filter (fun i ↦ x i = p),
              cellWeight μ (G i) φ * pointDistSq (x i) C := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i : Fin n, cellWeight μ (G i) φ * pointDistSq (x i) C :=
          Finset.sum_fiberwise_of_maps_to
            (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)) _

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
/-- Pointwise identity between `pointDistSq z C` and `sensorVoronoiCell`. -/
private theorem dist_sq_eq_pointDistSq_of_mem {Z : Set E} {k : ℕ} [NeZero k] {C : Fin k → E}
    {i : Fin k} {z : E} (hz : z ∈ sensorVoronoiCell Z C i) :
    ‖z - C i‖ ^ 2 = pointDistSq z C := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_eq_pointDistSq z C
    rw [hj]
    exact hz.2.1 j
  · exact pointDistSq_le z C i

omit [InnerProductSpace ℝ E] in
/-- **Voronoi integral representation**: for any measurable region `Z` and integrable
`z ↦ pointDistSq z C * φ z`, `H(C) = ∫_Z min_j ‖z - c_j‖² φ(z) dμ`. -/
theorem sensorCoverageCost_eq_integral_pointDistSq [OpensMeasurableSpace E]
    {μ : Measure E} {Z : Set E} (hZ : MeasurableSet Z) {φ : E → ℝ}
    {k : ℕ} [NeZero k] (C : Fin k → E)
    (hint : IntegrableOn (fun z ↦ pointDistSq z C * φ z) Z μ) :
    sensorCoverageCost μ Z φ C = ∫ z in Z, pointDistSq z C * φ z ∂μ := by
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin k)), MeasurableSet (sensorVoronoiCell Z C i) :=
    fun i _ ↦ measurableSet_sensorVoronoiCell hZ C i
  have hdisj :
      Set.Pairwise ((Finset.univ : Finset (Fin k)) : Set (Fin k))
        (Disjoint on sensorVoronoiCell Z C) :=
    fun i _ j _ hij ↦ pairwise_disjoint_sensorVoronoiCell Z C hij
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      IntegrableOn (fun z ↦ pointDistSq z C * φ z) (sensorVoronoiCell Z C i) μ := fun i _ ↦
    hint.mono_set (sensorVoronoiCell_subset Z C i)
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin k)), sensorVoronoiCell Z C i) = Z := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_sensorVoronoiCell Z C
  calc
    sensorCoverageCost μ Z φ C
        = ∑ i : Fin k, ∫ z in sensorVoronoiCell Z C i, pointDistSq z C * φ z ∂μ := by
          dsimp [sensorCoverageCost]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine setIntegral_congr_fun (measurableSet_sensorVoronoiCell hZ C i) fun z hz ↦ ?_
          rw [dist_sq_eq_pointDistSq_of_mem hz]
    _ = ∫ z in ⋃ i ∈ (Finset.univ : Finset (Fin k)), sensorVoronoiCell Z C i,
          pointDistSq z C * φ z ∂μ :=
          (integral_biUnion_finset Finset.univ hmeas hdisj hint_i).symm
    _ = ∫ z in Z, pointDistSq z C * φ z ∂μ := by rw [hunion]

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `sensorCoverageCost` under global `0 ≤ φ z`. -/
theorem sensorCoverageCost_nonneg_of_nonneg {μ : Measure E} {Z : Set E} {φ : E → ℝ}
    (hφ : ∀ z, 0 ≤ φ z) {k : ℕ} (C : Fin k → E) :
    0 ≤ sensorCoverageCost μ Z φ C := by
  dsimp [sensorCoverageCost]
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hφ z)

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `optSensorCoverageCost` under global `0 ≤ φ z`. -/
theorem optSensorCoverageCost_nonneg {μ : Measure E} {Z : Set E} {φ : E → ℝ}
    (hφ : ∀ z, 0 ≤ φ z) (k : ℕ) :
    0 ≤ optSensorCoverageCost μ Z φ k :=
  Real.sInf_nonneg fun _ ⟨C, hC⟩ ↦ hC ▸ sensorCoverageCost_nonneg_of_nonneg hφ C

omit [InnerProductSpace ℝ E] in
/-- Every `k`-sensor tuple has cost at least `optSensorCoverageCost`. -/
theorem optSensorCoverageCost_le {μ : Measure E} {Z : Set E} {φ : E → ℝ}
    (hφ : ∀ z, 0 ≤ φ z) {k : ℕ} (C : Fin k → E) :
    optSensorCoverageCost μ Z φ k ≤ sensorCoverageCost μ Z φ C :=
  csInf_le ⟨0, fun _ ⟨C', hC'⟩ ↦ hC' ▸ sensorCoverageCost_nonneg_of_nonneg hφ C'⟩ ⟨C, rfl⟩

/-- **Continuous parallel-axis identity** on a cell `G`:
`∫_G ‖z - c‖² φ(z) dμ = J_{G|x} + w_G ‖x - c‖²` where `x = cellCenterOfMass μ G φ`. -/
theorem integral_dist_sq_eq_inertia_add [CompleteSpace E]
    {μ : Measure E} {G : Set E} {φ : E → ℝ}
    (hW : cellWeight μ G φ ≠ 0)
    (hφ_int : IntegrableOn φ G μ)
    (hφz_int : IntegrableOn (fun z ↦ φ z • z) G μ)
    (hsq_int : IntegrableOn (fun z ↦ ‖z - cellCenterOfMass μ G φ‖ ^ 2 * φ z) G μ)
    (c : E) :
    ∫ z in G, ‖z - c‖ ^ 2 * φ z ∂μ =
      cellMomentOfInertia μ G φ + cellWeight μ G φ * ‖cellCenterOfMass μ G φ - c‖ ^ 2 := by
  set x := cellCenterOfMass μ G φ
  set w := cellWeight μ G φ
  have h1 : IntegrableOn (fun z ↦ φ z • (z - x)) G μ := by
    have heq : (fun z ↦ φ z • (z - x)) = fun z ↦ φ z • z - φ z • x := by
      funext z; exact smul_sub (φ z) z x
    rw [heq]
    exact hφz_int.sub (hφ_int.smul_const x)
  have hcenter : ∫ z in G, φ z • (z - x) ∂μ = 0 := by
    have heq : (fun z ↦ φ z • (z - x)) = fun z ↦ φ z • z - φ z • x := by
      funext z; exact smul_sub (φ z) z x
    rw [heq, integral_sub hφz_int (hφ_int.smul_const x), integral_smul_const]
    change (∫ z in G, φ z • z ∂μ) - w • (w⁻¹ • ∫ z in G, φ z • z ∂μ) = 0
    rw [smul_smul, mul_inv_cancel₀ hW, one_smul, sub_self]
  have hcross_int : IntegrableOn (fun z ↦ 2 * ⟪z - x, x - c⟫ * φ z) G μ := by
    have heq : (fun z ↦ 2 * ⟪z - x, x - c⟫ * φ z) =
        fun z ↦ (2 : ℝ) * (innerSL ℝ (x - c)) (φ z • (z - x)) := by
      funext z
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x - c)]
      ring
    rw [heq]
    exact ((innerSL ℝ (x - c)).integrable_comp h1).const_mul 2
  have hcross : ∫ z in G, 2 * ⟪z - x, x - c⟫ * φ z ∂μ = 0 := by
    have heq : (fun z ↦ 2 * ⟪z - x, x - c⟫ * φ z) =
        fun z ↦ (2 : ℝ) * (innerSL ℝ (x - c)) (φ z • (z - x)) := by
      funext z
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x - c)]
      ring
    rw [heq, integral_const_mul, ContinuousLinearMap.integral_comp_comm _ h1, hcenter, map_zero,
      mul_zero]
  have hconst_int : IntegrableOn (fun z ↦ ‖x - c‖ ^ 2 * φ z) G μ := hφ_int.const_mul _
  have hexp : (fun z ↦ ‖z - c‖ ^ 2 * φ z) =
      fun z ↦ (‖z - x‖ ^ 2 * φ z + ‖x - c‖ ^ 2 * φ z) + 2 * ⟪z - x, x - c⟫ * φ z := by
    funext z
    have hsplit : z - c = (z - x) + (x - c) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have h12 : IntegrableOn (fun z ↦ ‖z - x‖ ^ 2 * φ z + ‖x - c‖ ^ 2 * φ z) G μ :=
    hsq_int.add hconst_int
  rw [hexp, integral_add h12 hcross_int, integral_add hsq_int hconst_int,
    hcross, add_zero, integral_const_mul]
  dsimp [cellMomentOfInertia, cellWeight, w, x]
  ring

/-- **Exact cell-aligned Deshpande identity** (`thm:deshpande`, `main.tex:1027-1029`):
assigning each cell `G_i` as a whole to a single sensor gives exact equality
`cellAlignedCoverageCost = Δ^w(X, C) + ∑_i J_{G_i|x_i}`. -/
theorem deshpande_cellAligned_eq [CompleteSpace E]
    {μ : Measure E} {n : ℕ} {G : Fin n → Set E} {φ : E → ℝ}
    (hw_pos : ∀ i : Fin n, 0 < cellWeight μ (G i) φ)
    (hφ_int : ∀ i : Fin n, IntegrableOn φ (G i) μ)
    (hφz_int : ∀ i : Fin n, IntegrableOn (fun z ↦ φ z • z) (G i) μ)
    (hsq_int : ∀ i : Fin n,
      IntegrableOn (fun z ↦ ‖z - cellCenterOfMass μ (G i) φ‖ ^ 2 * φ z) (G i) μ)
    {k : ℕ} [NeZero k] (C : Fin k → E) :
    let x := fun i : Fin n ↦ cellCenterOfMass μ (G i) φ
    cellAlignedCoverageCost μ G φ C =
      weightedCost (gridPoints x) (gridWeight μ G φ x) C +
        ∑ i : Fin n, cellMomentOfInertia μ (G i) φ := by
  intro x
  rw [weightedCost_gridPoints, ← Finset.sum_add_distrib]
  dsimp [cellAlignedCoverageCost]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcell : ∀ j : Fin k,
      ∫ z in G i, ‖z - C j‖ ^ 2 * φ z ∂μ =
        cellMomentOfInertia μ (G i) φ + cellWeight μ (G i) φ * ‖x i - C j‖ ^ 2 := fun j ↦
    integral_dist_sq_eq_inertia_add (hw_pos i).ne' (hφ_int i) (hφz_int i) (hsq_int i) (C j)
  simp_rw [hcell]
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_eq_pointDistSq (x i) C
    rw [hj, add_comm]
    exact Finset.inf'_le (fun j : Fin k ↦
      cellMomentOfInertia μ (G i) φ + cellWeight μ (G i) φ * ‖x i - C j‖ ^ 2) (Finset.mem_univ j)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    have hle := pointDistSq_le (x i) C j
    have := mul_le_mul_of_nonneg_left hle (hw_pos i).le
    linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Set integral over a finite disjoint measurable partition equals the sum of cell integrals. -/
private theorem integral_partition_eq_sum {μ : Measure E} {Z : Set E} {n : ℕ}
    {G : Fin n → Set E} (hG_meas : ∀ i : Fin n, MeasurableSet (G i))
    (hG_disj : Pairwise (Disjoint on G)) (hG_union : ⋃ i : Fin n, G i = Z)
    {f : E → ℝ} (hf : IntegrableOn f Z μ) :
    ∫ z in Z, f z ∂μ = ∑ i : Fin n, ∫ z in G i, f z ∂μ := by
  have hunion' : (⋃ i ∈ (Finset.univ : Finset (Fin n)), G i) = Z := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hG_union
  rw [← hunion']
  exact integral_biUnion_finset Finset.univ (fun i _ ↦ hG_meas i)
    (fun i _ j _ hij ↦ hG_disj hij)
    (fun i _ ↦ hf.mono_set (hG_union ▸ Set.subset_iUnion G i))

/-- **Deshpande upper bound** (`thm:deshpande`, `main.tex:1027-1029`): for any measurable partition
`G_1, …, G_n` of `Z`, the continuous coverage cost always satisfies
`H(C) ≤ Δ^w(X, C) + ∑_i J_{G_i|x_i}`. -/
theorem deshpande_upper_bound [OpensMeasurableSpace E] [CompleteSpace E]
    {μ : Measure E} {Z : Set E} (hZ : MeasurableSet Z) {n : ℕ} {G : Fin n → Set E}
    (hG_meas : ∀ i : Fin n, MeasurableSet (G i))
    (hG_disj : Pairwise (Disjoint on G))
    (hG_union : ⋃ i : Fin n, G i = Z)
    {φ : E → ℝ} (hφ_nn : ∀ z, 0 ≤ φ z)
    (hw_pos : ∀ i : Fin n, 0 < cellWeight μ (G i) φ)
    (hφ_int : ∀ i : Fin n, IntegrableOn φ (G i) μ)
    (hφz_int : ∀ i : Fin n, IntegrableOn (fun z ↦ φ z • z) (G i) μ)
    (hsq_int : ∀ i : Fin n,
      IntegrableOn (fun z ↦ ‖z - cellCenterOfMass μ (G i) φ‖ ^ 2 * φ z) (G i) μ)
    {k : ℕ} [NeZero k] (C : Fin k → E)
    (hpt_int : IntegrableOn (fun z ↦ pointDistSq z C * φ z) Z μ)
    (hcell_int : ∀ (i : Fin n) (j : Fin k), IntegrableOn (fun z ↦ ‖z - C j‖ ^ 2 * φ z) (G i) μ) :
    let x := fun i : Fin n ↦ cellCenterOfMass μ (G i) φ
    sensorCoverageCost μ Z φ C ≤
      weightedCost (gridPoints x) (gridWeight μ G φ x) C +
        ∑ i : Fin n, cellMomentOfInertia μ (G i) φ := by
  intro x
  rw [← deshpande_cellAligned_eq hw_pos hφ_int hφz_int hsq_int C,
    sensorCoverageCost_eq_integral_pointDistSq hZ C hpt_int,
    integral_partition_eq_sum hG_meas hG_disj hG_union hpt_int]
  dsimp [cellAlignedCoverageCost]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
  refine integral_mono (hpt_int.mono_set (hG_union ▸ Set.subset_iUnion G i)) (hcell_int i j) ?_
  intro z
  exact mul_le_mul_of_nonneg_right (pointDistSq_le z C j) (hφ_nn z)

/-- **Deshpande exact equality condition** (`thm:deshpande`, `main.tex:1027-1029`):
when each cell `G_i` lies inside a single Voronoi cell `V_{σ(i)}`, exact equality
`H(C) = Δ^w(X, C) + ∑_i J_{G_i|x_i}` holds. -/
theorem deshpande_eq_of_cell_aligned [OpensMeasurableSpace E] [CompleteSpace E]
    {μ : Measure E} {Z : Set E} (hZ : MeasurableSet Z) {n : ℕ} {G : Fin n → Set E}
    (hG_meas : ∀ i : Fin n, MeasurableSet (G i))
    (hG_disj : Pairwise (Disjoint on G))
    (hG_union : ⋃ i : Fin n, G i = Z)
    {φ : E → ℝ} (hφ_nn : ∀ z, 0 ≤ φ z)
    (hw_pos : ∀ i : Fin n, 0 < cellWeight μ (G i) φ)
    (hφ_int : ∀ i : Fin n, IntegrableOn φ (G i) μ)
    (hφz_int : ∀ i : Fin n, IntegrableOn (fun z ↦ φ z • z) (G i) μ)
    (hsq_int : ∀ i : Fin n,
      IntegrableOn (fun z ↦ ‖z - cellCenterOfMass μ (G i) φ‖ ^ 2 * φ z) (G i) μ)
    {k : ℕ} [NeZero k] (C : Fin k → E)
    (hpt_int : IntegrableOn (fun z ↦ pointDistSq z C * φ z) Z μ)
    (hcell_int : ∀ (i : Fin n) (j : Fin k), IntegrableOn (fun z ↦ ‖z - C j‖ ^ 2 * φ z) (G i) μ)
    (σ : Fin n → Fin k) (halign : ∀ i : Fin n, G i ⊆ sensorVoronoiCell Z C (σ i)) :
    let x := fun i : Fin n ↦ cellCenterOfMass μ (G i) φ
    sensorCoverageCost μ Z φ C =
      weightedCost (gridPoints x) (gridWeight μ G φ x) C +
        ∑ i : Fin n, cellMomentOfInertia μ (G i) φ := by
  intro x
  apply le_antisymm
  · exact deshpande_upper_bound hZ hG_meas hG_disj hG_union hφ_nn hw_pos hφ_int hφz_int hsq_int C
      hpt_int hcell_int
  · rw [← deshpande_cellAligned_eq hw_pos hφ_int hφz_int hsq_int C,
      sensorCoverageCost_eq_integral_pointDistSq hZ C hpt_int,
      integral_partition_eq_sum hG_meas hG_disj hG_union hpt_int]
    dsimp [cellAlignedCoverageCost]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq_i : ∫ z in G i, pointDistSq z C * φ z ∂μ =
        ∫ z in G i, ‖z - C (σ i)‖ ^ 2 * φ z ∂μ := by
      refine setIntegral_congr_fun (hG_meas i) fun z hz ↦ ?_
      rw [dist_sq_eq_pointDistSq_of_mem (halign i hz)]
    rw [heq_i]
    exact Finset.inf'_le (fun j : Fin k ↦ ∫ z in G i, ‖z - C j‖ ^ 2 * φ z ∂μ) (Finset.mem_univ _)

omit [MeasurableSpace E] in
/-- Elementary weighted Cauchy–Schwarz / Young inequality for squared norms:
for `η > 0`, `‖a + b‖² ≤ (1 + 1 / η) ‖a‖² + (1 + η) ‖b‖²`. -/
private theorem norm_add_sq_le_young (a b : E) {η : ℝ} (hη : 0 < η) :
    ‖a + b‖ ^ 2 ≤ (1 + 1 / η) * ‖a‖ ^ 2 + (1 + η) * ‖b‖ ^ 2 := by
  have hcs : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (‖a‖ / Real.sqrt η - Real.sqrt η * ‖b‖) ^ 2 := sq_nonneg _
  have hcross : 2 * (‖a‖ * ‖b‖) ≤ (1 / η) * ‖a‖ ^ 2 + η * ‖b‖ ^ 2 := by
    have hexp :
        (‖a‖ / Real.sqrt η - Real.sqrt η * ‖b‖) ^ 2 =
          ‖a‖ ^ 2 / η + η * ‖b‖ ^ 2 - 2 * (‖a‖ * ‖b‖) := by
      have hrt : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      have hsqη : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
      field_simp [hrt]
      rw [hsqη]
      ring
    rw [one_div_mul_eq_div]
    linarith
  have hnorm := norm_add_sq_real a b
  linarith

/-- **Deshpande converse bound**: for any `η > 0` and measurable partition `G_1, …, G_n` of `Z`,
`Δ^w(X, C) ≤ (1 + η) H(C) + (1 + 1 / η) ∑_i J_{G_i|x_i}`. -/
theorem deshpande_lower_bound [OpensMeasurableSpace E]
    {μ : Measure E} {Z : Set E} (hZ : MeasurableSet Z) {n : ℕ} {G : Fin n → Set E}
    (hG_meas : ∀ i : Fin n, MeasurableSet (G i))
    (hG_disj : Pairwise (Disjoint on G))
    (hG_union : ⋃ i : Fin n, G i = Z)
    {φ : E → ℝ} (hφ_nn : ∀ z, 0 ≤ φ z)
    (hφ_int : ∀ i : Fin n, IntegrableOn φ (G i) μ)
    (hsq_int : ∀ i : Fin n,
      IntegrableOn (fun z ↦ ‖z - cellCenterOfMass μ (G i) φ‖ ^ 2 * φ z) (G i) μ)
    {k : ℕ} [NeZero k] (C : Fin k → E)
    (hpt_int : IntegrableOn (fun z ↦ pointDistSq z C * φ z) Z μ)
    {η : ℝ} (hη : 0 < η) :
    let x := fun i : Fin n ↦ cellCenterOfMass μ (G i) φ
    weightedCost (gridPoints x) (gridWeight μ G φ x) C ≤
      (1 + η) * sensorCoverageCost μ Z φ C +
        (1 + 1 / η) * ∑ i : Fin n, cellMomentOfInertia μ (G i) φ := by
  intro x
  rw [weightedCost_gridPoints, sensorCoverageCost_eq_integral_pointDistSq hZ C hpt_int,
    integral_partition_eq_sum hG_meas hG_disj hG_union hpt_int,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpt_i : IntegrableOn (fun z ↦ pointDistSq z C * φ z) (G i) μ :=
    hpt_int.mono_set (hG_union ▸ Set.subset_iUnion G i)
  have hconst_eq :
      cellWeight μ (G i) φ * pointDistSq (x i) C =
        ∫ z in G i, pointDistSq (x i) C * φ z ∂μ := by
    rw [integral_const_mul, mul_comm]
    rfl
  dsimp [cellMomentOfInertia]
  rw [hconst_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hpt_i.const_mul (1 + η)) ((hsq_int i).const_mul (1 + 1 / η))]
  refine integral_mono ((hφ_int i).const_mul (pointDistSq (x i) C))
    ((hpt_i.const_mul (1 + η)).add ((hsq_int i).const_mul (1 + 1 / η))) fun z ↦ ?_
  obtain ⟨j, hj⟩ := exists_eq_pointDistSq z C
  have htri : pointDistSq (x i) C ≤
      (1 + η) * pointDistSq z C + (1 + 1 / η) * ‖z - x i‖ ^ 2 := by
    have hle1 : pointDistSq (x i) C ≤ ‖x i - C j‖ ^ 2 := pointDistSq_le (x i) C j
    have hsplit : x i - C j = (x i - z) + (z - C j) := by abel
    have hy := norm_add_sq_le_young (x i - z) (z - C j) hη
    rw [← hsplit, norm_sub_rev (x i) z, ← hj] at hy
    linarith
  have hmul := mul_le_mul_of_nonneg_right htri (hφ_nn z)
  linarith

/-- **Repaired cell-aligned sensor coverage PTAS**: running `weightedKMeansPTASPMF` on the
grid-discretized weighted point set `(X, w)` produces a `(1 + ε)`-approximation to the
cell-aligned sensor coverage objective for every `ε > 0`, with probability at least
`1 - exp (-1)`. -/
theorem sensorCoverage_cellAligned_ptas [CompleteSpace E]
    {μ : Measure E} {n : ℕ} (hn : 0 < n) {G : Fin n → Set E} {φ : E → ℝ}
    (hφ_nn : ∀ z, 0 ≤ φ z)
    (hw_pos : ∀ i : Fin n, 0 < cellWeight μ (G i) φ)
    (hφ_int : ∀ i : Fin n, IntegrableOn φ (G i) μ)
    (hφz_int : ∀ i : Fin n, IntegrableOn (fun z ↦ φ z • z) (G i) μ)
    (hsq_int : ∀ i : Fin n,
      IntegrableOn (fun z ↦ ‖z - cellCenterOfMass μ (G i) φ‖ ^ 2 * φ z) (G i) μ)
    (k : ℕ) [NeZero k] {ε : ℝ} (hε0 : 0 < ε) :
    let x := fun i : Fin n ↦ cellCenterOfMass μ (G i) φ
    let X := gridPoints x
    let wX := gridWeight μ G φ x
    have hwnn : ∀ p ∈ X, 0 ≤ wX p := fun p _ ↦ gridWeight_nonneg (fun i ↦ (hw_pos i).le) p
    have hW : 0 < weightedWeight X wX := by
      rw [weightedWeight_gridPoints]
      exact Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    1 - Real.exp (-1) ≤
      ((weightedKMeansPTASPMF X wX hwnn hW k ε).toOuterMeasure
        {C : Fin k → E |
          cellAlignedCoverageCost μ G φ C ≤
            (1 + ε) * optCellAlignedCoverageCost μ G φ k}).toReal := by
  intro x X wX hwnn hW
  have happrox := weightedKMeansPTASPMF_approx hwnn hW k hε0
  refine happrox.trans (pmf_toOuterMeasure_toReal_mono _ fun C hC ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hC ⊢
  set I := ∑ i : Fin n, cellMomentOfInertia μ (G i) φ
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hφ_nn z)
  have hopt_eq : optWeightedCost X wX k + I ≤ optCellAlignedCoverageCost μ G φ k := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨C', rfl⟩
    dsimp only
    rw [deshpande_cellAligned_eq hw_pos hφ_int hφz_int hsq_int C']
    linarith [optWeightedCost_le hwnn C']
  rw [deshpande_cellAligned_eq hw_pos hφ_int hφz_int hsq_int C]
  nlinarith

/-- **Repaired continuous sensor coverage PTAS**: when the discretization grid is sufficiently fine
so that `∑_i J_{G_i|x_i} ≤ (ε² / 36) * H(C^o)` (`0 < ε ≤ 1`), running `weightedKMeansPTASPMF` at
accuracy `ε / 4` on `(X, w)` yields a `k`-sensor placement `C` satisfying
`H(C) ≤ (1 + ε) H(C^o)` with probability at least `1 - exp (-1)`. -/
theorem sensorCoverage_ptas_repaired [OpensMeasurableSpace E] [CompleteSpace E]
    {μ : Measure E} {Z : Set E} (hZ : MeasurableSet Z)
    {n : ℕ} (hn : 0 < n) {G : Fin n → Set E}
    (hG_meas : ∀ i : Fin n, MeasurableSet (G i))
    (hG_disj : Pairwise (Disjoint on G))
    (hG_union : ⋃ i : Fin n, G i = Z)
    {φ : E → ℝ} (hφ_nn : ∀ z, 0 ≤ φ z)
    (hw_pos : ∀ i : Fin n, 0 < cellWeight μ (G i) φ)
    (hφ_int : ∀ i : Fin n, IntegrableOn φ (G i) μ)
    (hφz_int : ∀ i : Fin n, IntegrableOn (fun z ↦ φ z • z) (G i) μ)
    (hsq_int : ∀ i : Fin n,
      IntegrableOn (fun z ↦ ‖z - cellCenterOfMass μ (G i) φ‖ ^ 2 * φ z) (G i) μ)
    (k : ℕ) [NeZero k]
    (hpt_int : ∀ C : Fin k → E, IntegrableOn (fun z ↦ pointDistSq z C * φ z) Z μ)
    (hcell_int : ∀ (C : Fin k → E) (i : Fin n) (j : Fin k),
      IntegrableOn (fun z ↦ ‖z - C j‖ ^ 2 * φ z) (G i) μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfine : ∑ i : Fin n, cellMomentOfInertia μ (G i) φ ≤
      (ε ^ 2 / 36) * optSensorCoverageCost μ Z φ k) :
    let x := fun i : Fin n ↦ cellCenterOfMass μ (G i) φ
    let X := gridPoints x
    let wX := gridWeight μ G φ x
    have hwnn : ∀ p ∈ X, 0 ≤ wX p := fun p _ ↦ gridWeight_nonneg (fun i ↦ (hw_pos i).le) p
    have hW : 0 < weightedWeight X wX := by
      rw [weightedWeight_gridPoints]
      exact Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    1 - Real.exp (-1) ≤
      ((weightedKMeansPTASPMF X wX hwnn hW k (ε / 4)).toOuterMeasure
        {C : Fin k → E |
          sensorCoverageCost μ Z φ C ≤ (1 + ε) * optSensorCoverageCost μ Z φ k}).toReal := by
  intro x X wX hwnn hW
  have happrox := weightedKMeansPTASPMF_approx hwnn hW k (by positivity : 0 < ε / 4)
  refine happrox.trans (pmf_toOuterMeasure_toReal_mono _ fun C hC ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hC ⊢
  set I := ∑ i : Fin n, cellMomentOfInertia μ (G i) φ
  set Hopt := optSensorCoverageCost μ Z φ k
  have hHopt_nn : 0 ≤ Hopt := optSensorCoverageCost_nonneg hφ_nn k
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hφ_nn z)
  have hopt_rel : optWeightedCost X wX k ≤ (1 + ε / 3) * Hopt + (1 + 3 / ε) * I := by
    have hdiv : (optWeightedCost X wX k - (1 + 3 / ε) * I) / (1 + ε / 3) ≤ Hopt := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨C₀, rfl⟩
      have hlow := deshpande_lower_bound hZ hG_meas hG_disj hG_union hφ_nn hφ_int hsq_int C₀
        (hpt_int C₀) (η := ε / 3) (by positivity)
      have hopt_le := optWeightedCost_le hwnn C₀
      have h13 : 1 / (ε / 3) = 3 / ε := by field_simp [hε0.ne']
      rw [h13] at hlow
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 3)]
      linarith
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 3)).mp hdiv
    linarith
  have hup := deshpande_upper_bound hZ hG_meas hG_disj hG_union hφ_nn hw_pos hφ_int hφz_int
    hsq_int C (hpt_int C) (hcell_int C)
  have hcoeff1 : (1 + ε / 4) * (1 + ε / 3) ≤ 1 + 2 * ε / 3 := by nlinarith
  have hcoeff2 : ((1 + ε / 4) * (1 + 3 / ε) + 1) * (ε ^ 2 / 36) ≤ ε / 6 := by
    have heq : ((1 + ε / 4) * (1 + 3 / ε) + 1) * (ε ^ 2 / 36) =
        (3 * ε + 11 * ε ^ 2 / 4 + ε ^ 3 / 4) / 36 := by
      field_simp [hε0.ne']; ring
    rw [heq]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε3 : ε ^ 3 ≤ ε := by nlinarith
    linarith
  have hI_term : ((1 + ε / 4) * (1 + 3 / ε) + 1) * I ≤ (ε / 6) * Hopt := by
    calc
      ((1 + ε / 4) * (1 + 3 / ε) + 1) * I
          ≤ ((1 + ε / 4) * (1 + 3 / ε) + 1) * ((ε ^ 2 / 36) * Hopt) :=
            mul_le_mul_of_nonneg_left hfine (by positivity)
      _ = (((1 + ε / 4) * (1 + 3 / ε) + 1) * (ε ^ 2 / 36)) * Hopt := by ring
      _ ≤ (ε / 6) * Hopt := mul_le_mul_of_nonneg_right hcoeff2 hHopt_nn
  have hstep1 : weightedCost X wX C + I ≤
      (1 + ε / 4) * (1 + ε / 3) * Hopt + ((1 + ε / 4) * (1 + 3 / ε) + 1) * I := by
    have hmul := mul_le_mul_of_nonneg_left hopt_rel (by linarith : (0 : ℝ) ≤ 1 + ε / 4)
    linarith
  have hstep2 : (1 + ε / 4) * (1 + ε / 3) * Hopt ≤ (1 + 2 * ε / 3) * Hopt :=
    mul_le_mul_of_nonneg_right hcoeff1 hHopt_nn
  linarith

end GeneralSensorCoverage

section PlanarBoxComputations

/-- Constructor for points `(x, y)` in `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private theorem pt2_zero (x y : ℝ) : (pt2 x y) 0 = x := rfl

private theorem pt2_one (x y : ℝ) : (pt2 x y) 1 = y := rfl

private theorem norm_sub_pt2_sq (z : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ‖z - pt2 a b‖ ^ 2 = (z 0 - a) ^ 2 + (z 1 - b) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [pt2, Real.norm_eq_abs, sq_abs]

/-- Volume-preserving measurable equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`. -/
private noncomputable def e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private theorem e2_apply (z : EuclideanSpace ℝ (Fin 2)) : e2 z = (z 0, z 1) := rfl

private theorem volume_preserving_e2 : MeasurePreserving e2 volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Axis-aligned square `[x₀, x₀ + L] × [y₀, y₀ + L]` in `ℝ²`. -/
noncomputable def planarSquare (x₀ y₀ L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  e2 ⁻¹' (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L))

/-- Axis-aligned box `[0, L] × [0, L]` in `ℝ²`. -/
noncomputable def planarBox (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarSquare 0 0 L

/-- `planarSquare` is measurable. -/
theorem measurableSet_planarSquare (x₀ y₀ L : ℝ) : MeasurableSet (planarSquare x₀ y₀ L) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage e2.measurable

/-- `planarBox` is measurable. -/
theorem measurableSet_planarBox (L : ℝ) : MeasurableSet (planarBox L) :=
  measurableSet_planarSquare 0 0 L

/-- `planarSquare` is convex. -/
theorem convex_planarSquare (x₀ y₀ L : ℝ) : Convex ℝ (planarSquare x₀ y₀ L) := by
  intro z hz w hw a b ha hb hab
  simp only [planarSquare, Set.mem_preimage, Set.mem_prod, e2_apply, Set.mem_Icc] at hz hw ⊢
  have hx0 : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
  have hxL : a * (x₀ + L) + b * (x₀ + L) = x₀ + L := by rw [← add_mul, hab, one_mul]
  have hy0 : a * y₀ + b * y₀ = y₀ := by rw [← add_mul, hab, one_mul]
  have hyL : a * (y₀ + L) + b * (y₀ + L) = y₀ + L := by rw [← add_mul, hab, one_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith [mul_le_mul_of_nonneg_left hz.1.1 ha, mul_le_mul_of_nonneg_left hw.1.1 hb,
      mul_le_mul_of_nonneg_left hz.1.2 ha, mul_le_mul_of_nonneg_left hw.1.2 hb,
      mul_le_mul_of_nonneg_left hz.2.1 ha, mul_le_mul_of_nonneg_left hw.2.1 hb,
      mul_le_mul_of_nonneg_left hz.2.2 ha, mul_le_mul_of_nonneg_left hw.2.2 hb]

/-- `planarBox` is convex. -/
theorem convex_planarBox (L : ℝ) : Convex ℝ (planarBox L) :=
  convex_planarSquare 0 0 L

/-- `planarSquare` is compact. -/
private theorem isCompact_planarSquare (x₀ y₀ L : ℝ) : IsCompact (planarSquare x₀ y₀ L) := by
  let he : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).trans Homeomorph.finTwoArrow
  have hset : planarSquare x₀ y₀ L = he ⁻¹' (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L)) := rfl
  rw [hset]
  exact he.isClosedEmbedding.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)

/-- Fubini evaluation of a set integral over `planarSquare x₀ y₀ L` (`0 ≤ L`) as an iterated
interval integral. -/
private theorem integral_planarSquare_eq_iterated {x₀ y₀ L : ℝ} (hL : 0 ≤ L) (F : ℝ → ℝ → ℝ)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L)) volume) :
    ∫ z in planarSquare x₀ y₀ L, F (z 0) (z 1) ∂volume =
      ∫ x in x₀..(x₀ + L), ∫ y in y₀..(y₀ + L), F x y := by
  have h1 := volume_preserving_e2.setIntegral_preimage_emb e2.measurableEmbedding
    (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L))
  have hpre : ∫ z in planarSquare x₀ y₀ L, F (z 0) (z 1) ∂volume =
      ∫ p in Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L), F p.1 p.2 ∂volume := h1
  rw [hpre, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- Continuity-based `IntegrableOn` over `planarSquare`. -/
private theorem integrableOn_planarSquare_of_continuous {x₀ y₀ L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (planarSquare x₀ y₀ L) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_planarSquare x₀ y₀ L)

/-- Basic interval integral `∫ x in x₀..(x₀ + L), (x - (x₀ + L / 2)) ^ 2 = L ^ 3 / 12`. -/
private theorem integral_sq_centered (x₀ L : ℝ) :
    ∫ x in x₀..(x₀ + L), (x - (x₀ + L / 2)) ^ 2 = L ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ 2) (x₀ + L / 2),
    integral_pow]
  ring

/-- Basic interval integral `∫ x in x₀..(x₀ + L), x = L * (x₀ + L / 2)`. -/
private theorem integral_id_shift (x₀ L : ℝ) :
    ∫ x in x₀..(x₀ + L), x = L * (x₀ + L / 2) := by
  rw [integral_id]
  ring

/-- Weight of `planarSquare x₀ y₀ L` under constant density `c` is `c * L ^ 2`. -/
private theorem cellWeight_planarSquare_const {x₀ y₀ L : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    cellWeight volume (planarSquare x₀ y₀ L) (fun _ ↦ c) = c * L ^ 2 := by
  dsimp [cellWeight]
  have hint : IntegrableOn (fun _ : ℝ × ℝ ↦ c)
      (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L)) volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_planarSquare_eq_iterated hL (fun _ _ ↦ c) hint]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Center of mass of `planarSquare x₀ y₀ L` under positive constant density `c` is
`(x₀ + L / 2, y₀ + L / 2)`. -/
private theorem cellCenterOfMass_planarSquare_const {x₀ y₀ L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    cellCenterOfMass volume (planarSquare x₀ y₀ L) (fun _ ↦ c) =
      pt2 (x₀ + L / 2) (y₀ + L / 2) := by
  have hw : cellWeight volume (planarSquare x₀ y₀ L) (fun _ ↦ c) = c * L ^ 2 :=
    cellWeight_planarSquare_const hL.le c
  have hint_vec : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ c • z)
      (planarSquare x₀ y₀ L) volume :=
    (continuous_id.const_smul c).continuousOn.integrableOn_compact (isCompact_planarSquare x₀ y₀ L)
  ext i
  fin_cases i
  · change ((cellWeight volume (planarSquare x₀ y₀ L) (fun _ ↦ c))⁻¹ •
        ∫ z in planarSquare x₀ y₀ L, c • z ∂volume) 0 = x₀ + L / 2
    rw [hw, PiLp.smul_apply, smul_eq_mul]
    have hcoord : (∫ z in planarSquare x₀ y₀ L, c • z ∂volume) 0 =
        ∫ z in planarSquare x₀ y₀ L, c * z 0 ∂volume := by
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hint_vec
      simpa [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using hcomm.symm
    rw [hcoord]
    have hintF : IntegrableOn (fun p : ℝ × ℝ ↦ c * p.1)
        (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L)) volume :=
      (continuous_fst.const_mul c).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [integral_planarSquare_eq_iterated hL.le (fun x _ ↦ c * x) hintF]
    have hinner : ∀ x : ℝ, ∫ _y in y₀..(y₀ + L), c * x = (L * c) * x := fun x ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, integral_id_shift]
    field_simp [hL.ne', hc.ne']
  · change ((cellWeight volume (planarSquare x₀ y₀ L) (fun _ ↦ c))⁻¹ •
        ∫ z in planarSquare x₀ y₀ L, c • z ∂volume) 1 = y₀ + L / 2
    rw [hw, PiLp.smul_apply, smul_eq_mul]
    have hcoord : (∫ z in planarSquare x₀ y₀ L, c • z ∂volume) 1 =
        ∫ z in planarSquare x₀ y₀ L, c * z 1 ∂volume := by
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).integral_comp_comm hint_vec
      simpa [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using hcomm.symm
    rw [hcoord]
    have hintF : IntegrableOn (fun p : ℝ × ℝ ↦ c * p.2)
        (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L)) volume :=
      (continuous_snd.const_mul c).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [integral_planarSquare_eq_iterated hL.le (fun _ y ↦ c * y) hintF]
    have hsub : x₀ + L - x₀ = L := by ring
    rw [intervalIntegral.integral_const, hsub, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_id_shift]
    field_simp [hL.ne', hc.ne']

/-- Moment of inertia of `planarSquare x₀ y₀ L` under positive constant density `c` is
`c * L ^ 4 / 6`. -/
private theorem cellMomentOfInertia_planarSquare_const {x₀ y₀ L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    cellMomentOfInertia volume (planarSquare x₀ y₀ L) (fun _ ↦ c) = c * L ^ 4 / 6 := by
  dsimp [cellMomentOfInertia]
  rw [cellCenterOfMass_planarSquare_const hL hc]
  simp_rw [norm_sub_pt2_sq]
  have hintF : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 - (x₀ + L / 2)) ^ 2 + (p.2 - (y₀ + L / 2)) ^ 2) * c)
      (Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L)) volume :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ((p.1 - (x₀ + L / 2)) ^ 2 + (p.2 - (y₀ + L / 2)) ^ 2) * c).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_planarSquare_eq_iterated hL.le
    (fun x y ↦ ((x - (x₀ + L / 2)) ^ 2 + (y - (y₀ + L / 2)) ^ 2) * c) hintF]
  have hinner : ∀ x : ℝ,
      ∫ y in y₀..(y₀ + L), ((x - (x₀ + L / 2)) ^ 2 + (y - (y₀ + L / 2)) ^ 2) * c =
        c * L * (x - (x₀ + L / 2)) ^ 2 + c * (L ^ 3 / 12) := fun x ↦ by
    have hcy : Continuous (fun y : ℝ ↦ (y - (y₀ + L / 2)) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const (hcy.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_sq_centered]
    ring
  simp_rw [hinner]
  have hcx : Continuous (fun x : ℝ ↦ c * L * (x - (x₀ + L / 2)) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_add (hcx.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_sq_centered, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- 1D piecewise-quadratic nearest-quarter-point distance squared on `[0, L]`. -/
private noncomputable def splitSq (L t : ℝ) : ℝ :=
  if t ≤ L / 2 then (t - L / 4) ^ 2 else (t - 3 * L / 4) ^ 2

private theorem continuous_splitSq {L : ℝ} (hL : 0 ≤ L) : Continuous (splitSq L) := by
  have heq : splitSq L = fun t ↦ min ((t - L / 4) ^ 2) ((t - 3 * L / 4) ^ 2) := by
    funext t
    dsimp [splitSq]
    split_ifs with h
    · exact (min_eq_left (by nlinarith)).symm
    · exact (min_eq_right (by nlinarith)).symm
  rw [heq]
  fun_prop

/-- 1D split-square integral: `∫ x in 0..L, splitSq L x = L ^ 3 / 48`. -/
private theorem integral_split_sq {L : ℝ} (hL : 0 ≤ L) :
    ∫ x in (0 : ℝ)..L, splitSq L x = L ^ 3 / 48 := by
  have hg_cont : Continuous (splitSq L) := continuous_splitSq hL
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 (L / 2))
    (hg_cont.intervalIntegrable (μ := volume) (L / 2) L)).symm
  have hleft : ∫ x in (0 : ℝ)..(L / 2), splitSq L x = L ^ 3 / 96 := by
    have hcongr : ∫ x in (0 : ℝ)..(L / 2), splitSq L x =
      ∫ x in (0 : ℝ)..(L / 2), (x - L / 4) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp [splitSq, hx.2]
    rw [hcongr]
    have h := integral_sq_centered 0 (L / 2)
    rw [show (0 + L / 2 : ℝ) = L / 2 by ring, show (0 + L / 2 / 2 : ℝ) = L / 4 by ring] at h
    rw [h]
    ring
  have hright : ∫ x in (L / 2)..L, splitSq L x = L ^ 3 / 96 := by
    have hcongr : ∫ x in (L / 2)..L, splitSq L x = ∫ x in (L / 2)..L, (x - 3 * L / 4) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hgt : ¬ x ≤ L / 2 := not_le.mpr hx.1
      simp [splitSq, hgt]
    rw [hcongr]
    have hL2 : L / 2 + L / 2 = L := by ring
    have hmid : L / 2 + (L / 2) / 2 = 3 * L / 4 := by ring
    have h := integral_sq_centered (L / 2) (L / 2)
    rw [hL2, hmid] at h
    linarith [show (L / 2) ^ 3 / 12 = L ^ 3 / 96 by ring]
  linarith

/-- Coverage cost on `planarBox L` (`φ = 1 / L²`) for `C = ![pt2 (L/4) (L/2), pt2 (3L/4) (L/2)]`
equals `5 L² / 48`. -/
private theorem sensorCoverageCost_planarBox_split2 {L : ℝ} (hL : 0 < L) :
    let C : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (L / 4) (L / 2), pt2 (3 * L / 4) (L / 2)]
    sensorCoverageCost volume (planarBox L) (fun _ ↦ 1 / L ^ 2) C = 5 * L ^ 2 / 48 := by
  intro C
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      pointDistSq z C = splitSq L (z 0) + (z 1 - L / 2) ^ 2 := fun z ↦ by
    have hd0 : ‖z - C 0‖ ^ 2 = (z 0 - L / 4) ^ 2 + (z 1 - L / 2) ^ 2 := by
      simpa [C] using norm_sub_pt2_sq z (L / 4) (L / 2)
    have hd1 : ‖z - C 1‖ ^ 2 = (z 0 - 3 * L / 4) ^ 2 + (z 1 - L / 2) ^ 2 := by
      simpa [C] using norm_sub_pt2_sq z (3 * L / 4) (L / 2)
    dsimp [splitSq]
    apply le_antisymm
    · split_ifs with hz
      · exact (pointDistSq_le z C 0).trans (le_of_eq hd0)
      · exact (pointDistSq_le z C 1).trans (le_of_eq hd1)
    · obtain ⟨j, hj⟩ := exists_eq_pointDistSq z C
      rw [hj]
      have hjc : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hjc with rfl | rfl
      · rw [hd0]; split_ifs with hz <;> nlinarith
      · rw [hd1]; split_ifs with hz <;> nlinarith
  have hcont_pt : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ pointDistSq z C * (1 / L ^ 2))
    := by
    simp_rw [hpt]
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact ((((continuous_splitSq hL.le).comp hc0).add ((hc1.sub continuous_const).pow 2)).mul
      continuous_const)
  rw [sensorCoverageCost_eq_integral_pointDistSq (measurableSet_planarBox L) C
    (integrableOn_planarSquare_of_continuous hcont_pt)]
  simp_rw [hpt]
  have hcontF : Continuous (fun p : ℝ × ℝ ↦ (splitSq L p.1 + (p.2 - L / 2) ^ 2) * (1 / L ^ 2)) :=
    ((((continuous_splitSq hL.le).comp continuous_fst).add
      ((continuous_snd.sub continuous_const).pow 2)).mul continuous_const)
  have hintF := hcontF.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc 0 (0 + L) ×ˢ Set.Icc 0 (0 + L)))
  rw [planarBox, integral_planarSquare_eq_iterated hL.le
    (fun x y ↦ (splitSq L x + (y - L / 2) ^ 2) * (1 / L ^ 2)) hintF, zero_add]
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..L, (splitSq L x + (y - L / 2) ^ 2) * (1 / L ^ 2) =
        (1 / L) * splitSq L x + L / 12 := fun x ↦ by
    have hcy : Continuous (fun y : ℝ ↦ (y - L / 2) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const (hcy.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      show ∫ y in (0 : ℝ)..L, (y - L / 2) ^ 2 = L ^ 3 / 12 by
        simpa [zero_add] using integral_sq_centered 0 L]
    field_simp [hL.ne']
    ring
  simp_rw [hinner]
  have hmul_cont : Continuous (fun x : ℝ ↦ (1 / L) * splitSq L x) :=
    continuous_const.mul (continuous_splitSq hL.le)
  rw [intervalIntegral.integral_add (hmul_cont.intervalIntegrable 0 L) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_split_sq hL.le,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hL.ne']
  ring

/-- Coverage cost on `planarBox L` (`φ = 1 / L²`) for the 4-sensor 2×2 sub-grid
`C = ![pt2 (L/4) (L/4), pt2 (L/4) (3L/4), pt2 (3L/4) (L/4), pt2 (3L/4) (3L/4)]`
equals `L² / 24`. -/
private theorem sensorCoverageCost_planarBox_split4 {L : ℝ} (hL : 0 < L) :
    let C : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![pt2 (L / 4) (L / 4), pt2 (L / 4) (3 * L / 4),
        pt2 (3 * L / 4) (L / 4), pt2 (3 * L / 4) (3 * L / 4)]
    sensorCoverageCost volume (planarBox L) (fun _ ↦ 1 / L ^ 2) C = L ^ 2 / 24 := by
  intro C
  have hg_cont : Continuous (splitSq L) := continuous_splitSq hL.le
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      pointDistSq z C = splitSq L (z 0) + splitSq L (z 1) := fun z ↦ by
    have hd0 : ‖z - C 0‖ ^ 2 = (z 0 - L / 4) ^ 2 + (z 1 - L / 4) ^ 2 := by
      simpa [C] using norm_sub_pt2_sq z (L / 4) (L / 4)
    have hd1 : ‖z - C 1‖ ^ 2 = (z 0 - L / 4) ^ 2 + (z 1 - 3 * L / 4) ^ 2 := by
      simpa [C] using norm_sub_pt2_sq z (L / 4) (3 * L / 4)
    have hd2 : ‖z - C 2‖ ^ 2 = (z 0 - 3 * L / 4) ^ 2 + (z 1 - L / 4) ^ 2 := by
      simpa [C] using norm_sub_pt2_sq z (3 * L / 4) (L / 4)
    have hd3 : ‖z - C 3‖ ^ 2 = (z 0 - 3 * L / 4) ^ 2 + (z 1 - 3 * L / 4) ^ 2 := by
      simpa [C] using norm_sub_pt2_sq z (3 * L / 4) (3 * L / 4)
    dsimp [splitSq]
    apply le_antisymm
    · by_cases hx : z 0 ≤ L / 2 <;> by_cases hy : z 1 ≤ L / 2
      · simp only [hx, hy, ↓reduceIte]
        exact (pointDistSq_le z C 0).trans (le_of_eq hd0)
      · simp only [hx, hy, ↓reduceIte]
        exact (pointDistSq_le z C 1).trans (le_of_eq hd1)
      · simp only [hx, hy, ↓reduceIte]
        exact (pointDistSq_le z C 2).trans (le_of_eq hd2)
      · simp only [hx, hy, ↓reduceIte]
        exact (pointDistSq_le z C 3).trans (le_of_eq hd3)
    · obtain ⟨j, hj⟩ := exists_eq_pointDistSq z C
      rw [hj]
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hjc with rfl | rfl | rfl | rfl
      · rw [hd0]; split_ifs <;> nlinarith
      · rw [hd1]; split_ifs <;> nlinarith
      · rw [hd2]; split_ifs <;> nlinarith
      · rw [hd3]; split_ifs <;> nlinarith
  have hcont_pt : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ pointDistSq z C * (1 / L ^ 2))
    := by
    simp_rw [hpt]
    have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (((hg_cont.comp hc0).add (hg_cont.comp hc1)).mul continuous_const)
  rw [sensorCoverageCost_eq_integral_pointDistSq (measurableSet_planarBox L) C
    (integrableOn_planarSquare_of_continuous hcont_pt)]
  simp_rw [hpt]
  have hcontF : Continuous (fun p : ℝ × ℝ ↦ (splitSq L p.1 + splitSq L p.2) * (1 / L ^ 2)) :=
    (((hg_cont.comp continuous_fst).add (hg_cont.comp continuous_snd)).mul continuous_const)
  have hintF := hcontF.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc 0 (0 + L) ×ˢ Set.Icc 0 (0 + L)))
  rw [planarBox, integral_planarSquare_eq_iterated hL.le
    (fun x y ↦ (splitSq L x + splitSq L y) * (1 / L ^ 2)) hintF, zero_add]
  have hinner : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..L, (splitSq L x + splitSq L y) * (1 / L ^ 2) =
        (1 / L) * splitSq L x + L / 48 := fun x ↦ by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const (hg_cont.intervalIntegrable 0 L),
      intervalIntegral.integral_const, smul_eq_mul, integral_split_sq hL.le]
    field_simp [hL.ne']
    ring
  simp_rw [hinner]
  have hmul_cont : Continuous (fun x : ℝ ↦ (1 / L) * splitSq L x) := continuous_const.mul hg_cont
  rw [intervalIntegral.integral_add (hmul_cont.intervalIntegrable 0 L) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_split_sq hL.le,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hL.ne']
  ring

/-- Coverage cost on `planarBox L` (`φ = 1 / L²`) when all `k` sensors coincide at the center of
mass `pt2 (L/2) (L/2)` equals `L² / 6`. -/
private theorem sensorCoverageCost_planarBox_center {L : ℝ} (hL : 0 < L)
    (k : ℕ) [NeZero k] :
    sensorCoverageCost volume (planarBox L) (fun _ ↦ 1 / L ^ 2)
      (fun _ : Fin k ↦ pt2 (L / 2) (L / 2)) = L ^ 2 / 6 := by
  let C : Fin k → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pt2 (L / 2) (L / 2)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      pointDistSq z C = ‖z - pt2 (L / 2) (L / 2)‖ ^ 2 := fun z ↦ by
    apply le_antisymm
    · exact pointDistSq_le z C ⟨0, NeZero.pos k⟩
    · obtain ⟨j, hj⟩ := exists_eq_pointDistSq z C
      rw [hj]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ pointDistSq z C * (1 / L ^ 2)) := by
    simp_rw [hpt]
    exact (((continuous_id.sub continuous_const).norm.pow 2).mul continuous_const)
  rw [sensorCoverageCost_eq_integral_pointDistSq (measurableSet_planarBox L) C
    (integrableOn_planarSquare_of_continuous hcont)]
  simp_rw [hpt]
  have hcm := cellCenterOfMass_planarSquare_const (x₀ := 0) (y₀ := 0) hL
    (by positivity : (0 : ℝ) < 1 / L ^ 2)
  have hJ := cellMomentOfInertia_planarSquare_const (x₀ := 0) (y₀ := 0) hL
    (by positivity : (0 : ℝ) < 1 / L ^ 2)
  dsimp [cellMomentOfInertia, planarBox] at hJ ⊢
  rw [hcm, zero_add] at hJ
  rw [hJ]
  field_simp [hL.ne']

end PlanarBoxComputations

section SensorCounterexamplesAndWitness

/-- **Case-1 Counterexample to the literal equality in Theorem `thm:deshpande`**
(`main.tex:1027-1029`): on the convex unit square `Z = [0, 1]²` with uniform normalized density
`φ ≡ 1`, single cell `G₀ = Z`, and `k = 2` sensors `C = ((1/4, 1/2), (3/4, 1/2))`,
`H(C) = 5 / 48 < 11 / 48 = Δ^w(X, C) + J_{G₀|x₀}`. -/
theorem counterexample_deshpande_strict_ineq :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : Fin 1 → Set (EuclideanSpace ℝ (Fin 2))) (C : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Convex ℝ Z ∧
      MeasurableSet Z ∧
      (∀ z, 0 ≤ φ z) ∧
      ∫ z in Z, φ z ∂volume = 1 ∧
      (⋃ i : Fin 1, G i) = Z ∧
      let x := fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ
      sensorCoverageCost volume Z φ C = 5 / 48 ∧
      weightedCost (gridPoints x) (gridWeight volume G φ x) C +
        ∑ i : Fin 1, cellMomentOfInertia volume (G i) φ = 11 / 48 ∧
      sensorCoverageCost volume Z φ C <
        weightedCost (gridPoints x) (gridWeight volume G φ x) C +
          ∑ i : Fin 1, cellMomentOfInertia volume (G i) φ := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := planarBox 1
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let G : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Z
  let C : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (1 / 4) (1 / 2), pt2 (3 / 4) (1 / 2)]
  have hφ_eq : φ = fun _ ↦ 1 / (1 : ℝ) ^ 2 := by funext _; norm_num [φ]
  have hW : cellWeight volume Z φ = 1 := by
    simpa [Z, planarBox] using cellWeight_planarSquare_const (x₀ := 0) (y₀ := 0) (L := 1)
      zero_le_one 1
  have hx0 : cellCenterOfMass volume Z φ = pt2 (1 / 2) (1 / 2) := by
    simpa [Z, planarBox] using cellCenterOfMass_planarSquare_const (x₀ := 0) (y₀ := 0)
      (L := 1) (c := 1) zero_lt_one zero_lt_one
  have hJ : cellMomentOfInertia volume Z φ = 1 / 6 := by
    simpa [Z, planarBox] using cellMomentOfInertia_planarSquare_const (x₀ := 0) (y₀ := 0)
      (L := 1) (c := 1) zero_lt_one zero_lt_one
  have hH : sensorCoverageCost volume Z φ C = 5 / 48 := by
    rw [hφ_eq]
    simpa [Z, C] using sensorCoverageCost_planarBox_split2 (L := 1) zero_lt_one
  have hdist : pointDistSq (pt2 (1 / 2) (1 / 2)) C = 1 / 16 := by
    have hd0 : ‖pt2 (1 / 2) (1 / 2) - C 0‖ ^ 2 = 1 / 16 := by
      have := norm_sub_pt2_sq (pt2 (1 / 2) (1 / 2)) (1 / 4) (1 / 2)
      simp only [pt2_zero, pt2_one] at this
      change ‖pt2 (1 / 2) (1 / 2) - pt2 (1 / 4) (1 / 2)‖ ^ 2 = 1 / 16
      linarith
    have hd1 : ‖pt2 (1 / 2) (1 / 2) - C 1‖ ^ 2 = 1 / 16 := by
      have := norm_sub_pt2_sq (pt2 (1 / 2) (1 / 2)) (3 / 4) (1 / 2)
      simp only [pt2_zero, pt2_one] at this
      change ‖pt2 (1 / 2) (1 / 2) - pt2 (3 / 4) (1 / 2)‖ ^ 2 = 1 / 16
      linarith
    apply le_antisymm
    · exact (pointDistSq_le _ C 0).trans (le_of_eq hd0)
    · obtain ⟨j, hj⟩ := exists_eq_pointDistSq (pt2 (1 / 2) (1 / 2)) C
      rw [hj]
      fin_cases j
      · exact le_of_eq hd0.symm
      · exact le_of_eq hd1.symm
  refine ⟨Z, φ, G, C, convex_planarBox 1, measurableSet_planarBox 1, fun _ ↦ zero_le_one, hW,
    Set.iUnion_const Z, hH, ?_, ?_⟩
  · rw [weightedCost_gridPoints, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp [G]
    rw [hW, hx0, hdist, hJ]
    norm_num
  · rw [hH, weightedCost_gridPoints, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp [G]
    rw [hW, hx0, hdist, hJ]
    norm_num

/-- **Case-2 Refutation of Theorems `thm:ptassensor` (`main.tex:653-656`) and `thm:mainptassensor`
(`main.tex:1039-1042`)**:
For every `ε ∈ (0, 1)` and every sample size `M ≥ 1`, consider the convex square
`Z = [0, ε / 2]² ⊂ [0, ε]²` with uniform normalized density `φ ≡ 4 / ε²`, discretized by the
`ε × ε` grid into the single cell `G₀ = Z` (weight `w₀ = 1 ≥ 1`, center of mass
`x₀ = (ε / 4, ε / 4)`), with `k = 4` sensors. Every Algorithm-1 candidate 4-tuple `C` — and indeed
every exact minimizer of `Δ^w(X, C)` — places all sensors at `x₀` (or incurs strictly worse cost),
achieving `H(C) = ε² / 24`, whereas `H(C^o) ≤ ε² / 96`, violating `H(C) ≤ (1 + ε) H(C^o)`. -/
theorem refutation_thm_ptassensor {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {M : ℕ} (hM : 1 ≤ M) :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : Fin 1 → Set (EuclideanSpace ℝ (Fin 2))),
      Convex ℝ Z ∧
      MeasurableSet Z ∧
      Z ⊆ planarBox ε ∧
      (∀ z, 0 ≤ φ z) ∧
      ∫ z in Z, φ z ∂volume = 1 ∧
      (⋃ i : Fin 1, G i) = Z ∧
      let x := fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ
      let X := gridPoints x
      let wX := gridWeight volume G φ x
      (∀ p ∈ X, (1 : ℝ) ≤ wX p) ∧
      (∀ C : Fin 4 → EuclideanSpace ℝ (Fin 2),
        (∀ j : Fin 4, Alg1CandidateCenter X wX M (C j)) →
          weightedCost X wX C = optWeightedCost X wX 4 ∧
          (1 + ε) * optSensorCoverageCost volume Z φ 4 < sensorCoverageCost volume Z φ C) := by
  set L : ℝ := ε / 2
  have hL : 0 < L := by dsimp [L]; positivity
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := planarBox L
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / L ^ 2
  let G : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Z
  have hZsub : Z ⊆ planarBox ε := by
    intro z hz
    simp only [Z, planarBox, planarSquare, Set.mem_preimage, Set.mem_prod, e2_apply,
      Set.mem_Icc, zero_add] at hz ⊢
    exact ⟨⟨hz.1.1, by dsimp [L] at hz; linarith⟩, ⟨hz.2.1, by dsimp [L] at hz; linarith⟩⟩
  have hφ_nn : ∀ z, 0 ≤ φ z := fun _ ↦ by dsimp [φ]; positivity
  have hW : cellWeight volume Z φ = 1 := by
    have h := cellWeight_planarSquare_const (x₀ := 0) (y₀ := 0) hL.le (1 / L ^ 2)
    dsimp [Z, planarBox, φ] at h ⊢
    rw [h]
    field_simp [hL.ne']
  have hx0 : cellCenterOfMass volume Z φ = pt2 (L / 2) (L / 2) := by
    simpa [Z, planarBox, φ] using cellCenterOfMass_planarSquare_const (x₀ := 0) (y₀ := 0) hL
      (by positivity : (0 : ℝ) < 1 / L ^ 2)
  refine ⟨Z, φ, G, convex_planarBox L, measurableSet_planarBox L, hZsub, hφ_nn, hW,
    Set.iUnion_const Z, ?_, ?_⟩
  · intro p hp
    have hpeq : p = pt2 (L / 2) (L / 2) := by
      simp only [gridPoints, Finset.mem_image, Finset.mem_univ, true_and] at hp
      obtain ⟨i, rfl⟩ := hp
      fin_cases i
      exact hx0
    subst hpeq
    dsimp [gridWeight]
    rw [Finset.sum_filter, Fin.sum_univ_one]
    simp [G, hx0, hW]
  · intro C hC
    have hXeq : gridPoints (fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ) =
        {pt2 (L / 2) (L / 2)} := by
      ext p
      simp only [gridPoints, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.exists_fin_one]
      exact ⟨fun h ↦ by rw [← h]; exact hx0, fun h ↦ by rw [h]; exact hx0⟩
    have hwX_x0 : gridWeight volume G φ (fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ)
        (pt2 (L / 2) (L / 2)) = 1 := by
      dsimp [gridWeight]
      rw [Finset.sum_filter, Fin.sum_univ_one]
      simp [G, hx0, hW]
    have hC_const : ∀ j : Fin 4, C j = pt2 (L / 2) (L / 2) := fun j ↦ by
      obtain ⟨T, hTj⟩ := (alg1CandidateCenter_iff _ _ M (C j)).mp (hC j)
      rw [hTj]
      have hTval : ∀ t : Fin M, (T t : EuclideanSpace ℝ (Fin 2)) = pt2 (L / 2) (L / 2) :=
        fun t ↦ Finset.mem_singleton.mp (hXeq ▸ (T t).2)
      rw [weightedTupleCentroid_eq_smul_sum]
      simp_rw [hTval, hwX_x0, one_smul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, inv_mul_cancel₀ hMne, one_smul]
    have hCeq : C = fun _ : Fin 4 ↦ pt2 (L / 2) (L / 2) := funext hC_const
    constructor
    · have hwnn : ∀ p ∈ gridPoints (fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ),
          0 ≤ gridWeight volume G φ (fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ) p :=
        fun p _ ↦ gridWeight_nonneg (fun i ↦ by dsimp [G]; linarith [hW]) p
      have hzero : weightedCost (gridPoints (fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ))
          (gridWeight volume G φ (fun i : Fin 1 ↦ cellCenterOfMass volume (G i) φ)) C = 0 := by
        rw [weightedCost_gridPoints, Fin.sum_univ_one]
        dsimp [G]
        rw [hx0, hCeq]
        have hd : pointDistSq (pt2 (L / 2) (L / 2)) (fun _ : Fin 4 ↦ pt2 (L / 2) (L / 2)) = 0 := by
          apply le_antisymm
          · exact (pointDistSq_le _ _ 0).trans (by simp)
          · exact pointDistSq_nonneg _ _
        rw [hd, mul_zero]
      apply le_antisymm
      · rw [hzero]; exact optWeightedCost_nonneg hwnn 4
      · exact optWeightedCost_le hwnn C
    · have hHC : sensorCoverageCost volume Z φ C = L ^ 2 / 6 := by
        rw [hCeq]
        exact sensorCoverageCost_planarBox_center hL 4
      have hopt_le : optSensorCoverageCost volume Z φ 4 ≤ L ^ 2 / 24 := by
        have h4 := sensorCoverageCost_planarBox_split4 hL
        exact (optSensorCoverageCost_le hφ_nn _).trans (le_of_eq h4)
      rw [hHC]
      have hL2pos : 0 < L ^ 2 := sq_pos_of_pos hL
      nlinarith

/-- Non-vacuity witness for `sensorCoverage_ptas_repaired`: on `Z = [0, 1]²` with `φ ≡ 1`,
`k = 1`, `ε = 1`, the `6 × 6` uniform grid (`n = 36` cells) satisfies every hypothesis of
`sensorCoverage_ptas_repaired`, including `∑_i J_{G_i|x_i} = 1 / 216 = (1² / 36) * H(C^o)`. -/
theorem sensorCoverage_ptas_repaired_nonvacuous :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : Fin 36 → Set (EuclideanSpace ℝ (Fin 2))),
      Convex ℝ Z ∧
      MeasurableSet Z ∧
      (∀ i : Fin 36, MeasurableSet (G i)) ∧
      Pairwise (Disjoint on G) ∧
      (⋃ i : Fin 36, G i) = Z ∧
      (∀ z, 0 ≤ φ z) ∧
      ∫ z in Z, φ z ∂volume = 1 ∧
      (∀ i : Fin 36, 0 < cellWeight volume (G i) φ) ∧
      ∑ i : Fin 36, cellMomentOfInertia volume (G i) φ ≤
        ((1 : ℝ) ^ 2 / 36) * optSensorCoverageCost volume Z φ 1 := by
  -- Use half-open 6×6 cells on [0, 1)² so the cells are genuinely pairwise disjoint!
  let halfCell (a b : Fin 6) : Set (EuclideanSpace ℝ (Fin 2)) :=
    e2 ⁻¹' (Set.Ico ((a.1 : ℝ) / 6) (((a.1 : ℝ) + 1) / 6) ×ˢ
      Set.Ico ((b.1 : ℝ) / 6) (((b.1 : ℝ) + 1) / 6))
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := e2 ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let e36 : Fin 36 ≃ Fin 6 × Fin 6 := (@finProdFinEquiv 6 6).symm
  let G : Fin 36 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ halfCell (e36 i).1 (e36 i).2
  have hZ_conv : Convex ℝ Z := by
    intro z hz w hw a b ha hb hab
    simp only [Z, Set.mem_preimage, Set.mem_prod, e2_apply, Set.mem_Ico] at hz hw ⊢
    have hlt : ∀ u v : ℝ, u < 1 → v < 1 → a * u + b * v < 1 := fun u v hu hv ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · nlinarith
      · have h1 : a * u < a * 1 := mul_lt_mul_of_pos_left hu ha'
        have h2 : b * v ≤ b * 1 := mul_le_mul_of_nonneg_left hv.le hb
        linarith
    exact ⟨⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith,
        by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact hlt _ _ hz.1.2 hw.1.2⟩,
      ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith,
        by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact hlt _ _ hz.2.2 hw.2.2⟩⟩
  have hZ_meas : MeasurableSet Z :=
    (measurableSet_Ico.prod measurableSet_Ico).preimage e2.measurable
  have hG_meas : ∀ i : Fin 36, MeasurableSet (G i) := fun _ ↦
    (measurableSet_Ico.prod measurableSet_Ico).preimage e2.measurable
  have hIco_disj : ∀ (a a' : Fin 6), a ≠ a' →
      Disjoint (Set.Ico ((a.1 : ℝ) / 6) (((a.1 : ℝ) + 1) / 6))
        (Set.Ico ((a'.1 : ℝ) / 6) (((a'.1 : ℝ) + 1) / 6)) := by
    intro a a' hne
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hlt : a.1 < a'.1 ∨ a'.1 < a.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt with h | h
    · have : (a.1 : ℝ) + 1 ≤ a'.1 := by exact_mod_cast h
      linarith [ht1.2, ht2.1]
    · have : (a'.1 : ℝ) + 1 ≤ a.1 := by exact_mod_cast h
      linarith [ht1.1, ht2.2]
  have hG_disj : Pairwise (Disjoint on G) := by
    intro i j hij
    have hne : e36 i ≠ e36 j := e36.injective.ne hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hzi hzj
    simp only [G, halfCell, Set.mem_preimage, Set.mem_prod, e2_apply] at hzi hzj
    by_cases h1 : (e36 i).1 = (e36 j).1
    · have h2 : (e36 i).2 ≠ (e36 j).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (hIco_disj _ _ h2) hzi.2 hzj.2
    · exact Set.disjoint_left.mp (hIco_disj _ _ h1) hzi.1 hzj.1
  have hIco_union : ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ↔
      ∃ a : Fin 6, t ∈ Set.Ico ((a.1 : ℝ) / 6) (((a.1 : ℝ) + 1) / 6) := fun t ↦ by
    constructor
    · intro ⟨ht0, ht1⟩
      have hfl : 0 ≤ Int.floor (6 * t) ∧ Int.floor (6 * t) < 6 :=
        ⟨Int.floor_nonneg.mpr (by linarith), Int.floor_lt.mpr (by push_cast; linarith)⟩
      let n : ℕ := (Int.floor (6 * t)).toNat
      have hn6 : n < 6 := by omega
      have hcast : (n : ℝ) = (Int.floor (6 * t) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl.1
      refine ⟨⟨n, hn6⟩, ?_, ?_⟩
      · have := Int.floor_le (6 * t)
        linarith
      · have := Int.lt_floor_add_one (6 * t)
        linarith
    · rintro ⟨a, ha1, ha2⟩
      have ha6 : (a.1 : ℝ) + 1 ≤ 6 := by exact_mod_cast a.2
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) a.1], by linarith⟩
  have hG_union : (⋃ i : Fin 36, G i) = Z := by
    ext z
    simp only [Set.mem_iUnion, G, halfCell, Z, Set.mem_preimage, Set.mem_prod, e2_apply]
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨(hIco_union (z 0)).mpr ⟨(e36 i).1, h1⟩, (hIco_union (z 1)).mpr ⟨(e36 i).2, h2⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha⟩ := (hIco_union (z 0)).mp h1
      obtain ⟨b, hb⟩ := (hIco_union (z 1)).mp h2
      refine ⟨e36.symm (a, b), ?_⟩
      simp [ha, hb]
  -- Each half-open cell agrees a.e. with the closed planarSquare, so weight & inertia match!
  have hcell_ae : ∀ a b : Fin 6,
      (halfCell a b : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
        planarSquare ((a.1 : ℝ) / 6) ((b.1 : ℝ) / 6) (1 / 6) := fun a b ↦ by
    have hIco_ae : ∀ u : ℝ, (Set.Ico u (u + 1 / 6) : Set ℝ) =ᵐ[volume] Set.Icc u (u + 1 / 6) :=
      fun u ↦ MeasureTheory.Ico_ae_eq_Icc
    have hprod_ae :
        (Set.Ico ((a.1 : ℝ) / 6) (((a.1 : ℝ) + 1) / 6) ×ˢ
            Set.Ico ((b.1 : ℝ) / 6) (((b.1 : ℝ) + 1) / 6) : Set (ℝ × ℝ)) =ᵐ[volume]
          Set.Icc ((a.1 : ℝ) / 6) ((a.1 : ℝ) / 6 + 1 / 6) ×ˢ
            Set.Icc ((b.1 : ℝ) / 6) ((b.1 : ℝ) / 6 + 1 / 6) := by
      have ha_eq : (((a.1 : ℝ) + 1) / 6) = (a.1 : ℝ) / 6 + 1 / 6 := by ring
      have hb_eq : (((b.1 : ℝ) + 1) / 6) = (b.1 : ℝ) / 6 + 1 / 6 := by ring
      rw [ha_eq, hb_eq, MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.Measure.set_prod_ae_eq (hIco_ae _) (hIco_ae _)
    exact volume_preserving_e2.quasiMeasurePreserving.tendsto_ae.eventually hprod_ae
  have hZ_ae : (Z : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] planarBox 1 := by
    have hprod_ae :
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
          Set.Icc (0 : ℝ) (0 + 1) ×ˢ Set.Icc (0 : ℝ) (0 + 1) := by
      rw [zero_add, MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.Measure.set_prod_ae_eq MeasureTheory.Ico_ae_eq_Icc
        MeasureTheory.Ico_ae_eq_Icc
    exact volume_preserving_e2.quasiMeasurePreserving.tendsto_ae.eventually hprod_ae
  have hZ_int : ∫ z in Z, φ z ∂volume = 1 := by
    rw [MeasureTheory.setIntegral_congr_set hZ_ae]
    have h := cellWeight_planarSquare_const (x₀ := 0) (y₀ := 0) (L := 1) zero_le_one 1
    dsimp [cellWeight] at h
    simpa [planarBox, φ] using h
  have hGi_w : ∀ i : Fin 36, cellWeight volume (G i) φ = 1 / 36 := fun i ↦ by
    dsimp [cellWeight, G]
    rw [MeasureTheory.setIntegral_congr_set (hcell_ae (e36 i).1 (e36 i).2)]
    have h := cellWeight_planarSquare_const (x₀ := ((e36 i).1.1 : ℝ) / 6)
      (y₀ := ((e36 i).2.1 : ℝ) / 6) (L := 1 / 6) (by norm_num) 1
    dsimp [cellWeight] at h
    rw [h]
    norm_num
  have hGi_J : ∀ i : Fin 36, cellMomentOfInertia volume (G i) φ = 1 / (6 * 1296) := fun i ↦ by
    have hcm_eq : cellCenterOfMass volume (G i) φ =
        cellCenterOfMass volume
          (planarSquare (((e36 i).1.1 : ℝ) / 6) (((e36 i).2.1 : ℝ) / 6) (1 / 6)) φ := by
      dsimp [cellCenterOfMass, cellWeight, G]
      rw [MeasureTheory.setIntegral_congr_set (hcell_ae (e36 i).1 (e36 i).2),
        MeasureTheory.setIntegral_congr_set (hcell_ae (e36 i).1 (e36 i).2)]
    dsimp [cellMomentOfInertia, G]
    rw [hcm_eq, MeasureTheory.setIntegral_congr_set (hcell_ae (e36 i).1 (e36 i).2)]
    have h := cellMomentOfInertia_planarSquare_const (x₀ := ((e36 i).1.1 : ℝ) / 6)
      (y₀ := ((e36 i).2.1 : ℝ) / 6) (L := 1 / 6) (c := 1) (by norm_num) zero_lt_one
    dsimp [cellMomentOfInertia] at h
    rw [h]
    norm_num
  have hopt1 : (1 / 6 : ℝ) ≤ optSensorCoverageCost volume Z φ 1 := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨C, rfl⟩
    have hV0 : sensorVoronoiCell Z C 0 = Z := by
      ext z
      simp only [sensorVoronoiCell, Set.mem_ofPred_eq, Fin.forall_fin_one, le_rfl,
        lt_self_iff_false, IsEmpty.forall_iff, and_true]
    dsimp [sensorCoverageCost]
    rw [Fin.sum_univ_one, hV0, MeasureTheory.setIntegral_congr_set hZ_ae]
    have hcomp : IsCompact (planarBox 1) := isCompact_planarSquare 0 0 1
    have hW1 : cellWeight volume (planarBox 1) φ = 1 := by
      simpa [planarBox, φ] using cellWeight_planarSquare_const (x₀ := 0) (y₀ := 0) (L := 1)
        zero_le_one 1
    have hpar := integral_dist_sq_eq_inertia_add (μ := volume) (G := planarBox 1) (φ := φ)
      (by rw [hW1]; norm_num)
      (continuous_const.continuousOn.integrableOn_compact hcomp)
      ((continuous_id.const_smul (1 : ℝ)).continuousOn.integrableOn_compact hcomp)
      ((((continuous_id.sub continuous_const).norm.pow 2).mul
        continuous_const).continuousOn.integrableOn_compact hcomp) (C 0)
    have hJ1 : cellMomentOfInertia volume (planarBox 1) φ = 1 / 6 := by
      simpa [planarBox, φ] using cellMomentOfInertia_planarSquare_const (x₀ := 0) (y₀ := 0)
        (L := 1) (c := 1) zero_lt_one zero_lt_one
    rw [hpar, hJ1, hW1]
    linarith [sq_nonneg ‖cellCenterOfMass volume (planarBox 1) φ - C 0‖]
  refine ⟨Z, φ, G, hZ_conv, hZ_meas, hG_meas, hG_disj, hG_union, fun _ ↦ zero_le_one, hZ_int,
    fun i ↦ by rw [hGi_w i]; norm_num, ?_⟩
  simp_rw [hGi_J]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end SensorCounterexamplesAndWitness

end Papers.arxiv_2508_06460
