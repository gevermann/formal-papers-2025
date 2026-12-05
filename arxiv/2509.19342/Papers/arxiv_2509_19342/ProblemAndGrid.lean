module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Qin, Ye Xue, Qi Yan, Shutao Zhang,
   Bingsheng Peng, Tsung-Hui Chang, "A Measurement Report Data-Driven Framework for Localized
   Statistical Channel Modeling", arXiv:2509.19342 (v1), https://arxiv.org/abs/2509.19342v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SparseRecovery.Basic
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Joint Problem Formulations, Evaluation Metrics, and Grid Construction Subproblem

This module formalizes Section III-A (single-grid sparse recovery), Section III-B (MR localization
objective and minimizer set, joint clustering and sparse recovery problem, RSRP MAE evaluation
metrics), Section IV-B.1 (grid construction subproblem, location centroid optimality, masked valid
beam distance, and nearest-neighbor grid assignment), and Section V-C/D (dB-domain conversion and
geographic test-sample grid assignment) of Qin et al. (`arXiv:2509.19342v1`), reusing canonical
`NormedSpace.l0Encard`, `Finset.centroid`, `ProbabilityTheory.IsClusterPartition`,
`ProbabilityTheory.voronoiCluster`, and `ProbabilityTheory.clusterWCSS`.

## Main declarations

- `Papers.arxiv_2509_19342.lscmFeasibleSet`, `Papers.arxiv_2509_19342.lscmObjective`,
  `Papers.arxiv_2509_19342.lscmSolutionSet`: single-grid nonnegative `ℓ₀`-constrained sparse
  recovery problem on `EuclideanSpace ℝ ν`.
- `Papers.arxiv_2509_19342.meanDistanceError`,
  `Papers.arxiv_2509_19342.localizationSolutionSet`: Euclidean localization error and optimal
  parameter set of the MR localization problem.
- `Papers.arxiv_2509_19342.mrLscmObjective`,
  `Papers.arxiv_2509_19342.mrLscmObjective_eq_sum_clusterWCSS`,
  `Papers.arxiv_2509_19342.mrLscmFeasibleSet`,
  `Papers.arxiv_2509_19342.mrLscmSolutionSet`: joint grid clustering and channel APS estimation
  problem on canonical `ProbabilityTheory.IsClusterPartition` and `Finset.centroid`.
- `Papers.arxiv_2509_19342.toDb`, `Papers.arxiv_2509_19342.gridRsrpMae`,
  `Papers.arxiv_2509_19342.datasetRsrpMae`, `Papers.arxiv_2509_19342.gridDbRsrpMae`,
  `Papers.arxiv_2509_19342.datasetDbRsrpMae`, `Papers.arxiv_2509_19342.minSqDistToGrid`,
  `Papers.arxiv_2509_19342.IsTestGridAssignment`: dB transformation, linear and dB-domain `ℓ₁`
  RSRP prediction mean absolute errors, and nearest-training-sample geographic test-grid assignment.
- `Papers.arxiv_2509_19342.gridSubproblemObjective`,
  `Papers.arxiv_2509_19342.mrLscm_spatial_centroid_le`,
  `Papers.arxiv_2509_19342.indicatorMask`, `Papers.arxiv_2509_19342.validDistance`,
  `Papers.arxiv_2509_19342.gridAssignmentCost`,
  `Papers.arxiv_2509_19342.IsOptimalGridAssignment`: grid construction subproblem, location
  centroid optimality, missing-beam masked Euclidean distance, and nearest-neighbor grid assignment.

## Source correspondence

- `main.tex` (`arXiv:2509.19342v1`):
  - Section III-A (`\label{eq:LSCM}`, lines 156–162): `lscmFeasibleSet`, `lscmObjective`,
    `lscmSolutionSet`.
  - Section III-B (lines 180–203) and Section V-B/C/D (lines 434–479): `meanDistanceError` and
    `localizationSolutionSet`, `mrLscmObjective`,
    `mrLscmFeasibleSet`, `mrLscmSolutionSet`, `toDb`, `gridRsrpMae`,
    `datasetRsrpMae`, `gridDbRsrpMae`, `datasetDbRsrpMae` (lines 187 fn. 2, 455–457, 477),
    `minSqDistToGrid` and `IsTestGridAssignment` (lines 458–461).
  - Section IV-B.1 (`\label{eq:sub1}`, lines 296–322): `gridSubproblemObjective`,
    `gridSubproblemFeasibleSet`, `mrLscm_spatial_centroid_le`,
    `indicatorMask`, `validDistance`, `gridAssignmentCost`,
    `IsOptimalGridAssignment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19342

open PaperLib ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Single-Grid LSCM Sparse Recovery Formulation -/

/-- Feasible set `{x ∈ ℝ^ν | ‖x‖₀ ≤ C ∧ x ≥ 0}` of the single-grid LSCM sparse recovery problem,
using canonical `NormedSpace.l0Encard` on `EuclideanSpace ℝ ν`. -/
def lscmFeasibleSet (ν : Type*) (C : ℕ) : Set (EuclideanSpace ℝ ν) :=
  {x | NormedSpace.l0Encard (x : ν → ℝ) ≤ C ∧ ∀ j : ν, 0 ≤ x j}

lemma lscmFeasibleSet_def (ν : Type*) (C : ℕ) :
    lscmFeasibleSet ν C =
      {x : EuclideanSpace ℝ ν | NormedSpace.l0Encard (x : ν → ℝ) ≤ C ∧ ∀ j : ν, 0 ≤ x j} := by
  rfl

@[simp]
lemma mem_lscmFeasibleSet_iff {ν : Type*} {C : ℕ} {x : EuclideanSpace ℝ ν} :
    x ∈ lscmFeasibleSet ν C ↔ NormedSpace.l0Encard (x : ν → ℝ) ≤ C ∧ ∀ j : ν, 0 ≤ x j := by
  rfl

/-- The zero APS vector is always feasible for `lscmFeasibleSet`. -/
theorem zero_mem_lscmFeasibleSet (ν : Type*) (C : ℕ) :
    (0 : EuclideanSpace ℝ ν) ∈ lscmFeasibleSet ν C := by
  rw [mem_lscmFeasibleSet_iff]
  refine ⟨?_, fun _ ↦ le_rfl⟩
  change NormedSpace.l0Encard (0 : ν → ℝ) ≤ (C : ℕ∞)
  rw [NormedSpace.l0Encard_zero]
  exact bot_le

/-- Equivalence between `NormedSpace.l0Encard (x : ν → ℝ) ≤ C` and finite support cardinality on a
finite angle domain `ν`. -/
theorem mem_lscmFeasibleSet_iff_card_filter {ν : Type*} [Fintype ν]
    {C : ℕ} {x : EuclideanSpace ℝ ν} :
    x ∈ lscmFeasibleSet ν C ↔
      (Finset.univ.filter fun j : ν ↦ x j ≠ 0).card ≤ C ∧ ∀ j : ν, 0 ≤ x j := by
  classical
  rw [mem_lscmFeasibleSet_iff]
  refine and_congr_left' ?_
  rw [NormedSpace.l0Encard_eq_ncard_of_finite (Set.toFinite _), Nat.cast_le]
  have hsupp : Function.support (x : ν → ℝ) = ↑(Finset.univ.filter fun j : ν ↦ x j ≠ 0) := by
    ext j
    simp [Function.mem_support]
  rw [hsupp, Set.ncard_coe_finset]

/-- Single-grid LSCM least-squares objective `‖A x - y‖₂²`. -/
noncomputable def lscmObjective {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) : ℝ :=
  ‖A.toEuclideanLin x - y‖ ^ 2

lemma lscmObjective_def {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    lscmObjective A y x = ‖A.toEuclideanLin x - y‖ ^ 2 := by
  rfl

@[simp]
lemma lscmObjective_apply {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    lscmObjective A y x = ‖A.toEuclideanLin x - y‖ ^ 2 := by
  rfl

/-- `lscmObjective` is always nonnegative. -/
theorem lscmObjective_nonneg {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    0 ≤ lscmObjective A y x := by
  rw [lscmObjective_def]
  exact sq_nonneg _

/-- Solution set (global minimizers on `lscmFeasibleSet ν C`) of the single-grid LSCM sparse
recovery problem. -/
def lscmSolutionSet {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : EuclideanSpace ℝ μ) (C : ℕ) : Set (EuclideanSpace ℝ ν) :=
  {x ∈ lscmFeasibleSet ν C | IsMinOn (lscmObjective A y) (lscmFeasibleSet ν C) x}

lemma lscmSolutionSet_def {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : EuclideanSpace ℝ μ) (C : ℕ) :
    lscmSolutionSet A y C =
      {x ∈ lscmFeasibleSet ν C | IsMinOn (lscmObjective A y) (lscmFeasibleSet ν C) x} := by
  rfl

@[simp]
lemma mem_lscmSolutionSet_iff {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {y : EuclideanSpace ℝ μ} {C : ℕ} {x : EuclideanSpace ℝ ν} :
    x ∈ lscmSolutionSet A y C ↔
      x ∈ lscmFeasibleSet ν C ∧ IsMinOn (lscmObjective A y) (lscmFeasibleSet ν C) x := by
  rfl

/-! ### Localization Error, Parameter Minimizers, and Joint MR-LSCM Problem -/

/-- Mean Euclidean localization distance error `(1 / |P|) ∑_{i ∈ P} ‖pHat_i - p_i‖₂`. -/
noncomputable def meanDistanceError {ι : Type*} (P : Finset ι)
    (pHat pTrue : ι → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ i ∈ P, ‖pHat i - pTrue i‖

lemma meanDistanceError_def {ι : Type*} (P : Finset ι)
    (pHat pTrue : ι → EuclideanSpace ℝ (Fin 2)) :
    meanDistanceError P pHat pTrue = (P.card : ℝ)⁻¹ * ∑ i ∈ P, ‖pHat i - pTrue i‖ := by
  rfl

/-- `meanDistanceError` is always nonnegative. -/
theorem meanDistanceError_nonneg {ι : Type*} (P : Finset ι)
    (pHat pTrue : ι → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ meanDistanceError P pHat pTrue := by
  rw [meanDistanceError_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- On a nonempty labeled set `P`, `meanDistanceError` vanishes if and only if every predicted
location on `P` matches the ground-truth location. -/
theorem meanDistanceError_eq_zero_iff {ι : Type*} {P : Finset ι} (hP : P.Nonempty)
    {pHat pTrue : ι → EuclideanSpace ℝ (Fin 2)} :
    meanDistanceError P pHat pTrue = 0 ↔ ∀ i ∈ P, pHat i = pTrue i := by
  rw [meanDistanceError_def, mul_eq_zero]
  have hcard : (P.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hP.card_pos.ne')
  simp only [hcard, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp [sub_eq_zero]

/-- Optimal parameter set `Ξ* = argmin_Ξ meanDistanceError P (f Ξ) pTrue` of the parameterized MR
localization problem. -/
def localizationSolutionSet {Ξ ι : Type*} (P : Finset ι)
    (f : Ξ → ι → EuclideanSpace ℝ (Fin 2)) (pTrue : ι → EuclideanSpace ℝ (Fin 2)) : Set Ξ :=
  {ξ | IsMinOn (fun ξ' ↦ meanDistanceError P (f ξ') pTrue) Set.univ ξ}

@[simp]
lemma mem_localizationSolutionSet_iff {Ξ ι : Type*} {P : Finset ι}
    {f : Ξ → ι → EuclideanSpace ℝ (Fin 2)} {pTrue : ι → EuclideanSpace ℝ (Fin 2)} {ξ : Ξ} :
    ξ ∈ localizationSolutionSet P f pTrue ↔
      ∀ ξ' : Ξ, meanDistanceError P (f ξ) pTrue ≤ meanDistanceError P (f ξ') pTrue := by
  simp [localizationSolutionSet, isMinOn_iff]

/-- Joint clustering and sparse recovery objective:
`∑_k (1 / |G_k|) ∑_{i ∈ G_k} (‖A x_k - y_i‖₂² + β ‖p̄_k - pHat_i‖₂²)`, where
`p̄_k = (G k).centroid ℝ pHat`. -/
noncomputable def mrLscmObjective {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (G : κ → Finset ι) (x : κ → EuclideanSpace ℝ ν) : ℝ :=
  ∑ k : κ, ((G k).card : ℝ)⁻¹ *
    ∑ i ∈ G k, (‖A.toEuclideanLin (x k) - y i‖ ^ 2 +
      β * ‖(G k).centroid ℝ pHat - pHat i‖ ^ 2)

lemma mrLscmObjective_def {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (G : κ → Finset ι) (x : κ → EuclideanSpace ℝ ν) :
    mrLscmObjective A y pHat β G x =
      ∑ k : κ, ((G k).card : ℝ)⁻¹ *
        ∑ i ∈ G k, (‖A.toEuclideanLin (x k) - y i‖ ^ 2 +
          β * ‖(G k).centroid ℝ pHat - pHat i‖ ^ 2) := by
  rfl

/-- Bridge expressing `mrLscmObjective` in terms of canonical within-cluster sum-of-squares
`ProbabilityTheory.clusterWCSS` in RSRP and location spaces. -/
theorem mrLscmObjective_eq_sum_clusterWCSS {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (G : κ → Finset ι) (x : κ → EuclideanSpace ℝ ν) :
    mrLscmObjective A y pHat β G x =
      ∑ k : κ, ((G k).card : ℝ)⁻¹ *
        (clusterWCSS (G k) y (A.toEuclideanLin (x k)) +
          β * clusterWCSS (G k) pHat ((G k).centroid ℝ pHat)) := by
  rw [mrLscmObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, clusterWCSS_apply, clusterWCSS_apply]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_rev]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_rev]

/-- Feasible set of joint pairs `(G, x)` for the MR-LSCM problem, with
nonempty disjoint grid partition `IsClusterPartition Finset.univ Finset.univ G` and sparse
nonnegative APS vectors `x_k`. -/
def mrLscmFeasibleSet (κ ν ι : Type*) [Fintype κ] [Fintype ι] [DecidableEq ι] (C : ℕ) :
    Set ((κ → Finset ι) × (κ → EuclideanSpace ℝ ν)) :=
  {pair | IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) pair.1 ∧
    (∀ k : κ, (pair.1 k).Nonempty) ∧
    ∀ k : κ, pair.2 k ∈ lscmFeasibleSet ν C}

@[simp]
lemma mem_mrLscmFeasibleSet_iff {κ ν ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] {C : ℕ}
    {pair : (κ → Finset ι) × (κ → EuclideanSpace ℝ ν)} :
    pair ∈ mrLscmFeasibleSet κ ν ι C ↔
      IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) pair.1 ∧
        (∀ k : κ, (pair.1 k).Nonempty) ∧
        ∀ k : κ, pair.2 k ∈ lscmFeasibleSet ν C := by
  rfl

/-- Global solution set of the joint clustering and sparse recovery problem. -/
def mrLscmSolutionSet {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (β : ℝ) (C : ℕ) :
    Set ((κ → Finset ι) × (κ → EuclideanSpace ℝ ν)) :=
  {pair ∈ mrLscmFeasibleSet κ ν ι C |
    IsMinOn (fun q ↦ mrLscmObjective A y pHat β q.1 q.2) (mrLscmFeasibleSet κ ν ι C) pair}

/-! ### Decibel Conversion, RSRP MAE Metrics, and Test-Sample Grid Assignment -/

/-- Decibel power conversion `10 log₁₀(x)` via canonical `Real.logb 10` (Section V-C, line 457). -/
noncomputable def toDb (x : ℝ) : ℝ :=
  10 * Real.logb 10 x

lemma toDb_def (x : ℝ) : toDb x = 10 * Real.logb 10 x := by
  rfl

/-- `toDb 1 = 0` dB. -/
@[simp]
theorem toDb_one : toDb 1 = 0 := by
  simp [toDb_def]

/-- `toDb` is strictly monotone on positive linear powers `(0, ∞)`. -/
theorem strictMonoOn_toDb : StrictMonoOn toDb (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [toDb_def, toDb_def]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) hx hxy) (by norm_num)

/-- Single-grid RSRP prediction `ℓ₁` mean absolute error
`(1 / (|μ| · |G|)) ∑_{i ∈ G} ‖A xHat - y_i‖₁` (Section III-B fn. 2). -/
noncomputable def gridRsrpMae {μ ν ι : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ) (G : Finset ι)
    (xHat : EuclideanSpace ℝ ν) : ℝ :=
  ((Fintype.card μ * G.card : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ G, ∑ m : μ, |A.toEuclideanLin xHat m - y i m|

lemma gridRsrpMae_def {μ ν ι : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ) (G : Finset ι)
    (xHat : EuclideanSpace ℝ ν) :
    gridRsrpMae A y G xHat =
      ((Fintype.card μ * G.card : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ G, ∑ m : μ, |A.toEuclideanLin xHat m - y i m| := by
  rfl

/-- Dataset-wide multi-grid RSRP `ℓ₁` mean absolute error
`(1 / |κ|) ∑_k gridRsrpMae A y (G_k) xHat_k` (Train/Test MAE in Section V-C and V-D). -/
noncomputable def datasetRsrpMae {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (G : κ → Finset ι) (xHat : κ → EuclideanSpace ℝ ν) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, gridRsrpMae A y (G k) (xHat k)

lemma datasetRsrpMae_def {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (G : κ → Finset ι) (xHat : κ → EuclideanSpace ℝ ν) :
    datasetRsrpMae A y G xHat =
      (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, gridRsrpMae A y (G k) (xHat k) := by
  rfl

/-- `datasetRsrpMae` is always nonnegative. -/
theorem datasetRsrpMae_nonneg {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (G : κ → Finset ι) (xHat : κ → EuclideanSpace ℝ ν) :
    0 ≤ datasetRsrpMae A y G xHat := by
  rw [datasetRsrpMae_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
  rw [gridRsrpMae_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Single-grid dB-domain RSRP prediction `ℓ₁` mean absolute error
`(1 / (|μ| · |G|)) ∑_{i ∈ G} ∑_m |toDb ((A xHat)_m) - toDb (y_{i,m})|`
(Section V-C, lines 455–457). -/
noncomputable def gridDbRsrpMae {μ ν ι : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ) (G : Finset ι)
    (xHat : EuclideanSpace ℝ ν) : ℝ :=
  ((Fintype.card μ * G.card : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ G, ∑ m : μ, |toDb (A.toEuclideanLin xHat m) - toDb (y i m)|

lemma gridDbRsrpMae_def {μ ν ι : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ) (G : Finset ι)
    (xHat : EuclideanSpace ℝ ν) :
    gridDbRsrpMae A y G xHat =
      ((Fintype.card μ * G.card : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ G, ∑ m : μ, |toDb (A.toEuclideanLin xHat m) - toDb (y i m)| := by
  rfl

/-- Dataset-wide dB-domain multi-grid RSRP `ℓ₁` mean absolute error
`(1 / |κ|) ∑_k gridDbRsrpMae A y (G_k) xHat_k`, formalizing Section V-C Test MAE with `A' xHat_k`
and `y'_i` transformed into the dB domain via `toDb` (lines 454–457). -/
noncomputable def datasetDbRsrpMae {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (G : κ → Finset ι) (xHat : κ → EuclideanSpace ℝ ν) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, gridDbRsrpMae A y (G k) (xHat k)

lemma datasetDbRsrpMae_def {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (G : κ → Finset ι) (xHat : κ → EuclideanSpace ℝ ν) :
    datasetDbRsrpMae A y G xHat =
      (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, gridDbRsrpMae A y (G k) (xHat k) := by
  rfl

/-- `datasetDbRsrpMae` is always nonnegative. -/
theorem datasetDbRsrpMae_nonneg {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (G : κ → Finset ι) (xHat : κ → EuclideanSpace ℝ ν) :
    0 ≤ datasetDbRsrpMae A y G xHat := by
  rw [datasetDbRsrpMae_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
  rw [gridDbRsrpMae_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- On a nonempty grid `G` and nonempty beam set `μ` with strictly positive predicted and measured
linear powers (`0 < (A xHat)_m`, `0 < y_{i,m}`), `gridDbRsrpMae` vanishes iff `A xHat = y_i` for
every `i ∈ G`. -/
theorem gridDbRsrpMae_eq_zero_iff {μ ν ι : Type*}
    [Fintype μ] [Nonempty μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {y : ι → EuclideanSpace ℝ μ} {G : Finset ι} (hG : G.Nonempty)
    {xHat : EuclideanSpace ℝ ν}
    (hxPos : ∀ m : μ, 0 < A.toEuclideanLin xHat m)
    (hyPos : ∀ i ∈ G, ∀ m : μ, 0 < y i m) :
    gridDbRsrpMae A y G xHat = 0 ↔ ∀ i ∈ G, A.toEuclideanLin xHat = y i := by
  have hden : ((Fintype.card μ * G.card : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero hG.card_pos.ne'))
  rw [gridDbRsrpMae_def, mul_eq_zero]
  simp only [hden, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  refine forall₂_congr fun i hi ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ by ext m; exact strictMonoOn_toDb.injOn (hxPos m) (hyPos i hi m) (h m),
    fun h m ↦ by rw [h]⟩

/-- Minimum squared Euclidean distance `min_{j ∈ G_k} ‖p' - p_j‖₂²` from a test location `p'` to a
nonempty training grid `G_k` (Section V-C, line 459). -/
noncomputable def minSqDistToGrid {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pTrain : ι → EuclideanSpace ℝ (Fin 2)) (pTest : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s.inf' hs fun j ↦ ‖pTest - pTrain j‖ ^ 2

lemma minSqDistToGrid_def {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pTrain : ι → EuclideanSpace ℝ (Fin 2)) (pTest : EuclideanSpace ℝ (Fin 2)) :
    minSqDistToGrid hs pTrain pTest = s.inf' hs fun j ↦ ‖pTest - pTrain j‖ ^ 2 := by
  rfl

/-- `minSqDistToGrid` is always nonnegative. -/
theorem minSqDistToGrid_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pTrain : ι → EuclideanSpace ℝ (Fin 2)) (pTest : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ minSqDistToGrid hs pTrain pTest := by
  rw [minSqDistToGrid_def, Finset.le_inf'_iff]
  exact fun _ _ ↦ sq_nonneg _

/-- Nearest-training-sample geographic test-grid assignment
`g'(i) ∈ argmin_{k ∈ κ} min_{j ∈ G_k} ‖p'_i - p_j‖₂²` inducing `G'_k = voronoiCluster univ g' k`
(Section V-C, lines 458–461). -/
def IsTestGridAssignment {κ ι ι' : Type*} {G : κ → Finset ι} (hG : ∀ k : κ, (G k).Nonempty)
    (pTrain : ι → EuclideanSpace ℝ (Fin 2)) (pTest : ι' → EuclideanSpace ℝ (Fin 2))
    (gTest : ι' → κ) : Prop :=
  ∀ i : ι', ∀ k : κ,
    minSqDistToGrid (hG (gTest i)) pTrain (pTest i) ≤ minSqDistToGrid (hG k) pTrain (pTest i)

/-- On any finite nonempty grid set `κ`, a geographic test-grid assignment `IsTestGridAssignment`
always exists, and its Voronoi clusters `voronoiCluster Finset.univ gTest` partition `ι'`. -/
theorem exists_isTestGridAssignment {κ ι ι' : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] {G : κ → Finset ι} (hG : ∀ k : κ, (G k).Nonempty)
    (pTrain : ι → EuclideanSpace ℝ (Fin 2)) (pTest : ι' → EuclideanSpace ℝ (Fin 2)) :
    ∃ gTest : ι' → κ, IsTestGridAssignment hG pTrain pTest gTest ∧
      IsClusterPartition (Finset.univ : Finset ι') (Finset.univ : Finset κ)
        (voronoiCluster Finset.univ gTest) := by
  have hex : ∀ i : ι', ∃ k₀ : κ, ∀ k : κ,
      minSqDistToGrid (hG k₀) pTrain (pTest i) ≤ minSqDistToGrid (hG k) pTrain (pTest i) := by
    intro i
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ
      (fun k ↦ minSqDistToGrid (hG k) pTrain (pTest i)) Finset.univ_nonempty
    exact ⟨k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩
  refine ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec, ?_⟩
  exact isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

/-! ### Section IV-B.1: Grid Construction Subproblem, Centroids, and Masked Assignment -/

/-- Grid construction subproblem objective for fixed channel APS vectors `x`. -/
noncomputable def gridSubproblemObjective {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (x : κ → EuclideanSpace ℝ ν) (G : κ → Finset ι) : ℝ :=
  mrLscmObjective A y pHat β G x

@[simp]
lemma gridSubproblemObjective_apply {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (x : κ → EuclideanSpace ℝ ν) (G : κ → Finset ι) :
    gridSubproblemObjective A y pHat β x G = mrLscmObjective A y pHat β G x := by
  rfl

/-- Feasible set of nonempty disjoint grid partitions for Subproblem 1. -/
def gridSubproblemFeasibleSet (κ ι : Type*) [Fintype κ] [Fintype ι] [DecidableEq ι] :
    Set (κ → Finset ι) :=
  {G | IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) G ∧
    ∀ k : κ, (G k).Nonempty}

@[simp]
lemma mem_gridSubproblemFeasibleSet_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {G : κ → Finset ι} :
    G ∈ gridSubproblemFeasibleSet κ ι ↔
      IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) G ∧
        ∀ k : κ, (G k).Nonempty := by
  rfl

/-- Location centroid update optimality: for `0 ≤ β`, setting each spatial
center to `(G k).centroid ℝ pHat` minimizes the joint objective over arbitrary spatial centers
`pCenter : κ → EuclideanSpace ℝ (Fin 2)`. -/
theorem mrLscm_spatial_centroid_le {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) {β : ℝ} (hβ : 0 ≤ β)
    (G : κ → Finset ι) (x : κ → EuclideanSpace ℝ ν)
    (pCenter : κ → EuclideanSpace ℝ (Fin 2)) :
    mrLscmObjective A y pHat β G x ≤
      ∑ k : κ, ((G k).card : ℝ)⁻¹ *
        ∑ i ∈ G k, (‖A.toEuclideanLin (x k) - y i‖ ^ 2 +
          β * ‖pCenter k - pHat i‖ ^ 2) := by
  rw [mrLscmObjective_eq_sum_clusterWCSS]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hrhs :
      (∑ i ∈ G k, (‖A.toEuclideanLin (x k) - y i‖ ^ 2 + β * ‖pCenter k - pHat i‖ ^ 2)) =
        clusterWCSS (G k) y (A.toEuclideanLin (x k)) +
          β * clusterWCSS (G k) pHat (pCenter k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, clusterWCSS_apply, clusterWCSS_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_sub_rev]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_sub_rev]
  rw [hrhs]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (clusterWCSS_centroid_le (G k) pHat (pCenter k)) hβ) _

/-- Binary `{0, 1}` mask vector associated with valid beam indicator `valid : μ → Bool`
(`m_j = 1` when valid, `0` otherwise; Section IV-B.1, line 312). -/
def indicatorMask {μ : Type*} (valid : μ → Bool) (j : μ) : ℝ :=
  if valid j then 1 else 0

@[simp]
lemma indicatorMask_apply {μ : Type*} (valid : μ → Bool) (j : μ) :
    indicatorMask valid j = if valid j then 1 else 0 := by
  rfl

/-- Every entry of `indicatorMask valid` is nonnegative. -/
theorem indicatorMask_nonneg {μ : Type*} (valid : μ → Bool) (j : μ) :
    0 ≤ indicatorMask valid j := by
  rw [indicatorMask_apply]
  split_ifs <;> norm_num

/-- Coordinatewise Hadamard masking `(m ⊙ v)_j = m_j v_j` in `EuclideanSpace ℝ μ`. -/
noncomputable def hadamardMask {μ : Type*} (m : μ → ℝ) (v : EuclideanSpace ℝ μ) :
    EuclideanSpace ℝ μ :=
  WithLp.toLp 2 fun j ↦ m j * v j

@[simp]
lemma hadamardMask_apply {μ : Type*} (m : μ → ℝ) (v : EuclideanSpace ℝ μ) (j : μ) :
    hadamardMask m v j = m j * v j := by
  rfl

/-- Missing-beam-aware valid RSRP distance `(sum(m) / M) ‖m ⊙ (A x - y)‖₂`. -/
noncomputable def validDistance {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (m : μ → ℝ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) : ℝ :=
  ((∑ j : μ, m j) / (Fintype.card μ : ℝ)) * ‖hadamardMask m (A.toEuclideanLin x - y)‖

lemma validDistance_def {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (m : μ → ℝ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    validDistance A m y x =
      ((∑ j : μ, m j) / (Fintype.card μ : ℝ)) * ‖hadamardMask m (A.toEuclideanLin x - y)‖ := by
  rfl

/-- For any nonnegative mask `m ≥ 0` (in particular `indicatorMask valid`), `validDistance` is
nonnegative. -/
theorem validDistance_nonneg {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) {m : μ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    0 ≤ validDistance A m y x := by
  rw [validDistance_def]
  exact mul_nonneg
    (div_nonneg (Finset.sum_nonneg fun j _ ↦ hm j) (Nat.cast_nonneg _))
    (norm_nonneg _)

/-- When all `M > 0` beams are valid (`m_j = 1` for all `j`), `validDistance` reduces to the
standard Euclidean residual `‖A x - y‖₂`. -/
theorem validDistance_ones {μ ν : Type*} [Fintype μ] [Nonempty μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    validDistance A (fun _ ↦ 1) y x = ‖A.toEuclideanLin x - y‖ := by
  have hM : (Fintype.card μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmask : hadamardMask (fun _ : μ ↦ (1 : ℝ)) (A.toEuclideanLin x - y) =
      A.toEuclideanLin x - y := by
    ext j
    simp
  rw [validDistance_def, hmask, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    div_self hM, one_mul]

/-- Sample-to-grid nearest-neighbor assignment cost
`d_valid(y_i, x_k) + β ‖p̄_k - pHat_i‖₂`. -/
noncomputable def gridAssignmentCost {κ μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (β : ℝ)
    (pBar : κ → EuclideanSpace ℝ (Fin 2)) (x : κ → EuclideanSpace ℝ ν)
    (m : μ → ℝ) (y : EuclideanSpace ℝ μ) (pHat : EuclideanSpace ℝ (Fin 2)) (k : κ) : ℝ :=
  validDistance A m y (x k) + β * ‖pBar k - pHat‖

lemma gridAssignmentCost_def {κ μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (β : ℝ)
    (pBar : κ → EuclideanSpace ℝ (Fin 2)) (x : κ → EuclideanSpace ℝ ν)
    (m : μ → ℝ) (y : EuclideanSpace ℝ μ) (pHat : EuclideanSpace ℝ (Fin 2)) (k : κ) :
    gridAssignmentCost A β pBar x m y pHat k =
      validDistance A m y (x k) + β * ‖pBar k - pHat‖ := by
  rfl

/-- Nearest-neighbor optimality predicate `g(i) ∈ argmin_{k ∈ κ} gridAssignmentCost(...)` for the
grid assignment step, inducing clusters
`voronoiCluster Finset.univ g`. -/
def IsOptimalGridAssignment {κ μ ν ι : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (β : ℝ)
    (pBar : κ → EuclideanSpace ℝ (Fin 2)) (x : κ → EuclideanSpace ℝ ν)
    (m : ι → μ → ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (g : ι → κ) : Prop :=
  ∀ i : ι, ∀ k : κ,
    gridAssignmentCost A β pBar x (m i) (y i) (pHat i) (g i) ≤
      gridAssignmentCost A β pBar x (m i) (y i) (pHat i) k

@[simp]
lemma isOptimalGridAssignment_iff {κ μ ν ι : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {β : ℝ}
    {pBar : κ → EuclideanSpace ℝ (Fin 2)} {x : κ → EuclideanSpace ℝ ν}
    {m : ι → μ → ℝ} {y : ι → EuclideanSpace ℝ μ}
    {pHat : ι → EuclideanSpace ℝ (Fin 2)} {g : ι → κ} :
    IsOptimalGridAssignment A β pBar x m y pHat g ↔
      ∀ i : ι, ∀ k : κ,
        gridAssignmentCost A β pBar x (m i) (y i) (pHat i) (g i) ≤
          gridAssignmentCost A β pBar x (m i) (y i) (pHat i) k := by
  rfl

/-- On any finite nonempty grid index set `κ`, an optimal nearest-neighbor grid assignment
satisfying `IsOptimalGridAssignment` always exists, and its induced clusters
`voronoiCluster Finset.univ g` form a valid `IsClusterPartition`. -/
theorem exists_isOptimalGridAssignment {κ μ ν ι : Type*}
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    [Fintype ι] [DecidableEq ι]
    (A : Matrix μ ν ℝ) (β : ℝ)
    (pBar : κ → EuclideanSpace ℝ (Fin 2)) (x : κ → EuclideanSpace ℝ ν)
    (m : ι → μ → ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) :
    ∃ g : ι → κ, IsOptimalGridAssignment A β pBar x m y pHat g ∧
      IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ)
        (voronoiCluster Finset.univ g) := by
  have hex : ∀ i : ι, ∃ k₀ : κ, ∀ k : κ,
      gridAssignmentCost A β pBar x (m i) (y i) (pHat i) k₀ ≤
        gridAssignmentCost A β pBar x (m i) (y i) (pHat i) k := by
    intro i
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ
      (gridAssignmentCost A β pBar x (m i) (y i) (pHat i)) Finset.univ_nonempty
    exact ⟨k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩
  refine ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec, ?_⟩
  exact isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

end Papers.arxiv_2509_19342
