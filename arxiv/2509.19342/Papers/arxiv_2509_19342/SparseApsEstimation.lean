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

public import Papers.arxiv_2509_19342.ProblemAndGrid

import Mathlib.Tactic.FinCases

/-!
# Channel APS Sparse Recovery Equivalence and Per-Grid Decoupling

This module formalizes Section IV-B.2 (multi-grid channel angular power spectrum estimation
subproblem, its equivalence with the sample-mean subproblem via the explicit two-step inner-product
expansion, and per-grid decoupling into independent single-grid sparse recovery problems) of Qin et
al. (`arXiv:2509.19342v1`), together with a concrete 2-grid, 4-sample, 2-beam, 3-angle non-vacuity
verification exhibiting strictly positive within-grid RSRP variance (`5 ≠ 0`).

## Main declarations

- `Papers.arxiv_2509_19342.apsSubproblemFeasibleSet`,
  `Papers.arxiv_2509_19342.apsSubproblemObjective`,
  `Papers.arxiv_2509_19342.apsSubproblemSolutionSet`,
  `Papers.arxiv_2509_19342.apsMeanSubproblemObjective`,
  `Papers.arxiv_2509_19342.apsMeanSubproblemSolutionSet`: multi-grid nonnegative sparse APS
  estimation subproblem and sample-mean subproblem on canonical `Finset.centroid`.
- `Papers.arxiv_2509_19342.apsSubproblemObjective_eq_inner_expansion`,
  `Papers.arxiv_2509_19342.apsSubproblemObjective_eq_mean_expansion`,
  `Papers.arxiv_2509_19342.apsSubproblemSolutionSet_eq`,
  `Papers.arxiv_2509_19342.mem_apsSubproblemSolutionSet_iff_forall`: explicit two-step inner
  product expansion, solution-set identity between empirical and sample-mean subproblems, and
  per-grid decoupling into independent single-grid sparse recovery problems.
- `Papers.arxiv_2509_19342.apsSubproblemObjective_ne_apsMeanSubproblemObjective_twoGrid`,
  `Papers.arxiv_2509_19342.twoGridOptimalAps_mem_apsSubproblemSolutionSet`: concrete 2-grid,
  4-sample, 2-beam, 3-angle verification with nonzero within-grid RSRP variance.

## Source correspondence

- `main.tex` (`arXiv:2509.19342v1`), Section IV-B.2
  (`\label{eq:sub2}`, lines 323–355):
  `apsSubproblemFeasibleSet`, `apsSubproblemObjective`, `apsSubproblemSolutionSet`,
  `apsMeanSubproblemObjective`, `apsMeanSubproblemSolutionSet`,
  `apsSubproblemObjective_eq_inner_expansion`, `apsSubproblemObjective_eq_mean_expansion`,
  `apsSubproblemObjective_eq_apsMeanSubproblemObjective_add`, `apsSubproblemSolutionSet_eq`,
  `mem_apsMeanSubproblemSolutionSet_iff_forall`, `mem_apsSubproblemSolutionSet_iff_forall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19342

open PaperLib ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Multi-Grid Channel APS Estimation Subproblems -/

/-- Common multi-grid feasible set `{x : κ → ℝ^ν | ∀ k, ‖x_k‖₀ ≤ C ∧ x_k ≥ 0}` shared by the
empirical and sample-mean channel APS subproblems. -/
def apsSubproblemFeasibleSet (κ ν : Type*) (C : ℕ) : Set (κ → EuclideanSpace ℝ ν) :=
  {x | ∀ k : κ, x k ∈ lscmFeasibleSet ν C}

@[simp]
lemma mem_apsSubproblemFeasibleSet_iff {κ ν : Type*} {C : ℕ} {x : κ → EuclideanSpace ℝ ν} :
    x ∈ apsSubproblemFeasibleSet κ ν C ↔ ∀ k : κ, x k ∈ lscmFeasibleSet ν C := by
  rfl

/-- Empirical multi-grid channel APS estimation objective
`∑_k (1 / |G_k|) ∑_{i ∈ G_k} ‖A x_k - y_i‖₂²`. -/
noncomputable def apsSubproblemObjective {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) : ℝ :=
  ∑ k : κ, ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, ‖A.toEuclideanLin (x k) - y i‖ ^ 2

lemma apsSubproblemObjective_def {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) :
    apsSubproblemObjective A G y x =
      ∑ k : κ, ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, ‖A.toEuclideanLin (x k) - y i‖ ^ 2 := by
  rfl

/-- Solution set (global minimizers on `apsSubproblemFeasibleSet κ ν C`) of the empirical channel
APS estimation subproblem. -/
def apsSubproblemSolutionSet {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ) (C : ℕ) :
    Set (κ → EuclideanSpace ℝ ν) :=
  {x ∈ apsSubproblemFeasibleSet κ ν C |
    IsMinOn (apsSubproblemObjective A G y) (apsSubproblemFeasibleSet κ ν C) x}

@[simp]
lemma mem_apsSubproblemSolutionSet_iff {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {G : κ → Finset ι} {y : ι → EuclideanSpace ℝ μ} {C : ℕ}
    {x : κ → EuclideanSpace ℝ ν} :
    x ∈ apsSubproblemSolutionSet A G y C ↔
      x ∈ apsSubproblemFeasibleSet κ ν C ∧
        IsMinOn (apsSubproblemObjective A G y) (apsSubproblemFeasibleSet κ ν C) x := by
  rfl

/-- For fixed grid clusters `G`, the joint objective `mrLscmObjective` splits into
`apsSubproblemObjective A G y x` plus an `x`-independent spatial location dispersion sum. -/
theorem mrLscmObjective_eq_apsSubproblemObjective_add_loc {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ) (pHat : ι → EuclideanSpace ℝ (Fin 2))
    (β : ℝ) (G : κ → Finset ι) (x : κ → EuclideanSpace ℝ ν) :
    mrLscmObjective A y pHat β G x =
      apsSubproblemObjective A G y x +
        ∑ k : κ, ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, β * ‖(G k).centroid ℝ pHat - pHat i‖ ^ 2 := by
  rw [mrLscmObjective_def, apsSubproblemObjective_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]

/-- Minimizing `mrLscmObjective` in `x` for fixed `G` over `apsSubproblemFeasibleSet κ ν C` yields
precisely `apsSubproblemSolutionSet A G y C`. -/
theorem mrLscm_x_solutionSet_eq_apsSubproblemSolutionSet {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (y : ι → EuclideanSpace ℝ μ) (pHat : ι → EuclideanSpace ℝ (Fin 2))
    (β : ℝ) (G : κ → Finset ι) (C : ℕ) :
    {x ∈ apsSubproblemFeasibleSet κ ν C |
      IsMinOn (mrLscmObjective A y pHat β G) (apsSubproblemFeasibleSet κ ν C) x} =
      apsSubproblemSolutionSet A G y C := by
  ext x
  simp only [Set.mem_sep_iff, mem_apsSubproblemSolutionSet_iff, isMinOn_iff,
    mrLscmObjective_eq_apsSubproblemObjective_add_loc, add_le_add_iff_right]

/-- Sample-mean multi-grid channel APS estimation objective
`∑_k ‖A x_k - ȳ_k‖₂²`, where `ȳ_k = (G k).centroid ℝ y`. -/
noncomputable def apsMeanSubproblemObjective {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) : ℝ :=
  ∑ k : κ, ‖A.toEuclideanLin (x k) - (G k).centroid ℝ y‖ ^ 2

lemma apsMeanSubproblemObjective_def {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) :
    apsMeanSubproblemObjective A G y x =
      ∑ k : κ, ‖A.toEuclideanLin (x k) - (G k).centroid ℝ y‖ ^ 2 := by
  rfl

/-- `apsMeanSubproblemObjective` decomposes as the sum of single-grid `lscmObjective` values at
the sample means `(G k).centroid ℝ y`. -/
theorem apsMeanSubproblemObjective_eq_sum_lscmObjective {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) :
    apsMeanSubproblemObjective A G y x =
      ∑ k : κ, lscmObjective A ((G k).centroid ℝ y) (x k) := by
  simp_rw [apsMeanSubproblemObjective_def, lscmObjective_def]

/-- Solution set (global minimizers on `apsSubproblemFeasibleSet κ ν C`) of the sample-mean channel
APS estimation subproblem. -/
def apsMeanSubproblemSolutionSet {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ) (C : ℕ) :
    Set (κ → EuclideanSpace ℝ ν) :=
  {x ∈ apsSubproblemFeasibleSet κ ν C |
    IsMinOn (apsMeanSubproblemObjective A G y) (apsSubproblemFeasibleSet κ ν C) x}

@[simp]
lemma mem_apsMeanSubproblemSolutionSet_iff {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {G : κ → Finset ι} {y : ι → EuclideanSpace ℝ μ} {C : ℕ}
    {x : κ → EuclideanSpace ℝ ν} :
    x ∈ apsMeanSubproblemSolutionSet A G y C ↔
      x ∈ apsSubproblemFeasibleSet κ ν C ∧
        IsMinOn (apsMeanSubproblemObjective A G y) (apsSubproblemFeasibleSet κ ν C) x := by
  rfl

/-! ### Sample-Mean Equivalence and Per-Grid Decoupling -/

private lemma centroid_eq_smul_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (p : ι → E) :
    s.centroid ℝ p = (s.card : ℝ)⁻¹ • ∑ i ∈ s, p i := by
  rw [Finset.centroid_eq_centerMass s hs p,
    s.centerMass_eq_of_sum_1 p (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s hs)]
  simp [Finset.centroidWeights_apply, Finset.smul_sum]

/-- First algebraic step of the inner-product expansion: on nonempty grids
`G k`, expanding `‖A x_k - y_i‖₂²` and averaging over `i ∈ G k` yields
`∑_k (‖A x_k‖₂² - 2 ⟪A x_k, (1 / |G_k|) • ∑_{i ∈ G_k} y_i⟫ + (1 / |G_k|) ∑_{i ∈ G_k} ‖y_i‖₂²)`. -/
theorem apsSubproblemObjective_eq_inner_expansion {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) (hG : ∀ k : κ, (G k).Nonempty) :
    apsSubproblemObjective A G y x =
      ∑ k : κ, (‖A.toEuclideanLin (x k)‖ ^ 2 -
        2 * ⟪A.toEuclideanLin (x k), ((G k).card : ℝ)⁻¹ • ∑ i ∈ G k, y i⟫ +
        ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, ‖y i‖ ^ 2) := by
  rw [apsSubproblemObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcard : ((G k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hG k).card_pos.ne'
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, real_inner_smul_right]
  rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  ring

/-- Second algebraic step completing the square around `ȳ_k = (G k).centroid ℝ y`:
`apsSubproblemObjective A G y x = ∑_k (‖A x_k - ȳ_k‖₂² - ‖ȳ_k‖₂² + (1 / |G_k|) ∑ ‖y_i‖₂²)`. -/
theorem apsSubproblemObjective_eq_mean_expansion {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) (hG : ∀ k : κ, (G k).Nonempty) :
    apsSubproblemObjective A G y x =
      ∑ k : κ, (‖A.toEuclideanLin (x k) - (G k).centroid ℝ y‖ ^ 2 -
        ‖(G k).centroid ℝ y‖ ^ 2 + ((G k).card : ℝ)⁻¹ * ∑ i ∈ G k, ‖y i‖ ^ 2) := by
  rw [apsSubproblemObjective_eq_inner_expansion A G y x hG]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← centroid_eq_smul_sum (hG k) y, norm_sub_sq_real]
  ring

/-- Additive variance decomposition separating `apsMeanSubproblemObjective` from the `x`-independent
within-grid RSRP variance constant. -/
theorem apsSubproblemObjective_eq_apsMeanSubproblemObjective_add {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ)
    (x : κ → EuclideanSpace ℝ ν) (hG : ∀ k : κ, (G k).Nonempty) :
    apsSubproblemObjective A G y x =
      apsMeanSubproblemObjective A G y x +
        ∑ k : κ, (((G k).card : ℝ)⁻¹ * (∑ i ∈ G k, ‖y i‖ ^ 2) - ‖(G k).centroid ℝ y‖ ^ 2) := by
  rw [apsSubproblemObjective_eq_mean_expansion A G y x hG, apsMeanSubproblemObjective_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Equivalence of the empirical and sample-mean channel APS sparse recovery subproblems: on
nonempty grids `{G_k}`, their global solution sets are identical. -/
theorem apsSubproblemSolutionSet_eq {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (G : κ → Finset ι) (y : ι → EuclideanSpace ℝ μ) (C : ℕ)
    (hG : ∀ k : κ, (G k).Nonempty) :
    apsSubproblemSolutionSet A G y C = apsMeanSubproblemSolutionSet A G y C := by
  ext x
  simp only [mem_apsSubproblemSolutionSet_iff, mem_apsMeanSubproblemSolutionSet_iff, isMinOn_iff,
    apsSubproblemObjective_eq_apsMeanSubproblemObjective_add A G y _ hG, add_le_add_iff_right]

/-- The sample-mean multi-grid APS subproblem decouples across `k : κ` into
independent single-grid sparse recovery problems `lscmSolutionSet A ((G k).centroid ℝ y) C`. -/
theorem mem_apsMeanSubproblemSolutionSet_iff_forall {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {G : κ → Finset ι} {y : ι → EuclideanSpace ℝ μ} {C : ℕ}
    {x : κ → EuclideanSpace ℝ ν} :
    x ∈ apsMeanSubproblemSolutionSet A G y C ↔
      ∀ k : κ, x k ∈ lscmSolutionSet A ((G k).centroid ℝ y) C := by
  classical
  simp only [mem_apsMeanSubproblemSolutionSet_iff, mem_apsSubproblemFeasibleSet_iff,
    mem_lscmSolutionSet_iff, isMinOn_iff, apsMeanSubproblemObjective_eq_sum_lscmObjective]
  constructor
  · rintro ⟨hfeas, hmin⟩ k
    refine ⟨hfeas k, fun z hz ↦ ?_⟩
    have hx' : ∀ j : κ, Function.update x k z j ∈ lscmFeasibleSet ν C := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa using hz
      · simpa [hjk] using hfeas j
    have hineq := hmin (Function.update x k z) hx'
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hineq
    have hrest :
        (∑ j ∈ Finset.univ.erase k, lscmObjective A ((G j).centroid ℝ y)
            (Function.update x k z j)) =
          ∑ j ∈ Finset.univ.erase k, lscmObjective A ((G j).centroid ℝ y) (x j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrest, Function.update_self] at hineq
    exact le_of_add_le_add_right hineq
  · intro hall
    exact ⟨fun k ↦ (hall k).1, fun x' hx' ↦ Finset.sum_le_sum fun k _ ↦ (hall k).2 (x' k) (hx' k)⟩

/-- On nonempty grids `G k`, a multi-grid APS family solves the empirical channel APS subproblem
if and only if each `x k` solves the single-grid problem
at the sample mean `(G k).centroid ℝ y`. -/
theorem mem_apsSubproblemSolutionSet_iff_forall {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {G : κ → Finset ι} {y : ι → EuclideanSpace ℝ μ} {C : ℕ}
    (hG : ∀ k : κ, (G k).Nonempty) {x : κ → EuclideanSpace ℝ ν} :
    x ∈ apsSubproblemSolutionSet A G y C ↔
      ∀ k : κ, x k ∈ lscmSolutionSet A ((G k).centroid ℝ y) C := by
  rw [apsSubproblemSolutionSet_eq A G y C hG, mem_apsMeanSubproblemSolutionSet_iff_forall]

/-! ### Concrete Multi-Grid Multi-Beam Non-Vacuity Verification -/

/-- Concrete `2 × 3` measurement matrix (2 beams, 3 candidate departure angles). -/
def twoGridMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1], ![0, 1, 1]]

@[simp]
lemma twoGridMatrix_apply (m : Fin 2) (j : Fin 3) :
    twoGridMatrix m j = (![![1, 0, 1], ![0, 1, 1]] : Fin 2 → Fin 3 → ℝ) m j := by
  rfl

/-- Concrete 2-grid partition of 4 MR samples: `G_0 = {0, 1}` and `G_1 = {2, 3}`. -/
def twoGridClusters : Fin 2 → Finset (Fin 4) :=
  ![({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))]

@[simp]
lemma twoGridClusters_zero : twoGridClusters 0 = {0, 1} := by
  rfl

@[simp]
lemma twoGridClusters_one : twoGridClusters 1 = {2, 3} := by
  rfl

/-- `twoGridClusters` forms a disjoint cluster partition of `Fin 4`. -/
theorem isClusterPartition_twoGridClusters :
    IsClusterPartition (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 2))
      twoGridClusters := by
  rw [isClusterPartition_iff]
  refine ⟨by decide, fun k _ j _ hkj ↦ ?_⟩
  fin_cases k <;> fin_cases j
  · exact absurd rfl hkj
  · decide
  · decide
  · exact absurd rfl hkj

/-- Both grids in `twoGridClusters` are nonempty. -/
theorem twoGridClusters_nonempty (k : Fin 2) : (twoGridClusters k).Nonempty := by
  fin_cases k
  · exact ⟨0, by simp [twoGridClusters]⟩
  · exact ⟨2, by simp [twoGridClusters]⟩

/-- Concrete 4-sample 2-beam RSRP observations with distinct nonzero within-grid variances:
`y_0 = (3, 0)`, `y_1 = (5, 0)` on grid `0`, and `y_2 = (0, 2)`, `y_3 = (0, 6)` on grid `1`. -/
def twoGridObservations : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![5, 0],
    WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, 6]]

@[simp]
lemma twoGridObservations_apply (i : Fin 4) :
    twoGridObservations i =
      (![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![5, 0],
        WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, 6]] :
          Fin 4 → EuclideanSpace ℝ (Fin 2)) i := by
  rfl

/-- Sample-mean RSRP centroid on grid `0` equals `(4, 0)`. -/
theorem centroid_twoGridClusters_zero :
    (twoGridClusters 0).centroid ℝ twoGridObservations = WithLp.toLp 2 ![4, 0] := by
  rw [centroid_eq_smul_sum (twoGridClusters_nonempty 0) twoGridObservations]
  ext m
  fin_cases m <;> simp [twoGridClusters, twoGridObservations]
  norm_num

/-- Sample-mean RSRP centroid on grid `1` equals `(0, 4)`. -/
theorem centroid_twoGridClusters_one :
    (twoGridClusters 1).centroid ℝ twoGridObservations = WithLp.toLp 2 ![0, 4] := by
  rw [centroid_eq_smul_sum (twoGridClusters_nonempty 1) twoGridObservations]
  ext m
  fin_cases m <;> simp [twoGridClusters, twoGridObservations]
  norm_num

/-- Optimal 1-sparse nonnegative multi-grid APS family: `(4, 0, 0)` on grid `0` and `(0, 4, 0)` on
grid `1`. -/
def twoGridOptimalAps : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![4, 0, 0], WithLp.toLp 2 ![0, 4, 0]]

@[simp]
lemma twoGridOptimalAps_zero : twoGridOptimalAps 0 = WithLp.toLp 2 ![4, 0, 0] := by
  rfl

@[simp]
lemma twoGridOptimalAps_one : twoGridOptimalAps 1 = WithLp.toLp 2 ![0, 4, 0] := by
  rfl

private lemma toEuclideanLin_twoGridOptimalAps_zero :
    twoGridMatrix.toEuclideanLin (twoGridOptimalAps 0) = WithLp.toLp 2 ![4, 0] := by
  ext m
  change twoGridMatrix.mulVec (twoGridOptimalAps 0) m = (![(4 : ℝ), 0] : Fin 2 → ℝ) m
  fin_cases m <;>
    simp [twoGridMatrix, twoGridOptimalAps, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma toEuclideanLin_twoGridOptimalAps_one :
    twoGridMatrix.toEuclideanLin (twoGridOptimalAps 1) = WithLp.toLp 2 ![0, 4] := by
  ext m
  change twoGridMatrix.mulVec (twoGridOptimalAps 1) m = (![(0 : ℝ), 4] : Fin 2 → ℝ) m
  fin_cases m <;>
    simp [twoGridMatrix, twoGridOptimalAps, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- At `twoGridOptimalAps`, the sample-mean subproblem objective vanishes (`= 0`). -/
theorem apsMeanSubproblemObjective_twoGridOptimalAps :
    apsMeanSubproblemObjective twoGridMatrix twoGridClusters twoGridObservations
      twoGridOptimalAps = 0 := by
  rw [apsMeanSubproblemObjective_def, Fin.sum_univ_two,
    toEuclideanLin_twoGridOptimalAps_zero, centroid_twoGridClusters_zero,
    toEuclideanLin_twoGridOptimalAps_one, centroid_twoGridClusters_one]
  simp

/-- At `twoGridOptimalAps`, the empirical subproblem objective equals `5` due to within-grid RSRP
variance (`1` on grid `0` plus `4` on grid `1`). -/
theorem apsSubproblemObjective_twoGridOptimalAps :
    apsSubproblemObjective twoGridMatrix twoGridClusters twoGridObservations
      twoGridOptimalAps = 5 := by
  rw [apsSubproblemObjective_def, Fin.sum_univ_two,
    toEuclideanLin_twoGridOptimalAps_zero, toEuclideanLin_twoGridOptimalAps_one]
  have h0 : twoGridClusters 0 = {0, 1} := rfl
  have h1 : twoGridClusters 1 = {2, 3} := rfl
  rw [h0, h1]
  simp only [Finset.card_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.card_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, twoGridObservations]
  norm_num

/-- Non-trivial variance gap: the empirical and sample-mean objectives take strictly distinct values
(`5 ≠ 0`) at `twoGridOptimalAps`. -/
theorem apsSubproblemObjective_ne_apsMeanSubproblemObjective_twoGrid :
    apsSubproblemObjective twoGridMatrix twoGridClusters twoGridObservations twoGridOptimalAps ≠
      apsMeanSubproblemObjective twoGridMatrix twoGridClusters twoGridObservations
        twoGridOptimalAps := by
  rw [apsSubproblemObjective_twoGridOptimalAps, apsMeanSubproblemObjective_twoGridOptimalAps]
  norm_num

private lemma twoGridOptimalAps_mem_lscmFeasibleSet (k : Fin 2) :
    twoGridOptimalAps k ∈ lscmFeasibleSet (Fin 3) 1 := by
  fin_cases k <;> dsimp
  · have hsub : Function.support (twoGridOptimalAps 0 : Fin 3 → ℝ) ⊆ ({0} : Finset (Fin 3)) := by
      intro j hj
      fin_cases j <;> simp [twoGridOptimalAps] at hj ⊢
    rw [mem_lscmFeasibleSet_iff]
    refine ⟨(NormedSpace.l0Encard_le_of_support_subset hsub).trans (by simp), fun j ↦ ?_⟩
    fin_cases j <;> simp [twoGridOptimalAps]
  · have hsub : Function.support (twoGridOptimalAps 1 : Fin 3 → ℝ) ⊆ ({1} : Finset (Fin 3)) := by
      intro j hj
      fin_cases j <;> simp [twoGridOptimalAps] at hj ⊢
    rw [mem_lscmFeasibleSet_iff]
    refine ⟨(NormedSpace.l0Encard_le_of_support_subset hsub).trans (by simp), fun j ↦ ?_⟩
    fin_cases j <;> simp [twoGridOptimalAps]

/-- Concrete verification of `apsSubproblemSolutionSet_eq` and
`mem_apsSubproblemSolutionSet_iff_forall`: despite the nonzero empirical variance `5 ≠ 0`,
`twoGridOptimalAps` is a global 1-sparse nonnegative minimizer of `apsSubproblemObjective`. -/
theorem twoGridOptimalAps_mem_apsSubproblemSolutionSet :
    twoGridOptimalAps ∈
      apsSubproblemSolutionSet twoGridMatrix twoGridClusters twoGridObservations 1 := by
  rw [mem_apsSubproblemSolutionSet_iff_forall twoGridClusters_nonempty]
  intro k
  rw [mem_lscmSolutionSet_iff]
  refine ⟨twoGridOptimalAps_mem_lscmFeasibleSet k, fun z _ ↦ ?_⟩
  have hzero :
      lscmObjective twoGridMatrix ((twoGridClusters k).centroid ℝ twoGridObservations)
        (twoGridOptimalAps k) = 0 := by
    fin_cases k <;> dsimp
    · rw [lscmObjective_def, toEuclideanLin_twoGridOptimalAps_zero,
        centroid_twoGridClusters_zero, sub_self, norm_zero, sq]; ring
    · rw [lscmObjective_def, toEuclideanLin_twoGridOptimalAps_one,
        centroid_twoGridClusters_one, sub_self, norm_zero, sq]; ring
  rw [hzero]
  exact lscmObjective_nonneg _ _ z

end Papers.arxiv_2509_19342
