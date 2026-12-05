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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2509_19342.SparseApsEstimation

import Mathlib.Tactic.FinCases

/-!
# GM-NNOMP Sparse Recovery and Joint Alternating Optimization (JGCCAE)

This module formalizes Section IV-B.2 (the geometry- and missing-value-aware nonnegative orthogonal
matching pursuit algorithm GM-NNOMP, its geometric radial-basis angular weights, missing-value-aware
constrained nonnegative least squares, iterate carrier, stopping rule, full geometric/missing-beam
step specialization, and sparsity/residual loop invariants) and Section IV-C (Algorithm 2: Joint
Grid Construction and Channel APS Estimation `JGCCAE`, its outer-loop state, step relation,
partition/sparsity invariants, and exact block-coordinate descent properties) of Qin et al.
(`arXiv:2509.19342v1`).

## Main declarations

- `Papers.arxiv_2509_19342.normalizedCol`, `Papers.arxiv_2509_19342.normalizedMatrix`,
  `Papers.arxiv_2509_19342.wnompAtomScore`: `ℓ₂`-normalized measurement columns, normalized
  coefficient matrix, and baseline WNOMP column-selection score.
- `Papers.arxiv_2509_19342.bsRelativeAzimuth`, `Papers.arxiv_2509_19342.bsRelativeElevation`,
  `Papers.arxiv_2509_19342.geometricAngularWeight`,
  `Papers.arxiv_2509_19342.gmNnompGeomWeights`, `Papers.arxiv_2509_19342.gmNnompAtomScore`:
  BS-to-grid relative LoS angles, RBF geometric angular weights, and geometry-weighted atom score.
- `Papers.arxiv_2509_19342.minObservedRsrp`,
  `Papers.arxiv_2509_19342.missingAwareNnlsFeasible`,
  `Papers.arxiv_2509_19342.missingAwareNnlsObjective`, `Papers.arxiv_2509_19342.OmpIterate`,
  `Papers.arxiv_2509_19342.gmNnompInit`, `Papers.arxiv_2509_19342.gmNnompShouldStop`,
  `Papers.arxiv_2509_19342.IsGmNnompStep`, `Papers.arxiv_2509_19342.IsFullGmNnompStep`,
  `Papers.arxiv_2509_19342.IsGmNnompOutput`,
  `Papers.arxiv_2509_19342.gmNnomp_reachable_invariants`: observed-beam minimum threshold,
  missing-value-aware NNLS subproblem, GM-NNOMP step and complete-execution relations, and reachable
  loop invariants.
- `Papers.arxiv_2509_19342.JgccaeIterate`, `Papers.arxiv_2509_19342.jgccaeInit`,
  `Papers.arxiv_2509_19342.IsJgccaeStep`, `Papers.arxiv_2509_19342.jgccae_reachable_invariants`,
  `Papers.arxiv_2509_19342.mrLscmObjective_le_of_mem_apsMeanSubproblemSolutionSet`,
  `Papers.arxiv_2509_19342.mrLscmObjective_descent_of_grid_and_aps_min`,
  `Papers.arxiv_2509_19342.mrLscmObjective_descent_of_aps_and_grid_min`: Algorithm 2 (`JGCCAE`)
  iterate carrier, outer-loop transition, reachable partition/sparsity invariants, and exact
  block-minimization joint objective descent.
- `Papers.arxiv_2509_19342.isGmNnompStep_twoGridOmpIterate`,
  `Papers.arxiv_2509_19342.isGmNnompOutput_missingBeam`,
  `Papers.arxiv_2509_19342.isJgccaeStep_twoGrid`: concrete greedy recovery, missing-beam LoS
  tie-breaking, and multi-grid JGCCAE outer-step verifications.

## Source correspondence

- `main.tex` (`arXiv:2509.19342v1`):
  - Section IV-B.2 (`\label{alg:GM-NNOMP}`, lines 357–388): `normalizedCol`, `normalizedMatrix`,
    `wnompAtomScore`, `bsRelativeAzimuth`, `bsRelativeElevation`, `geometricAngularWeight`,
    `gmNnompGeomWeights`, `gmNnompAtomScore`, `minObservedRsrp`, `missingAwareNnlsFeasible`,
    `missingAwareNnlsObjective`, `OmpIterate`, `gmNnompInit`, `gmNnompShouldStop`, `IsGmNnompStep`,
    `IsFullGmNnompStep`, `IsGmNnompOutput`, `IsGmNnompStep.invariants_of_not_shouldStop`,
    `gmNnomp_reachable_invariants`, `IsGmNnompOutput.mem_lscmFeasibleSet`.
  - Section IV-C (`\label{alg:JGCCAE}`, lines 389–411): `JgccaeIterate`, `jgccaeInit`,
    `IsJgccaeStep`, `IsJgccaeStep.invariants`, `IsJgccaeStep.mem_mrLscmFeasibleSet_of_nonempty`,
    `jgccae_reachable_invariants`, plus exact block-minimization descent counterparts
    `mrLscmObjective_le_of_mem_apsMeanSubproblemSolutionSet`,
    `mrLscmObjective_descent_of_grid_and_aps_min`, and
    `mrLscmObjective_descent_of_aps_and_grid_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19342

open PaperLib ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Column Normalization, Geometric Weights, and GM-NNOMP -/

/-- `ℓ₂`-normalized `j`-th column vector `â_j = a_j / ‖a_j‖₂` of `A` in `EuclideanSpace ℝ μ`,
using canonical `Matrix.col`. -/
noncomputable def normalizedCol {μ ν : Type*} [Fintype μ]
    (A : Matrix μ ν ℝ) (j : ν) : EuclideanSpace ℝ μ :=
  (‖WithLp.toLp 2 (A.col j)‖)⁻¹ • WithLp.toLp 2 (A.col j)

lemma normalizedCol_def {μ ν : Type*} [Fintype μ] (A : Matrix μ ν ℝ) (j : ν) :
    normalizedCol A j = (‖WithLp.toLp 2 (A.col j)‖)⁻¹ • WithLp.toLp 2 (A.col j) := by
  rfl

/-- Column-wise `ℓ₂`-normalized measurement matrix `Â = [â_1, …, â_{N_A}]`
(`\label{alg:GM-NNOMP}`, Step 2). -/
noncomputable def normalizedMatrix {μ ν : Type*} [Fintype μ]
    (A : Matrix μ ν ℝ) : Matrix μ ν ℝ :=
  Matrix.of fun m j ↦ normalizedCol A j m

@[simp]
lemma normalizedMatrix_apply {μ ν : Type*} [Fintype μ] (A : Matrix μ ν ℝ) (m : μ) (j : ν) :
    normalizedMatrix A m j = normalizedCol A j m := by
  rfl

/-- Every nonzero measurement column has unit Euclidean norm after `normalizedCol`. -/
theorem norm_normalizedCol {μ ν : Type*} [Fintype μ] {A : Matrix μ ν ℝ} {j : ν}
    (h : WithLp.toLp 2 (A.col j) ≠ 0) :
    ‖normalizedCol A j‖ = 1 := by
  rw [normalizedCol_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Baseline WNOMP column-selection score combining normalized residual correlation and relative
column magnitude (Section IV-B.2, line 358). -/
noncomputable def wnompAtomScore {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A : Matrix μ ν ℝ) (r : EuclideanSpace ℝ μ) (j : ν) : ℝ :=
  ⟪normalizedCol A j, r⟫ / ‖WithLp.toLp 2 (fun k : ν ↦ ⟪normalizedCol A k, r⟫)‖ +
    ‖WithLp.toLp 2 (A.col j)‖ / ∑ k : ν, ‖WithLp.toLp 2 (A.col k)‖

lemma wnompAtomScore_def {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A : Matrix μ ν ℝ) (r : EuclideanSpace ℝ μ) (j : ν) :
    wnompAtomScore A r j =
      ⟪normalizedCol A j, r⟫ / ‖WithLp.toLp 2 (fun k : ν ↦ ⟪normalizedCol A k, r⟫)‖ +
        ‖WithLp.toLp 2 (A.col j)‖ / ∑ k : ν, ‖WithLp.toLp 2 (A.col k)‖ := by
  rfl

/-- Relative azimuth angle `θ = arctan((y - y_bs) / (x - x_bs))` between the BS horizontal position
`(xBs, yBs)` and the 2D grid location centroid `pGrid` (`\label{alg:GM-NNOMP}`, Step 3). -/
noncomputable def bsRelativeAzimuth (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs : ℝ) : ℝ :=
  Real.arctan ((pGrid 1 - yBs) / (pGrid 0 - xBs))

lemma bsRelativeAzimuth_def (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs : ℝ) :
    bsRelativeAzimuth pGrid xBs yBs = Real.arctan ((pGrid 1 - yBs) / (pGrid 0 - xBs)) := by
  rfl

/-- Relative elevation angle `φ = arctan(h_bs / √((x - x_bs)² + (y - y_bs)²))` from BS height `hBs`
and horizontal distance to `pGrid` (`\label{alg:GM-NNOMP}`, Step 3). -/
noncomputable def bsRelativeElevation (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs : ℝ) : ℝ :=
  Real.arctan (hBs / Real.sqrt ((pGrid 0 - xBs) ^ 2 + (pGrid 1 - yBs) ^ 2))

lemma bsRelativeElevation_def (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs : ℝ) :
    bsRelativeElevation pGrid xBs yBs hBs =
      Real.arctan (hBs / Real.sqrt ((pGrid 0 - xBs) ^ 2 + (pGrid 1 - yBs) ^ 2)) := by
  rfl

/-- For positive BS height `0 < hBs` and positive horizontal displacement from the BS,
`bsRelativeElevation` lies strictly in `(0, π / 2)`. -/
theorem bsRelativeElevation_mem_Ioo {pGrid : EuclideanSpace ℝ (Fin 2)} {xBs yBs hBs : ℝ}
    (hh : 0 < hBs) (hd : 0 < (pGrid 0 - xBs) ^ 2 + (pGrid 1 - yBs) ^ 2) :
    bsRelativeElevation pGrid xBs yBs hBs ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [bsRelativeElevation_def]
  exact ⟨Real.arctan_pos.mpr (div_pos hh (Real.sqrt_pos.mpr hd)), Real.arctan_lt_pi_div_two _⟩

/-- Radial-basis geometric angular weight
`w_i = exp(-((θ_i - θ)² / σ_θ²) - ((φ_i - φ)² / σ_φ²))` (`\label{alg:GM-NNOMP}`, Step 4). -/
noncomputable def geometricAngularWeight (θ φ σθ σφ θi φi : ℝ) : ℝ :=
  Real.exp (-((θi - θ) ^ 2 / σθ ^ 2) - ((φi - φ) ^ 2 / σφ ^ 2))

lemma geometricAngularWeight_def (θ φ σθ σφ θi φi : ℝ) :
    geometricAngularWeight θ φ σθ σφ θi φi =
      Real.exp (-((θi - θ) ^ 2 / σθ ^ 2) - ((φi - φ) ^ 2 / σφ ^ 2)) := by
  rfl

/-- Every `geometricAngularWeight` is strictly positive. -/
theorem geometricAngularWeight_pos (θ φ σθ σφ θi φi : ℝ) :
    0 < geometricAngularWeight θ φ σθ σφ θi φi := by
  rw [geometricAngularWeight_def]
  exact Real.exp_pos _

/-- Every `geometricAngularWeight` is bounded above by `1`. -/
theorem geometricAngularWeight_le_one (θ φ σθ σφ θi φi : ℝ) :
    geometricAngularWeight θ φ σθ σφ θi φi ≤ 1 := by
  rw [geometricAngularWeight_def, Real.exp_le_one_iff]
  linarith [div_nonneg (sq_nonneg (θi - θ)) (sq_nonneg σθ),
    div_nonneg (sq_nonneg (φi - φ)) (sq_nonneg σφ)]

/-- At the exact BS-to-grid LoS direction `(θ, φ)`, `geometricAngularWeight` attains `1`. -/
@[simp]
theorem geometricAngularWeight_self (θ φ σθ σφ : ℝ) :
    geometricAngularWeight θ φ σθ σφ θ φ = 1 := by
  simp [geometricAngularWeight_def]

/-- For nonzero kernel bandwidths `σθ ≠ 0` and `σφ ≠ 0`, any candidate angle `(θi, φi) ≠ (θ, φ)`
receives a geometric weight strictly less than `1`. -/
theorem geometricAngularWeight_lt_one_of_ne {θ φ σθ σφ θi φi : ℝ}
    (hσθ : σθ ≠ 0) (hσφ : σφ ≠ 0) (hne : (θi, φi) ≠ (θ, φ)) :
    geometricAngularWeight θ φ σθ σφ θi φi < 1 := by
  rw [geometricAngularWeight_def, Real.exp_lt_one_iff]
  by_cases hθ : θi = θ
  · have hφ : φi ≠ φ := fun h ↦ hne (Prod.ext hθ h)
    have hpos : 0 < (φi - φ) ^ 2 / σφ ^ 2 :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hφ)) (sq_pos_of_ne_zero hσφ)
    subst hθ
    linarith [div_nonneg (sq_nonneg (θi - θi)) (sq_nonneg σθ)]
  · have hpos : 0 < (θi - θ) ^ 2 / σθ ^ 2 :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hθ)) (sq_pos_of_ne_zero hσθ)
    linarith [div_nonneg (sq_nonneg (φi - φ)) (sq_nonneg σφ)]

/-- Candidate-angle RBF weight vector `w_j` computed from the grid location centroid `pGrid` and BS
3D coordinates `(xBs, yBs, hBs)` via `bsRelativeAzimuth`, `bsRelativeElevation`, and
`geometricAngularWeight` (`\label{alg:GM-NNOMP}`, Steps 3–4). -/
noncomputable def gmNnompGeomWeights {ν : Type*}
    (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs σθ σφ : ℝ)
    (candAngle : ν → ℝ × ℝ) (j : ν) : ℝ :=
  geometricAngularWeight (bsRelativeAzimuth pGrid xBs yBs)
    (bsRelativeElevation pGrid xBs yBs hBs) σθ σφ (candAngle j).1 (candAngle j).2

@[simp]
lemma gmNnompGeomWeights_apply {ν : Type*}
    (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs σθ σφ : ℝ)
    (candAngle : ν → ℝ × ℝ) (j : ν) :
    gmNnompGeomWeights pGrid xBs yBs hBs σθ σφ candAngle j =
      geometricAngularWeight (bsRelativeAzimuth pGrid xBs yBs)
        (bsRelativeElevation pGrid xBs yBs hBs) σθ σφ (candAngle j).1 (candAngle j).2 := by
  rfl

/-- Every entry of `gmNnompGeomWeights` is strictly positive. -/
theorem gmNnompGeomWeights_pos {ν : Type*}
    (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs σθ σφ : ℝ)
    (candAngle : ν → ℝ × ℝ) (j : ν) :
    0 < gmNnompGeomWeights pGrid xBs yBs hBs σθ σφ candAngle j :=
  geometricAngularWeight_pos _ _ _ _ _ _

/-- Every entry of `gmNnompGeomWeights` is bounded above by `1`. -/
theorem gmNnompGeomWeights_le_one {ν : Type*}
    (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs σθ σφ : ℝ)
    (candAngle : ν → ℝ × ℝ) (j : ν) :
    gmNnompGeomWeights pGrid xBs yBs hBs σθ σφ candAngle j ≤ 1 :=
  geometricAngularWeight_le_one _ _ _ _ _ _

/-- Geometry-weighted atom-selection correlation `w_j · ⟪â_j, r_S⟫`
(`\label{alg:GM-NNOMP}`, Step 8). -/
noncomputable def gmNnompAtomScore {μ ν : Type*} [Fintype μ]
    (A : Matrix μ ν ℝ) (w : ν → ℝ) (r : EuclideanSpace ℝ μ) (j : ν) : ℝ :=
  w j * ⟪normalizedCol A j, r⟫

@[simp]
lemma gmNnompAtomScore_apply {μ ν : Type*} [Fintype μ]
    (A : Matrix μ ν ℝ) (w : ν → ℝ) (r : EuclideanSpace ℝ μ) (j : ν) :
    gmNnompAtomScore A w r j = w j * ⟪normalizedCol A j, r⟫ := by
  rfl

/-- Minimum observed RSRP value `min_{m ∈ Ω} y_m` across a nonempty valid beam set `Ω`, defining the
missing-beam upper threshold `y_min` (`\label{alg:GM-NNOMP}`, Step 10 & line 387). -/
noncomputable def minObservedRsrp {μ : Type*} {Ω : Finset μ} (hΩ : Ω.Nonempty)
    (y : EuclideanSpace ℝ μ) : ℝ :=
  Ω.inf' hΩ fun m ↦ y m

lemma minObservedRsrp_def {μ : Type*} {Ω : Finset μ} (hΩ : Ω.Nonempty) (y : EuclideanSpace ℝ μ) :
    minObservedRsrp hΩ y = Ω.inf' hΩ fun m ↦ y m := by
  rfl

/-- `minObservedRsrp hΩ y` bounds every valid beam RSRP `y m` (`m ∈ Ω`) from below. -/
theorem minObservedRsrp_le {μ : Type*} {Ω : Finset μ} (hΩ : Ω.Nonempty) (y : EuclideanSpace ℝ μ)
    {m : μ} (hm : m ∈ Ω) :
    minObservedRsrp hΩ y ≤ y m :=
  Finset.inf'_le (fun m ↦ y m) hm

/-- When all observed beam RSRPs are nonnegative, `minObservedRsrp hΩ y` is nonnegative. -/
theorem minObservedRsrp_nonneg {μ : Type*} {Ω : Finset μ} (hΩ : Ω.Nonempty)
    {y : EuclideanSpace ℝ μ} (hy : ∀ m ∈ Ω, 0 ≤ y m) :
    0 ≤ minObservedRsrp hΩ y := by
  rw [minObservedRsrp_def, Finset.le_inf'_iff]
  exact hy

/-- Feasible set of the missing-value-aware support-constrained NNLS subproblem in GM-NNOMP
(`\label{alg:GM-NNOMP}`, Step 10): support contained in `S`, entrywise nonnegativity `x ≥ 0`, and
upper bound `(A x)_m ≤ yMin` on missing beams `m ∉ Ω`. -/
def missingAwareNnlsFeasible {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (S : Finset ν) (yMin : ℝ) : Set (EuclideanSpace ℝ ν) :=
  {x | (∀ j, j ∉ S → x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ ∀ m, m ∉ Ω → A.toEuclideanLin x m ≤ yMin}

@[simp]
lemma mem_missingAwareNnlsFeasible_iff {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {Ω : Finset μ} {S : Finset ν} {yMin : ℝ} {x : EuclideanSpace ℝ ν} :
    x ∈ missingAwareNnlsFeasible A Ω S yMin ↔
      (∀ j, j ∉ S → x j = 0) ∧ (∀ j, 0 ≤ x j) ∧ ∀ m, m ∉ Ω → A.toEuclideanLin x m ≤ yMin := by
  rfl

/-- Least-squares objective `∑_{m ∈ Ω} ((A x)_m - y_m)²` on the observed beam set `Ω` for the
missing-value-aware NNLS update (`\label{alg:GM-NNOMP}`, Step 10). -/
noncomputable def missingAwareNnlsObjective {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) : ℝ :=
  ∑ m ∈ Ω, (A.toEuclideanLin x m - y m) ^ 2

lemma missingAwareNnlsObjective_def {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    missingAwareNnlsObjective A Ω y x = ∑ m ∈ Ω, (A.toEuclideanLin x m - y m) ^ 2 := by
  rfl

/-- `missingAwareNnlsObjective` is always nonnegative. -/
theorem missingAwareNnlsObjective_nonneg {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (y : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ ν) :
    0 ≤ missingAwareNnlsObjective A Ω y x := by
  rw [missingAwareNnlsObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Whenever `0 ≤ yMin`, the zero vector is feasible for `missingAwareNnlsFeasible`. -/
theorem zero_mem_missingAwareNnlsFeasible {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (S : Finset ν) {yMin : ℝ} (hy : 0 ≤ yMin) :
    (0 : EuclideanSpace ℝ ν) ∈ missingAwareNnlsFeasible A Ω S yMin := by
  rw [mem_missingAwareNnlsFeasible_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl, fun _ _ ↦ by simpa using hy⟩

/-- Every vector in `missingAwareNnlsFeasible A Ω S yMin` with `S.card ≤ C` automatically belongs to
the sparse nonnegative feasible set `lscmFeasibleSet ν C`. -/
theorem mem_lscmFeasibleSet_of_mem_missingAwareNnlsFeasible {μ ν : Type*}
    [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {Ω : Finset μ} {S : Finset ν} {yMin : ℝ} {x : EuclideanSpace ℝ ν} {C : ℕ}
    (hx : x ∈ missingAwareNnlsFeasible A Ω S yMin) (hS : S.card ≤ C) :
    x ∈ lscmFeasibleSet ν C := by
  rw [mem_lscmFeasibleSet_iff]
  refine ⟨?_, hx.2.1⟩
  have hsub : Function.support (x : ν → ℝ) ⊆ (S : Set ν) := fun j hj ↦ by
    by_contra hjS
    exact Function.mem_support.mp hj (hx.1 j hjS)
  exact (NormedSpace.l0Encard_le_of_support_subset hsub).trans (by simpa using hS)

/-- Loop iterate carrier `(x, S, r_S)` of GM-NNOMP. -/
@[ext]
structure OmpIterate (μ ν : Type*) where
  /-- Current sparse nonnegative channel APS estimate `x ∈ ℝ^ν`. -/
  aps : EuclideanSpace ℝ ν
  /-- Current active support index set `S ⊆ ν`. -/
  activeSupport : Finset ν
  /-- Current beam-space residual vector `r_S ∈ ℝ^μ`. -/
  residual : EuclideanSpace ℝ μ

/-- Initial GM-NNOMP iterate `x = 0`, `S = ∅`, `r_S = y` (`\label{alg:GM-NNOMP}`, Step 6). -/
def gmNnompInit {μ ν : Type*} (y : EuclideanSpace ℝ μ) : OmpIterate μ ν := ⟨0, ∅, y⟩

@[simp]
lemma gmNnompInit_aps {μ ν : Type*} (y : EuclideanSpace ℝ μ) :
    (gmNnompInit (ν := ν) y).aps = 0 := by rfl

@[simp]
lemma gmNnompInit_activeSupport {μ ν : Type*} (y : EuclideanSpace ℝ μ) :
    (gmNnompInit (ν := ν) y).activeSupport = ∅ := by rfl

@[simp]
lemma gmNnompInit_residual {μ ν : Type*} (y : EuclideanSpace ℝ μ) :
    (gmNnompInit (ν := ν) y).residual = y := by rfl

/-- The initial GM-NNOMP iterate has feasible APS `0 ∈ lscmFeasibleSet ν C`. -/
theorem gmNnompInit_aps_mem_lscmFeasibleSet {μ ν : Type*} (y : EuclideanSpace ℝ μ) (C : ℕ) :
    (gmNnompInit (ν := ν) y).aps ∈ lscmFeasibleSet ν C := by
  rw [gmNnompInit_aps]
  exact zero_mem_lscmFeasibleSet ν C

/-- Termination predicate `(∀ j ∉ S, ⟪â_j, r_S⟫ < 0) ∨ C ≤ |S|` of GM-NNOMP
(`\label{alg:GM-NNOMP}`, Step 14). -/
def gmNnompShouldStop {μ ν : Type*} [Fintype μ]
    (A : Matrix μ ν ℝ) (C : ℕ) (iter : OmpIterate μ ν) : Prop :=
  (∀ j : ν, j ∉ iter.activeSupport → ⟪normalizedCol A j, iter.residual⟫ < 0) ∨
    C ≤ iter.activeSupport.card

@[simp]
lemma gmNnompShouldStop_iff {μ ν : Type*} [Fintype μ]
    {A : Matrix μ ν ℝ} {C : ℕ} {iter : OmpIterate μ ν} :
    gmNnompShouldStop A C iter ↔
      (∀ j : ν, j ∉ iter.activeSupport → ⟪normalizedCol A j, iter.residual⟫ < 0) ∨
        C ≤ iter.activeSupport.card := by
  rfl

/-- When the unselected atom set `Finset.univ \ iter.activeSupport` is nonempty, `gmNnompShouldStop`
matches `max_{j ∈ Sᶜ} ⟪â_j, r_S⟫ < 0 ∨ C ≤ |S|` (`\label{alg:GM-NNOMP}`, Step 14). -/
theorem gmNnompShouldStop_iff_sup'_lt_zero {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {C : ℕ} {iter : OmpIterate μ ν}
    (hcompl : (Finset.univ \ iter.activeSupport).Nonempty) :
    gmNnompShouldStop A C iter ↔
      (Finset.univ \ iter.activeSupport).sup' hcompl
          (fun j ↦ ⟪normalizedCol A j, iter.residual⟫) < 0 ∨
        C ≤ iter.activeSupport.card := by
  rw [gmNnompShouldStop_iff, Finset.sup'_lt_iff]
  refine or_congr_left ?_
  constructor
  · intro h j hj
    exact h j (Finset.mem_sdiff.mp hj).2
  · intro h j hj
    exact h j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Relational specification of one outer iteration of GM-NNOMP (`\label{alg:GM-NNOMP}`, Steps
8–13): greedy selection of an unselected atom `q` maximizing `gmNnompAtomScore`,
missing-value-aware constrained NNLS minimization on `insert q iter.activeSupport`, support pruning
`S ← supp(x)`, and residual update `r_S = y - A x`. -/
def IsGmNnompStep {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (w : ν → ℝ) (y : EuclideanSpace ℝ μ) (yMin : ℝ)
    (iter next : OmpIterate μ ν) : Prop :=
  ∃ q : ν,
    q ∉ iter.activeSupport ∧
    (∀ j : ν, j ∉ iter.activeSupport →
      gmNnompAtomScore A w iter.residual j ≤ gmNnompAtomScore A w iter.residual q) ∧
    next.aps ∈ missingAwareNnlsFeasible A Ω (insert q iter.activeSupport) yMin ∧
    IsMinOn (missingAwareNnlsObjective A Ω y)
      (missingAwareNnlsFeasible A Ω (insert q iter.activeSupport) yMin) next.aps ∧
    (∀ j : ν, j ∈ next.activeSupport ↔ next.aps j ≠ 0) ∧
    next.residual = y - A.toEuclideanLin next.aps

/-- Every GM-NNOMP step executed while `¬ gmNnompShouldStop A C iter` produces a feasible sparse
nonnegative APS `next.aps ∈ lscmFeasibleSet ν C`, maintains `next.residual = y - A next.aps`, and
keeps `next.activeSupport.card ≤ C`. -/
theorem IsGmNnompStep.invariants_of_not_shouldStop {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {Ω : Finset μ} {w : ν → ℝ} {y : EuclideanSpace ℝ μ} {yMin : ℝ} {C : ℕ}
    {iter next : OmpIterate μ ν} (hcont : ¬ gmNnompShouldStop A C iter)
    (hstep : IsGmNnompStep A Ω w y yMin iter next) :
    next.aps ∈ lscmFeasibleSet ν C ∧
      next.residual = y - A.toEuclideanLin next.aps ∧ next.activeSupport.card ≤ C := by
  rw [gmNnompShouldStop_iff, not_or, not_le] at hcont
  rcases hstep with ⟨q, hq_not_mem, _, hfeas, _, hsupp, hres⟩
  have hcard_ins : (insert q iter.activeSupport).card ≤ C := by
    rw [Finset.card_insert_of_notMem hq_not_mem]
    exact Nat.succ_le_of_lt hcont.2
  have hsub : next.activeSupport ⊆ insert q iter.activeSupport := fun j hj ↦ by
    by_contra hj_not
    exact (hsupp j).mp hj (hfeas.1 j hj_not)
  exact ⟨mem_lscmFeasibleSet_of_mem_missingAwareNnlsFeasible hfeas hcard_ins,
    hres, (Finset.card_le_card hsub).trans hcard_ins⟩

/-- Starting from `gmNnompInit y`, every iterate reachable by guarded GM-NNOMP steps satisfies
`iter.aps ∈ lscmFeasibleSet ν C`, `iter.residual = y - A iter.aps`, and
`iter.activeSupport.card ≤ C`. -/
theorem gmNnomp_reachable_invariants {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (w : ν → ℝ) (y : EuclideanSpace ℝ μ) (yMin : ℝ) (C : ℕ)
    {iter : OmpIterate μ ν}
    (hreach : Relation.ReflTransGen
      (fun u v ↦ ¬ gmNnompShouldStop A C u ∧ IsGmNnompStep A Ω w y yMin u v)
      (gmNnompInit y) iter) :
    iter.aps ∈ lscmFeasibleSet ν C ∧
      iter.residual = y - A.toEuclideanLin iter.aps ∧ iter.activeSupport.card ≤ C := by
  induction hreach with
  | refl => exact ⟨gmNnompInit_aps_mem_lscmFeasibleSet y C, by simp, by simp⟩
  | tail _ hstep _ => exact hstep.2.invariants_of_not_shouldStop hstep.1

/-- Full GM-NNOMP single-step relation wiring Steps 3–4 (`gmNnompGeomWeights`) and Step 10
(`minObservedRsrp hΩ y`) into `IsGmNnompStep` (`\label{alg:GM-NNOMP}`, Steps 3–13). -/
def IsFullGmNnompStep {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (hΩ : Ω.Nonempty)
    (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs σθ σφ : ℝ)
    (candAngle : ν → ℝ × ℝ) (y : EuclideanSpace ℝ μ)
    (iter next : OmpIterate μ ν) : Prop :=
  IsGmNnompStep A Ω (gmNnompGeomWeights pGrid xBs yBs hBs σθ σφ candAngle)
    y (minObservedRsrp hΩ y) iter next

/-- Input-output relation of a complete GM-NNOMP execution (`\label{alg:GM-NNOMP}`, Steps 1–14):
starting from `gmNnompInit y`, guarded `IsFullGmNnompStep` transitions reach a terminal iterate
`out` satisfying `gmNnompShouldStop A C out` with `out.aps = xOut`. -/
def IsGmNnompOutput {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℝ) (Ω : Finset μ) (hΩ : Ω.Nonempty)
    (pGrid : EuclideanSpace ℝ (Fin 2)) (xBs yBs hBs σθ σφ : ℝ)
    (candAngle : ν → ℝ × ℝ) (C : ℕ) (y : EuclideanSpace ℝ μ)
    (xOut : EuclideanSpace ℝ ν) : Prop :=
  ∃ out : OmpIterate μ ν,
    Relation.ReflTransGen
      (fun u v ↦ ¬ gmNnompShouldStop A C u ∧
        IsFullGmNnompStep A Ω hΩ pGrid xBs yBs hBs σθ σφ candAngle y u v)
      (gmNnompInit y) out ∧
    gmNnompShouldStop A C out ∧
    out.aps = xOut

/-- Every output vector `xOut` produced by `IsGmNnompOutput` satisfies the sparse nonnegative
feasibility constraint `xOut ∈ lscmFeasibleSet ν C`. -/
theorem IsGmNnompOutput.mem_lscmFeasibleSet {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {Ω : Finset μ} {hΩ : Ω.Nonempty}
    {pGrid : EuclideanSpace ℝ (Fin 2)} {xBs yBs hBs σθ σφ : ℝ}
    {candAngle : ν → ℝ × ℝ} {C : ℕ} {y : EuclideanSpace ℝ μ}
    {xOut : EuclideanSpace ℝ ν}
    (hout : IsGmNnompOutput A Ω hΩ pGrid xBs yBs hBs σθ σφ candAngle C y xOut) :
    xOut ∈ lscmFeasibleSet ν C := by
  rcases hout with ⟨out, hreach, _, rfl⟩
  exact (gmNnomp_reachable_invariants A Ω
    (gmNnompGeomWeights pGrid xBs yBs hBs σθ σφ candAngle)
    y (minObservedRsrp hΩ y) C hreach).1

/-! ### Algorithm 2 (JGCCAE) and Joint Alternating Optimization -/

/-- Outer-loop state `(G, p̄, x)` of Algorithm 2, storing the current grid
clusters `clusters`, grid 2D spatial centroids `centroids`, and per-grid sparse channel APS
estimates `aps`. -/
@[ext]
structure JgccaeIterate (κ ν ι : Type*) where
  /-- Current sample index clusters `{G_k}_{k ∈ κ}`. -/
  clusters : κ → Finset ι
  /-- Current 2D spatial grid centroids `{p̄_k}_{k ∈ κ}`. -/
  centroids : κ → EuclideanSpace ℝ (Fin 2)
  /-- Current per-grid sparse nonnegative channel APS estimates `{x_k}_{k ∈ κ}`. -/
  aps : κ → EuclideanSpace ℝ ν

/-- Initial JGCCAE state induced by an initial grid partition `G₀` (`\label{alg:JGCCAE}`,
Initialization): sets `clusters = G₀`, `centroids k = (G₀ k).centroid ℝ pHat`, and `aps = 0`. -/
noncomputable def jgccaeInit {κ ι : Type*} (ν : Type*)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (G₀ : κ → Finset ι) :
    JgccaeIterate κ ν ι where
  clusters := G₀
  centroids k := (G₀ k).centroid ℝ pHat
  aps := 0

@[simp]
lemma jgccaeInit_clusters {κ ι : Type*} (ν : Type*)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (G₀ : κ → Finset ι) :
    (jgccaeInit ν pHat G₀).clusters = G₀ := by
  rfl

@[simp]
lemma jgccaeInit_centroids {κ ι : Type*} (ν : Type*)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (G₀ : κ → Finset ι) (k : κ) :
    (jgccaeInit ν pHat G₀).centroids k = (G₀ k).centroid ℝ pHat := by
  rfl

@[simp]
lemma jgccaeInit_aps {κ ι : Type*} (ν : Type*)
    (pHat : ι → EuclideanSpace ℝ (Fin 2)) (G₀ : κ → Finset ι) :
    (jgccaeInit ν pHat G₀).aps = 0 := by
  rfl

/-- Relational specification of one outer iteration of Algorithm 2 (`\label{alg:JGCCAE}`, Steps
2–7): per-grid `GM-NNOMP` execution on the sample-mean RSRP vector `(curr.clusters k).centroid ℝ y`
at `curr.centroids k`, nearest-neighbor Voronoi reassignment `IsOptimalGridAssignment` using
unsquared `validDistance`, and spatial centroid update
`(next.clusters k).centroid ℝ pHat`. -/
def IsJgccaeStep {κ μ ν ι : Type*}
    [DecidableEq κ] [Fintype μ] [Fintype ν] [DecidableEq ν] [Fintype ι]
    (A : Matrix μ ν ℝ) (Ω : κ → Finset μ) (hΩ : ∀ k : κ, (Ω k).Nonempty)
    (xBs yBs hBs σθ σφ : ℝ) (candAngle : ν → ℝ × ℝ) (C : ℕ) (β : ℝ)
    (m : ι → μ → ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2))
    (curr next : JgccaeIterate κ ν ι) : Prop :=
  (∀ k : κ, IsGmNnompOutput A (Ω k) (hΩ k) (curr.centroids k) xBs yBs hBs σθ σφ
    candAngle C ((curr.clusters k).centroid ℝ y) (next.aps k)) ∧
  (∃ g : ι → κ, IsOptimalGridAssignment A β curr.centroids next.aps m y pHat g ∧
    next.clusters = voronoiCluster Finset.univ g) ∧
  (∀ k : κ, next.centroids k = (next.clusters k).centroid ℝ pHat)

/-- Every outer step `IsJgccaeStep` produces a valid cluster partition `IsClusterPartition`,
feasible sparse nonnegative APS estimates `next.aps k ∈ lscmFeasibleSet ν C`, and exact spatial
centroids `(next.clusters k).centroid ℝ pHat`. -/
theorem IsJgccaeStep.invariants {κ μ ν ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    [Fintype ι] [DecidableEq ι]
    {A : Matrix μ ν ℝ} {Ω : κ → Finset μ} {hΩ : ∀ k : κ, (Ω k).Nonempty}
    {xBs yBs hBs σθ σφ : ℝ} {candAngle : ν → ℝ × ℝ} {C : ℕ} {β : ℝ}
    {m : ι → μ → ℝ} {y : ι → EuclideanSpace ℝ μ}
    {pHat : ι → EuclideanSpace ℝ (Fin 2)} {curr next : JgccaeIterate κ ν ι}
    (hstep : IsJgccaeStep A Ω hΩ xBs yBs hBs σθ σφ candAngle C β m y pHat curr next) :
    IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) next.clusters ∧
      (∀ k : κ, next.aps k ∈ lscmFeasibleSet ν C) ∧
      (∀ k : κ, next.centroids k = (next.clusters k).centroid ℝ pHat) := by
  rcases hstep with ⟨haps, ⟨g, _, hcl⟩, hcent⟩
  refine ⟨?_, fun k ↦ (haps k).mem_lscmFeasibleSet, hcent⟩
  rw [hcl]
  exact isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

/-- Whenever an `IsJgccaeStep` reassignment leaves every grid cluster nonempty, `(next.clusters,
next.aps)` belongs to the joint feasible set `mrLscmFeasibleSet κ ν ι C`. -/
theorem IsJgccaeStep.mem_mrLscmFeasibleSet_of_nonempty {κ μ ν ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    [Fintype ι] [DecidableEq ι]
    {A : Matrix μ ν ℝ} {Ω : κ → Finset μ} {hΩ : ∀ k : κ, (Ω k).Nonempty}
    {xBs yBs hBs σθ σφ : ℝ} {candAngle : ν → ℝ × ℝ} {C : ℕ} {β : ℝ}
    {m : ι → μ → ℝ} {y : ι → EuclideanSpace ℝ μ}
    {pHat : ι → EuclideanSpace ℝ (Fin 2)} {curr next : JgccaeIterate κ ν ι}
    (hstep : IsJgccaeStep A Ω hΩ xBs yBs hBs σθ σφ candAngle C β m y pHat curr next)
    (hne : ∀ k : κ, (next.clusters k).Nonempty) :
    (next.clusters, next.aps) ∈ mrLscmFeasibleSet κ ν ι C := by
  obtain ⟨hpart, haps, _⟩ := hstep.invariants
  exact mem_mrLscmFeasibleSet_iff.mpr ⟨hpart, hne, haps⟩

/-- Along any finite sequence of Algorithm 2 steps (`IsJgccaeStep`) from `jgccaeInit ν pHat G₀`
initialized at a partition `G₀`, every iterate preserves `IsClusterPartition`, per-grid sparse
nonnegative APS feasibility, and exact cluster spatial centroids. -/
theorem jgccae_reachable_invariants {κ μ ν ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    [Fintype ι] [DecidableEq ι]
    (A : Matrix μ ν ℝ) (Ω : κ → Finset μ) (hΩ : ∀ k : κ, (Ω k).Nonempty)
    (xBs yBs hBs σθ σφ : ℝ) (candAngle : ν → ℝ × ℝ) (C : ℕ) (β : ℝ)
    (m : ι → μ → ℝ) (y : ι → EuclideanSpace ℝ μ)
    (pHat : ι → EuclideanSpace ℝ (Fin 2))
    {G₀ : κ → Finset ι}
    (hG₀ : IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) G₀)
    {iter : JgccaeIterate κ ν ι}
    (hreach : Relation.ReflTransGen
      (IsJgccaeStep A Ω hΩ xBs yBs hBs σθ σφ candAngle C β m y pHat)
      (jgccaeInit ν pHat G₀) iter) :
    IsClusterPartition (Finset.univ : Finset ι) (Finset.univ : Finset κ) iter.clusters ∧
      (∀ k : κ, iter.aps k ∈ lscmFeasibleSet ν C) ∧
      (∀ k : κ, iter.centroids k = (iter.clusters k).centroid ℝ pHat) := by
  induction hreach with
  | refl =>
      exact ⟨hG₀, fun _ ↦ zero_mem_lscmFeasibleSet ν C, fun _ ↦ rfl⟩
  | tail _ hstep _ =>
      exact hstep.invariants

/-- Exact block-minimization counterpart: solving the sample-mean channel APS subproblem on
nonempty grids `G` monotonically decreases the full joint objective
`mrLscmObjective`. -/
theorem mrLscmObjective_le_of_mem_apsMeanSubproblemSolutionSet {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]
    {A : Matrix μ ν ℝ} {y : ι → EuclideanSpace ℝ μ} {pHat : ι → EuclideanSpace ℝ (Fin 2)}
    {β : ℝ} {G : κ → Finset ι} {C : ℕ} (hG : ∀ k : κ, (G k).Nonempty)
    {x x' : κ → EuclideanSpace ℝ ν} (hx : x ∈ apsSubproblemFeasibleSet κ ν C)
    (hx' : x' ∈ apsMeanSubproblemSolutionSet A G y C) :
    mrLscmObjective A y pHat β G x' ≤ mrLscmObjective A y pHat β G x := by
  rw [← apsSubproblemSolutionSet_eq A G y C hG, mem_apsSubproblemSolutionSet_iff] at hx'
  rw [mrLscmObjective_eq_apsSubproblemObjective_add_loc A y pHat β G x',
    mrLscmObjective_eq_apsSubproblemObjective_add_loc A y pHat β G x]
  linarith [isMinOn_iff.mp hx'.2 x hx]

/-- Exact block-minimization descent of `mrLscmObjective` across a monotone grid update `G → G'`
followed by an exact sample-mean channel APS minimizer `x → x'`. -/
theorem mrLscmObjective_descent_of_grid_and_aps_min {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
    {A : Matrix μ ν ℝ} {y : ι → EuclideanSpace ℝ μ} {pHat : ι → EuclideanSpace ℝ (Fin 2)}
    {β : ℝ} {C : ℕ} {G G' : κ → Finset ι} {x x' : κ → EuclideanSpace ℝ ν}
    (hGx : (G, x) ∈ mrLscmFeasibleSet κ ν ι C)
    (hG' : G' ∈ gridSubproblemFeasibleSet κ ι)
    (hgrid : gridSubproblemObjective A y pHat β x G' ≤ gridSubproblemObjective A y pHat β x G)
    (hx' : x' ∈ apsMeanSubproblemSolutionSet A G' y C) :
    (G', x') ∈ mrLscmFeasibleSet κ ν ι C ∧
      mrLscmObjective A y pHat β G' x' ≤ mrLscmObjective A y pHat β G x := by
  rw [mem_mrLscmFeasibleSet_iff] at hGx ⊢
  rw [mem_gridSubproblemFeasibleSet_iff] at hG'
  refine ⟨⟨hG'.1, hG'.2,
    mem_apsSubproblemFeasibleSet_iff.mp (mem_apsMeanSubproblemSolutionSet_iff.mp hx').1⟩, ?_⟩
  rw [gridSubproblemObjective_apply, gridSubproblemObjective_apply] at hgrid
  exact (mrLscmObjective_le_of_mem_apsMeanSubproblemSolutionSet hG'.2
    (mem_apsSubproblemFeasibleSet_iff.mpr hGx.2.2) hx').trans hgrid

/-- Exact block-minimization descent of `mrLscmObjective` across an exact sample-mean channel APS
minimizer `x → x'` followed by a monotone grid update `G → G'`. -/
theorem mrLscmObjective_descent_of_aps_and_grid_min {κ μ ν ι : Type*}
    [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
    {A : Matrix μ ν ℝ} {y : ι → EuclideanSpace ℝ μ} {pHat : ι → EuclideanSpace ℝ (Fin 2)}
    {β : ℝ} {C : ℕ} {G G' : κ → Finset ι} {x x' : κ → EuclideanSpace ℝ ν}
    (hGx : (G, x) ∈ mrLscmFeasibleSet κ ν ι C)
    (hx' : x' ∈ apsMeanSubproblemSolutionSet A G y C)
    (hG' : G' ∈ gridSubproblemFeasibleSet κ ι)
    (hgrid : gridSubproblemObjective A y pHat β x' G' ≤ gridSubproblemObjective A y pHat β x' G) :
    (G', x') ∈ mrLscmFeasibleSet κ ν ι C ∧
      mrLscmObjective A y pHat β G' x' ≤ mrLscmObjective A y pHat β G x := by
  rw [mem_mrLscmFeasibleSet_iff] at hGx ⊢
  rw [mem_gridSubproblemFeasibleSet_iff] at hG'
  refine ⟨⟨hG'.1, hG'.2,
    mem_apsSubproblemFeasibleSet_iff.mp (mem_apsMeanSubproblemSolutionSet_iff.mp hx').1⟩, ?_⟩
  rw [gridSubproblemObjective_apply, gridSubproblemObjective_apply] at hgrid
  exact hgrid.trans (mrLscmObjective_le_of_mem_apsMeanSubproblemSolutionSet hGx.2.1
    (mem_apsSubproblemFeasibleSet_iff.mpr hGx.2.2) hx')

/-! ### Concrete GM-NNOMP and JGCCAE Verification -/

/-- Concrete GM-NNOMP iterate `⟨(4, 0, 0), {0}, 0⟩` produced after one greedy step on grid `0`. -/
def twoGridOmpIterate : OmpIterate (Fin 2) (Fin 3) := ⟨WithLp.toLp 2 ![4, 0, 0], {0}, 0⟩

private lemma toEuclideanLin_twoGridIterate_zero :
    twoGridMatrix.toEuclideanLin twoGridOmpIterate.aps = WithLp.toLp 2 ![4, 0] := by
  ext m
  change twoGridMatrix.mulVec twoGridOmpIterate.aps m = (![(4 : ℝ), 0] : Fin 2 → ℝ) m
  fin_cases m <;>
    simp [twoGridOmpIterate, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- One GM-NNOMP step on grid `0` transitions from `gmNnompInit` to `twoGridOmpIterate`, recovering
the exact optimal 1-sparse APS `(4, 0, 0)` and zero residual. -/
theorem isGmNnompStep_twoGridOmpIterate :
    IsGmNnompStep twoGridMatrix Finset.univ (fun _ ↦ 1)
      ((twoGridClusters 0).centroid ℝ twoGridObservations) 0
      (gmNnompInit ((twoGridClusters 0).centroid ℝ twoGridObservations))
      twoGridOmpIterate := by
  refine ⟨0, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    rw [gmNnompInit_residual, centroid_twoGridClusters_zero,
      gmNnompAtomScore_apply, gmNnompAtomScore_apply, one_mul, one_mul]
    have hnorm0 : ‖WithLp.toLp 2 (twoGridMatrix.col 0)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Matrix.col]
    have hscore0 : ⟪normalizedCol twoGridMatrix 0, WithLp.toLp 2 ![4, 0]⟫ = 4 := by
      rw [normalizedCol_def, hnorm0, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two]
      simp [Matrix.col]
    rw [hscore0]
    fin_cases j <;> dsimp
    · rw [hscore0]
    · have hnorm1 : ‖WithLp.toLp 2 (twoGridMatrix.col 1)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Matrix.col]
      rw [normalizedCol_def, hnorm1, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two]
      simp [Matrix.col]
    · have hnorm2 : ‖WithLp.toLp 2 (twoGridMatrix.col 2)‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Matrix.col]; norm_num
      rw [normalizedCol_def, hnorm2, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp [Matrix.col]
      linarith [inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))]
  · rw [mem_missingAwareNnlsFeasible_iff]
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun m hm ↦ absurd (Finset.mem_univ m) hm⟩
    · fin_cases j <;> simp [twoGridOmpIterate] at hj ⊢
    · fin_cases j <;> simp [twoGridOmpIterate]
  · intro z _
    have hobj0 :
        missingAwareNnlsObjective twoGridMatrix Finset.univ
          ((twoGridClusters 0).centroid ℝ twoGridObservations) twoGridOmpIterate.aps = 0 := by
      rw [missingAwareNnlsObjective_def, toEuclideanLin_twoGridIterate_zero,
        centroid_twoGridClusters_zero, Fin.sum_univ_two]
      simp
    rw [hobj0]
    exact missingAwareNnlsObjective_nonneg _ _ _ z
  · intro j; fin_cases j <;> simp [twoGridOmpIterate]
  · rw [toEuclideanLin_twoGridIterate_zero, centroid_twoGridClusters_zero, sub_self]
    rfl

/-- At `twoGridOmpIterate`, GM-NNOMP satisfies `gmNnompShouldStop` for sparsity budget `C = 1`. -/
theorem gmNnompShouldStop_twoGridOmpIterate :
    gmNnompShouldStop twoGridMatrix 1 twoGridOmpIterate := by
  rw [gmNnompShouldStop_iff]
  exact Or.inr (by simp [twoGridOmpIterate])

/-- Unit-column `3 × 2` measurement matrix `[[3/5, 0], [0, 3/5], [4/5, 4/5]]` exercising both
LoS geometric tie-breaking and missing-beam NNLS upper-bound truncation (`Ω = {0, 1} ≠ univ`). -/
noncomputable def missingBeamMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![3 / 5, 0], ![0, 3 / 5], ![4 / 5, 4 / 5]]

/-- Proper subset of valid observed beams `Ω = {0, 1} ⊂ Fin 3` (beam `2` is missing). -/
def missingBeamValidSet : Finset (Fin 3) := {0, 1}

/-- `missingBeamValidSet` is nonempty (`0 ∈ {0, 1}`). -/
theorem missingBeamValidSet_nonempty : missingBeamValidSet.Nonempty :=
  ⟨0, by decide⟩

/-- Multi-beam RSRP vector `(5, 5, 0)` on `Fin 3` with valid beams `Ω = {0, 1}` (`y_min = 5`). -/
def missingBeamObs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 5, 0]

/-- Grid location `(1, 0)` at relative azimuth `0` and elevation `π / 4` from BS `(0, 0, 1)`. -/
def missingBeamGridPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Candidate angle pair: atom `0` aligned with BS-to-grid LoS `(0, π / 4)` and atom `1` off-LoS at
`(1, π / 4)`. -/
noncomputable def missingBeamCandAngle : Fin 2 → ℝ × ℝ :=
  ![(0, Real.pi / 4), (1, Real.pi / 4)]

/-- GM-NNOMP iterate after one full geometric/missing-beam step: atom `0` is selected and truncated
by the missing-beam constraint `(4 / 5) x_0 ≤ 5` from unconstrained `25 / 3` to `25 / 4`. -/
noncomputable def missingBeamNextIterate : OmpIterate (Fin 3) (Fin 2) :=
  ⟨WithLp.toLp 2 ![25 / 4, 0], {0}, WithLp.toLp 2 ![5 / 4, 5, -5]⟩

private lemma bsRelativeAngles_missingBeamGridPos :
    bsRelativeAzimuth missingBeamGridPos 0 0 = 0 ∧
      bsRelativeElevation missingBeamGridPos 0 0 1 = Real.pi / 4 := by
  refine ⟨?_, ?_⟩
  · simp [bsRelativeAzimuth_def, missingBeamGridPos]
  · rw [bsRelativeElevation_def]
    have hsq : (missingBeamGridPos 0 - 0) ^ 2 + (missingBeamGridPos 1 - 0) ^ 2 = 1 := by
      simp [missingBeamGridPos]
    rw [hsq, Real.sqrt_one, div_one, Real.arctan_one]

private lemma norm_col_missingBeamMatrix (j : Fin 2) :
    ‖WithLp.toLp 2 (missingBeamMatrix.col j)‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  fin_cases j <;> simp [missingBeamMatrix, Matrix.col] <;> norm_num

private lemma minObservedRsrp_missingBeamObs :
    minObservedRsrp missingBeamValidSet_nonempty missingBeamObs = 5 := by
  refine le_antisymm ?_ ?_
  · simpa [missingBeamObs] using
      minObservedRsrp_le missingBeamValidSet_nonempty missingBeamObs (m := 0) (by decide)
  · rw [minObservedRsrp_def, Finset.le_inf'_iff]
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp [missingBeamObs]
    · rw [Finset.mem_singleton.mp hm']
      simp [missingBeamObs]

private lemma toEuclideanLin_missingBeamNext :
    missingBeamMatrix.toEuclideanLin missingBeamNextIterate.aps =
      WithLp.toLp 2 ![15 / 4, 0, 5] := by
  ext m
  change missingBeamMatrix.mulVec missingBeamNextIterate.aps m =
    (![(15 / 4 : ℝ), 0, 5] : Fin 3 → ℝ) m
  fin_cases m <;>
    simp [missingBeamMatrix, missingBeamNextIterate, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    norm_num

/-- Although both columns of `missingBeamMatrix` have identical raw correlation `3` with
`missingBeamObs`, `gmNnompGeomWeights` strictly breaks the tie in favor of LoS-aligned atom `0`. -/
theorem gmNnompAtomScore_missingBeam_strict_tiebreak :
    let w := gmNnompGeomWeights missingBeamGridPos 0 0 1 1 1 missingBeamCandAngle
    ⟪normalizedCol missingBeamMatrix 0, missingBeamObs⟫ =
      ⟪normalizedCol missingBeamMatrix 1, missingBeamObs⟫ ∧
      gmNnompAtomScore missingBeamMatrix w missingBeamObs 1 <
        gmNnompAtomScore missingBeamMatrix w missingBeamObs 0 := by
  dsimp only
  have hcorr0 : ⟪normalizedCol missingBeamMatrix 0, missingBeamObs⟫ = 3 := by
    rw [normalizedCol_def, norm_col_missingBeamMatrix 0, inv_one, one_smul, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp [missingBeamMatrix, missingBeamObs, Matrix.col]
    norm_num
  have hcorr1 : ⟪normalizedCol missingBeamMatrix 1, missingBeamObs⟫ = 3 := by
    rw [normalizedCol_def, norm_col_missingBeamMatrix 1, inv_one, one_smul, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp [missingBeamMatrix, missingBeamObs, Matrix.col]
    norm_num
  refine ⟨hcorr0.trans hcorr1.symm, ?_⟩
  rw [gmNnompAtomScore_apply, gmNnompAtomScore_apply, hcorr0, hcorr1,
    gmNnompGeomWeights_apply, gmNnompGeomWeights_apply,
    bsRelativeAngles_missingBeamGridPos.1, bsRelativeAngles_missingBeamGridPos.2]
  simp only [missingBeamCandAngle, Matrix.cons_val_zero, Matrix.cons_val_one,
    geometricAngularWeight_self, one_mul]
  have hw1 : geometricAngularWeight 0 (Real.pi / 4) 1 1 1 (Real.pi / 4) < 1 :=
    geometricAngularWeight_lt_one_of_ne one_ne_zero one_ne_zero
      (fun h ↦ one_ne_zero (congrArg Prod.fst h))
  linarith

/-- One full GM-NNOMP step (`IsFullGmNnompStep`) on `missingBeamObs` with incomplete beams
`Ω = {0, 1} ≠ Finset.univ` selects LoS atom `0` and truncates its power to `25 / 4` via the
missing-beam constraint `(A z)_2 ≤ y_min = 5`. -/
theorem isFullGmNnompStep_missingBeam :
    IsFullGmNnompStep missingBeamMatrix missingBeamValidSet missingBeamValidSet_nonempty
      missingBeamGridPos 0 0 1 1 1 missingBeamCandAngle missingBeamObs
      (gmNnompInit missingBeamObs) missingBeamNextIterate := by
  refine ⟨0, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    rw [gmNnompInit_residual]
    fin_cases j
    · exact le_rfl
    · exact gmNnompAtomScore_missingBeam_strict_tiebreak.2.le
  · rw [minObservedRsrp_missingBeamObs, mem_missingAwareNnlsFeasible_iff]
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun m hm ↦ ?_⟩
    · fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · simp [missingBeamNextIterate]
    · fin_cases j <;> simp [missingBeamNextIterate]; norm_num
    · rw [toEuclideanLin_missingBeamNext]
      fin_cases m
      · exact absurd (by decide : (0 : Fin 3) ∈ missingBeamValidSet) hm
      · exact absurd (by decide : (1 : Fin 3) ∈ missingBeamValidSet) hm
      · norm_num
  · rw [minObservedRsrp_missingBeamObs]
    intro z hz
    rw [mem_missingAwareNnlsFeasible_iff] at hz
    have hz1 : z 1 = 0 := hz.1 1 (by decide)
    have hz_ub : (4 / 5 : ℝ) * z 0 ≤ 5 := by
      have hm2 := hz.2.2 2 (by decide : (2 : Fin 3) ∉ missingBeamValidSet)
      change missingBeamMatrix.mulVec z 2 ≤ 5 at hm2
      simp only [missingBeamMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_two, hz1, mul_zero, add_zero] at hm2
      exact hm2
    have hobj_next :
        missingAwareNnlsObjective missingBeamMatrix missingBeamValidSet missingBeamObs
          missingBeamNextIterate.aps = 25 / 16 + 25 := by
      rw [missingAwareNnlsObjective_def, toEuclideanLin_missingBeamNext]
      have hset : missingBeamValidSet = {0, 1} := rfl
      rw [hset, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp [missingBeamObs]
      norm_num
    have hobj_z :
        missingAwareNnlsObjective missingBeamMatrix missingBeamValidSet missingBeamObs z =
          ((3 / 5 : ℝ) * z 0 - 5) ^ 2 + 25 := by
      rw [missingAwareNnlsObjective_def]
      have hset : missingBeamValidSet = {0, 1} := rfl
      rw [hset, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      change (missingBeamMatrix.mulVec z 0 - missingBeamObs 0) ^ 2 +
        (missingBeamMatrix.mulVec z 1 - missingBeamObs 1) ^ 2 = _
      simp only [missingBeamMatrix, missingBeamObs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz1, mul_zero, add_zero]
      ring
    change missingAwareNnlsObjective missingBeamMatrix missingBeamValidSet missingBeamObs
        missingBeamNextIterate.aps ≤
      missingAwareNnlsObjective missingBeamMatrix missingBeamValidSet missingBeamObs z
    rw [hobj_next, hobj_z]
    nlinarith
  · intro j
    fin_cases j <;> simp [missingBeamNextIterate]
  · ext m
    rw [PiLp.sub_apply, toEuclideanLin_missingBeamNext]
    fin_cases m <;> simp [missingBeamObs, missingBeamNextIterate]; norm_num

/-- Complete missing-beam `IsGmNnompOutput` witness (`Ω = {0, 1} ≠ Finset.univ`) terminating at
sparsity budget `C = 1` with sparse nonnegative output `(25 / 4, 0)`. -/
theorem isGmNnompOutput_missingBeam :
    missingBeamValidSet ≠ Finset.univ ∧
      IsGmNnompOutput missingBeamMatrix missingBeamValidSet missingBeamValidSet_nonempty
        missingBeamGridPos 0 0 1 1 1 missingBeamCandAngle 1 missingBeamObs
        (WithLp.toLp 2 ![25 / 4, 0]) := by
  refine ⟨fun h ↦ by
    have hmem : (2 : Fin 3) ∈ missingBeamValidSet := h ▸ Finset.mem_univ 2
    exact absurd hmem (by decide), ?_⟩
  refine ⟨missingBeamNextIterate, Relation.ReflTransGen.single ⟨?_, isFullGmNnompStep_missingBeam⟩,
    ?_, rfl⟩
  · rw [gmNnompShouldStop_iff, not_or]
    refine ⟨fun hall ↦ ?_, by simp⟩
    have h0 := hall 0 (by simp)
    rw [gmNnompInit_residual, normalizedCol_def, norm_col_missingBeamMatrix 0, inv_one, one_smul,
      PiLp.inner_apply, Fin.sum_univ_three] at h0
    simp [missingBeamMatrix, missingBeamObs, Matrix.col] at h0
    norm_num at h0
  · rw [gmNnompShouldStop_iff]
    exact Or.inr (by simp [missingBeamNextIterate])

/-- Sample 2D locations for the 2-grid, 4-sample benchmark: `(1, 0)` on grid `0` (`i = 0, 1`) and
`(1, 1)` on grid `1` (`i = 2, 3`). -/
def twoGridLocations : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1]]

/-- Candidate angles for `twoGridMatrix`: atom `0` aligned with grid `0` LoS `(0, π / 4)`, atom `1`
aligned with grid `1` LoS `(π / 4, arctan(1 / √2))`, and atom `2` at `(0, 0)`. -/
noncomputable def twoGridCandAngle : Fin 3 → ℝ × ℝ :=
  ![(0, Real.pi / 4), (Real.pi / 4, Real.arctan (1 / Real.sqrt 2)), (0, 0)]

/-- Next outer-loop state of Algorithm 2 (`JGCCAE`) on the 2-grid, 4-sample system. -/
noncomputable def twoGridJgccaeNext : JgccaeIterate (Fin 2) (Fin 3) (Fin 4) where
  clusters := twoGridClusters
  centroids k := (twoGridClusters k).centroid ℝ twoGridLocations
  aps := twoGridOptimalAps

private lemma centroid_eq_smul_sum_alg {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (p : ι → E) :
    s.centroid ℝ p = (s.card : ℝ)⁻¹ • ∑ i ∈ s, p i := by
  rw [Finset.centroid_eq_centerMass s hs p,
    s.centerMass_eq_of_sum_1 p (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s hs)]
  simp [Finset.centroidWeights_apply, Finset.smul_sum]

private lemma centroid_twoGridLocations_zero :
    (twoGridClusters 0).centroid ℝ twoGridLocations = WithLp.toLp 2 ![1, 0] := by
  rw [centroid_eq_smul_sum_alg (twoGridClusters_nonempty 0) twoGridLocations]
  ext d
  fin_cases d <;> simp [twoGridLocations]
  norm_num

private lemma centroid_twoGridLocations_one :
    (twoGridClusters 1).centroid ℝ twoGridLocations = WithLp.toLp 2 ![1, 1] := by
  rw [centroid_eq_smul_sum_alg (twoGridClusters_nonempty 1) twoGridLocations]
  ext d
  fin_cases d <;> simp [twoGridLocations] <;> norm_num

private lemma toEuclideanLin_twoGridOptimalAps_one_alg :
    twoGridMatrix.toEuclideanLin (twoGridOptimalAps 1) = WithLp.toLp 2 ![0, 4] := by
  ext m
  change twoGridMatrix.mulVec (twoGridOptimalAps 1) m = (![(0 : ℝ), 4] : Fin 2 → ℝ) m
  fin_cases m <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Concrete Algorithm 2 (`IsJgccaeStep`) verification on the 2-grid, 4-sample system: one full
outer step runs `GM-NNOMP` on each grid's mean RSRP at its spatial centroid, reassigns samples via
`IsOptimalGridAssignment`, updates centroids, and yields a feasible joint pair in
`mrLscmFeasibleSet (Fin 2) (Fin 3) (Fin 4) 1`. -/
theorem isJgccaeStep_twoGrid :
    IsJgccaeStep twoGridMatrix (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
        0 0 1 1 1 twoGridCandAngle 1 1 (fun _ _ ↦ 1) twoGridObservations twoGridLocations
        (jgccaeInit (Fin 3) twoGridLocations twoGridClusters) twoGridJgccaeNext ∧
      (twoGridJgccaeNext.clusters, twoGridJgccaeNext.aps) ∈
        mrLscmFeasibleSet (Fin 2) (Fin 3) (Fin 4) 1 := by
  have hnorm0 : ‖WithLp.toLp 2 (twoGridMatrix.col 0)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Matrix.col]
  have hnorm1 : ‖WithLp.toLp 2 (twoGridMatrix.col 1)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Matrix.col]
  have hnorm2 : ‖WithLp.toLp 2 (twoGridMatrix.col 2)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Matrix.col]; norm_num
  have hstep :
      IsJgccaeStep twoGridMatrix (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
        0 0 1 1 1 twoGridCandAngle 1 1 (fun _ _ ↦ 1) twoGridObservations twoGridLocations
        (jgccaeInit (Fin 3) twoGridLocations twoGridClusters) twoGridJgccaeNext := by
    refine ⟨fun k ↦ ?_, ⟨![0, 0, 1, 1], ?_, ?_⟩, fun _ ↦ rfl⟩
    · fin_cases k <;> dsimp
      · refine ⟨twoGridOmpIterate, Relation.ReflTransGen.single ⟨?_, ?_⟩,
          gmNnompShouldStop_twoGridOmpIterate, by simp [twoGridJgccaeNext, twoGridOmpIterate]⟩
        · rw [gmNnompShouldStop_iff, not_or]
          refine ⟨fun hall ↦ ?_, by simp⟩
          have h0 := hall 0 (by simp)
          rw [gmNnompInit_residual, jgccaeInit_clusters, centroid_twoGridClusters_zero,
            normalizedCol_def, hnorm0, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two] at h0
          simp [Matrix.col] at h0
          norm_num at h0
        · refine ⟨0, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · intro j _
            rw [gmNnompInit_residual, jgccaeInit_clusters, centroid_twoGridClusters_zero,
              jgccaeInit_centroids, centroid_twoGridLocations_zero]
            have haz : bsRelativeAzimuth (WithLp.toLp 2 ![1, 0]) 0 0 = 0 := by
              simp [bsRelativeAzimuth_def]
            have hel : bsRelativeElevation (WithLp.toLp 2 ![1, 0]) 0 0 1 = Real.pi / 4 := by
              rw [bsRelativeElevation_def]
              have hsq : ((WithLp.toLp 2 ![(1 : ℝ), 0]) 0 - 0) ^ 2 +
                  ((WithLp.toLp 2 ![(1 : ℝ), 0]) 1 - 0) ^ 2 = 1 := by simp
              rw [hsq, Real.sqrt_one, div_one, Real.arctan_one]
            have hsc0 : gmNnompAtomScore twoGridMatrix
                (gmNnompGeomWeights (WithLp.toLp 2 ![1, 0]) 0 0 1 1 1 twoGridCandAngle)
                (WithLp.toLp 2 ![4, 0]) 0 = 4 := by
              rw [gmNnompAtomScore_apply, gmNnompGeomWeights_apply, haz, hel,
                normalizedCol_def, hnorm0, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two]
              simp [twoGridCandAngle, Matrix.col]
            rw [hsc0]
            fin_cases j <;> dsimp
            · rw [hsc0]
            · rw [gmNnompAtomScore_apply, normalizedCol_def, hnorm1, inv_one, one_smul,
                PiLp.inner_apply, Fin.sum_univ_two]
              simp [Matrix.col]
            · have hcorr2 : ⟪normalizedCol twoGridMatrix 2, WithLp.toLp 2 ![4, 0]⟫ =
                  (Real.sqrt 2)⁻¹ * 4 := by
                rw [normalizedCol_def, hnorm2, real_inner_smul_left,
                  PiLp.inner_apply, Fin.sum_univ_two]
                simp [Matrix.col]
              rw [gmNnompAtomScore_apply, hcorr2]
              have hwle := gmNnompGeomWeights_le_one (WithLp.toLp 2 ![1, 0]) 0 0 1 1 1
                twoGridCandAngle 2
              have hinv : (Real.sqrt 2)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
              have hinv_nn : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
              nlinarith
          · rw [mem_missingAwareNnlsFeasible_iff]
            refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun m hm ↦ absurd (Finset.mem_univ m) hm⟩
            · fin_cases j <;> simp [twoGridOmpIterate] at hj ⊢
            · fin_cases j <;> simp [twoGridOmpIterate]
          · intro z _
            change missingAwareNnlsObjective twoGridMatrix Finset.univ
                ((jgccaeInit (Fin 3) twoGridLocations twoGridClusters).clusters 0
                  |>.centroid ℝ twoGridObservations) twoGridOmpIterate.aps ≤
              missingAwareNnlsObjective twoGridMatrix Finset.univ _ z
            have hobj0 : missingAwareNnlsObjective twoGridMatrix Finset.univ
                ((twoGridClusters 0).centroid ℝ twoGridObservations) twoGridOmpIterate.aps = 0 := by
              rw [missingAwareNnlsObjective_def, toEuclideanLin_twoGridIterate_zero,
                centroid_twoGridClusters_zero, Fin.sum_univ_two]
              simp
            rw [jgccaeInit_clusters, hobj0]
            exact missingAwareNnlsObjective_nonneg _ _ _ z
          · intro j; fin_cases j <;> simp [twoGridOmpIterate]
          · rw [jgccaeInit_clusters, toEuclideanLin_twoGridIterate_zero,
              centroid_twoGridClusters_zero, sub_self]
            rfl
      · let iter₁ : OmpIterate (Fin 2) (Fin 3) := ⟨WithLp.toLp 2 ![0, 4, 0], {1}, 0⟩
        refine ⟨iter₁, Relation.ReflTransGen.single ⟨?_, ?_⟩, ?_,
          by simp [twoGridJgccaeNext, iter₁]⟩
        · rw [gmNnompShouldStop_iff, not_or]
          refine ⟨fun hall ↦ ?_, by simp⟩
          have h1 := hall 1 (by simp)
          rw [gmNnompInit_residual, jgccaeInit_clusters, centroid_twoGridClusters_one,
            normalizedCol_def, hnorm1, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two] at h1
          simp [Matrix.col] at h1
          norm_num at h1
        · refine ⟨1, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · intro j _
            rw [gmNnompInit_residual, jgccaeInit_clusters, centroid_twoGridClusters_one,
              jgccaeInit_centroids, centroid_twoGridLocations_one]
            have haz : bsRelativeAzimuth (WithLp.toLp 2 ![1, 1]) 0 0 = Real.pi / 4 := by
              simp [bsRelativeAzimuth_def, Real.arctan_one]
            have hel : bsRelativeElevation (WithLp.toLp 2 ![1, 1]) 0 0 1 =
                Real.arctan (1 / Real.sqrt 2) := by
              rw [bsRelativeElevation_def]
              have hsq : ((WithLp.toLp 2 ![(1 : ℝ), 1]) 0 - 0) ^ 2 +
                  ((WithLp.toLp 2 ![(1 : ℝ), 1]) 1 - 0) ^ 2 = 2 := by
                simp; norm_num
              rw [hsq]
            have hsc1 : gmNnompAtomScore twoGridMatrix
                (gmNnompGeomWeights (WithLp.toLp 2 ![1, 1]) 0 0 1 1 1 twoGridCandAngle)
                (WithLp.toLp 2 ![0, 4]) 1 = 4 := by
              rw [gmNnompAtomScore_apply, gmNnompGeomWeights_apply, haz, hel,
                normalizedCol_def, hnorm1, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two]
              simp [twoGridCandAngle, Matrix.col]
            rw [hsc1]
            fin_cases j <;> dsimp
            · rw [gmNnompAtomScore_apply, normalizedCol_def, hnorm0, inv_one, one_smul,
                PiLp.inner_apply, Fin.sum_univ_two]
              simp [Matrix.col]
            · rw [hsc1]
            · have hcorr2 : ⟪normalizedCol twoGridMatrix 2, WithLp.toLp 2 ![0, 4]⟫ =
                  (Real.sqrt 2)⁻¹ * 4 := by
                rw [normalizedCol_def, hnorm2, real_inner_smul_left,
                  PiLp.inner_apply, Fin.sum_univ_two]
                simp [Matrix.col]
              rw [gmNnompAtomScore_apply, hcorr2]
              have hwle := gmNnompGeomWeights_le_one (WithLp.toLp 2 ![1, 1]) 0 0 1 1 1
                twoGridCandAngle 2
              have hinv : (Real.sqrt 2)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
              have hinv_nn : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
              nlinarith
          · rw [mem_missingAwareNnlsFeasible_iff]
            refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun m hm ↦ absurd (Finset.mem_univ m) hm⟩
            · fin_cases j <;> simp [iter₁] at hj ⊢
            · fin_cases j <;> simp [iter₁]
          · intro z _
            change missingAwareNnlsObjective twoGridMatrix Finset.univ
                ((jgccaeInit (Fin 3) twoGridLocations twoGridClusters).clusters 1
                  |>.centroid ℝ twoGridObservations) iter₁.aps ≤
              missingAwareNnlsObjective twoGridMatrix Finset.univ _ z
            have hobj1 : missingAwareNnlsObjective twoGridMatrix Finset.univ
                ((twoGridClusters 1).centroid ℝ twoGridObservations) iter₁.aps = 0 := by
              rw [missingAwareNnlsObjective_def,
                show iter₁.aps = twoGridOptimalAps 1 by simp [iter₁],
                toEuclideanLin_twoGridOptimalAps_one_alg,
                centroid_twoGridClusters_one, Fin.sum_univ_two]
              simp
            rw [jgccaeInit_clusters, hobj1]
            exact missingAwareNnlsObjective_nonneg _ _ _ z
          · intro j; fin_cases j <;> simp [iter₁]
          · rw [jgccaeInit_clusters, show iter₁.aps = twoGridOptimalAps 1 by simp [iter₁],
              toEuclideanLin_twoGridOptimalAps_one_alg,
              centroid_twoGridClusters_one, sub_self]
        · rw [gmNnompShouldStop_iff]
          exact Or.inr (by simp [iter₁])
    · rw [isOptimalGridAssignment_iff]
      intro i k
      rw [gridAssignmentCost_def, gridAssignmentCost_def, validDistance_ones, validDistance_ones,
        one_mul, one_mul]
      have hlin0 : twoGridMatrix.toEuclideanLin (twoGridJgccaeNext.aps 0) =
          WithLp.toLp 2 ![4, 0] := by
        simpa [twoGridJgccaeNext, twoGridOmpIterate] using toEuclideanLin_twoGridIterate_zero
      have hlin1 : twoGridMatrix.toEuclideanLin (twoGridJgccaeNext.aps 1) =
          WithLp.toLp 2 ![0, 4] := toEuclideanLin_twoGridOptimalAps_one_alg
      fin_cases i <;> fin_cases k
      · exact le_rfl
      · dsimp
        rw [hlin0, hlin1, jgccaeInit_centroids, jgccaeInit_centroids,
          centroid_twoGridLocations_zero, centroid_twoGridLocations_one]
        have hl : ‖WithLp.toLp 2 ![(4 : ℝ), 0] - twoGridObservations 0‖ = 1 := by
          rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp; norm_num
        have hl_loc : ‖WithLp.toLp 2 ![(1 : ℝ), 0] - twoGridLocations 0‖ = 0 := by
          simp [twoGridLocations]
        have hr : (3 : ℝ) ≤ ‖WithLp.toLp 2 ![(0 : ℝ), 4] - twoGridObservations 0‖ := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
            ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          apply Real.sqrt_le_sqrt
          simp
        linarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 1] - twoGridLocations 0)]
      · exact le_rfl
      · dsimp
        rw [hlin0, hlin1, jgccaeInit_centroids, jgccaeInit_centroids,
          centroid_twoGridLocations_zero, centroid_twoGridLocations_one]
        have hl : ‖WithLp.toLp 2 ![(4 : ℝ), 0] - twoGridObservations 1‖ = 1 := by
          rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp; norm_num
        have hl_loc : ‖WithLp.toLp 2 ![(1 : ℝ), 0] - twoGridLocations 1‖ = 0 := by
          simp [twoGridLocations]
        have hr : (5 : ℝ) ≤ ‖WithLp.toLp 2 ![(0 : ℝ), 4] - twoGridObservations 1‖ := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5),
            ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          apply Real.sqrt_le_sqrt
          simp
        linarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 1] - twoGridLocations 1)]
      · dsimp
        rw [hlin0, hlin1, jgccaeInit_centroids, jgccaeInit_centroids,
          centroid_twoGridLocations_zero, centroid_twoGridLocations_one]
        have hl : ‖WithLp.toLp 2 ![(0 : ℝ), 4] - twoGridObservations 2‖ = 2 := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
            PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          congr 1; simp; norm_num
        have hl_loc : ‖WithLp.toLp 2 ![(1 : ℝ), 1] - twoGridLocations 2‖ = 0 := by
          simp [twoGridLocations]
        have hr : (4 : ℝ) ≤ ‖WithLp.toLp 2 ![(4 : ℝ), 0] - twoGridObservations 2‖ := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
            ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          apply Real.sqrt_le_sqrt
          simp
        linarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] - twoGridLocations 2)]
      · exact le_rfl
      · dsimp
        rw [hlin0, hlin1, jgccaeInit_centroids, jgccaeInit_centroids,
          centroid_twoGridLocations_zero, centroid_twoGridLocations_one]
        have hl : ‖WithLp.toLp 2 ![(0 : ℝ), 4] - twoGridObservations 3‖ = 2 := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
            PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          congr 1; simp; norm_num
        have hl_loc : ‖WithLp.toLp 2 ![(1 : ℝ), 1] - twoGridLocations 3‖ = 0 := by
          simp [twoGridLocations]
        have hr : (4 : ℝ) ≤ ‖WithLp.toLp 2 ![(4 : ℝ), 0] - twoGridObservations 3‖ := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
            ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          apply Real.sqrt_le_sqrt
          simp
        linarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] - twoGridLocations 3)]
      · exact le_rfl
    · ext k i
      fin_cases k <;> fin_cases i <;> simp [twoGridJgccaeNext]
  exact ⟨hstep, hstep.mem_mrLscmFeasibleSet_of_nonempty twoGridClusters_nonempty⟩

end Papers.arxiv_2509_19342
