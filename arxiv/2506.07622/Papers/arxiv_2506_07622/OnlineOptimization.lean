module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Jorge Cortes, "Set-valued
   regression and cautious suboptimization: From noisy data to optimality", arXiv:2506.07622,
   https://arxiv.org/abs/2506.07622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2506_07622.Convexity

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Singular
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Online Cautious Optimization, Stopping Criterion, and Simulation Benchmark

This module formalizes the deterministic online optimization theory of Section IV and the
quadratic simulation benchmark and adversarial-noise analysis of Section V of Jaap Eising and
Jorge Cortés, *Set-valued regression and cautious suboptimization: From noisy data to optimality*
(`arXiv:2506.07622v1`), under standard Lean axioms:

1. **Local stencil feature matrices, local search polytopes, and smallest singular values**:
   `localFeatureMatrix`, `localSearchSet`, `z_mem_interior_localSearchSet`,
   `convex_localSearchSet`, `isCompact_localSearchSet`, and `smallestSingularValue` with rank
   positivity, Euclidean norm lower bounds, and continuity.
2. **Online cautious optimization and recursive trajectory**: `stepMeasurement`,
   `stepRegressionMatrix`, `stepConsistentParams`, `cumConsistentParams`, strict convexity of
   `phiUpper` on compact parameter intersections, unique constrained minimizers, relational runs
   `IsOnlineOptimizationRun`, causal recursive runs `onlineTrajectory`, uniqueness, and the four
   properties of online cautious gradient descent (`online_gradient_descent`).
3. **Stopping criterion and global optimality**: `stopping_criterion_of_bddAbove`,
   `stopping_criterion_of_isCompact`, zero-uncertainty optimality coincidence, and interior global
   optimality (`global_min_of_uncertainty_eq_zero_of_mem_interior`).
4. **Section V quadratic benchmark and constant-noise non-convergence**: `simBasis`,
   `simTrueParam`, `simStencil`, `simNoiseMatrix`, `simInitPoint`, determinant and full-row-rank
   verification on `ℝ²`, strict convexity on the initial consistent set, trajectory-wide singular
   value lower bounds, constant-noise non-convergence (`sim_adversarial_noise_nonconvergence`),
   and a globally excited two-dimensional quadratic benchmark (`crossQuadBasis`, `crossStencil`).

## Main declarations

- `Papers.arxiv_2506_07622.localFeatureMatrix`, `Papers.arxiv_2506_07622.localSearchSet`,
  `Papers.arxiv_2506_07622.z_mem_interior_localSearchSet`,
  `Papers.arxiv_2506_07622.smallestSingularValue`,
  `Papers.arxiv_2506_07622.smallestSingularValue_mul_norm_le_norm_vecMul`,
  `Papers.arxiv_2506_07622.continuous_smallestSingularValue`.
- `Papers.arxiv_2506_07622.stepMeasurement`, `Papers.arxiv_2506_07622.stepRegressionMatrix`,
  `Papers.arxiv_2506_07622.stepConsistentParams`,
  `Papers.arxiv_2506_07622.cumConsistentParams`,
  `Papers.arxiv_2506_07622.strictConvexOn_phiUpper_of_subset`,
  `Papers.arxiv_2506_07622.existsUnique_isMinOn_of_strictConvexOn`,
  `Papers.arxiv_2506_07622.IsOnlineOptimizationRun`,
  `Papers.arxiv_2506_07622.onlineTrajectory`,
  `Papers.arxiv_2506_07622.isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn`,
  `Papers.arxiv_2506_07622.eq_onlineTrajectory_of_isOnlineOptimizationRun`,
  `Papers.arxiv_2506_07622.online_gradient_descent`.
- `Papers.arxiv_2506_07622.stopping_criterion_of_bddAbove`,
  `Papers.arxiv_2506_07622.stopping_criterion_of_isCompact`,
  `Papers.arxiv_2506_07622.global_min_of_uncertainty_eq_zero_of_mem_interior`.
- `Papers.arxiv_2506_07622.simBasis`, `Papers.arxiv_2506_07622.simTrueParam`,
  `Papers.arxiv_2506_07622.simStencil`, `Papers.arxiv_2506_07622.simNoiseMatrix`,
  `Papers.arxiv_2506_07622.zero_mem_interior_convexHull_simStencil`,
  `Papers.arxiv_2506_07622.rank_localFeatureMatrix_simBasis`,
  `Papers.arxiv_2506_07622.sim_adversarial_noise_nonconvergence`,
  `Papers.arxiv_2506_07622.smallestSingularValue_crossQuadBasis_ge`.

## Source correspondence

In `main.tex` (`arXiv:2506.07622v1`):
- Notation (lines 297–300) and Section IV, lines 990–1179 (`\eqref{eq:measure}`,
  `\eqref{eq:def Gk}`, Theorem IV.1 `\label{thm:online}`, Lemma IV.2 `\label{lem:stop}`):
  `smallestSingularValue`, `localFeatureMatrix`, `localSearchSet`, `stepMeasurement`,
  `stepRegressionMatrix`, `stepConsistentParams`, `cumConsistentParams`,
  `IsOnlineOptimizationRun`, `onlineTrajectory`, `online_gradient_descent`,
  `stopping_criterion_of_bddAbove`, `stopping_criterion_of_isCompact`,
  `global_min_of_uncertainty_eq_zero_of_mem_interior`.
- Section V, lines 1310–1507 (`\label{sec:sims}`, Figure 3 `tex/nonrandomplotphi.tex`):
  `simBasis`, `simTrueParam`, `simStencil`, `simNoiseMatrix`, `simInitPoint`,
  `zero_mem_interior_convexHull_simStencil`, `det_localFeatureMatrix_simBasis`,
  `rank_localFeatureMatrix_simBasis`, `strictConvexOn_of_mem_stepConsistentParams_simInitialNoise`,
  `exists_pos_le_smallestSingularValue_along_sim_run`, `sim_adversarial_noise_nonconvergence`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter
open scoped Matrix MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2506_07622

/-! ### Local Stencil Feature Matrices, Local Search Polytopes, and Smallest Singular Value -/

section LocalStencilAndSingularValues
variable {n k T m p : ℕ}

/-- Local feature matrix `Φ^F(z) = [b(z + f₁) ⋯ b(z + f_T)]` of size `k × T` for a finite
measurement stencil `F : Fin T → EuclideanSpace ℝ (Fin n)`. -/
def localFeatureMatrix (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k) (Fin T) ℝ := featureMatrix φ (fun j ↦ z + F j)
/-- Definitional expansion of `localFeatureMatrix`. -/
lemma localFeatureMatrix_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    localFeatureMatrix φ F z = featureMatrix φ (fun j ↦ z + F j) := by rfl
/-- Entry evaluation of `localFeatureMatrix`. -/
@[simp, grind =] lemma localFeatureMatrix_apply (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) (i : Fin k) (j : Fin T) :
    localFeatureMatrix φ F z i j = φ i (z + F j) := by
  rw [localFeatureMatrix_def, featureMatrix_apply]
/-- Column `j` of `localFeatureMatrix φ F z` equals `basisVec φ (z + F j)`. -/
lemma localFeatureMatrix_col (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) (j : Fin T) :
    (localFeatureMatrix φ F z).col j = basisVec φ (z + F j) := by
  rw [localFeatureMatrix_def, featureMatrix_col]
/-- Right multiplication `γ ᵥ* localFeatureMatrix φ F z` evaluates `paramFun φ γ` at `z + F j`. -/
@[simp, grind =] lemma vecMul_localFeatureMatrix_apply (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n))
    (γ : Fin k → ℝ) (j : Fin T) :
    (γ ᵥ* localFeatureMatrix φ F z) j = paramFun φ γ (z + F j) := by
  rw [localFeatureMatrix_def, vecMul_featureMatrix_apply]
/-- Continuity of `z ↦ localFeatureMatrix φ F z` when every basis function `φ i` is continuous. -/
theorem continuous_localFeatureMatrix {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (F : Fin T → EuclideanSpace ℝ (Fin n)) :
    Continuous (localFeatureMatrix φ F) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun z ↦ localFeatureMatrix φ F z i j) = fun z ↦ φ i (z + F j) :=
    funext fun z ↦ localFeatureMatrix_apply φ F z i j
  rw [heq]; exact (hφ i).comp (continuous_id.add continuous_const)

/-- Translated local search polytope `S(z) = z + conv(F)`. -/
def localSearchSet (F : Fin T → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := (fun v ↦ z + v) '' convexHull ℝ (Set.range F)
/-- Definitional expansion of `localSearchSet`. -/
lemma localSearchSet_def (F : Fin T → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    localSearchSet F z = (fun v ↦ z + v) '' convexHull ℝ (Set.range F) := by rfl
/-- Membership characterization `y ∈ localSearchSet F z ↔ y - z ∈ convexHull ℝ (Set.range F)`. -/
@[simp, grind =] theorem mem_localSearchSet_iff {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {z y : EuclideanSpace ℝ (Fin n)} :
    y ∈ localSearchSet F z ↔ y - z ∈ convexHull ℝ (Set.range F) := by
  rw [localSearchSet_def]; refine ⟨?_, fun hy ↦ ⟨y - z, hy, add_sub_cancel z y⟩⟩
  rintro ⟨v, hv, rfl⟩; simpa using hv
/-- Translated membership characterization for `z + v ∈ localSearchSet F z`. -/
theorem add_mem_localSearchSet_iff {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {z v : EuclideanSpace ℝ (Fin n)} :
    z + v ∈ localSearchSet F z ↔ v ∈ convexHull ℝ (Set.range F) := by simp
/-- Each sampled stencil point `z + F j` belongs to `localSearchSet F z`. -/
theorem stencil_add_mem_localSearchSet (F : Fin T → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin T) : z + F j ∈ localSearchSet F z :=
  add_mem_localSearchSet_iff.mpr (subset_convexHull ℝ (Set.range F) ⟨j, rfl⟩)
/-- If `0 ∈ convexHull ℝ (Set.range F)`, then `z ∈ localSearchSet F z`. -/
theorem self_mem_localSearchSet_of_zero_mem {F : Fin T → EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (Set.range F))
    (z : EuclideanSpace ℝ (Fin n)) : z ∈ localSearchSet F z := by simpa using h0
/-- If `0 ∈ interior (convexHull ℝ (Set.range F))`, then `z ∈ localSearchSet F z`. -/
theorem self_mem_localSearchSet {F : Fin T → EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (z : EuclideanSpace ℝ (Fin n)) : z ∈ localSearchSet F z :=
  self_mem_localSearchSet_of_zero_mem (interior_subset h0) z
/-- If `0 ∈ interior (convexHull ℝ (Set.range F))`, then `z ∈ interior (localSearchSet F z)`. -/
theorem z_mem_interior_localSearchSet {F : Fin T → EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (z : EuclideanSpace ℝ (Fin n)) : z ∈ interior (localSearchSet F z) := by
  have himg : (Homeomorph.addLeft z) '' interior (convexHull ℝ (Set.range F)) =
      interior (localSearchSet F z) := by
    simpa [localSearchSet_def] using (Homeomorph.addLeft z).image_interior (convexHull ℝ _)
  rw [← himg]; exact ⟨0, h0, add_zero z⟩
/-- The local search polytope `localSearchSet F z` is convex. -/
theorem convex_localSearchSet (F : Fin T → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Convex ℝ (localSearchSet F z) := by
  intro x hx y hy a b ha hb hab; rw [mem_localSearchSet_iff] at hx hy ⊢
  have hcomb : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb]; exact (convex_convexHull ℝ (Set.range F)) hx hy ha hb hab
/-- The local search polytope `localSearchSet F z` is compact. -/
theorem isCompact_localSearchSet (F : Fin T → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : IsCompact (localSearchSet F z) :=
  ((Set.finite_range F).isCompact_convexHull ℝ).image (continuous_const.add continuous_id)
/-- The local search polytope `localSearchSet F z` is closed. -/
theorem isClosed_localSearchSet (F : Fin T → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : IsClosed (localSearchSet F z) :=
  (isCompact_localSearchSet F z).isClosed
/-- The local search polytope `localSearchSet F z` is bounded. -/
theorem isBounded_localSearchSet (F : Fin T → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Bornology.IsBounded (localSearchSet F z) :=
  (isCompact_localSearchSet F z).isBounded
/-- When `0 < T`, `localSearchSet F z` is nonempty. -/
theorem localSearchSet_nonempty_of_pos (hT : 0 < T) (F : Fin T → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : (localSearchSet F z).Nonempty :=
  ⟨z + F ⟨0, hT⟩, stencil_add_mem_localSearchSet F z ⟨0, hT⟩⟩
/-- When `0 ∈ interior (convexHull ℝ (Set.range F))`, `localSearchSet F z` is nonempty. -/
theorem localSearchSet_nonempty {F : Fin T → EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (z : EuclideanSpace ℝ (Fin n)) : (localSearchSet F z).Nonempty :=
  ⟨z, self_mem_localSearchSet h0 z⟩

/-- Smallest singular value `σ_-(M)` of a real `m × p` matrix `M` (`(min m p - 1)`-th singular
value when `0 < min m p`, and `0` otherwise). -/
def smallestSingularValue (M : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  if min m p = 0 then 0 else (Matrix.toEuclideanLin M).singularValues (min m p - 1)
/-- Definitional expansion of `smallestSingularValue`. -/
lemma smallestSingularValue_def (M : Matrix (Fin m) (Fin p) ℝ) : smallestSingularValue M =
    if min m p = 0 then 0 else (Matrix.toEuclideanLin M).singularValues (min m p - 1) := by rfl
/-- Nonnegativity of `smallestSingularValue M`. -/
theorem smallestSingularValue_nonneg (M : Matrix (Fin m) (Fin p) ℝ) :
    0 ≤ smallestSingularValue M := by
  rw [smallestSingularValue_def]; split_ifs
  · exact le_rfl
  · exact (Matrix.toEuclideanLin M).singularValues_nonneg _
private lemma singularValues_toEuclideanLin_transpose (M : Matrix (Fin m) (Fin p) ℝ) :
    (Matrix.toEuclideanLin Mᵀ).singularValues = (Matrix.toEuclideanLin M).singularValues := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
/-- Transpose invariance `smallestSingularValue Mᵀ = smallestSingularValue M`. -/
@[simp, grind =] theorem smallestSingularValue_transpose (M : Matrix (Fin m) (Fin p) ℝ) :
    smallestSingularValue Mᵀ = smallestSingularValue M := by
  rw [smallestSingularValue_def, smallestSingularValue_def, Nat.min_comm,
    singularValues_toEuclideanLin_transpose]
/-- When `0 < m` and `m ≤ p`, `smallestSingularValue M` is the `(m - 1)`-th singular value. -/
theorem smallestSingularValue_of_le (hm : 0 < m) (hmp : m ≤ p) (M : Matrix (Fin m) (Fin p) ℝ) :
    smallestSingularValue M = (Matrix.toEuclideanLin M).singularValues (m - 1) := by
  rw [smallestSingularValue_def, Nat.min_eq_left hmp]; split_ifs with h0
  · exact absurd h0 hm.ne'
  · rfl
private lemma le_of_rank_eq_height {M : Matrix (Fin m) (Fin p) ℝ} (hrank : M.rank = m) : m ≤ p := by
  simpa [hrank] using M.rank_le_width
/-- When `0 < m` and `M.rank = m`, `smallestSingularValue M` is the `(m - 1)`-th singular value. -/
theorem smallestSingularValue_of_rank_eq (hm : 0 < m) {M : Matrix (Fin m) (Fin p) ℝ}
    (hrank : M.rank = m) :
    smallestSingularValue M = (Matrix.toEuclideanLin M).singularValues (m - 1) :=
  smallestSingularValue_of_le hm (le_of_rank_eq_height hrank) M
private lemma finrank_range_toEuclideanLin_eq_rank (M : Matrix (Fin m) (Fin p) ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) = M.rank := by
  let eDom : (Fin p → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) := (WithLp.linearEquiv 2 ℝ _).symm
  let eCod : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ _
  have hcomp : eCod.toLinearMap ∘ₗ Matrix.toEuclideanLin M ∘ₗ eDom.toLinearMap = M.mulVecLin := by
    ext j i; simp [eDom, eCod, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hr : LinearMap.range M.mulVecLin =
      Submodule.map eCod.toLinearMap (LinearMap.range (Matrix.toEuclideanLin M)) := by
    rw [← hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [Matrix.rank, hr, LinearEquiv.finrank_map_eq]
/-- For `0 < min m p`, `0 < smallestSingularValue M` if and only if `M.rank = min m p`. -/
theorem smallestSingularValue_pos_iff_rank_eq_min (hmp : 0 < min m p)
    (M : Matrix (Fin m) (Fin p) ℝ) : 0 < smallestSingularValue M ↔ M.rank = min m p := by
  rw [smallestSingularValue_def]; split_ifs with h0
  · exact absurd h0 hmp.ne'
  · rw [LinearMap.singularValues_pos_iff_lt_finrank_range, finrank_range_toEuclideanLin_eq_rank]
    have hle : M.rank ≤ min m p :=
      le_min (by simpa using M.rank_le_height) (by simpa using M.rank_le_width)
    omega
/-- For `0 < m` and `m ≤ p`, `0 < smallestSingularValue M` if and only if `M.rank = m`. -/
theorem smallestSingularValue_pos_iff_rank_eq (hm : 0 < m) (hmp : m ≤ p)
    (M : Matrix (Fin m) (Fin p) ℝ) : 0 < smallestSingularValue M ↔ M.rank = m := by
  rw [smallestSingularValue_pos_iff_rank_eq_min (by omega) M, Nat.min_eq_left hmp]
/-- Any full-row-rank matrix `M` with `0 < m` and `M.rank = m` has `0 < smallestSingularValue M`. -/
theorem smallestSingularValue_pos_of_rank_eq (hm : 0 < m) {M : Matrix (Fin m) (Fin p) ℝ}
    (hrank : M.rank = m) : 0 < smallestSingularValue M :=
  (smallestSingularValue_pos_iff_rank_eq hm (le_of_rank_eq_height hrank) M).mpr hrank

/-- Euclidean norm lower bound: when `m ≤ p`, `smallestSingularValue M * ‖u‖ ≤ ‖Mᵀ u‖₂` for every
`u : EuclideanSpace ℝ (Fin m)`. -/
theorem smallestSingularValue_mul_norm_le_norm_vecMul (hmp : m ≤ p) (M : Matrix (Fin m) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    smallestSingularValue M * ‖u‖ ≤ ‖WithLp.toLp 2 (u.ofLp ᵥ* M)‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Subsingleton.elim u 0]
  · rw [smallestSingularValue_of_le hm hmp M, ← singularValues_toEuclideanLin_transpose]
    let A := Matrix.toEuclideanLin Mᵀ
    have hmem : u ∈ A.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ m - 1} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi; exfalso; apply hi; rw [Set.mem_ofPred_eq]
      have hlt : (i : ℕ) < m := by simpa [finrank_euclideanSpace_fin] using i.isLt
      omega
    have hle := A.singularValues_mul_norm_le_norm_apply hmem
    have hAu : A u = WithLp.toLp 2 (u.ofLp ᵥ* M) := by
      ext j; simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_transpose]
    rwa [hAu] at hle
/-- Full-row-rank Euclidean norm lower bound `smallestSingularValue M * ‖u‖ ≤ ‖Mᵀ u‖₂`. -/
theorem smallestSingularValue_mul_norm_le_norm_vecMul_of_rank_eq {M : Matrix (Fin m) (Fin p) ℝ}
    (hrank : M.rank = m) (u : EuclideanSpace ℝ (Fin m)) :
    smallestSingularValue M * ‖u‖ ≤ ‖WithLp.toLp 2 (u.ofLp ᵥ* M)‖ :=
  smallestSingularValue_mul_norm_le_norm_vecMul (le_of_rank_eq_height hrank) M u
/-- Squared dot-product lower bound `(smallestSingularValue M)² (v ⬝ᵥ v) ≤ (v ᵥ* M) ⬝ᵥ (v ᵥ* M)`
when `m ≤ p`. -/
theorem sq_smallestSingularValue_mul_dotProduct_le (hmp : m ≤ p) (M : Matrix (Fin m) (Fin p) ℝ)
    (v : Fin m → ℝ) : smallestSingularValue M ^ 2 * (v ⬝ᵥ v) ≤ (v ᵥ* M) ⬝ᵥ (v ᵥ* M) := by
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hnorm := smallestSingularValue_mul_norm_le_norm_vecMul hmp M u
  have hsq := pow_le_pow_left₀ (mul_nonneg (smallestSingularValue_nonneg M) (norm_nonneg u)) hnorm 2
  have hu2 : ‖u‖ ^ 2 = v ⬝ᵥ v := by rw [PiLp.norm_sq_eq_of_L2]; simp [u, dotProduct, sq]
  have hvM2 : ‖WithLp.toLp 2 (u.ofLp ᵥ* M)‖ ^ 2 = (v ᵥ* M) ⬝ᵥ (v ᵥ* M) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [u, dotProduct, sq]
  rwa [mul_pow, hu2, hvM2] at hsq
/-- Full-row-rank squared dot-product lower bound for `v ᵥ* M`. -/
theorem sq_smallestSingularValue_mul_dotProduct_le_of_rank_eq {M : Matrix (Fin m) (Fin p) ℝ}
    (hrank : M.rank = m) (v : Fin m → ℝ) :
    smallestSingularValue M ^ 2 * (v ⬝ᵥ v) ≤ (v ᵥ* M) ⬝ᵥ (v ᵥ* M) :=
  sq_smallestSingularValue_mul_dotProduct_le (le_of_rank_eq_height hrank) M v
/-- Attainment of `smallestSingularValue M` on a unit vector when `0 < m` and `m ≤ p`. -/
theorem exists_unit_norm_vecMul_eq_smallestSingularValue (hm : 0 < m) (hmp : m ≤ p)
    (M : Matrix (Fin m) (Fin p) ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin m),
      ‖u‖ = 1 ∧ ‖WithLp.toLp 2 (u.ofLp ᵥ* M)‖ = smallestSingularValue M := by
  let A := Matrix.toEuclideanLin Mᵀ
  have hlt : m - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := ⟨m - 1, hlt⟩
  let u := A.rightSingularBasis idx
  refine ⟨u, A.rightSingularBasis.orthonormal.1 idx, ?_⟩
  have hAu : A u = WithLp.toLp 2 (u.ofLp ᵥ* M) := by
    ext j; simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_transpose]
  rw [← hAu, A.norm_apply_rightSingularBasis idx, smallestSingularValue_of_le hm hmp M,
    ← singularValues_toEuclideanLin_transpose M]

/-- Hoffman–Wielandt Lipschitz bound for `smallestSingularValue` in entrywise Frobenius distance. -/
theorem sq_smallestSingularValue_sub_le (M₁ M₂ : Matrix (Fin m) (Fin p) ℝ) :
    (smallestSingularValue M₁ - smallestSingularValue M₂) ^ 2 ≤
      ∑ j : Fin p, ∑ i : Fin m, (M₁ i j - M₂ i j) ^ 2 := by
  let bDom := EuclideanSpace.basisFun (Fin p) ℝ
  let bCod := EuclideanSpace.basisFun (Fin m) ℝ
  have hfrob : TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))
      (Matrix.toEuclideanLin M₁ - Matrix.toEuclideanLin M₂) ^ 2 =
      ∑ j : Fin p, ∑ i : Fin m, (M₁ i j - M₂ i j) ^ 2 := by
    rw [← map_sub,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq bDom bCod]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have happ : Matrix.toEuclideanLin (M₁ - M₂) (bDom j) i = M₁ i j - M₂ i j := by
      simp [bDom, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [EuclideanSpace.basisFun_inner, happ, Real.norm_eq_abs, sq_abs]
  rw [smallestSingularValue_def, smallestSingularValue_def]; split_ifs with h0
  · rw [sub_self, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hpos : 0 < min m p := Nat.pos_of_ne_zero h0
    have hlt : min m p - 1 < min (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
      simp only [finrank_euclideanSpace_fin, Nat.min_comm p m]; omega
    let idx : Fin (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) := ⟨min m p - 1, hlt⟩
    have hterm := Finset.single_le_sum
      (f := fun r : Fin (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ↦
        ((Matrix.toEuclideanLin M₁).singularValues r -
          (Matrix.toEuclideanLin M₂).singularValues r) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
    refine (hterm.trans ?_).trans_eq hfrob
    exact (Matrix.toEuclideanLin M₁).sum_sq_singularValues_sub_le_sq_frobenius_apply_sub
      (Matrix.toEuclideanLin M₂)
/-- Continuity of `smallestSingularValue` on `Matrix (Fin m) (Fin p) ℝ`. -/
theorem continuous_smallestSingularValue :
    Continuous (smallestSingularValue (m := m) (p := p)) := by
  rw [continuous_iff_continuousAt]; intro M₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun M : Matrix (Fin m) (Fin p) ℝ ↦
      Real.sqrt (∑ j : Fin p, ∑ i : Fin m, (M i j - M₀ i j) ^ 2)) := by fun_prop
  have h0 : Real.sqrt (∑ j : Fin p, ∑ i : Fin m, (M₀ i j - M₀ i j) ^ 2) = 0 := by simp
  have htend : Tendsto (fun M : Matrix (Fin m) (Fin p) ℝ ↦
      Real.sqrt (∑ j : Fin p, ∑ i : Fin m, (M i j - M₀ i j) ^ 2)) (𝓝 M₀) (𝓝 0) :=
    h0 ▸ hcont.continuousAt.tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) htend
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_smallestSingularValue_sub_le M M₀)
/-- On any compact set `K` where `localFeatureMatrix φ F z` has full row rank `k > 0` and each `φ i`
is continuous, `smallestSingularValue (localFeatureMatrix φ F z)` is uniformly bounded below by a
strictly positive constant `a > 0`. -/
theorem exists_pos_le_smallestSingularValue_on_isCompact (hk : 0 < k)
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, Continuous (φ i))
    (F : Fin T → EuclideanSpace ℝ (Fin n)) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hrank : ∀ z ∈ K, (localFeatureMatrix φ F z).rank = k) :
    ∃ a > 0, ∀ z ∈ K, a ≤ smallestSingularValue (localFeatureMatrix φ F z) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  · have hcont : Continuous (fun z ↦ smallestSingularValue (localFeatureMatrix φ F z)) :=
      continuous_smallestSingularValue.comp (continuous_localFeatureMatrix hφ F)
    obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
    exact ⟨smallestSingularValue (localFeatureMatrix φ F z_min),
      smallestSingularValue_pos_of_rank_eq hk (hrank z_min hz_min), fun z hz ↦ hmin hz⟩

end LocalStencilAndSingularValues

/-! ### Online Cautious Optimization, Recursive Trajectory, and Monotone Descent -/

section OnlineConvexity
variable {n k : ℕ}

/-- Strict convexity of `phiUpper φ Γ` on `ℝ^n` for any nonempty closed subset `Γ ⊆ Γ₀` of a compact
set `Γ₀` on which every `paramFun φ γ` is strictly convex. -/
theorem strictConvexOn_phiUpper_of_subset {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {Γ Γ₀ : Set (Fin k → ℝ)} (hsub : Γ ⊆ Γ₀) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
    (hΓ₀ : IsCompact Γ₀) (hstrict : ∀ γ ∈ Γ₀, StrictConvexOn ℝ Set.univ (paramFun φ γ)) :
    StrictConvexOn ℝ Set.univ (phiUpper φ Γ) :=
  strictConvexOn_phiUpper_of_isCompact (hΓ₀.of_isClosed_subset hclosed hsub) hne
    (fun γ hγ ↦ hstrict γ (hsub hγ))

/-- On a convex set `S`, a minimizer of a strictly convex function is strictly below every other
point of `S`. -/
theorem strict_lt_of_isMinOn_of_strictConvexOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) (hg : StrictConvexOn ℝ Set.univ g)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) (hmin : IsMinOn g S x)
    (hne : x ≠ y) : g x < g y := by
  by_contra hnot; have hle : g y ≤ g x := not_lt.mp hnot
  let mid := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmid_mem : mid ∈ S := hS hx hy (by norm_num) (by norm_num) (by norm_num)
  have hlt : g mid < (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g y :=
    hg.2 (mem_univ x) (mem_univ y) hne (by norm_num) (by norm_num) (by norm_num)
  have hge : g x ≤ g mid := hmin hmid_mem
  linarith
/-- Uniqueness of minimizers of a strictly convex function over a convex set `S`. -/
theorem eq_of_isMinOn_of_strictConvexOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) (hg : StrictConvexOn ℝ Set.univ g)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) (hmin : IsMinOn g S x)
    (hle : g y ≤ g x) : y = x := by
  by_contra hne
  exact (strict_lt_of_isMinOn_of_strictConvexOn hS hg hx hy hmin (Ne.symm hne)).not_ge hle
/-- Every continuous strictly convex function on `ℝ^n` admits a unique minimizer on any nonempty
compact convex subset `S`. -/
theorem existsUnique_isMinOn_of_strictConvexOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (hS_conv : Convex ℝ S) (hg_cont : Continuous g) (hg_strict : StrictConvexOn ℝ Set.univ g) :
    ∃! z_star : EuclideanSpace ℝ (Fin n), z_star ∈ S ∧ IsMinOn g S z_star := by
  obtain ⟨z_star, hz_mem, hz_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
  refine ⟨z_star, ⟨hz_mem, hz_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  exact eq_of_isMinOn_of_strictConvexOn hS_conv hg_strict hz_mem hy_mem hz_min (hy_min hz_mem)

end OnlineConvexity

section OnlineDefs
variable {n k T : ℕ}
variable (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (F : Fin T → EuclideanSpace ℝ (Fin n))
  (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (γHat : Fin k → ℝ)

/-- Stepwise local measurement vector `Y_m = γ̂ᵀ Φ^F(z_m) + W_m` at step `m`. -/
def stepMeasurement (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) : Fin T → ℝ :=
  γHat ᵥ* localFeatureMatrix φ F (z m) + W m
/-- Definitional expansion of `stepMeasurement`. -/
lemma stepMeasurement_def (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    stepMeasurement φ F γHat z W m = γHat ᵥ* localFeatureMatrix φ F (z m) + W m := by rfl
/-- Coordinate evaluation of `stepMeasurement`. -/
@[simp, grind =] lemma stepMeasurement_apply (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) (j : Fin T) :
    stepMeasurement φ F γHat z W m j = paramFun φ γHat (z m + F j) + W m j := by
  simp [stepMeasurement_def]

/-- Partitioned `(1 + k) × (1 + k)` regression matrix `N_m` at step `m`. -/
def stepRegressionMatrix (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  regressionMatrix P (stepMeasurement φ F γHat z W m) (localFeatureMatrix φ F (z m))
/-- Definitional expansion of `stepRegressionMatrix`. -/
lemma stepRegressionMatrix_def (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    stepRegressionMatrix φ F P γHat z W m =
      regressionMatrix P (stepMeasurement φ F γHat z W m) (localFeatureMatrix φ F (z m)) := by rfl

/-- Parameter set `Γ_m` consistent with the `m`-th local measurement `(Y_m, Φ^F(z_m))`. -/
def stepConsistentParams (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    Set (Fin k → ℝ) :=
  consistentParams P (stepMeasurement φ F γHat z W m) (localFeatureMatrix φ F (z m))
/-- Definitional expansion of `stepConsistentParams`. -/
lemma stepConsistentParams_def (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    stepConsistentParams φ F P γHat z W m =
      consistentParams P (stepMeasurement φ F γHat z W m) (localFeatureMatrix φ F (z m)) := by rfl
/-- Representation `stepConsistentParams ... m = quadSet (stepRegressionMatrix ... m)`. -/
theorem stepConsistentParams_eq_quadSet (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) :
    stepConsistentParams φ F P γHat z W m = quadSet (stepRegressionMatrix φ F P γHat z W m) := by
  rw [stepConsistentParams_def, stepRegressionMatrix_def, consistentParams_eq_quadSet]
/-- Each `stepConsistentParams` set is closed. -/
theorem isClosed_stepConsistentParams (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) : IsClosed (stepConsistentParams φ F P γHat z W m) := by
  rw [stepConsistentParams_def]; exact isClosed_consistentParams P _ _

/-- Cumulative consistent parameter set `Γ₀ ∩ ⋯ ∩ Γ_m` through step `m`. -/
def cumConsistentParams (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    Set (Fin k → ℝ) := ⋂ j ≤ m, stepConsistentParams φ F P γHat z W j
/-- Definitional expansion of `cumConsistentParams`. -/
lemma cumConsistentParams_def (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    cumConsistentParams φ F P γHat z W m = ⋂ j ≤ m, stepConsistentParams φ F P γHat z W j := by rfl
/-- At `m = 0`, `cumConsistentParams` equals `stepConsistentParams ... 0`. -/
@[simp, grind =] theorem cumConsistentParams_zero (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) :
    cumConsistentParams φ F P γHat z W 0 = stepConsistentParams φ F P γHat z W 0 := by
  ext γ; simp [cumConsistentParams_def]
/-- Recursive intersection update `cumConsistentParams ... (m + 1) = ... m ∩ Γ_{m+1}`. -/
theorem cumConsistentParams_succ (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) (m : ℕ) :
    cumConsistentParams φ F P γHat z W (m + 1) =
      cumConsistentParams φ F P γHat z W m ∩ stepConsistentParams φ F P γHat z W (m + 1) := by
  ext γ; simp only [cumConsistentParams_def, Set.mem_iInter, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (m + 1) le_rfl⟩,
    fun ⟨hm, hsucc⟩ j hj ↦ ?_⟩
  rcases Nat.of_le_succ hj with hj' | rfl
  · exact hm j hj'
  · exact hsucc
/-- Inclusion `cumConsistentParams ... m ⊆ stepConsistentParams ... j` for `j ≤ m`. -/
theorem cumConsistentParams_subset_stepConsistentParams (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) {j m : ℕ} (hjm : j ≤ m) :
    cumConsistentParams φ F P γHat z W m ⊆ stepConsistentParams φ F P γHat z W j := by
  intro γ hγ; rw [cumConsistentParams_def, Set.mem_iInter₂] at hγ; exact hγ j hjm
/-- Inclusion `cumConsistentParams ... m ⊆ stepConsistentParams ... 0`. -/
theorem cumConsistentParams_subset_zero (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) :
    cumConsistentParams φ F P γHat z W m ⊆ stepConsistentParams φ F P γHat z W 0 :=
  cumConsistentParams_subset_stepConsistentParams φ F P γHat z W (Nat.zero_le m)
/-- Monotonicity inclusion `cumConsistentParams ... (m + 1) ⊆ cumConsistentParams ... m`. -/
theorem cumConsistentParams_succ_subset (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) :
    cumConsistentParams φ F P γHat z W (m + 1) ⊆ cumConsistentParams φ F P γHat z W m := by
  rw [cumConsistentParams_succ]; exact Set.inter_subset_left
/-- `m ↦ cumConsistentParams φ F P γHat z W m` is antitone with respect to set inclusion. -/
theorem cumConsistentParams_antitone (z : ℕ → EuclideanSpace ℝ (Fin n)) (W : ℕ → Fin T → ℝ) :
    Antitone (cumConsistentParams φ F P γHat z W) :=
  antitone_nat_of_succ_le (cumConsistentParams_succ_subset φ F P γHat z W)
/-- Every `cumConsistentParams` set is closed. -/
theorem isClosed_cumConsistentParams (z : ℕ → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Fin T → ℝ) (m : ℕ) : IsClosed (cumConsistentParams φ F P γHat z W m) := by
  rw [cumConsistentParams_def]
  exact isClosed_iInter fun j ↦
    isClosed_iInter fun _ ↦ isClosed_stepConsistentParams φ F P γHat z W j

/-- Relational specification of an online cautious optimization trajectory starting at `z₀`:
`z 0 = z₀` and each `z (m + 1)` minimizes `phiUpper φ (cumConsistentParams ... m)` over
`localSearchSet F (z m)`. -/
def IsOnlineOptimizationRun (W : ℕ → Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  z 0 = z₀ ∧ ∀ m, z (m + 1) ∈ localSearchSet F (z m) ∧
    IsMinOn (phiUpper φ (cumConsistentParams φ F P γHat z W m)) (localSearchSet F (z m)) (z (m + 1))
/-- Definitional expansion of `IsOnlineOptimizationRun`. -/
lemma isOnlineOptimizationRun_def (W : ℕ → Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsOnlineOptimizationRun φ F P γHat W z₀ z =
      (z 0 = z₀ ∧ ∀ m, z (m + 1) ∈ localSearchSet F (z m) ∧
        IsMinOn (phiUpper φ (cumConsistentParams φ F P γHat z W m))
          (localSearchSet F (z m)) (z (m + 1))) := by rfl
end OnlineDefs

section OnlineProperties
variable {n k T : ℕ}
variable {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
  {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}

/-- Parameter `γ` lies in `stepConsistentParams` iff `(γHat - γ) ᵥ* Φ^F(z_m) + W_m ∈ quadSet P`. -/
@[simp, grind =] theorem mem_stepConsistentParams_iff {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {W : ℕ → Fin T → ℝ} {m : ℕ} {γ : Fin k → ℝ} :
    γ ∈ stepConsistentParams φ F P γHat z W m ↔
      (γHat - γ) ᵥ* localFeatureMatrix φ F (z m) + W m ∈ quadSet P := by
  rw [stepConsistentParams_def, mem_consistentParams_iff, stepMeasurement_def]
  have hsub : γHat ᵥ* localFeatureMatrix φ F (z m) + W m - γ ᵥ* localFeatureMatrix φ F (z m) =
      (γHat - γ) ᵥ* localFeatureMatrix φ F (z m) + W m := by rw [Matrix.sub_vecMul]; abel
  rw [hsub]
/-- Membership in `cumConsistentParams` iff membership in `stepConsistentParams` for all `j ≤ m`. -/
@[simp, grind =] theorem mem_cumConsistentParams_iff {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {W : ℕ → Fin T → ℝ} {m : ℕ} {γ : Fin k → ℝ} :
    γ ∈ cumConsistentParams φ F P γHat z W m ↔
      ∀ j ≤ m, γ ∈ stepConsistentParams φ F P γHat z W j := by simp [cumConsistentParams_def]
/-- Logical equivalence for `IsOnlineOptimizationRun`. -/
@[simp, grind =] lemma isOnlineOptimizationRun_iff {W : ℕ → Fin T → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} {z : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsOnlineOptimizationRun φ F P γHat W z₀ z ↔
      z 0 = z₀ ∧ ∀ m, z (m + 1) ∈ localSearchSet F (z m) ∧
        IsMinOn (phiUpper φ (cumConsistentParams φ F P γHat z W m))
          (localSearchSet F (z m)) (z (m + 1)) := by rfl
/-- True parameter membership `γHat ∈ stepConsistentParams` whenever `W m ∈ quadSet P`. -/
theorem trueParam_mem_stepConsistentParams (γHat : Fin k → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin n))
    {W : ℕ → Fin T → ℝ} {m : ℕ} (hW : W m ∈ quadSet P) :
    γHat ∈ stepConsistentParams φ F P γHat z W m := by simpa using hW
/-- Compactness of `stepConsistentParams` under `IsNoiseMatrix P` and full row rank at `z m`. -/
theorem isCompact_stepConsistentParams (γHat : Fin k → ℝ) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {W : ℕ → Fin T → ℝ} {m : ℕ} (hP : IsNoiseMatrix P) (hW : W m ∈ quadSet P)
    (hrank : (localFeatureMatrix φ F (z m)).rank = k) :
    IsCompact (stepConsistentParams φ F P γHat z W m) := by
  have hne : (stepConsistentParams φ F P γHat z W m).Nonempty :=
    ⟨γHat, trueParam_mem_stepConsistentParams γHat z hW⟩
  rw [stepConsistentParams_def] at hne ⊢
  exact (isCompact_consistentParams_iff_rank_eq hP hne).mpr hrank
/-- Congruence of `cumConsistentParams` when trajectories and noises agree up to step `m`. -/
theorem cumConsistentParams_congr (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) {z₁ z₂ : ℕ → EuclideanSpace ℝ (Fin n)} {W₁ W₂ : ℕ → Fin T → ℝ} {m : ℕ}
    (hz : ∀ j ≤ m, z₁ j = z₂ j) (hW : ∀ j ≤ m, W₁ j = W₂ j) :
    cumConsistentParams φ F P γHat z₁ W₁ m = cumConsistentParams φ F P γHat z₂ W₂ m := by
  ext γ; simp only [mem_cumConsistentParams_iff, mem_stepConsistentParams_iff]
  exact ⟨fun h j hj ↦ by rw [← hz j hj, ← hW j hj]; exact h j hj,
    fun h j hj ↦ by rw [hz j hj, hW j hj]; exact h j hj⟩
/-- True parameter membership `γHat ∈ cumConsistentParams ... m` when `∀ j ≤ m, W j ∈ quadSet P`. -/
theorem trueParam_mem_cumConsistentParams (γHat : Fin k → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin n))
    {W : ℕ → Fin T → ℝ} {m : ℕ} (hW : ∀ j ≤ m, W j ∈ quadSet P) :
    γHat ∈ cumConsistentParams φ F P γHat z W m :=
  mem_cumConsistentParams_iff.mpr fun j hj ↦ trueParam_mem_stepConsistentParams γHat z (hW j hj)
/-- Nonemptiness of `cumConsistentParams ... m` when `∀ j ≤ m, W j ∈ quadSet P`. -/
theorem cumConsistentParams_nonempty (γHat : Fin k → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin n))
    {W : ℕ → Fin T → ℝ} {m : ℕ} (hW : ∀ j ≤ m, W j ∈ quadSet P) :
    (cumConsistentParams φ F P γHat z W m).Nonempty :=
  ⟨γHat, trueParam_mem_cumConsistentParams γHat z hW⟩
/-- Compactness of `cumConsistentParams` under `IsNoiseMatrix P` and full row rank at `z 0`. -/
theorem isCompact_cumConsistentParams (γHat : Fin k → ℝ) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {W : ℕ → Fin T → ℝ} (hP : IsNoiseMatrix P) (hW0 : W 0 ∈ quadSet P)
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (m : ℕ) :
    IsCompact (cumConsistentParams φ F P γHat z W m) :=
  (isCompact_stepConsistentParams γHat hP hW0 hrank0).of_isClosed_subset
    (isClosed_cumConsistentParams φ F P γHat z W m)
    (cumConsistentParams_subset_zero φ F P γHat z W m)
/-- Boundedness of `cumConsistentParams` under `IsNoiseMatrix P` and full row rank at `z 0`. -/
theorem isBounded_cumConsistentParams (γHat : Fin k → ℝ) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {W : ℕ → Fin T → ℝ} (hP : IsNoiseMatrix P) (hW0 : W 0 ∈ quadSet P)
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (m : ℕ) :
    Bornology.IsBounded (cumConsistentParams φ F P γHat z W m) :=
  (isCompact_cumConsistentParams γHat hP hW0 hrank0 m).isBounded
/-- Pointwise monotonic decrease of uncertainty `U(y; Γ₀ ∩ ⋯ ∩ Γ_{m+1}) ≤ U(y; Γ₀ ∩ ⋯ ∩ Γ_m)`. -/
theorem uncertainty_cumConsistentParams_succ_le (γHat : Fin k → ℝ)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Fin T → ℝ} {m : ℕ}
    (hP : IsNoiseMatrix P) (hW : ∀ j ≤ m + 1, W j ∈ quadSet P)
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (y : EuclideanSpace ℝ (Fin n)) :
    uncertainty φ (cumConsistentParams φ F P γHat z W (m + 1)) y ≤
      uncertainty φ (cumConsistentParams φ F P γHat z W m) y :=
  uncertainty_mono φ (cumConsistentParams_succ_subset φ F P γHat z W m)
    (cumConsistentParams_nonempty γHat z hW)
    (isBounded_cumConsistentParams γHat hP (hW 0 (Nat.zero_le _)) hrank0 m) y

private def onlineStepChoice (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (Γ : Set (Fin k → ℝ))
    (z_curr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ z_star ∈ localSearchSet F z_curr,
      IsMinOn (phiUpper φ Γ) (localSearchSet F z_curr) z_star then Classical.choose h else z_curr

private lemma onlineStepChoice_spec {Γ : Set (Fin k → ℝ)} {z_curr : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ z_star ∈ localSearchSet F z_curr,
      IsMinOn (phiUpper φ Γ) (localSearchSet F z_curr) z_star) :
    onlineStepChoice φ F Γ z_curr ∈ localSearchSet F z_curr ∧
      IsMinOn (phiUpper φ Γ) (localSearchSet F z_curr) (onlineStepChoice φ F Γ z_curr) := by
  classical
  dsimp only [onlineStepChoice]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

private def onlineHistory (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (W : ℕ → Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    (m : ℕ) → Fin (m + 1) → EuclideanSpace ℝ (Fin n)
  | 0 => fun _ ↦ z₀
  | m + 1 =>
      let hist := onlineHistory φ F P γHat W z₀ m
      let Γ_cum : Set (Fin k → ℝ) :=
        ⋂ j : Fin (m + 1),
          consistentParams P (γHat ᵥ* localFeatureMatrix φ F (hist j) + W j)
            (localFeatureMatrix φ F (hist j))
      Fin.snoc hist (onlineStepChoice φ F Γ_cum (hist (Fin.last m)))

private lemma onlineHistory_castSucc (W : ℕ → Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (m : ℕ) (j : Fin (m + 1)) :
    onlineHistory φ F P γHat W z₀ (m + 1) j.castSucc = onlineHistory φ F P γHat W z₀ m j := by
  simp [onlineHistory, Fin.snoc_castSucc]

private lemma onlineHistory_eq_last (W : ℕ → Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ {m : ℕ} (j : Fin (m + 1)),
      onlineHistory φ F P γHat W z₀ m j = onlineHistory φ F P γHat W z₀ j.1 (Fin.last j.1)
  | 0, j => by have hj : j = 0 := Fin.eq_zero j; subst hj; rfl
  | m + 1, j => by
      refine Fin.lastCases rfl (fun i ↦ ?_) j
      have ih := onlineHistory_eq_last W z₀ i
      rw [onlineHistory_castSucc, ih, Fin.val_castSucc]

/-- Canonical recursive online cautious optimization trajectory `z_m` starting at `z₀`. -/
def onlineTrajectory (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (W : ℕ → Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (m : ℕ) : EuclideanSpace ℝ (Fin n) :=
  onlineHistory φ F P γHat W z₀ m (Fin.last m)
/-- Initial value `onlineTrajectory φ F P γHat W z₀ 0 = z₀`. -/
@[simp, grind =] theorem onlineTrajectory_zero (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) (W : ℕ → Fin T → ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    onlineTrajectory φ F P γHat W z₀ 0 = z₀ := by rfl

private lemma onlineHistory_congr {W₁ W₂ : ℕ → Fin T → ℝ} (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ {m : ℕ}, (∀ j < m, W₁ j = W₂ j) →
      onlineHistory φ F P γHat W₁ z₀ m = onlineHistory φ F P γHat W₂ z₀ m
  | 0, _ => rfl
  | m + 1, hW => by
      have ih := onlineHistory_congr z₀ (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj))
      have hΓ : (⋂ j : Fin (m + 1),
          consistentParams P
            (γHat ᵥ* localFeatureMatrix φ F (onlineHistory φ F P γHat W₁ z₀ m j) + W₁ j)
            (localFeatureMatrix φ F (onlineHistory φ F P γHat W₁ z₀ m j))) =
          (⋂ j : Fin (m + 1),
          consistentParams P
            (γHat ᵥ* localFeatureMatrix φ F (onlineHistory φ F P γHat W₂ z₀ m j) + W₂ j)
            (localFeatureMatrix φ F (onlineHistory φ F P γHat W₂ z₀ m j))) :=
        Set.iInter_congr fun j ↦ by rw [ih, hW j.1 j.isLt]
      dsimp only [onlineHistory]; rw [hΓ, ih]

/-- Causality (non-anticipativeness) of `onlineTrajectory`: `onlineTrajectory ... m` depends only
on the noise realizations `W 0, …, W (m - 1)` strictly prior to step `m`. -/
theorem onlineTrajectory_congr (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin T → EuclideanSpace ℝ (Fin n)) (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (γHat : Fin k → ℝ) {W₁ W₂ : ℕ → Fin T → ℝ} (z₀ : EuclideanSpace ℝ (Fin n)) {m : ℕ}
    (hW : ∀ j < m, W₁ j = W₂ j) :
    onlineTrajectory φ F P γHat W₁ z₀ m = onlineTrajectory φ F P γHat W₂ z₀ m := by
  unfold onlineTrajectory; rw [onlineHistory_congr z₀ hW]

/-- One-step characterization of `onlineTrajectory ... (m + 1)` whenever a minimizer exists on
`localSearchSet F (z m)`. -/
theorem onlineTrajectory_succ_spec {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hex : ∃ z_star ∈ localSearchSet F (onlineTrajectory φ F P γHat W z₀ m),
      IsMinOn (phiUpper φ
        (cumConsistentParams φ F P γHat (onlineTrajectory φ F P γHat W z₀) W m))
        (localSearchSet F (onlineTrajectory φ F P γHat W z₀ m)) z_star) :
    let z := onlineTrajectory φ F P γHat W z₀
    z (m + 1) ∈ localSearchSet F (z m) ∧
      IsMinOn (phiUpper φ (cumConsistentParams φ F P γHat z W m))
        (localSearchSet F (z m)) (z (m + 1)) := by
  intro z
  have hΓ : (⋂ j : Fin (m + 1),
      consistentParams P
        (γHat ᵥ* localFeatureMatrix φ F (onlineHistory φ F P γHat W z₀ m j) + W j)
        (localFeatureMatrix φ F (onlineHistory φ F P γHat W z₀ m j))) =
      cumConsistentParams φ F P γHat z W m := by
    ext γ; simp only [Set.mem_iInter, mem_cumConsistentParams_iff, stepConsistentParams_def,
      stepMeasurement_def]
    refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
    · have heq : onlineHistory φ F P γHat W z₀ m ⟨j, Nat.lt_succ_of_le hj⟩ = z j :=
        onlineHistory_eq_last W z₀ ⟨j, Nat.lt_succ_of_le hj⟩
      simpa [heq] using h ⟨j, Nat.lt_succ_of_le hj⟩
    · have heq : onlineHistory φ F P γHat W z₀ m j = z j.1 := onlineHistory_eq_last W z₀ j
      simpa [heq] using h j.1 (Nat.le_of_lt_succ j.isLt)
  have hstep : z (m + 1) = onlineStepChoice φ F (cumConsistentParams φ F P γHat z W m) (z m) := by
    change onlineHistory φ F P γHat W z₀ (m + 1) (Fin.last (m + 1)) = _
    dsimp only [onlineHistory]; rw [Fin.snoc_last, hΓ]; rfl
  rw [hstep]; exact onlineStepChoice_spec hex

/-- Under bounded noise, continuous basis functions, nonempty stencil (`0 < T`), and initial full
row rank, `onlineTrajectory` is a valid `IsOnlineOptimizationRun`. -/
theorem isOnlineOptimizationRun_onlineTrajectory (γHat : Fin k → ℝ) {W : ℕ → Fin T → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P) (hT : 0 < T)
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hφ : ∀ i, Continuous (φ i)) :
    IsOnlineOptimizationRun φ F P γHat W z₀ (onlineTrajectory φ F P γHat W z₀) := by
  refine ⟨onlineTrajectory_zero φ F P γHat W z₀, fun m ↦ ?_⟩
  have hrank0' : (localFeatureMatrix φ F (onlineTrajectory φ F P γHat W z₀ 0)).rank = k := by
    rwa [onlineTrajectory_zero]
  have hbdd := isBounded_cumConsistentParams γHat hP (hW 0) hrank0' m
  have hne := cumConsistentParams_nonempty (φ := φ) (F := F) (P := P) (m := m) γHat
    (onlineTrajectory φ F P γHat W z₀) (fun j _ ↦ hW j)
  exact onlineTrajectory_succ_spec
    ((isCompact_localSearchSet F (onlineTrajectory φ F P γHat W z₀ m)).exists_isMinOn
      (localSearchSet_nonempty_of_pos hT F (onlineTrajectory φ F P γHat W z₀ m))
      (continuous_phiUpper hφ hbdd hne).continuousOn)
private lemma pos_of_zero_mem_interior_convexHull {F : Fin T → EuclideanSpace ℝ (Fin n)}
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F))) : 0 < T := by
  by_contra hT0; have hempty : Set.range F = ∅ := by ext x; simp [Nat.eq_zero_of_not_pos hT0]
  rw [hempty, convexHull_empty, interior_empty] at hF; exact hF

/-- Under `0 ∈ interior (convexHull (range F))`, `onlineTrajectory` satisfies
`IsOnlineOptimizationRun`. -/
theorem isOnlineOptimizationRun_onlineTrajectory_of_zero_mem_interior (γHat : Fin k → ℝ)
    {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hW : ∀ m, W m ∈ quadSet P) (hφ : ∀ i, Continuous (φ i)) :
    IsOnlineOptimizationRun φ F P γHat W z₀ (onlineTrajectory φ F P γHat W z₀) :=
  isOnlineOptimizationRun_onlineTrajectory γHat hP (pos_of_zero_mem_interior_convexHull hF)
    hrank0 hW hφ

private lemma strictConvexOn_phiUpper_cumConsistentParams {W : ℕ → Fin T → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} {z : ℕ → EuclideanSpace ℝ (Fin n)} (hz0 : z 0 = z₀)
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hW : ∀ m, W m ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + W 0)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ)) (m : ℕ) :
    StrictConvexOn ℝ Set.univ (phiUpper φ (cumConsistentParams φ F P γHat z W m)) :=
  strictConvexOn_phiUpper_of_subset (cumConsistentParams_subset_zero φ F P γHat z W m)
    (cumConsistentParams_nonempty (φ := φ) (F := F) (P := P) (m := m) γHat z (fun j _ ↦ hW j))
    (isClosed_cumConsistentParams φ F P γHat z W m)
    (isCompact_stepConsistentParams γHat hP (hW 0) (hz0.symm ▸ hrank0))
    (by simpa [stepConsistentParams_def, stepMeasurement_def, hz0] using hstrict0)

/-- Under bounded noise, nonempty stencil (`0 < T`), initial full row rank, and strict convexity of
`paramFun φ γ` for all `γ ∈ Γ₀`, `onlineTrajectory` satisfies `IsOnlineOptimizationRun` without
assuming continuity of the individual basis functions `φ i`. -/
theorem isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn {W : ℕ → Fin T → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P) (hT : 0 < T)
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + W 0)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ)) :
    IsOnlineOptimizationRun φ F P γHat W z₀ (onlineTrajectory φ F P γHat W z₀) := by
  refine ⟨onlineTrajectory_zero φ F P γHat W z₀, fun m ↦ onlineTrajectory_succ_spec ?_⟩
  have hstrict := strictConvexOn_phiUpper_cumConsistentParams
    (onlineTrajectory_zero φ F P γHat W z₀) hP hrank0 hW hstrict0 m
  exact (isCompact_localSearchSet F _).exists_isMinOn (localSearchSet_nonempty_of_pos hT F _)
    (continuousOn_univ.mp (hstrict.convexOn.continuousOn isOpen_univ)).continuousOn

/-- Uniqueness of `IsOnlineOptimizationRun`: when every `paramFun φ γ` for `γ ∈ Γ₀` is strictly
convex, every valid online optimization run coincides with `onlineTrajectory`. -/
theorem eq_onlineTrajectory_of_isOnlineOptimizationRun {W : ℕ → Fin T → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + W 0)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hrun : IsOnlineOptimizationRun φ F P γHat W z₀ z) :
    z = onlineTrajectory φ F P γHat W z₀ := by
  have htraj := isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn hP
    (pos_of_zero_mem_interior_convexHull hF) hrank0 hW hstrict0
  funext m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · rw [hrun.1, onlineTrajectory_zero]
    · have hzm : z m = onlineTrajectory φ F P γHat W z₀ m := ih m (Nat.lt_succ_self m)
      have hΓ : cumConsistentParams φ F P γHat z W m =
          cumConsistentParams φ F P γHat (onlineTrajectory φ F P γHat W z₀) W m :=
        cumConsistentParams_congr φ F P γHat (fun j hj ↦ ih j (Nat.lt_succ_of_le hj))
          (fun _ _ ↦ rfl)
      have hstrict := strictConvexOn_phiUpper_cumConsistentParams hrun.1 hP hrank0 hW hstrict0 m
      obtain ⟨hz_mem, hz_min⟩ := hrun.2 m; obtain ⟨ht_mem, ht_min⟩ := htraj.2 m
      rw [← hzm] at ht_mem ht_min; rw [← hΓ] at ht_min
      exact eq_of_isMinOn_of_strictConvexOn (convex_localSearchSet F (z m)) hstrict
        ht_mem hz_mem ht_min (hz_min ht_mem)
/-- Existence and uniqueness of `IsOnlineOptimizationRun` under online gradient descent. -/
theorem existsUnique_isOnlineOptimizationRun {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + W 0)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ)) :
    ∃! z : ℕ → EuclideanSpace ℝ (Fin n), IsOnlineOptimizationRun φ F P γHat W z₀ z :=
  ⟨onlineTrajectory φ F P γHat W z₀,
    isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn hP
      (pos_of_zero_mem_interior_convexHull hF) hrank0 hW hstrict0,
    fun _ hz ↦ eq_onlineTrajectory_of_isOnlineOptimizationRun hP hF hrank0 hW hstrict0 hz⟩

/-- Part (1) of online gradient descent: strict convexity of `phiUpper` and unique minimizer. -/
theorem online_strictConvexOn_phiUpper {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ stepConsistentParams φ F P γHat z W 0,
      StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hrun : IsOnlineOptimizationRun φ F P γHat W z₀ z) (m : ℕ) :
    StrictConvexOn ℝ Set.univ (phiUpper φ (cumConsistentParams φ F P γHat z W m)) ∧
      Convex ℝ (localSearchSet F (z m)) ∧
      ∀ y ∈ localSearchSet F (z m),
        phiUpper φ (cumConsistentParams φ F P γHat z W m) y ≤
          phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)) → y = z (m + 1) := by
  have hstrict := strictConvexOn_phiUpper_of_subset
    (cumConsistentParams_subset_zero φ F P γHat z W m)
    (cumConsistentParams_nonempty (φ := φ) (F := F) (P := P) (m := m) γHat z (fun j _ ↦ hW j))
    (isClosed_cumConsistentParams φ F P γHat z W m)
    (isCompact_stepConsistentParams γHat hP (hW 0) hrank0) hstrict0
  obtain ⟨hz_mem, hz_min⟩ := hrun.2 m
  exact ⟨hstrict, convex_localSearchSet F (z m), fun y hy hle ↦
    eq_of_isMinOn_of_strictConvexOn (convex_localSearchSet F (z m)) hstrict hz_mem hy hz_min hle⟩
/-- Part (2) of online gradient descent (pointwise true value bound). -/
theorem online_trueParam_le_phiUpper (γHat : Fin k → ℝ) {W : ℕ → Fin T → ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (hW : ∀ m, W m ∈ quadSet P) (m : ℕ) :
    paramFun φ γHat (z (m + 1)) ≤ phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)) :=
  paramFun_le_phiUpper φ (isBounded_cumConsistentParams γHat hP (hW 0) hrank0 m)
    (trueParam_mem_cumConsistentParams (φ := φ) (F := F) (P := P) (m := m) γHat z (fun j _ ↦ hW j))
    (z (m + 1))
/-- Part (2) of online gradient descent (global minimum upper bound). -/
theorem online_min_le_phiUpper {W : ℕ → Fin T → ℝ} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k)
    (hW : ∀ m, W m ∈ quadSet P) {z_opt : EuclideanSpace ℝ (Fin n)}
    (hopt : IsMinOn (paramFun φ γHat) Set.univ z_opt) (m : ℕ) :
    paramFun φ γHat z_opt ≤ phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)) :=
  (hopt (mem_univ (z (m + 1)))).trans (online_trueParam_le_phiUpper γHat hP hrank0 hW m)
/-- Part (2) of online gradient descent (`sInf` global infimum form). -/
theorem online_sInf_le_phiUpper {W : ℕ → Fin T → ℝ} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hP : IsNoiseMatrix P) (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k)
    (hW : ∀ m, W m ∈ quadSet P) (hbdd : BddBelow (Set.range (paramFun φ γHat))) (m : ℕ) :
    sInf (Set.range (paramFun φ γHat)) ≤
      phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)) :=
  (csInf_le hbdd ⟨z (m + 1), rfl⟩).trans (online_trueParam_le_phiUpper γHat hP hrank0 hW m)
/-- Part (3) of online gradient descent: monotonic nonincrease of worst-case upper bounds. -/
theorem online_phiUpper_succ_le {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hrun : IsOnlineOptimizationRun φ F P γHat W z₀ z) (m : ℕ) :
    phiUpper φ (cumConsistentParams φ F P γHat z W (m + 1)) (z (m + 2)) ≤
      phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)) :=
  ((hrun.2 (m + 1)).2 (self_mem_localSearchSet hF (z (m + 1)))).trans
    (phiUpper_mono φ (cumConsistentParams_succ_subset φ F P γHat z W m)
      (cumConsistentParams_nonempty (φ := φ) (F := F) (P := P) (m := m + 1) γHat z
        (fun j _ ↦ hW j))
      (isBounded_cumConsistentParams γHat hP (hW 0) hrank0 m) (z (m + 1)))
/-- Antitonicity of `m ↦ phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1))`. -/
theorem online_phiUpper_antitone {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hrun : IsOnlineOptimizationRun φ F P γHat W z₀ z) :
    Antitone (fun m ↦ phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1))) :=
  antitone_nat_of_succ_le (online_phiUpper_succ_le hP hF hrank0 hW hrun)
/-- Part (4) of online gradient descent: strict decrease whenever `z (m + 1) ≠ z (m + 2)`. -/
theorem online_phiUpper_strict_lt_of_ne {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ stepConsistentParams φ F P γHat z W 0,
      StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hrun : IsOnlineOptimizationRun φ F P γHat W z₀ z) {m : ℕ} (hne : z (m + 1) ≠ z (m + 2)) :
    phiUpper φ (cumConsistentParams φ F P γHat z W (m + 1)) (z (m + 2)) <
      phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)) := by
  have hstrict := (online_strictConvexOn_phiUpper hP hrank0 hW hstrict0 hrun (m + 1)).1
  obtain ⟨hz2_mem, hz2_min⟩ := hrun.2 (m + 1)
  have hlt := strict_lt_of_isMinOn_of_strictConvexOn (convex_localSearchSet F (z (m + 1))) hstrict
    hz2_mem (self_mem_localSearchSet hF (z (m + 1))) hz2_min hne.symm
  exact hlt.trans_le (phiUpper_mono φ (cumConsistentParams_succ_subset φ F P γHat z W m)
    (cumConsistentParams_nonempty (φ := φ) (F := F) (P := P) (m := m + 1) γHat z (fun j _ ↦ hW j))
    (isBounded_cumConsistentParams γHat hP (hW 0) hrank0 m) (z (m + 1)))
/-- Convergence of the online worst-case upper bounds when `paramFun φ γHat` is bounded below. -/
theorem online_phiUpper_tendsto {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F (z 0)).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hrun : IsOnlineOptimizationRun φ F P γHat W z₀ z)
    (hbdd : BddBelow (Set.range (paramFun φ γHat))) :
    ∃ L : ℝ, sInf (Set.range (paramFun φ γHat)) ≤ L ∧
      Tendsto (fun m ↦ phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)))
        atTop (𝓝 L) := by
  set u : ℕ → ℝ := fun m ↦ phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1))
  have hlow := online_sInf_le_phiUpper hP hrank0 hW hbdd
  exact ⟨⨅ m, u m, le_ciInf hlow, tendsto_atTop_ciInf
    (online_phiUpper_antitone hP hF hrank0 hW hrun)
    ⟨sInf (Set.range (paramFun φ γHat)), by rintro _ ⟨m, rfl⟩; exact hlow m⟩⟩

/-- **Online cautious gradient descent**: under `IsNoiseMatrix P`, `0 ∈ interior (conv F)`, full
row rank of `Φ^F(z)`, bounded disturbances `W m ∈ quadSet P`, and strict convexity on `Γ₀`, any
online run `z` equals `onlineTrajectory` and satisfies strict convexity, global/pointwise upper
bounds, monotonicity, and strict decrease on nonzero steps. -/
theorem online_gradient_descent {W : ℕ → Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} (hP : IsNoiseMatrix P)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank : ∀ y, (localFeatureMatrix φ F y).rank = k) (hW : ∀ m, W m ∈ quadSet P)
    (hstrict0 : ∀ γ ∈ stepConsistentParams φ F P γHat z W 0,
      StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hrun : IsOnlineOptimizationRun φ F P γHat W z₀ z) :
    (z = onlineTrajectory φ F P γHat W z₀) ∧
    (∀ m, StrictConvexOn ℝ Set.univ (phiUpper φ (cumConsistentParams φ F P γHat z W m)) ∧
      Convex ℝ (localSearchSet F (z m))) ∧
    (∀ m, paramFun φ γHat (z (m + 1)) ≤
      phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1)) ∧
      ∀ z_opt, IsMinOn (paramFun φ γHat) Set.univ z_opt →
        paramFun φ γHat z_opt ≤
          phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1))) ∧
    (∀ m, phiUpper φ (cumConsistentParams φ F P γHat z W (m + 1)) (z (m + 2)) ≤
      phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1))) ∧
    (∀ m, z (m + 1) ≠ z (m + 2) →
      phiUpper φ (cumConsistentParams φ F P γHat z W (m + 1)) (z (m + 2)) <
        phiUpper φ (cumConsistentParams φ F P γHat z W m) (z (m + 1))) := by
  have hrank0 : (localFeatureMatrix φ F (z 0)).rank = k := hrank (z 0)
  have hstrict0' : ∀ γ ∈ consistentParams P (γHat ᵥ* localFeatureMatrix φ F z₀ + W 0)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ) := by
    simpa [stepConsistentParams_def, stepMeasurement_def, hrun.1] using hstrict0
  exact ⟨eq_onlineTrajectory_of_isOnlineOptimizationRun hP hF (hrank z₀) hW hstrict0' hrun,
    fun m ↦ ⟨(online_strictConvexOn_phiUpper hP hrank0 hW hstrict0 hrun m).1,
      convex_localSearchSet F (z m)⟩,
    fun m ↦ ⟨online_trueParam_le_phiUpper γHat hP hrank0 hW m,
      fun _ hopt ↦ online_min_le_phiUpper hP hrank0 hW hopt m⟩,
    online_phiUpper_succ_le hP hF hrank0 hW hrun,
    fun m hne ↦ online_phiUpper_strict_lt_of_ne hP hF hrank0 hW hstrict0 hrun hne⟩
end OnlineProperties

/-! ### Stopping Criterion and Global Optimality -/

section StoppingCriterion
variable {n k : ℕ}
variable {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {Γ : Set (Fin k → ℝ)}
  {S : Set (EuclideanSpace ℝ (Fin n))} {γHat : Fin k → ℝ}

/-- Upper half of the stopping criterion: on bounded `Γ` with `γHat ∈ Γ`, the minimum of `φ̂` on `S`
is bounded above by `phiUpper φ Γ zBar` for any `zBar ∈ S`. -/
theorem stopping_criterion_upper {zBar zHat : EuclideanSpace ℝ (Fin n)}
    (hΓ : Bornology.IsBounded Γ) (hγHat : γHat ∈ Γ) (hzBar : zBar ∈ S)
    (hminHat : IsMinOn (paramFun φ γHat) S zHat) :
    paramFun φ γHat zHat ≤ phiUpper φ Γ zBar :=
  (hminHat hzBar).trans (paramFun_le_phiUpper φ hΓ hγHat zBar)
/-- Lower half of the stopping criterion: when `zBar` minimizes `phiUpper φ Γ` on `S` and
`uncertainty φ Γ '' S` is bounded above, `phiUpper φ Γ zBar - sSup (uncertainty φ Γ '' S)` bounds
`paramFun φ γHat zHat` from below. -/
theorem stopping_criterion_lower_of_bddAbove {zBar zHat : EuclideanSpace ℝ (Fin n)}
    (hΓ : Bornology.IsBounded Γ) (hγHat : γHat ∈ Γ) (hminBar : IsMinOn (phiUpper φ Γ) S zBar)
    (hzHat : zHat ∈ S) (hbddU : BddAbove (uncertainty φ Γ '' S)) :
    phiUpper φ Γ zBar - sSup (uncertainty φ Γ '' S) ≤ paramFun φ γHat zHat := by
  have h1 : phiUpper φ Γ zBar ≤ phiUpper φ Γ zHat := hminBar hzHat
  have h2 : uncertainty φ Γ zHat ≤ sSup (uncertainty φ Γ '' S) :=
    le_csSup hbddU ⟨zHat, hzHat, rfl⟩
  have h3 : phiLower φ Γ zHat ≤ paramFun φ γHat zHat := phiLower_le_paramFun φ hΓ hγHat zHat
  have hdef := uncertainty_def φ Γ zHat
  linarith
/-- **Stopping criterion** with bounded uncertainty: for compact `Γ` with `γHat ∈ Γ`,
`zBar ∈ argmin_{z ∈ S} φ⁺(z; Γ)`, and `zHat ∈ argmin_{z ∈ S} φ̂(z)`,
`φ⁺(zBar; Γ) - sup_{z ∈ S} U(z; Γ) ≤ φ̂(zHat) ≤ φ⁺(zBar; Γ)`. -/
theorem stopping_criterion_of_bddAbove {zBar zHat : EuclideanSpace ℝ (Fin n)}
    (hΓ : IsCompact Γ) (hγHat : γHat ∈ Γ) (hzBar : zBar ∈ S)
    (hminBar : IsMinOn (phiUpper φ Γ) S zBar) (hzHat : zHat ∈ S)
    (hminHat : IsMinOn (paramFun φ γHat) S zHat) (hbddU : BddAbove (uncertainty φ Γ '' S)) :
    phiUpper φ Γ zBar - sSup (uncertainty φ Γ '' S) ≤ paramFun φ γHat zHat ∧
      paramFun φ γHat zHat ≤ phiUpper φ Γ zBar :=
  ⟨stopping_criterion_lower_of_bddAbove hΓ.isBounded hγHat hminBar hzHat hbddU,
    stopping_criterion_upper hΓ.isBounded hγHat hzBar hminHat⟩
/-- **Stopping criterion on compact `S`**: when `Γ` and `S` are compact and every `φ i` is
continuous, `max_{z ∈ S} U(z; Γ)` is attained and sandwiches `φ̂(zHat)` within `max_{z ∈ S} U` of
`φ⁺(zBar; Γ)`. -/
theorem stopping_criterion_of_isCompact (hφ : ∀ i, Continuous (φ i))
    {zBar zHat : EuclideanSpace ℝ (Fin n)} (hΓ : IsCompact Γ) (hγHat : γHat ∈ Γ)
    (hS : IsCompact S) (hzBar : zBar ∈ S) (hminBar : IsMinOn (phiUpper φ Γ) S zBar)
    (hzHat : zHat ∈ S) (hminHat : IsMinOn (paramFun φ γHat) S zHat) :
    IsGreatest (uncertainty φ Γ '' S) (sSup (uncertainty φ Γ '' S)) ∧
      phiUpper φ Γ zBar - sSup (uncertainty φ Γ '' S) ≤ paramFun φ γHat zHat ∧
      paramFun φ γHat zHat ≤ phiUpper φ Γ zBar := by
  have hKU : IsCompact (uncertainty φ Γ '' S) :=
    hS.image (continuous_uncertainty hφ hΓ.isBounded ⟨γHat, hγHat⟩)
  have hneU : (uncertainty φ Γ '' S).Nonempty := ⟨uncertainty φ Γ zBar, zBar, hzBar, rfl⟩
  have hgreat : IsGreatest (uncertainty φ Γ '' S) (sSup (uncertainty φ Γ '' S)) :=
    ⟨hKU.sSup_mem hneU, mem_upperBounds.mpr fun _ hx ↦ le_csSup hKU.bddAbove hx⟩
  exact ⟨hgreat, stopping_criterion_of_bddAbove hΓ hγHat hzBar hminBar hzHat hminHat hKU.bddAbove⟩

/-- If `uncertainty φ Γ z = 0`, then `phiUpper φ Γ z = paramFun φ γHat z` for any `γHat ∈ Γ`. -/
theorem phiUpper_eq_paramFun_of_uncertainty_eq_zero {z : EuclideanSpace ℝ (Fin n)}
    (hΓ : Bornology.IsBounded Γ) (hγHat : γHat ∈ Γ) (hU : uncertainty φ Γ z = 0) :
    phiUpper φ Γ z = paramFun φ γHat z := by
  have hup := paramFun_le_phiUpper φ hΓ hγHat z
  have hlo := phiLower_le_paramFun φ hΓ hγHat z
  rw [uncertainty_def] at hU; linarith
/-- When `uncertainty φ Γ` vanishes on `S`, any minimizer `zBar` of `phiUpper φ Γ` on `S` also
minimizes `paramFun φ γHat` on `S`, and `phiUpper φ Γ zBar = paramFun φ γHat zHat` for every
minimizer `zHat` of `paramFun φ γHat` on `S`. -/
theorem isMinOn_trueParam_of_uncertainty_eq_zero {zBar : EuclideanSpace ℝ (Fin n)}
    (hΓ : IsCompact Γ) (hγHat : γHat ∈ Γ) (hzBar : zBar ∈ S)
    (hminBar : IsMinOn (phiUpper φ Γ) S zBar) (hU : ∀ z ∈ S, uncertainty φ Γ z = 0) :
    IsMinOn (paramFun φ γHat) S zBar ∧
      ∀ zHat ∈ S, IsMinOn (paramFun φ γHat) S zHat →
        phiUpper φ Γ zBar = paramFun φ γHat zHat := by
  have heq_on : ∀ z ∈ S, phiUpper φ Γ z = paramFun φ γHat z :=
    fun z hz ↦ phiUpper_eq_paramFun_of_uncertainty_eq_zero hΓ.isBounded hγHat (hU z hz)
  have hmin_true : IsMinOn (paramFun φ γHat) S zBar := by
    rw [isMinOn_iff]; intro y hy
    rw [← heq_on zBar hzBar, ← heq_on y hy]; exact hminBar hy
  refine ⟨hmin_true, fun zHat hzHat hminHat ↦ ?_⟩
  rw [heq_on zBar hzBar]; exact le_antisymm (hmin_true hzHat) (hminHat hzBar)
/-- Any local minimum of a convex function on `ℝ^n` attained in `interior S` is a global minimum on
`ℝ^n`. -/
theorem isMinOn_univ_of_mem_interior {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {zBar : EuclideanSpace ℝ (Fin n)} (hf : ConvexOn ℝ Set.univ f) (hint : zBar ∈ interior S)
    (hmin : IsMinOn f S zBar) : IsMinOn f Set.univ zBar := by
  rw [isMinOn_iff]; intro y _
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  set d := ‖y - zBar‖ + 1
  have hd_pos : 0 < d := by positivity
  set t : ℝ := min (1 / 2) (r / (2 * d))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  let w := (1 - t) • zBar + t • y
  have hw_mem : w ∈ S := by
    apply hball; rw [Metric.mem_ball, dist_eq_norm]
    have hw_sub : w - zBar = t • (y - zBar) := by
      calc (1 - t) • zBar + t • y - zBar = (1 - t) • zBar + t • y - (1 : ℝ) • zBar := by
            rw [one_smul]
        _ = t • (y - zBar) := by rw [sub_smul, one_smul, smul_sub]; abel
    rw [hw_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle : t * ‖y - zBar‖ ≤ (r / (2 * d)) * d :=
      mul_le_mul (min_le_right _ _) (by dsimp [d]; linarith) (norm_nonneg _)
        (div_nonneg hr_pos.le (by positivity))
    have heq : (r / (2 * d)) * d = r / 2 := by field_simp
    linarith
  have h1 : f zBar ≤ f w := hmin hw_mem
  have h2 : f w ≤ (1 - t) * f zBar + t * f y :=
    hf.2 (mem_univ zBar) (mem_univ y) (by linarith [min_le_left (1 / 2 : ℝ) (r / (2 * d))])
      ht_pos.le (by ring)
  exact le_of_mul_le_mul_left (by linarith : t * f zBar ≤ t * f y) ht_pos
/-- If `uncertainty φ Γ` vanishes on `S`, `paramFun φ γHat` is strictly convex on `ℝ^n`, and
`zBar ∈ interior S` minimizes `phiUpper φ Γ` on `S`, then `zBar` is the unique global minimizer of
`paramFun φ γHat` on `ℝ^n`. -/
theorem global_min_of_uncertainty_eq_zero_of_mem_interior {zBar : EuclideanSpace ℝ (Fin n)}
    (hΓ : IsCompact Γ) (hγHat : γHat ∈ Γ)
    (hstrict : StrictConvexOn ℝ Set.univ (paramFun φ γHat))
    (hint : zBar ∈ interior S) (hminBar : IsMinOn (phiUpper φ Γ) S zBar)
    (hU : ∀ z ∈ S, uncertainty φ Γ z = 0) :
    IsMinOn (paramFun φ γHat) Set.univ zBar ∧
      ∀ y, paramFun φ γHat y ≤ paramFun φ γHat zBar → y = zBar := by
  have hzBar_S : zBar ∈ S := interior_subset hint
  have hminS := (isMinOn_trueParam_of_uncertainty_eq_zero hΓ hγHat hzBar_S hminBar hU).1
  have hglob := isMinOn_univ_of_mem_interior hstrict.convexOn hint hminS
  exact ⟨hglob, fun y hle ↦
    eq_of_isMinOn_of_strictConvexOn convex_univ hstrict (mem_univ zBar) (mem_univ y) hglob hle⟩

end StoppingCriterion

/-! ### Quadratic Simulation Benchmark, Excitation Bounds, and Constant-Noise Non-Convergence -/

section SimulationBenchmark

/-- Quadratic basis `φ₁(z) = 1, φ₂(z) = z₁, φ₃(z) = z₂, φ₄(z) = ‖z‖²` on `ℝ²`. -/
def simBasis : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun _ ↦ 1, fun z ↦ z 0, fun z ↦ z 1, fun z ↦ ‖z‖ ^ 2]
/-- Definitional expansion of `simBasis`. -/
lemma simBasis_def : simBasis = ![fun _ ↦ 1, fun z ↦ z 0, fun z ↦ z 1, fun z ↦ ‖z‖ ^ 2] := by rfl
/-- First basis function `simBasis 0 z = 1`. -/
@[simp, grind =] lemma simBasis_zero (z : EuclideanSpace ℝ (Fin 2)) : simBasis 0 z = 1 := by rfl
/-- Second basis function `simBasis 1 z = z 0`. -/
@[simp, grind =] lemma simBasis_one (z : EuclideanSpace ℝ (Fin 2)) : simBasis 1 z = z 0 := by rfl
/-- Third basis function `simBasis 2 z = z 1`. -/
@[simp, grind =] lemma simBasis_two (z : EuclideanSpace ℝ (Fin 2)) : simBasis 2 z = z 1 := by rfl
/-- Fourth basis function `simBasis 3 z = ‖z‖ ^ 2`. -/
@[simp, grind =] lemma simBasis_three (z : EuclideanSpace ℝ (Fin 2)) :
    simBasis 3 z = ‖z‖ ^ 2 := by rfl
/-- Coordinate sum-of-squares expansion `simBasis 3 z = z 0 ^ 2 + z 1 ^ 2`. -/
lemma simBasis_three_eq_add_sq (z : EuclideanSpace ℝ (Fin 2)) :
    simBasis 3 z = z 0 ^ 2 + z 1 ^ 2 := by
  rw [simBasis_three, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
/-- Continuity of each basis function in `simBasis`. -/
theorem continuous_simBasis (i : Fin 4) : Continuous (simBasis i) := by
  fin_cases i
  · exact continuous_const
  · exact PiLp.continuous_apply 2 _ 0
  · exact PiLp.continuous_apply 2 _ 1
  · exact continuous_norm.pow 2
/-- Differentiability of each basis function in `simBasis`. -/
theorem differentiable_simBasis (i : Fin 4) : Differentiable ℝ (simBasis i) := by
  fin_cases i
  · exact differentiable_const 1
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiable
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiable
  · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
    simp_rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiable.pow 2).add
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiable.pow 2))

/-- True parameter vector `γ̂ = [1, 0, 0, 1]ᵀ` of the quadratic benchmark. -/
def simTrueParam : Fin 4 → ℝ := ![1, 0, 0, 1]
/-- Definitional expansion of `simTrueParam`. -/
lemma simTrueParam_def : simTrueParam = ![1, 0, 0, 1] := by rfl
/-- Initial candidate point `z₀ = [3, 3]ᵀ` of the quadratic benchmark. -/
def simInitPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
/-- Definitional expansion of `simInitPoint`. -/
lemma simInitPoint_def : simInitPoint = WithLp.toLp 2 ![3, 3] := by rfl
/-- Evaluation of the unknown true function `φ̂(z) = 1 + ‖z‖²`. -/
@[simp, grind =] theorem paramFun_simTrueParam (z : EuclideanSpace ℝ (Fin 2)) :
    paramFun simBasis simTrueParam z = 1 + ‖z‖ ^ 2 := by
  rw [paramFun_eq_sum, Fin.sum_univ_four]; simp [simTrueParam]
/-- Optimal value `φ̂(0) = 1` at the origin. -/
@[grind =] theorem paramFun_simTrueParam_zero : paramFun simBasis simTrueParam 0 = 1 := by
  simp
/-- Initial value `φ̂([3, 3]ᵀ) = 19` at `simInitPoint`. -/
theorem paramFun_simTrueParam_simInitPoint : paramFun simBasis simTrueParam simInitPoint = 19 := by
  rw [paramFun_simTrueParam, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [simInitPoint]; norm_num
/-- The origin `0` is the global minimizer of `paramFun simBasis simTrueParam` on `ℝ²`. -/
theorem isMinOn_simTrueParam_zero : IsMinOn (paramFun simBasis simTrueParam) Set.univ 0 := by
  rw [isMinOn_iff]; intro z _; rw [paramFun_simTrueParam_zero, paramFun_simTrueParam]
  linarith [sq_nonneg ‖z‖]

/-- Four-point local measurement stencil `F = {(0,0), (1,0), (0,1), (-1,-1)}` in `ℝ²`. -/
def simStencil : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, -1]]
/-- Definitional expansion of `simStencil`. -/
lemma simStencil_def : simStencil = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, -1]] := by rfl
/-- Bounded-energy noise matrix `Π = diag(30, -I₄)` for the four-point stencil. -/
def simNoiseMatrix : Matrix (Unit ⊕ Fin 4) (Unit ⊕ Fin 4) ℝ := energyNoiseMatrix 4 30
/-- Definitional expansion of `simNoiseMatrix`. -/
lemma simNoiseMatrix_def : simNoiseMatrix = energyNoiseMatrix 4 30 := by rfl
/-- `simNoiseMatrix` satisfies `IsNoiseMatrix`. -/
theorem isNoiseMatrix_simNoiseMatrix : IsNoiseMatrix simNoiseMatrix :=
  isNoiseMatrix_energyNoiseMatrix (by norm_num)

/-- The open ball `Metric.ball 0 (1 / 6)` is contained in `convexHull ℝ (Set.range simStencil)`. -/
theorem ball_subset_convexHull_simStencil :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 6) ⊆ convexHull ℝ (Set.range simStencil) := by
  intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
  have hx0_abs : |x 0| < 1 / 6 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt hx
  have hx1_abs : |x 1| < 1 / 6 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans_lt hx
  obtain ⟨hx0_lo, hx0_hi⟩ := abs_lt.mp hx0_abs; obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1_abs
  let w : Fin 4 → ℝ := ![1 / 2 - x 0 - x 1, x 0 + 1 / 6, x 1 + 1 / 6, 1 / 6]
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w j := fun j _ ↦ by
    fin_cases j <;> dsimp [w] <;> linarith
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin 4)), w j = 1 := by
    rw [Fin.sum_univ_four]; dsimp [w]; ring
  have hw_mem : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      simStencil j ∈ convexHull ℝ (Set.range simStencil) :=
    fun j _ ↦ subset_convexHull ℝ (Set.range simStencil) ⟨j, rfl⟩
  have hcomb : ∑ j ∈ (Finset.univ : Finset (Fin 4)), w j • simStencil j = x := by
    ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [w, simStencil]
  rw [← hcomb]; exact (convex_convexHull ℝ (Set.range simStencil)).sum_mem hw_nonneg hw_sum hw_mem
/-- `0 ∈ interior (convexHull ℝ (Set.range simStencil))` for the four-point stencil `simStencil`. -/
theorem zero_mem_interior_convexHull_simStencil :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range simStencil)) :=
  mem_interior.mpr ⟨Metric.ball 0 (1 / 6), ball_subset_convexHull_simStencil,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩

/-- Constant determinant `(localFeatureMatrix simBasis simStencil z).det = 4` for all `z ∈ ℝ²`. -/
theorem det_localFeatureMatrix_simBasis (z : EuclideanSpace ℝ (Fin 2)) :
    (localFeatureMatrix simBasis simStencil z).det = 4 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i with
    | 0 => 1 | 1 => (z + simStencil j) 0 | 2 => (z + simStencil j) 1
    | 3 => (z + simStencil j) 0 ^ 2 + (z + simStencil j) 1 ^ 2
  have hM : localFeatureMatrix simBasis simStencil z = M := by
    ext i j; rw [localFeatureMatrix_apply]; fin_cases i
    · rfl
    · rfl
    · rfl
    · exact simBasis_three_eq_add_sq (z + simStencil j)
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [M, Fin.succAbove, simStencil]; ring
/-- Full row rank `(localFeatureMatrix simBasis simStencil z).rank = 4` for every `z ∈ ℝ²`. -/
theorem rank_localFeatureMatrix_simBasis (z : EuclideanSpace ℝ (Fin 2)) :
    (localFeatureMatrix simBasis simStencil z).rank = 4 := by
  have hdet : IsUnit (localFeatureMatrix simBasis simStencil z).det := by
    rw [det_localFeatureMatrix_simBasis z]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  simpa using Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
/-- Uniform positive lower bound on `smallestSingularValue` over any compact `K ⊆ ℝ²`. -/
theorem exists_pos_le_smallestSingularValue_simBasis_on_isCompact
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    ∃ a > 0, ∀ z ∈ K, a ≤ smallestSingularValue (localFeatureMatrix simBasis simStencil z) :=
  exists_pos_le_smallestSingularValue_on_isCompact (by decide) continuous_simBasis simStencil hK
    (fun z _ ↦ rank_localFeatureMatrix_simBasis z)

/-- Strict convexity characterization: `paramFun simBasis γ` is strictly convex iff `0 < γ 3`. -/
theorem strictConvexOn_paramFun_simBasis_iff {γ : Fin 4 → ℝ} :
    StrictConvexOn ℝ Set.univ (paramFun simBasis γ) ↔ 0 < γ 3 := by
  have hexp : ∀ z : EuclideanSpace ℝ (Fin 2),
      paramFun simBasis γ z = γ 0 + γ 1 * z 0 + γ 2 * z 1 + γ 3 * (z 0 ^ 2 + z 1 ^ 2) := fun z ↦ by
    rw [paramFun_eq_sum, Fin.sum_univ_four, simBasis_zero, simBasis_one, simBasis_two,
      simBasis_three_eq_add_sq]; ring
  refine ⟨fun hstrict ↦ ?_, fun hγ3 ↦ ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩⟩
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [e₁] at this
    have hlt := hstrict.2 (mem_univ 0) (mem_univ e₁) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [hexp, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₁,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hlt; linarith
  · obtain rfl : b = 1 - a := by linarith
    have hnorm_pos : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      have hsq : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
      rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    have hid : a * paramFun simBasis γ x + (1 - a) * paramFun simBasis γ y -
        paramFun simBasis γ (a • x + (1 - a) • y) =
        γ 3 * a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      simp only [hexp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hpos : 0 < γ 3 * a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
    simp only [smul_eq_mul]; linarith

/-- Second-order stencil probe `(δ ᵥ* Φ^F(z)) ⬝ᵥ [-3, 1, 1, 1]ᵀ = 4 * δ 3`. -/
lemma vecMul_localFeatureMatrix_simBasis_dot_probe (z : EuclideanSpace ℝ (Fin 2)) (δ : Fin 4 → ℝ) :
    (δ ᵥ* localFeatureMatrix simBasis simStencil z) ⬝ᵥ ![-3, 1, 1, 1] = 4 * δ 3 := by
  rw [dotProduct, Fin.sum_univ_four]
  simp [paramFun_eq_sum, Fin.sum_univ_four, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, simStencil]
  ring
/-- Concrete bounded initial noise `W₀ = [-9/2, 3/2, 3/2, 3/2]ᵀ` in `quadSet simNoiseMatrix`. -/
def simInitialNoise : Fin 4 → ℝ := ![-9 / 2, 3 / 2, 3 / 2, 3 / 2]
/-- Definitional expansion of `simInitialNoise`. -/
lemma simInitialNoise_def : simInitialNoise = ![-9 / 2, 3 / 2, 3 / 2, 3 / 2] := by rfl
/-- `simInitialNoise` lies in `quadSet simNoiseMatrix`. -/
theorem simInitialNoise_mem_quadSet : simInitialNoise ∈ quadSet simNoiseMatrix := by
  rw [simNoiseMatrix_def, mem_quadSet_energyNoiseMatrix_iff, dotProduct, Fin.sum_univ_four]
  simp [simInitialNoise]; norm_num
/-- Every `γ ∈ Γ₀` under `simInitialNoise` satisfies `3 / 4 ≤ γ 3` and strict convexity. -/
theorem strictConvexOn_of_mem_stepConsistentParams_simInitialNoise
    (z : ℕ → EuclideanSpace ℝ (Fin 2)) {W : ℕ → Fin 4 → ℝ} (hW0 : W 0 = simInitialNoise)
    {γ : Fin 4 → ℝ}
    (hγ : γ ∈ stepConsistentParams simBasis simStencil simNoiseMatrix simTrueParam z W 0) :
    3 / 4 ≤ γ 3 ∧ StrictConvexOn ℝ Set.univ (paramFun simBasis γ) := by
  rw [mem_stepConsistentParams_iff, hW0, simNoiseMatrix_def,
    mem_quadSet_energyNoiseMatrix_iff] at hγ
  set r := (simTrueParam - γ) ᵥ* localFeatureMatrix simBasis simStencil (z 0) + simInitialNoise
  let c : Fin 4 → ℝ := ![-3, 1, 1, 1]
  have hprobe : r ⬝ᵥ c = 22 - 4 * γ 3 := by
    dsimp only [r]; rw [add_dotProduct, vecMul_localFeatureMatrix_simBasis_dot_probe,
      dotProduct, Fin.sum_univ_four]
    simp [simTrueParam, simInitialNoise, c]; ring
  have hcc : c ⬝ᵥ c = 12 := by rw [dotProduct, Fin.sum_univ_four]; simp [c]; norm_num
  have hsq_nonneg : 0 ≤ ((2 : ℝ) • r - (3 : ℝ) • c) ⬝ᵥ ((2 : ℝ) • r - (3 : ℝ) • c) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hexpand : ((2 : ℝ) • r - (3 : ℝ) • c) ⬝ᵥ ((2 : ℝ) • r - (3 : ℝ) • c) =
      4 * (r ⬝ᵥ r) - 12 * (r ⬝ᵥ c) + 9 * (c ⬝ᵥ c) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm c r]; ring
  rw [hexpand, hcc, hprobe] at hsq_nonneg
  exact ⟨by linarith, strictConvexOn_paramFun_simBasis_iff.mpr (by linarith)⟩

/-- Every online trajectory on the quadratic benchmark enjoys a uniform positive lower bound on
`smallestSingularValue (localFeatureMatrix simBasis simStencil (z m))`. -/
theorem exists_pos_le_smallestSingularValue_along_sim_run
    {W : ℕ → Fin 4 → ℝ} {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hW : ∀ m, W m ∈ quadSet simNoiseMatrix)
    (hrun : IsOnlineOptimizationRun simBasis simStencil simNoiseMatrix simTrueParam W z₀ z) :
    ∃ a > 0, ∀ m, a ≤ smallestSingularValue (localFeatureMatrix simBasis simStencil (z m)) := by
  let B : ℝ := max ‖z₀‖ (Real.sqrt (max 0 (phiUpper simBasis
    (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam z W 0) (z 1) - 1)))
  have hmem_ball : ∀ m, z m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) B := by
    intro m; rw [Metric.mem_closedBall, dist_zero_right]
    rcases m with _ | m
    · rw [hrun.1]; exact le_max_left _ _
    · have hub := online_trueParam_le_phiUpper simTrueParam isNoiseMatrix_simNoiseMatrix
        (rank_localFeatureMatrix_simBasis (z 0)) hW m
      have hmono := online_phiUpper_antitone isNoiseMatrix_simNoiseMatrix
        zero_mem_interior_convexHull_simStencil (rank_localFeatureMatrix_simBasis (z 0)) hW hrun
        (Nat.zero_le m)
      rw [paramFun_simTrueParam] at hub
      have hsq : ‖z (m + 1)‖ ^ 2 ≤ max 0 (phiUpper simBasis
          (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam z W 0) (z 1) - 1) :=
        (le_of_not_gt fun hgt ↦ by linarith).trans (le_max_right 0 _)
      rw [← Real.sqrt_sq (norm_nonneg (z (m + 1)))]
      exact (Real.sqrt_le_sqrt hsq).trans (le_max_right _ _)
  obtain ⟨a, ha_pos, ha_le⟩ := exists_pos_le_smallestSingularValue_simBasis_on_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) B)
  exact ⟨a, ha_pos, fun m ↦ ha_le (z m) (hmem_ball m)⟩

/-- Adversarial noise: `simInitialNoise` at `m = 0`, and `[5/2, 5/2, 5/2, 5/2]ᵀ` for `m ≥ 1`. -/
def simAdversarialNoise : ℕ → Fin 4 → ℝ
  | 0 => simInitialNoise
  | _ + 1 => fun _ ↦ 5 / 2
/-- Every sample of `simAdversarialNoise` lies in `quadSet simNoiseMatrix`. -/
theorem simAdversarialNoise_mem_quadSet (m : ℕ) :
    simAdversarialNoise m ∈ quadSet simNoiseMatrix := by
  rcases m with _ | m
  · exact simInitialNoise_mem_quadSet
  · rw [simNoiseMatrix_def, mem_quadSet_energyNoiseMatrix_iff, dotProduct, Fin.sum_univ_four]
    simp [simAdversarialNoise]; norm_num

/-- **Constant-noise non-convergence on the quadratic benchmark**: starting at `simInitPoint =
[3, 3]ᵀ` under `simAdversarialNoise`, every deterministic hypothesis of `online_gradient_descent`
holds for `z`, yet `1 / 2 ≤ uncertainty ... y` for all `m, y` and `3 / 2 ≤ phiUpper ... (z (m + 1))`
for all `m`, strictly above the true global minimum `paramFun simBasis simTrueParam 0 = 1`. -/
theorem sim_adversarial_noise_nonconvergence :
    let z := onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam
      simAdversarialNoise simInitPoint
    IsOnlineOptimizationRun simBasis simStencil simNoiseMatrix simTrueParam
      simAdversarialNoise simInitPoint z ∧
    (∀ γ ∈ stepConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
      z simAdversarialNoise 0, StrictConvexOn ℝ Set.univ (paramFun simBasis γ)) ∧
    (∀ m y, 1 / 2 ≤ uncertainty simBasis
      (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
        z simAdversarialNoise m) y) ∧
    (∀ m, 3 / 2 ≤ phiUpper simBasis
      (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
        z simAdversarialNoise m) (z (m + 1))) ∧
    (∃ L : ℝ, 3 / 2 ≤ L ∧ paramFun simBasis simTrueParam 0 < L ∧
      Tendsto (fun m ↦ phiUpper simBasis
        (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
          z simAdversarialNoise m) (z (m + 1))) atTop (𝓝 L)) := by
  set z := onlineTrajectory simBasis simStencil simNoiseMatrix simTrueParam
    simAdversarialNoise simInitPoint
  have hstrict0 : ∀ γ ∈ stepConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
      z simAdversarialNoise 0, StrictConvexOn ℝ Set.univ (paramFun simBasis γ) :=
    fun _ hγ ↦ (strictConvexOn_of_mem_stepConsistentParams_simInitialNoise z rfl hγ).2
  have hrun := isOnlineOptimizationRun_onlineTrajectory_of_strictConvexOn
    isNoiseMatrix_simNoiseMatrix (by decide) (rank_localFeatureMatrix_simBasis simInitPoint)
    simAdversarialNoise_mem_quadSet
    (by simpa [stepConsistentParams_def, stepMeasurement_def, z] using hstrict0)
  let γShift : Fin 4 → ℝ := ![3 / 2, 0, 0, 1]
  have hshift_mem : ∀ m, γShift ∈ cumConsistentParams simBasis simStencil simNoiseMatrix
      simTrueParam z simAdversarialNoise m := by
    intro m; rw [mem_cumConsistentParams_iff]; intro j _
    rw [mem_stepConsistentParams_iff, simNoiseMatrix_def, mem_quadSet_energyNoiseMatrix_iff]
    have hdiff : (simTrueParam - γShift) ᵥ* localFeatureMatrix simBasis simStencil (z j) =
        fun _ ↦ (-1 / 2 : ℝ) := by
      ext r; rw [vecMul_localFeatureMatrix_apply, paramFun_eq_sum, Fin.sum_univ_four]
      simp [simTrueParam, γShift]; norm_num
    rw [hdiff, dotProduct, Fin.sum_univ_four]
    rcases j with _ | j
    · simp [simAdversarialNoise, simInitialNoise]; norm_num
    · simp [simAdversarialNoise]; norm_num
  have hval_shift : ∀ y, paramFun simBasis γShift y = 3 / 2 + ‖y‖ ^ 2 := fun y ↦ by
    rw [paramFun_eq_sum, Fin.sum_univ_four]; simp [γShift]
  have hbdd := isBounded_cumConsistentParams simTrueParam isNoiseMatrix_simNoiseMatrix
    (simAdversarialNoise_mem_quadSet 0) (rank_localFeatureMatrix_simBasis (z 0))
  have hunc : ∀ m y, 1 / 2 ≤ uncertainty simBasis
      (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
        z simAdversarialNoise m) y := by
    intro m y; rw [uncertainty_def]
    have hup := paramFun_le_phiUpper simBasis (hbdd m) (hshift_mem m) y
    have hlo := phiLower_le_paramFun simBasis (hbdd m)
      (trueParam_mem_cumConsistentParams (φ := simBasis) (F := simStencil) (P := simNoiseMatrix)
        (m := m) simTrueParam z (fun j _ ↦ simAdversarialNoise_mem_quadSet j)) y
    rw [hval_shift] at hup; rw [paramFun_simTrueParam] at hlo; linarith
  have hub : ∀ m, 3 / 2 ≤ phiUpper simBasis
      (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
        z simAdversarialNoise m) (z (m + 1)) := by
    intro m; have hup := paramFun_le_phiUpper simBasis (hbdd m) (hshift_mem m) (z (m + 1))
    rw [hval_shift] at hup; linarith [sq_nonneg ‖z (m + 1)‖]
  have hanti := online_phiUpper_antitone isNoiseMatrix_simNoiseMatrix
    zero_mem_interior_convexHull_simStencil (rank_localFeatureMatrix_simBasis (z 0))
    simAdversarialNoise_mem_quadSet hrun
  set u : ℕ → ℝ := fun m ↦ phiUpper simBasis
    (cumConsistentParams simBasis simStencil simNoiseMatrix simTrueParam
      z simAdversarialNoise m) (z (m + 1))
  have hbdd_u : BddBelow (Set.range u) := ⟨3 / 2, by rintro _ ⟨m, rfl⟩; exact hub m⟩
  refine ⟨hrun, hstrict0, hunc, hub, ⨅ m, u m, le_ciInf hub, ?_, tendsto_atTop_ciInf hanti hbdd_u⟩
  rw [paramFun_simTrueParam_zero]; linarith [le_ciInf hub]

/-- Separable two-dimensional quadratic basis `φ₁(z) = 1 + z₁², φ₂(z) = 1 + z₂²` on `ℝ²`. -/
def crossQuadBasis : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun z ↦ 1 + z 0 ^ 2, fun z ↦ 1 + z 1 ^ 2]
/-- Definitional expansion of `crossQuadBasis`. -/
lemma crossQuadBasis_def :
    crossQuadBasis = ![fun z ↦ 1 + z 0 ^ 2, fun z ↦ 1 + z 1 ^ 2] := by rfl
/-- Five-point symmetric cross stencil `{(0,0), (1,0), (-1,0), (0,1), (0,-1)}` in `ℝ²`. -/
def crossStencil : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
/-- Definitional expansion of `crossStencil`. -/
lemma crossStencil_def : crossStencil =
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
      WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]] := by rfl
/-- `0 ∈ interior (convexHull ℝ (Set.range crossStencil))` for the five-point cross stencil. -/
theorem zero_mem_interior_convexHull_crossStencil :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range crossStencil)) := by
  refine mem_interior.mpr ⟨Metric.ball 0 (1 / 4), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩
  intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
  have hx0_abs : |x 0| < 1 / 4 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt hx
  have hx1_abs : |x 1| < 1 / 4 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans_lt hx
  obtain ⟨hx0_lo, hx0_hi⟩ := abs_lt.mp hx0_abs; obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1_abs
  let w : Fin 5 → ℝ := ![0, 1 / 4 + x 0 / 2, 1 / 4 - x 0 / 2, 1 / 4 + x 1 / 2, 1 / 4 - x 1 / 2]
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ w j := fun j _ ↦ by
    fin_cases j <;> dsimp [w] <;> linarith
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin 5)), w j = 1 := by
    simp [Fin.sum_univ_five, w]; ring
  have hw_mem : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      crossStencil j ∈ convexHull ℝ (Set.range crossStencil) :=
    fun j _ ↦ subset_convexHull ℝ (Set.range crossStencil) ⟨j, rfl⟩
  have hcomb : ∑ j ∈ (Finset.univ : Finset (Fin 5)), w j • crossStencil j = x := by
    ext i; rw [Fin.sum_univ_five]; fin_cases i <;> simp [w, crossStencil] <;> ring
  rw [← hcomb]; exact (convex_convexHull ℝ (Set.range crossStencil)).sum_mem hw_nonneg hw_sum hw_mem

/-- Global uniform singular-value lower bound `1 / √3 ≤ smallestSingularValue (Φ^F(z))` on `ℝ²`. -/
theorem smallestSingularValue_crossQuadBasis_ge (z : EuclideanSpace ℝ (Fin 2)) :
    1 / Real.sqrt 3 ≤ smallestSingularValue (localFeatureMatrix crossQuadBasis crossStencil z) := by
  obtain ⟨u, hu_unit, hu_eq⟩ := exists_unit_norm_vecMul_eq_smallestSingularValue
    (by decide : 0 < 2) (by decide : 2 ≤ 5) (localFeatureMatrix crossQuadBasis crossStencil z)
  set v : Fin 5 → ℝ := u.ofLp ᵥ* localFeatureMatrix crossQuadBasis crossStencil z
  have hv1 : v 1 + v 2 - 2 * v 0 = 2 * u 0 := by
    simp [v, paramFun_eq_sum, Fin.sum_univ_two, crossQuadBasis, crossStencil]; ring
  have hv2 : v 3 + v 4 - 2 * v 0 = 2 * u 1 := by
    simp [v, paramFun_eq_sum, Fin.sum_univ_two, crossQuadBasis, crossStencil]; ring
  have hcs1 : 4 * u 0 ^ 2 ≤ 6 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    have hnn : 0 ≤ 2 * (v 0 + v 1 + v 2) ^ 2 + 3 * (v 1 - v 2) ^ 2 := by positivity
    have hid : 6 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - (v 1 + v 2 - 2 * v 0) ^ 2 =
        2 * (v 0 + v 1 + v 2) ^ 2 + 3 * (v 1 - v 2) ^ 2 := by ring
    have h1 : (v 1 + v 2 - 2 * v 0) ^ 2 ≤ 6 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by linarith
    rw [hv1] at h1; linarith [show (2 * u 0) ^ 2 = 4 * u 0 ^ 2 by ring]
  have hcs2 : 4 * u 1 ^ 2 ≤ 6 * (v 0 ^ 2 + v 3 ^ 2 + v 4 ^ 2) := by
    have hnn : 0 ≤ 2 * (v 0 + v 3 + v 4) ^ 2 + 3 * (v 3 - v 4) ^ 2 := by positivity
    have hid : 6 * (v 0 ^ 2 + v 3 ^ 2 + v 4 ^ 2) - (v 3 + v 4 - 2 * v 0) ^ 2 =
        2 * (v 0 + v 3 + v 4) ^ 2 + 3 * (v 3 - v 4) ^ 2 := by ring
    have h2 : (v 3 + v 4 - 2 * v 0) ^ 2 ≤ 6 * (v 0 ^ 2 + v 3 ^ 2 + v 4 ^ 2) := by linarith
    rw [hv2] at h2; linarith [show (2 * u 1) ^ 2 = 4 * u 1 ^ 2 by ring]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_unit
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
  have hle_sq : (1 / 3 : ℝ) ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [hv_sq]; linarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4)]
  have h13 : 1 / Real.sqrt 3 = Real.sqrt (1 / 3) := by rw [one_div, ← Real.sqrt_inv, ← one_div]
  rw [← hu_eq, h13, ← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hle_sq
end SimulationBenchmark
end Papers.arxiv_2506_07622
