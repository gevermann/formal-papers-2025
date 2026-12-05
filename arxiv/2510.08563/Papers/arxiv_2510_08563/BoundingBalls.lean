module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Houcine Bergou, Soumia Boucherouite,
   Aritra Dutta, Xin Li, Anna Ma, "Where Have All the Kaczmarz Iterates Gone?",
   arXiv:2510.08563, https://arxiv.org/abs/2510.08563. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08563.ReferencePoints
public import Papers.arxiv_2510_08563.SingularVectors

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bounding the Limit Points and Smallest Convergence Balls of Randomized Kaczmarz Iterates

This module formalizes Section 4 of Bergou, Boucherouite, Dutta, Li, and Ma,
*"Where Have All the Kaczmarz Iterates Gone?"* (`arXiv:2510.08563`), characterizing the asymptotic
convergence balls of randomized Kaczmarz (RK) iterates on general (possibly inconsistent and
rank-deficient) linear systems and proving that the smallest balls in both families coincide. All
declarations reside in `Papers.arxiv_2510_08563` and are proved in Lean with standard Lean axioms.

## Main declarations

- **Horizon radii and feasible consistent reference set**: `consistentHorizonRadius`,
  `consistentHorizonRadius_def`, `consistentHorizonRadius_nonneg`,
  `consistentHorizonRadius_of_isConsistent`, `consistentRefSet`, `consistentRefSet_def`,
  `mem_consistentRefSet_iff`, `refHorizonRadius`, `refHorizonRadius_def`,
  `refHorizonRadius_nonneg`.
- **Expected-iterate limit, cluster points, and ball inclusions**: `tendsto_rkExpectedIterate`,
  `expectedClusterPoints`, `expectedClusterPoints_def`, `mem_expectedClusterPoints_iff`,
  `nullProj_add_leastSquaresSol_mem_expectedClusterPoints`, `expectedClusterPoints_nonempty`,
  `eq_of_mem_expectedClusterPoints`, `l2ClusterPoints`, `l2ClusterPoints_def`,
  `mem_l2ClusterPoints_iff`, `l2ClusterPoints_subset_expectedClusterPoints`,
  `expectedClusterPoints_subset_iInter_consistentRefSet`,
  `l2ClusterPoints_subset_iInter_consistentRefSet`,
  `eventually_expected_norm_sq_lt_consistentHorizonRadius`,
  `expectedClusterPoints_subset_iInter_refBalls`, `l2ClusterPoints_subset_iInter_refBalls`,
  `eventually_expected_norm_sq_lt_refHorizonRadius`.
- **Smallest consistent-reference ball**: `exists_isConsistent_leastSquaresSol_eq`,
  `IsConsistentResidualMinimizer`, `isConsistentResidualMinimizer_def`,
  `exists_isConsistentResidualMinimizer`, `smallest_ball_of_isConsistentResidualMinimizer`,
  `isConsistentResidualMinimizer_iff`, `consistentRefSet_nonempty`,
  `isLeast_consistentHorizonRadius`, `consistentHorizonRadius_eq_min_iff_leastSquaresSol_eq`.
- **Smallest arbitrary-reference ball and cross-family coincidence**:
  `isLeast_refHorizonRadius`, `refHorizonRadius_eq_min_iff`,
  `center_eq_of_refHorizonRadius_eq_min`, `smallest_ball_eq_across_families`.
- **Rank-deficient doubly-noisy joint witness**: `exists_rank_deficient_doubly_noisy_witness`.

## Source correspondence

- `\label{sec:bounding_balls}` (`Final_SIMAX_Submission_2025.tex`): all declarations in this
  module; Section 4.1 ball intersection inclusion corresponds to
  `expectedClusterPoints_subset_iInter_consistentRefSet`,
  `l2ClusterPoints_subset_iInter_consistentRefSet`, and
  `eventually_expected_norm_sq_lt_consistentHorizonRadius`; Section 4.2 ball intersection inclusion
  corresponds to `expectedClusterPoints_subset_iInter_refBalls`,
  `l2ClusterPoints_subset_iInter_refBalls`, and
  `eventually_expected_norm_sq_lt_refHorizonRadius`.
- `\label{thm:smallest-ball}`:
  `exists_isConsistent_leastSquaresSol_eq`, `IsConsistentResidualMinimizer`,
  `exists_isConsistentResidualMinimizer`, `smallest_ball_of_isConsistentResidualMinimizer`,
  `isConsistentResidualMinimizer_iff`.
- `\label{cor:center1}`: `consistentRefSet_nonempty`, `isLeast_consistentHorizonRadius`,
  `consistentHorizonRadius_eq_min_iff_leastSquaresSol_eq`.
- `\label{thm:smallest-ball2}`: `isLeast_refHorizonRadius`, `refHorizonRadius_eq_min_iff`,
  `center_eq_of_refHorizonRadius_eq_min`, `smallest_ball_eq_across_families`.
-/

public section

namespace Papers.arxiv_2510_08563

open scoped Matrix InnerProductSpace Topology

/-! ### 1. Horizon radii and feasible consistent reference set -/

section HorizonRadii

variable {m n : ℕ}

/-- The convergence horizon radius `‖(A_tilde - A) (A⁺ b) - (b_tilde - b)‖ / σ_min^+(A_tilde)`
associated with a reference system `(A, b)` for RK applied to `(A_tilde, b_tilde)`. -/
noncomputable def consistentHorizonRadius (A_tilde A : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ /
    A_tilde.minPosSingularValue

/-- Definitional formula for `consistentHorizonRadius`. -/
theorem consistentHorizonRadius_def (A_tilde A : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde b : EuclideanSpace ℝ (Fin m)) :
    consistentHorizonRadius A_tilde A b_tilde b =
      ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ /
        A_tilde.minPosSingularValue := by
  rfl

/-- `consistentHorizonRadius` is always nonnegative. -/
theorem consistentHorizonRadius_nonneg (A_tilde A : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde b : EuclideanSpace ℝ (Fin m)) :
    0 ≤ consistentHorizonRadius A_tilde A b_tilde b := by
  rw [consistentHorizonRadius_def]
  exact div_nonneg (norm_nonneg _) (Matrix.minPosSingularValue_nonneg A_tilde)

/-- When `(A, b)` is consistent, `consistentHorizonRadius A_tilde A b_tilde b` simplifies to
`‖A_tilde (A⁺ b) - b_tilde‖ / σ_min^+(A_tilde)`. -/
theorem consistentHorizonRadius_of_isConsistent {A_tilde A : Matrix (Fin m) (Fin n) ℝ}
    {b_tilde b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b) :
    consistentHorizonRadius A_tilde A b_tilde b =
      ‖A_tilde.toEuclideanLin (leastSquaresSol A b) - b_tilde‖ /
        A_tilde.minPosSingularValue := by
  rw [consistentHorizonRadius_def, map_sub, LinearMap.sub_apply,
    toEuclideanLin_leastSquaresSol_of_isConsistent hcons]
  congr 2
  abel

/-- The set of consistent pairs `(A, b)` satisfying `x₀ - A⁺ b ∈ rowSpace A_tilde`. -/
def consistentRefSet (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | IsConsistent p.1 p.2 ∧ x₀ - leastSquaresSol p.1 p.2 ∈ rowSpace A_tilde}

/-- Definitional formula for `consistentRefSet`. -/
theorem consistentRefSet_def (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    consistentRefSet A_tilde x₀ =
      {p | IsConsistent p.1 p.2 ∧ x₀ - leastSquaresSol p.1 p.2 ∈ rowSpace A_tilde} := by
  rfl

/-- Membership characterization for `consistentRefSet`. -/
@[simp, grind =]
theorem mem_consistentRefSet_iff (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :
    p ∈ consistentRefSet A_tilde x₀ ↔
      IsConsistent p.1 p.2 ∧ x₀ - leastSquaresSol p.1 p.2 ∈ rowSpace A_tilde := by
  rfl

/-- The arbitrary-reference-point convergence horizon radius
`‖A_tilde x_star - b_tilde‖ / σ_min^+(A_tilde)`. -/
noncomputable def refHorizonRadius (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x_star : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue

/-- Definitional formula for `refHorizonRadius`. -/
theorem refHorizonRadius_def (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x_star : EuclideanSpace ℝ (Fin n)) :
    refHorizonRadius A_tilde b_tilde x_star =
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue := by
  rfl

/-- `refHorizonRadius` is always nonnegative. -/
theorem refHorizonRadius_nonneg (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x_star : EuclideanSpace ℝ (Fin n)) :
    0 ≤ refHorizonRadius A_tilde b_tilde x_star := by
  rw [refHorizonRadius_def]
  exact div_nonneg (norm_nonneg _) (Matrix.minPosSingularValue_nonneg A_tilde)

end HorizonRadii

/-! ### 2. Expected-iterate limit, cluster points, and ball intersection inclusions -/

section ClusterPointsAndInclusions

variable {m n : ℕ}

private lemma integral_rkTrajectory_sub_ref_eq {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k -
        nullProj A_tilde x₀ - rowProj A_tilde x_star =
      ∫ ω, (rkTrajectory A_tilde b_tilde x₀ k ω -
        nullProj A_tilde x₀ - rowProj A_tilde x_star) ∂rkMeasure A_tilde hA_tilde := by
  let μ := rkMeasure A_tilde hA_tilde
  have hint1 : MeasureTheory.Integrable (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω) μ :=
    integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k id
  have hint2 : MeasureTheory.Integrable
      (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀) μ :=
    hint1.sub (MeasureTheory.integrable_const _)
  rw [rkExpectedIterate_def, MeasureTheory.integral_sub hint2 (MeasureTheory.integrable_const _),
    MeasureTheory.integral_sub hint1 (MeasureTheory.integrable_const _),
    MeasureTheory.integral_const, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ]
  simp only [one_smul]
  rfl

private lemma inner_leastSquaresSol_residual_leftSingularVec_eq_zero
    (A_tilde : Matrix (Fin m) (Fin n) ℝ) (b_tilde : EuclideanSpace ℝ (Fin m))
    {j : Fin n} (hj : (j : ℕ) < A_tilde.rank) :
    inner ℝ (A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde)
      (leftSingularVec A_tilde j) = 0 := by
  let σj := A_tilde.toEuclideanLin.singularValues j
  have hσj_pos : 0 < σj := (singularValues_pos_iff_lt_rank A_tilde j).mpr hj
  have hleft : leftSingularVec A_tilde j =
      σj⁻¹ • A_tilde.toEuclideanLin (rightSingularVec A_tilde j) := by
    rw [apply_rightSingularVec A_tilde j, smul_smul, inv_mul_cancel₀ hσj_pos.ne', one_smul]
  have hnorm_eq :
      (A_tildeᴴ * A_tilde).toEuclideanLin (leastSquaresSol A_tilde b_tilde) =
        A_tildeᴴ.toEuclideanLin b_tilde :=
    Matrix.isLeastSquaresSol_iff_normal_eq.mp (isLeastSquaresSol_leastSquaresSol A_tilde b_tilde)
  have hadj_res :
      LinearMap.adjoint A_tilde.toEuclideanLin
          (A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde) = 0 := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, map_sub, sub_eq_zero, ← hnorm_eq,
      Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hleft, inner_smul_right, ← LinearMap.adjoint_inner_left, hadj_res, inner_zero_left,
    mul_zero]

/-- **Exact convergence of the expected randomized Kaczmarz iterate**: for every nonzero matrix
`A_tilde`, right-hand side `b_tilde`, and arbitrary initialization `x₀`, the expected iterate
`rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k` converges to
`nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde` as `k → ∞`. -/
theorem tendsto_rkExpectedIterate {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (rkExpectedIterate A_tilde hA_tilde b_tilde x₀) Filter.atTop
      (nhds (nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde)) := by
  let μ := rkMeasure A_tilde hA_tilde
  let x_LS := leastSquaresSol A_tilde b_tilde
  let d : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k - (nullProj A_tilde x₀ + x_LS)
  have hF_pos : 0 < frobeniusNorm A_tilde ^ 2 :=
    pow_pos (frobeniusNorm_pos_iff.mpr hA_tilde) 2
  have hd_eq (k : ℕ) :
      d k = rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k -
        nullProj A_tilde x₀ - rowProj A_tilde x_LS := by
    dsimp only [d]
    rw [rowProj_leastSquaresSol, sub_sub]
  have hinner_d (k : ℕ) (j : Fin n) :
      inner ℝ (d k) (rightSingularVec A_tilde j) =
        ∫ ω, inner ℝ (rkTrajectory A_tilde b_tilde x₀ k ω -
          nullProj A_tilde x₀ - rowProj A_tilde x_LS) (rightSingularVec A_tilde j) ∂μ := by
    have hint : MeasureTheory.Integrable
        (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω -
          nullProj A_tilde x₀ - rowProj A_tilde x_LS) μ :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k
        (fun x ↦ x - nullProj A_tilde x₀ - rowProj A_tilde x_LS)
    have hcomm := (innerSL ℝ (rightSingularVec A_tilde j)).integral_comp_comm hint
    rw [hd_eq k, integral_rkTrajectory_sub_ref_eq]
    simpa only [innerSL_apply_apply, real_inner_comm] using hcomm.symm
  have hcoord_tendsto (j : Fin n) :
      Filter.Tendsto (fun k ↦ inner ℝ (d k) (rightSingularVec A_tilde j))
        Filter.atTop (nhds 0) := by
    rcases lt_or_ge (j : ℕ) A_tilde.rank with hj | hge
    · let σj := A_tilde.toEuclideanLin.singularValues j
      let rj : ℝ := 1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2
      have hσj_pos : 0 < σj := (singularValues_pos_iff_lt_rank A_tilde j).mpr hj
      have hrj_nn : 0 ≤ rj := by
        dsimp only [rj]
        rw [sub_nonneg, div_le_one hF_pos]
        exact singularValues_sq_le_frobeniusNorm_sq A_tilde j.isLt
      have hrj_lt : rj < 1 := by
        dsimp only [rj]
        exact sub_lt_self 1 (div_pos (pow_pos hσj_pos 2) hF_pos)
      have hexp (k : ℕ) :
          inner ℝ (d k) (rightSingularVec A_tilde j) =
            rj ^ k * inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_LS)
              (rightSingularVec A_tilde j) := by
        rw [hinner_d k j, expected_inner_sub_rightSingularVec hA_tilde b_tilde x₀ x_LS hj k,
          inner_leastSquaresSol_residual_leftSingularVec_eq_zero A_tilde b_tilde hj,
          zero_div, mul_zero, sub_zero]
      simp_rw [hexp]
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hrj_nn hrj_lt).mul_const _
    · have hzero (k : ℕ) : inner ℝ (d k) (rightSingularVec A_tilde j) = 0 := by
        have hpt (ω : ℕ → Fin m) :
            inner ℝ (rkTrajectory A_tilde b_tilde x₀ k ω -
              nullProj A_tilde x₀ - rowProj A_tilde x_LS) (rightSingularVec A_tilde j) = 0 :=
          inner_eq_zero_of_mem_rowSpace_of_rank_le
            (rkTrajectory_sub_mem_rowSpace A_tilde b_tilde x₀ x_LS k ω) hge
        rw [hinner_d k j]
        simp [hpt]
      simp_rw [hzero]
      exact tendsto_const_nhds
  have hnorm_sq_tendsto : Filter.Tendsto (fun k ↦ ‖d k‖ ^ 2) Filter.atTop (nhds 0) := by
    have hsum_eq (k : ℕ) :
        ‖d k‖ ^ 2 = ∑ j : Fin n, (inner ℝ (d k) (rightSingularVec A_tilde j)) ^ 2 :=
      (sum_sq_inner_rightSingularVec A_tilde (d k)).symm
    simp_rw [hsum_eq]
    have hterm (j : Fin n) :
        Filter.Tendsto (fun k ↦ (inner ℝ (d k) (rightSingularVec A_tilde j)) ^ 2)
          Filter.atTop (nhds 0) := by
      simpa only [zero_pow two_ne_zero] using (hcoord_tendsto j).pow 2
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hnorm_tendsto : Filter.Tendsto (fun k ↦ ‖d k‖) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (‖d k‖ ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq_tendsto
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto

/-- The set of cluster points of the expected randomized Kaczmarz iterate sequence
`k ↦ rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k`. -/
def expectedClusterPoints (A_tilde : Matrix (Fin m) (Fin n) ℝ) (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | MapClusterPt z Filter.atTop (rkExpectedIterate A_tilde hA_tilde b_tilde x₀)}

/-- Definitional characterization of `expectedClusterPoints`. -/
theorem expectedClusterPoints_def (A_tilde : Matrix (Fin m) (Fin n) ℝ) (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    expectedClusterPoints A_tilde hA_tilde b_tilde x₀ =
      {z | MapClusterPt z Filter.atTop (rkExpectedIterate A_tilde hA_tilde b_tilde x₀)} := by
  rfl

/-- Membership characterization for `expectedClusterPoints`. -/
@[simp, grind =]
theorem mem_expectedClusterPoints_iff (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ z : EuclideanSpace ℝ (Fin n)) :
    z ∈ expectedClusterPoints A_tilde hA_tilde b_tilde x₀ ↔
      MapClusterPt z Filter.atTop (rkExpectedIterate A_tilde hA_tilde b_tilde x₀) := by
  rfl

/-- The limit point `nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde` belongs to
`expectedClusterPoints`. -/
theorem nullProj_add_leastSquaresSol_mem_expectedClusterPoints
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde ∈
      expectedClusterPoints A_tilde hA_tilde b_tilde x₀ :=
  (tendsto_rkExpectedIterate hA_tilde b_tilde x₀).mapClusterPt

/-- `expectedClusterPoints` is nonempty for every nonzero matrix `A_tilde`. -/
theorem expectedClusterPoints_nonempty {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (expectedClusterPoints A_tilde hA_tilde b_tilde x₀).Nonempty :=
  ⟨nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde,
    nullProj_add_leastSquaresSol_mem_expectedClusterPoints hA_tilde b_tilde x₀⟩

/-- Every element of `expectedClusterPoints` equals
`nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde`. -/
theorem eq_of_mem_expectedClusterPoints {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) {b_tilde : EuclideanSpace ℝ (Fin m)}
    {x₀ z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ expectedClusterPoints A_tilde hA_tilde b_tilde x₀) :
    z = nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde := by
  have hlim := tendsto_rkExpectedIterate hA_tilde b_tilde x₀
  have hne : Filter.NeBot
      (nhds z ⊓ nhds (nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde)) :=
    hz.neBot.mono (inf_le_inf_left (nhds z) hlim)
  exact eq_of_nhds_neBot hne

/-- The set of `L²` cluster points of the random RK trajectory `rkTrajectory A_tilde b_tilde x₀`:
points `z` for which some strictly increasing subsequence `φ` satisfies
`E[‖x_{φ(k)} - z‖^2] → 0`. -/
def l2ClusterPoints (A_tilde : Matrix (Fin m) (Fin n) ℝ) (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Filter.Tendsto
      (fun k ↦ ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ (φ k) ω - z‖ ^ 2
        ∂rkMeasure A_tilde hA_tilde)
      Filter.atTop (nhds 0)}

/-- Definitional characterization of `l2ClusterPoints`. -/
theorem l2ClusterPoints_def (A_tilde : Matrix (Fin m) (Fin n) ℝ) (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    l2ClusterPoints A_tilde hA_tilde b_tilde x₀ =
      {z | ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto
          (fun k ↦ ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ (φ k) ω - z‖ ^ 2
            ∂rkMeasure A_tilde hA_tilde)
          Filter.atTop (nhds 0)} := by
  rfl

/-- Membership characterization for `l2ClusterPoints`. -/
@[simp, grind =]
theorem mem_l2ClusterPoints_iff (A_tilde : Matrix (Fin m) (Fin n) ℝ) (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ z : EuclideanSpace ℝ (Fin n)) :
    z ∈ l2ClusterPoints A_tilde hA_tilde b_tilde x₀ ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto
          (fun k ↦ ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ (φ k) ω - z‖ ^ 2
            ∂rkMeasure A_tilde hA_tilde)
          Filter.atTop (nhds 0) := by
  rfl

private lemma norm_rkExpectedIterate_sub_le_sqrt_expected_norm_sq
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ z : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k - z‖ ≤
      Real.sqrt (∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω - z‖ ^ 2
        ∂rkMeasure A_tilde hA_tilde) := by
  let μ := rkMeasure A_tilde hA_tilde
  let g : (ℕ → Fin m) → ℝ := fun ω ↦ ‖rkTrajectory A_tilde b_tilde x₀ k ω - z‖
  have hint_traj : MeasureTheory.Integrable (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω) μ :=
    integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k id
  have hint_g : MeasureTheory.Integrable g μ :=
    integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k (fun y ↦ ‖y - z‖)
  have hint_g2 : MeasureTheory.Integrable (fun ω ↦ g ω ^ 2) μ :=
    integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k (fun y ↦ ‖y - z‖ ^ 2)
  have hdiff : rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k - z =
      ∫ ω, (rkTrajectory A_tilde b_tilde x₀ k ω - z) ∂μ := by
    rw [rkExpectedIterate_def,
      MeasureTheory.integral_sub hint_traj (MeasureTheory.integrable_const z),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hnorm_le : ‖rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k - z‖ ≤ ∫ ω, g ω ∂μ := by
    rw [hdiff]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hjensen : (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
    set c : ℝ := ∫ ω, g ω ∂μ
    have hnn : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂μ := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (g ω - c) ^ 2 ∂μ = (∫ ω, g ω ^ 2 ∂μ) - c ^ 2 := by
      have h1 : MeasureTheory.Integrable (fun ω ↦ g ω ^ 2 - 2 * c * g ω) μ :=
        hint_g2.sub (hint_g.const_mul (2 * c))
      have h2 : MeasureTheory.Integrable (fun _ : ℕ → Fin m ↦ c ^ 2) μ :=
        MeasureTheory.integrable_const _
      calc ∫ ω, (g ω - c) ^ 2 ∂μ
          = ∫ ω, ((g ω ^ 2 - 2 * c * g ω) + c ^ 2) ∂μ := by
            refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun ω ↦ ?_)
            ring
        _ = (∫ ω, (g ω ^ 2 - 2 * c * g ω) ∂μ) + ∫ _ : ℕ → Fin m, c ^ 2 ∂μ :=
            MeasureTheory.integral_add h1 h2
        _ = ((∫ ω, g ω ^ 2 ∂μ) - 2 * c * (∫ ω, g ω ∂μ)) + c ^ 2 := by
            rw [MeasureTheory.integral_sub hint_g2 (hint_g.const_mul (2 * c)),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
              MeasureTheory.probReal_univ, one_smul]
        _ = (∫ ω, g ω ^ 2 ∂μ) - c ^ 2 := by
            dsimp only [c]
            ring
    linarith
  have hsq : ‖rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k - z‖ ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hjensen
  exact Real.le_sqrt_of_sq_le hsq

/-- Every `L²` cluster point of the random RK trajectory is a cluster point of the expected
iterates. -/
theorem l2ClusterPoints_subset_expectedClusterPoints
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    l2ClusterPoints A_tilde hA_tilde b_tilde x₀ ⊆
      expectedClusterPoints A_tilde hA_tilde b_tilde x₀ := by
  intro z hz
  obtain ⟨φ, hmono, htend⟩ := (mem_l2ClusterPoints_iff _ _ _ _ _).mp hz
  have hsqrt : Filter.Tendsto
      (fun k ↦ Real.sqrt (∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ (φ k) ω - z‖ ^ 2
        ∂rkMeasure A_tilde hA_tilde))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp htend
  have hsub : Filter.Tendsto (fun k ↦ rkExpectedIterate A_tilde hA_tilde b_tilde x₀ (φ k))
      Filter.atTop (nhds z) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_rkExpectedIterate_sub_le_sqrt_expected_norm_sq hA_tilde b_tilde x₀ z (φ k))
      hsqrt)
  rw [mem_expectedClusterPoints_iff, MapClusterPt, ClusterPt]
  exact Filter.neBot_of_le (le_inf hsub (Filter.map_mono hmono.tendsto_atTop))

/-- Arbitrary-reference-point ball intersection inclusion: every cluster point of the expected RK
iterates lies in the intersection over all `x_star` of the closed balls centered at
`nullProj A_tilde x₀ + rowProj A_tilde x_star` with radius
`refHorizonRadius A_tilde b_tilde x_star`. -/
theorem expectedClusterPoints_subset_iInter_refBalls
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    expectedClusterPoints A_tilde hA_tilde b_tilde x₀ ⊆
      ⋂ x_star : EuclideanSpace ℝ (Fin n),
        Metric.closedBall (nullProj A_tilde x₀ + rowProj A_tilde x_star)
          (refHorizonRadius A_tilde b_tilde x_star) := by
  intro z hz
  rw [Set.mem_iInter]
  intro x_star
  rw [Metric.mem_closedBall]
  have hz_eq := eq_of_mem_expectedClusterPoints hA_tilde hz
  have hdist : Filter.Tendsto
      (fun k ↦ dist (rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k)
        (nullProj A_tilde x₀ + rowProj A_tilde x_star))
      Filter.atTop (nhds (dist z (nullProj A_tilde x₀ + rowProj A_tilde x_star))) := by
    rw [hz_eq]
    exact (tendsto_rkExpectedIterate hA_tilde b_tilde x₀).dist tendsto_const_nhds
  have hbound (k : ℕ) :
      dist (rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k)
          (nullProj A_tilde x₀ + rowProj A_tilde x_star) ≤
        (1 - 1 / scaledCondNumber A_tilde) ^ k *
            ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ +
          refHorizonRadius A_tilde b_tilde x_star := by
    rw [dist_eq_norm, ← sub_sub, refHorizonRadius_def]
    exact norm_rkExpectedIterate_sub_le hA_tilde b_tilde x₀ x_star k
  have hrhs := (tendsto_rms_and_mean_bounds_horizon hA_tilde b_tilde x₀ x_star).2
  exact le_of_tendsto_of_tendsto hdist hrhs (Filter.Eventually.of_forall hbound)

/-- Arbitrary-reference-point ball intersection inclusion for `L²` cluster points. -/
theorem l2ClusterPoints_subset_iInter_refBalls
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    l2ClusterPoints A_tilde hA_tilde b_tilde x₀ ⊆
      ⋂ x_star : EuclideanSpace ℝ (Fin n),
        Metric.closedBall (nullProj A_tilde x₀ + rowProj A_tilde x_star)
          (refHorizonRadius A_tilde b_tilde x_star) :=
  (l2ClusterPoints_subset_expectedClusterPoints hA_tilde b_tilde x₀).trans
    (expectedClusterPoints_subset_iInter_refBalls hA_tilde b_tilde x₀)

/-- Asymptotic mean-squared attraction to every arbitrary-reference ball
`Metric.closedBall (nullProj A_tilde x₀ + rowProj A_tilde x_star) (refHorizonRadius ...)`. -/
theorem eventually_expected_norm_sq_lt_refHorizonRadius
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ x_star : EuclideanSpace ℝ (Fin n), ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω -
          (nullProj A_tilde x₀ + rowProj A_tilde x_star)‖ ^ 2
        ∂rkMeasure A_tilde hA_tilde <
        refHorizonRadius A_tilde b_tilde x_star ^ 2 + ε := by
  intro x_star ε hε
  let r : ℝ := 1 - 1 / scaledCondNumber A_tilde
  have hr_lim : Filter.Tendsto
      (fun k : ℕ ↦ r ^ k * ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (one_sub_inv_scaledCondNumber_nonneg hA_tilde) (one_sub_inv_scaledCondNumber_lt_one hA_tilde)
    simpa only [zero_mul] using hpow.mul_const (‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2)
  have hev : ∀ᶠ k in Filter.atTop,
      r ^ k * ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 < ε :=
    hr_lim.eventually (Iio_mem_nhds hε)
  refine hev.mono fun k hk ↦ ?_
  have hle := expected_norm_sq_sub_nullProj_sub_rowProj_le hA_tilde b_tilde x₀ x_star k
  simp_rw [← sub_sub]
  have hsq : ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2 =
      refHorizonRadius A_tilde b_tilde x_star ^ 2 :=
    (div_pow _ _ 2).symm
  rw [hsq] at hle
  exact hle.trans_lt (by linarith)

/-- Consistent-reference ball intersection inclusion: every cluster point of the expected RK
iterates lies in the intersection over all `(A, b) ∈ consistentRefSet A_tilde x₀` of the closed
balls centered at `leastSquaresSol A b` with radius `consistentHorizonRadius A_tilde A b_tilde b`.
-/
theorem expectedClusterPoints_subset_iInter_consistentRefSet
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    expectedClusterPoints A_tilde hA_tilde b_tilde x₀ ⊆
      ⋂ p ∈ consistentRefSet A_tilde x₀,
        Metric.closedBall (leastSquaresSol p.1 p.2)
          (consistentHorizonRadius A_tilde p.1 b_tilde p.2) := by
  intro z hz
  rw [Set.mem_iInter₂]
  intro p hp
  have hball := Set.mem_iInter.mp
    (expectedClusterPoints_subset_iInter_refBalls hA_tilde b_tilde x₀ hz) (leastSquaresSol p.1 p.2)
  obtain ⟨hcons, hx₀⟩ := (mem_consistentRefSet_iff A_tilde x₀ p).mp hp
  have hnull : nullProj A_tilde x₀ = nullProj A_tilde (leastSquaresSol p.1 p.2) :=
    (sub_mem_rowSpace_iff_nullProj_eq A_tilde x₀ (leastSquaresSol p.1 p.2)).mp hx₀
  have hctr : nullProj A_tilde x₀ + rowProj A_tilde (leastSquaresSol p.1 p.2) =
      leastSquaresSol p.1 p.2 := by
    rw [hnull, nullProj_add_rowProj]
  have hrad : refHorizonRadius A_tilde b_tilde (leastSquaresSol p.1 p.2) =
      consistentHorizonRadius A_tilde p.1 b_tilde p.2 := by
    rw [refHorizonRadius_def, consistentHorizonRadius_of_isConsistent hcons]
  rwa [hctr, hrad] at hball

/-- Consistent-reference ball intersection inclusion for `L²` cluster points. -/
theorem l2ClusterPoints_subset_iInter_consistentRefSet
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    l2ClusterPoints A_tilde hA_tilde b_tilde x₀ ⊆
      ⋂ p ∈ consistentRefSet A_tilde x₀,
        Metric.closedBall (leastSquaresSol p.1 p.2)
          (consistentHorizonRadius A_tilde p.1 b_tilde p.2) :=
  (l2ClusterPoints_subset_expectedClusterPoints hA_tilde b_tilde x₀).trans
    (expectedClusterPoints_subset_iInter_consistentRefSet hA_tilde b_tilde x₀)

/-- Asymptotic mean-squared attraction to every consistent-reference ball
`Metric.closedBall (leastSquaresSol p.1 p.2) (consistentHorizonRadius A_tilde p.1 b_tilde p.2)`
for `p ∈ consistentRefSet A_tilde x₀`. -/
theorem eventually_expected_norm_sq_lt_consistentHorizonRadius
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ p ∈ consistentRefSet A_tilde x₀, ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      ∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω - leastSquaresSol p.1 p.2‖ ^ 2
        ∂rkMeasure A_tilde hA_tilde <
        consistentHorizonRadius A_tilde p.1 b_tilde p.2 ^ 2 + ε := by
  intro p hp ε hε
  obtain ⟨hcons, hx₀⟩ := (mem_consistentRefSet_iff A_tilde x₀ p).mp hp
  have hnull : nullProj A_tilde x₀ = nullProj A_tilde (leastSquaresSol p.1 p.2) :=
    (sub_mem_rowSpace_iff_nullProj_eq A_tilde x₀ (leastSquaresSol p.1 p.2)).mp hx₀
  have hctr : nullProj A_tilde x₀ + rowProj A_tilde (leastSquaresSol p.1 p.2) =
      leastSquaresSol p.1 p.2 := by
    rw [hnull, nullProj_add_rowProj]
  have hrad : refHorizonRadius A_tilde b_tilde (leastSquaresSol p.1 p.2) =
      consistentHorizonRadius A_tilde p.1 b_tilde p.2 := by
    rw [refHorizonRadius_def, consistentHorizonRadius_of_isConsistent hcons]
  simpa only [hctr, hrad] using
    eventually_expected_norm_sq_lt_refHorizonRadius hA_tilde b_tilde x₀
      (leastSquaresSol p.1 p.2) ε hε

end ClusterPointsAndInclusions

/-! ### 3. Smallest ball among underlying consistent systems -/

section SmallestConsistentBall

variable {m n : ℕ}

private lemma residual_sub_eq_of_isConsistent (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} (b_tilde : EuclideanSpace ℝ (Fin m))
    {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b) :
    (A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b) =
      A_tilde.toEuclideanLin (leastSquaresSol A b) - b_tilde := by
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_leastSquaresSol_of_isConsistent hcons]
  abel

/-- Whenever `0 < m`, every vector `z : EuclideanSpace ℝ (Fin n)` is the minimum-norm least-squares
solution `leastSquaresSol A b` of some consistent linear system `(A, b)` of rank at most `1`. -/
theorem exists_isConsistent_leastSquaresSol_eq (hm : 0 < m)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)),
      IsConsistent A b ∧ leastSquaresSol A b = z := by
  let i₀ : Fin m := ⟨0, hm⟩
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ then z.ofLp j else 0
  let b : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin z
  have hcons : IsConsistent A b := (isConsistent_def A b).mpr ⟨z, rfl⟩
  have hz_row : z ∈ rowSpace A := by
    rw [rowSpace_def]
    refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
    ext j
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
      PiLp.ofLp_single]
  have hd_row : leastSquaresSol A b - z ∈ rowSpace A :=
    (rowSpace A).sub_mem (leastSquaresSol_mem_rowSpace A b) hz_row
  have hd_null : leastSquaresSol A b - z ∈ nullSpace A := by
    rw [mem_nullSpace_iff, map_sub, toEuclideanLin_leastSquaresSol_of_isConsistent hcons]
    exact sub_self b
  have hd_orth : leastSquaresSol A b - z ∈ (rowSpace A)ᗮ := by
    rwa [← nullSpace_eq_rowSpace_orthogonal]
  have hd_zero : leastSquaresSol A b - z = 0 :=
    inner_self_eq_zero.mp (((Submodule.mem_orthogonal' _ _).mp hd_orth) _ hd_row)
  exact ⟨A, b, hcons, sub_eq_zero.mp hd_zero⟩

/-- Predicate stating that `(A_hat, b_hat)` minimizes `‖(A_tilde - A) (A⁺ b) - (b_tilde - b)‖`
over all consistent linear systems `(A, b)`. -/
def IsConsistentResidualMinimizer (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (A_hat : Matrix (Fin m) (Fin n) ℝ)
    (b_hat : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsConsistent A_hat b_hat ∧
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)),
      IsConsistent A b →
        ‖(A_tilde - A_hat).toEuclideanLin (leastSquaresSol A_hat b_hat) - (b_tilde - b_hat)‖ ≤
          ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖

/-- Definitional characterization of `IsConsistentResidualMinimizer`. -/
theorem isConsistentResidualMinimizer_def (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (A_hat : Matrix (Fin m) (Fin n) ℝ)
    (b_hat : EuclideanSpace ℝ (Fin m)) :
    IsConsistentResidualMinimizer A_tilde b_tilde A_hat b_hat ↔
      IsConsistent A_hat b_hat ∧
        ∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)),
          IsConsistent A b →
            ‖(A_tilde - A_hat).toEuclideanLin (leastSquaresSol A_hat b_hat) - (b_tilde - b_hat)‖ ≤
              ‖(A_tilde - A).toEuclideanLin (leastSquaresSol A b) - (b_tilde - b)‖ := by
  rfl

/-- Unconditional existence of a consistent residual minimizer `(A_hat, b_hat)` for arbitrary
dimensions `m n : ℕ`, matrix `A_tilde`, and vector `b_tilde`. -/
theorem exists_isConsistentResidualMinimizer (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) :
    ∃ (A_hat : Matrix (Fin m) (Fin n) ℝ) (b_hat : EuclideanSpace ℝ (Fin m)),
      IsConsistentResidualMinimizer A_tilde b_tilde A_hat b_hat := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, 0, (isConsistent_def _ _).mpr ⟨0, map_zero _⟩, fun A b _ ↦ ?_⟩
    have hzero (v : EuclideanSpace ℝ (Fin 0)) : v = 0 := Subsingleton.elim v 0
    rw [hzero ((A_tilde - 0).toEuclideanLin _ - _), hzero ((A_tilde - A).toEuclideanLin _ - _)]
  · obtain ⟨A_hat, b_hat, hcons, hls⟩ :=
      exists_isConsistent_leastSquaresSol_eq hm (leastSquaresSol A_tilde b_tilde)
    refine ⟨A_hat, b_hat, hcons, fun A b hAB ↦ ?_⟩
    rw [residual_sub_eq_of_isConsistent A_tilde b_tilde hcons,
      residual_sub_eq_of_isConsistent A_tilde b_tilde hAB, hls]
    exact isLeastSquaresSol_leastSquaresSol A_tilde b_tilde (leastSquaresSol A b)

/-- Characterization of any minimizer `(A_hat, b_hat)` of the consistent residual minimization
problem: its objective value equals `‖A_tilde (A_tilde⁺ b_tilde) - b_tilde‖` and its
least-squares solution differs from `A_tilde⁺ b_tilde` by an element of `nullSpace A_tilde`. -/
theorem smallest_ball_of_isConsistentResidualMinimizer
    (A_tilde : Matrix (Fin m) (Fin n) ℝ) (b_tilde : EuclideanSpace ℝ (Fin m))
    {A_hat : Matrix (Fin m) (Fin n) ℝ} {b_hat : EuclideanSpace ℝ (Fin m)}
    (hmin : IsConsistentResidualMinimizer A_tilde b_tilde A_hat b_hat) :
    ‖(A_tilde - A_hat).toEuclideanLin (leastSquaresSol A_hat b_hat) - (b_tilde - b_hat)‖ =
      ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ ∧
    ∃ y ∈ nullSpace A_tilde,
      leastSquaresSol A_hat b_hat = leastSquaresSol A_tilde b_tilde + y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero (v : EuclideanSpace ℝ (Fin 0)) : v = 0 := Subsingleton.elim v 0
    refine ⟨by rw [hzero (_ - (b_tilde - b_hat)), hzero (_ - b_tilde)],
      leastSquaresSol A_hat b_hat - leastSquaresSol A_tilde b_tilde, ?_, (add_sub_cancel _ _).symm⟩
    rw [mem_nullSpace_iff]
    exact hzero _
  · obtain ⟨A₀, b₀, hcons₀, hls₀⟩ :=
      exists_isConsistent_leastSquaresSol_eq hm (leastSquaresSol A_tilde b_tilde)
    have hle : ‖A_tilde.toEuclideanLin (leastSquaresSol A_hat b_hat) - b_tilde‖ ≤
        ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ := by
      have h0 := hmin.2 A₀ b₀ hcons₀
      rw [residual_sub_eq_of_isConsistent A_tilde b_tilde hmin.1,
        residual_sub_eq_of_isConsistent A_tilde b_tilde hcons₀, hls₀] at h0
      exact h0
    have hge : ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ ≤
        ‖A_tilde.toEuclideanLin (leastSquaresSol A_hat b_hat) - b_tilde‖ :=
      isLeastSquaresSol_leastSquaresSol A_tilde b_tilde (leastSquaresSol A_hat b_hat)
    have heq : ‖A_tilde.toEuclideanLin (leastSquaresSol A_hat b_hat) - b_tilde‖ =
        ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ :=
      le_antisymm hle hge
    refine ⟨?_, leastSquaresSol A_hat b_hat - leastSquaresSol A_tilde b_tilde, ?_,
      (add_sub_cancel _ _).symm⟩
    · rwa [residual_sub_eq_of_isConsistent A_tilde b_tilde hmin.1]
    · rw [← isLeastSquaresSol_iff_sub_leastSquaresSol_mem_nullSpace]
      intro y
      rw [heq]
      exact isLeastSquaresSol_leastSquaresSol A_tilde b_tilde y

/-- Two-way characterization of `IsConsistentResidualMinimizer`: `(A_hat, b_hat)` minimizes the
consistent residual objective if and only if `(A_hat, b_hat)` is consistent and
`leastSquaresSol A_hat b_hat = leastSquaresSol A_tilde b_tilde + y` for some
`y ∈ nullSpace A_tilde`. -/
theorem isConsistentResidualMinimizer_iff (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (A_hat : Matrix (Fin m) (Fin n) ℝ)
    (b_hat : EuclideanSpace ℝ (Fin m)) :
    IsConsistentResidualMinimizer A_tilde b_tilde A_hat b_hat ↔
      IsConsistent A_hat b_hat ∧
        ∃ y ∈ nullSpace A_tilde,
          leastSquaresSol A_hat b_hat = leastSquaresSol A_tilde b_tilde + y := by
  constructor
  · intro hmin
    exact ⟨hmin.1, (smallest_ball_of_isConsistentResidualMinimizer A_tilde b_tilde hmin).2⟩
  · rintro ⟨hcons, y, hy, hls⟩
    refine ⟨hcons, fun A b hAB ↦ ?_⟩
    rw [residual_sub_eq_of_isConsistent A_tilde b_tilde hcons,
      residual_sub_eq_of_isConsistent A_tilde b_tilde hAB, hls, map_add,
      (mem_nullSpace_iff A_tilde y).mp hy, add_zero]
    exact isLeastSquaresSol_leastSquaresSol A_tilde b_tilde (leastSquaresSol A b)

private lemma pos_rows_of_ne_zero {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) : 0 < m := by
  by_contra hm0
  have hm_eq : m = 0 := by omega
  subst hm_eq
  apply hA_tilde
  ext i
  exact i.elim0

/-- For every nonzero matrix `A_tilde` and initial vector `x₀`, `consistentRefSet A_tilde x₀` is
nonempty. -/
theorem consistentRefSet_nonempty {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (consistentRefSet A_tilde x₀).Nonempty := by
  obtain ⟨A, b, hcons, hls⟩ := exists_isConsistent_leastSquaresSol_eq
    (pos_rows_of_ne_zero hA_tilde) (nullProj A_tilde x₀)
  refine ⟨(A, b), hcons, ?_⟩
  rw [hls]
  have hsub : x₀ - nullProj A_tilde x₀ = rowProj A_tilde x₀ :=
    sub_eq_of_eq_add (rowProj_add_nullProj A_tilde x₀).symm
  rw [hsub]
  exact rowProj_mem_rowSpace A_tilde x₀

/-- The minimum radius among all balls generated by pairs `(A, b) ∈ consistentRefSet A_tilde x₀`
is `‖A_tilde (A_tilde⁺ b_tilde) - b_tilde‖ / σ_min^+(A_tilde)`. -/
theorem isLeast_consistentHorizonRadius {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsLeast
      {r : ℝ | ∃ p ∈ consistentRefSet A_tilde x₀,
        r = consistentHorizonRadius A_tilde p.1 b_tilde p.2}
      (‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
        A_tilde.minPosSingularValue) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, b, hcons, hls⟩ := exists_isConsistent_leastSquaresSol_eq
      (pos_rows_of_ne_zero hA_tilde) (leastSquaresSol A_tilde b_tilde + nullProj A_tilde x₀)
    have hmem : (A, b) ∈ consistentRefSet A_tilde x₀ := by
      refine ⟨hcons, ?_⟩
      rw [hls]
      have hsplit : x₀ - (leastSquaresSol A_tilde b_tilde + nullProj A_tilde x₀) =
          rowProj A_tilde x₀ - leastSquaresSol A_tilde b_tilde := by
        have hx₀ : x₀ - nullProj A_tilde x₀ = rowProj A_tilde x₀ :=
          sub_eq_of_eq_add (rowProj_add_nullProj A_tilde x₀).symm
        rw [← hx₀]
        abel
      rw [hsplit]
      exact (rowSpace A_tilde).sub_mem (rowProj_mem_rowSpace A_tilde x₀)
        (leastSquaresSol_mem_rowSpace A_tilde b_tilde)
    refine ⟨(A, b), hmem, ?_⟩
    rw [consistentHorizonRadius_of_isConsistent hcons, hls, map_add, toEuclideanLin_nullProj,
      add_zero]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hcons, _⟩ := (mem_consistentRefSet_iff A_tilde x₀ p).mp hp
    rw [consistentHorizonRadius_of_isConsistent hcons]
    exact div_le_div_of_nonneg_right
      (isLeastSquaresSol_leastSquaresSol A_tilde b_tilde (leastSquaresSol p.1 p.2))
      (Matrix.minPosSingularValue_nonneg A_tilde)

/-- Among pairs `p ∈ consistentRefSet A_tilde x₀`, the minimum convergence horizon radius is
attained if and only if the ball center `leastSquaresSol p.1 p.2` equals
`leastSquaresSol A_tilde b_tilde + nullProj A_tilde x₀`. -/
theorem consistentHorizonRadius_eq_min_iff_leastSquaresSol_eq
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    {p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ consistentRefSet A_tilde x₀) :
    consistentHorizonRadius A_tilde p.1 b_tilde p.2 =
        ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
          A_tilde.minPosSingularValue ↔
      leastSquaresSol p.1 p.2 = leastSquaresSol A_tilde b_tilde + nullProj A_tilde x₀ := by
  obtain ⟨hcons, hx₀⟩ := (mem_consistentRefSet_iff A_tilde x₀ p).mp hp
  have hσ_pos : 0 < A_tilde.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA_tilde
  constructor
  · intro heq
    rw [consistentHorizonRadius_of_isConsistent hcons, div_left_inj₀ hσ_pos.ne'] at heq
    have hls_p : A_tilde.IsLeastSquaresSol b_tilde (leastSquaresSol p.1 p.2) := fun y ↦ by
      rw [heq]
      exact isLeastSquaresSol_leastSquaresSol A_tilde b_tilde y
    have hker : leastSquaresSol p.1 p.2 - leastSquaresSol A_tilde b_tilde ∈ nullSpace A_tilde :=
      isLeastSquaresSol_iff_sub_leastSquaresSol_mem_nullSpace.mp hls_p
    have hrow : rowProj A_tilde (leastSquaresSol p.1 p.2) = leastSquaresSol A_tilde b_tilde := by
      have h0 : rowProj A_tilde (leastSquaresSol p.1 p.2 - leastSquaresSol A_tilde b_tilde) = 0 :=
        (rowProj_eq_zero_iff A_tilde _).mpr hker
      rw [rowProj_sub, rowProj_leastSquaresSol, sub_eq_zero] at h0
      exact h0
    have hnull : nullProj A_tilde (leastSquaresSol p.1 p.2) = nullProj A_tilde x₀ :=
      ((sub_mem_rowSpace_iff_nullProj_eq A_tilde x₀ (leastSquaresSol p.1 p.2)).mp hx₀).symm
    calc leastSquaresSol p.1 p.2
        = rowProj A_tilde (leastSquaresSol p.1 p.2) +
            nullProj A_tilde (leastSquaresSol p.1 p.2) :=
          (rowProj_add_nullProj A_tilde (leastSquaresSol p.1 p.2)).symm
      _ = leastSquaresSol A_tilde b_tilde + nullProj A_tilde x₀ := by rw [hrow, hnull]
  · intro hcenter
    rw [consistentHorizonRadius_of_isConsistent hcons, hcenter, map_add, toEuclideanLin_nullProj,
      add_zero]

end SmallestConsistentBall

/-! ### 4. Smallest ball without initialization assumptions and cross-family coincidence -/

section SmallestArbitraryBall

variable {m n : ℕ}

/-- The minimum arbitrary-reference horizon radius over all `x_star : EuclideanSpace ℝ (Fin n)`
is `‖A_tilde (A_tilde⁺ b_tilde) - b_tilde‖ / σ_min^+(A_tilde)`. -/
theorem isLeast_refHorizonRadius (A_tilde : Matrix (Fin m) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) :
    IsLeast (Set.range (refHorizonRadius A_tilde b_tilde))
      (‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
        A_tilde.minPosSingularValue) := by
  refine ⟨⟨leastSquaresSol A_tilde b_tilde, rfl⟩, ?_⟩
  rintro _ ⟨x_star, rfl⟩
  rw [refHorizonRadius_def]
  exact div_le_div_of_nonneg_right
    (isLeastSquaresSol_leastSquaresSol A_tilde b_tilde x_star)
    (Matrix.minPosSingularValue_nonneg A_tilde)

/-- An arbitrary reference vector `x_star` attains the minimum `refHorizonRadius` if and only if
`x_star = leastSquaresSol A_tilde b_tilde + y` for some `y ∈ nullSpace A_tilde`. -/
theorem refHorizonRadius_eq_min_iff {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x_star : EuclideanSpace ℝ (Fin n)) :
    refHorizonRadius A_tilde b_tilde x_star =
        ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
          A_tilde.minPosSingularValue ↔
      ∃ y ∈ nullSpace A_tilde, x_star = leastSquaresSol A_tilde b_tilde + y := by
  have hσ_pos : 0 < A_tilde.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA_tilde
  constructor
  · intro heq
    rw [refHorizonRadius_def, div_left_inj₀ hσ_pos.ne'] at heq
    have hls : A_tilde.IsLeastSquaresSol b_tilde x_star := fun y ↦ by
      rw [heq]
      exact isLeastSquaresSol_leastSquaresSol A_tilde b_tilde y
    refine ⟨x_star - leastSquaresSol A_tilde b_tilde, ?_, (add_sub_cancel _ _).symm⟩
    exact isLeastSquaresSol_iff_sub_leastSquaresSol_mem_nullSpace.mp hls
  · rintro ⟨y, hy, rfl⟩
    rw [refHorizonRadius_def, map_add, (mem_nullSpace_iff A_tilde y).mp hy, add_zero]

/-- Whenever `x_star` minimizes `refHorizonRadius`, the ball center
`nullProj A_tilde x₀ + rowProj A_tilde x_star` equals
`nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde`. -/
theorem center_eq_of_refHorizonRadius_eq_min {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n))
    (hmin : refHorizonRadius A_tilde b_tilde x_star =
      ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
        A_tilde.minPosSingularValue) :
    nullProj A_tilde x₀ + rowProj A_tilde x_star =
      nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde := by
  obtain ⟨y, hy, rfl⟩ := (refHorizonRadius_eq_min_iff hA_tilde b_tilde x_star).mp hmin
  rw [rowProj_add, rowProj_leastSquaresSol, (rowProj_eq_zero_iff A_tilde y).mpr hy, add_zero]

/-- **Coincidence of smallest balls across both families**: any minimum-radius ball from
`consistentRefSet A_tilde x₀` and any minimum-radius ball from the arbitrary-reference family
coincide with `Metric.closedBall (nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde)
(‖A_tilde (A_tilde⁺ b_tilde) - b_tilde‖ / σ_min^+(A_tilde))`. -/
theorem smallest_ball_eq_across_families {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    {p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ consistentRefSet A_tilde x₀)
    (hp_min : consistentHorizonRadius A_tilde p.1 b_tilde p.2 =
      ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
        A_tilde.minPosSingularValue)
    {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_min : refHorizonRadius A_tilde b_tilde x_star =
      ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
        A_tilde.minPosSingularValue) :
    Metric.closedBall (leastSquaresSol p.1 p.2)
        (consistentHorizonRadius A_tilde p.1 b_tilde p.2) =
      Metric.closedBall (nullProj A_tilde x₀ + rowProj A_tilde x_star)
        (refHorizonRadius A_tilde b_tilde x_star) ∧
    Metric.closedBall (nullProj A_tilde x₀ + rowProj A_tilde x_star)
        (refHorizonRadius A_tilde b_tilde x_star) =
      Metric.closedBall (nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde)
        (‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
          A_tilde.minPosSingularValue) := by
  have hcp : leastSquaresSol p.1 p.2 = nullProj A_tilde x₀ + leastSquaresSol A_tilde b_tilde := by
    rw [(consistentHorizonRadius_eq_min_iff_leastSquaresSol_eq hA_tilde b_tilde x₀ hp).mp hp_min,
      add_comm]
  have hcx := center_eq_of_refHorizonRadius_eq_min hA_tilde b_tilde x₀ x_star hx_min
  rw [hcp, hcx, hp_min, hx_min]
  exact ⟨rfl, rfl⟩

end SmallestArbitraryBall

/-! ### 5. Rank-deficient doubly-noisy `3 × 3` intended-domain joint witness -/

section JointWitness

private def witnessATilde : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]

private def witnessA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 2, 0], ![1, 2, 0]]

private def witnessBTilde : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 1, 3]

private def witnessB : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 2, 3]

private def witnessX0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, -1, 2]

private lemma witnessATilde_ne_zero : witnessATilde ≠ 0 := by
  intro h
  have h00 : witnessATilde 0 0 = 0 := by simp [h]
  simp [witnessATilde] at h00

private lemma witnessATilde_rank : witnessATilde.rank = 2 := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₂_ne : e₂ ≠ 0 := by
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h
    simp [e₂, EuclideanSpace.single] at h2
  have he₂_ker : e₂ ∈ LinearMap.ker witnessATilde.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    ext i
    fin_cases i <;>
      simp [e₂, witnessATilde, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.single, PiLp.ofLp_single]
  have hker_eq : LinearMap.ker witnessATilde.toEuclideanLin = Submodule.span ℝ {e₂} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hx
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hx
      simp only [witnessATilde, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero, zero_add,
        PiLp.zero_apply] at h0 h1
      rw [Submodule.mem_span_singleton]
      refine ⟨x.ofLp 2, ?_⟩
      ext j
      fin_cases j
      · simp [e₂, EuclideanSpace.single, h0]
      · simp [e₂, EuclideanSpace.single, h1]
      · simp [e₂, EuclideanSpace.single]
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₂_ker)
  have hfinrank_ker : Module.finrank ℝ (LinearMap.ker witnessATilde.toEuclideanLin) = 1 := by
    rw [hker_eq]
    exact finrank_span_singleton he₂_ne
  have hrk := LinearMap.finrank_range_add_finrank_ker witnessATilde.toEuclideanLin
  rw [← witnessATilde.rank_eq_finrank_range_toEuclideanLin, hfinrank_ker,
    finrank_euclideanSpace_fin] at hrk
  omega

private lemma witnessATilde_not_injective : ¬ Function.Injective witnessATilde.toEuclideanLin := by
  intro hinj
  have hzero : witnessATilde.toEuclideanLin (EuclideanSpace.single 2 1) =
      witnessATilde.toEuclideanLin 0 := by
    rw [map_zero]
    ext i
    fin_cases i <;>
      simp [witnessATilde, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.single, PiLp.ofLp_single]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) (hinj hzero)
  simp [EuclideanSpace.single] at h0

private lemma witnessATilde_rows_ne_zero (i : Fin 3) : rowVec witnessATilde i ≠ 0 := by
  intro h
  fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    simp [witnessATilde] at h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h
    simp [witnessATilde] at h1
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    simp [witnessATilde] at h0

private lemma not_isConsistent_witnessATilde : ¬ IsConsistent witnessATilde witnessBTilde := by
  rw [isConsistent_def]
  rintro ⟨x, hx⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hx
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hx
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hx
  simp only [witnessATilde, witnessBTilde, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue] at h0 h1 h2
  norm_num [Fin.isValue] at h0 h1 h2
  linarith

private lemma isConsistent_witnessA : IsConsistent witnessA witnessB := by
  rw [isConsistent_def]
  refine ⟨WithLp.toLp 2 ![1, 1, 0], ?_⟩
  ext i
  fin_cases i <;>
    simp [witnessA, witnessB, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  norm_num

private lemma witnessATilde_sub_witnessA_ne_zero : witnessATilde - witnessA ≠ 0 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) h
  simp [witnessATilde, witnessA] at h11
  norm_num at h11

private lemma witnessBTilde_sub_witnessB_ne_zero : witnessBTilde - witnessB ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h
  simp [witnessBTilde, witnessB] at h1
  norm_num at h1

private lemma nullProj_witnessX0_ne_zero : nullProj witnessATilde witnessX0 ≠ 0 := by
  intro hnull
  have hrow : witnessX0 ∈ rowSpace witnessATilde :=
    (nullProj_eq_zero_iff witnessATilde witnessX0).mp hnull
  have he₂ : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ nullSpace witnessATilde := by
    rw [mem_nullSpace_iff]
    ext i
    fin_cases i <;>
      simp [witnessATilde, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.single, PiLp.ofLp_single]
  have horth : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ (rowSpace witnessATilde)ᗮ := by
    rwa [← nullSpace_eq_rowSpace_orthogonal]
  have h0 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) witnessX0 = 0 :=
    ((Submodule.mem_orthogonal' _ _).mp horth) witnessX0 hrow
  have hval : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) witnessX0 = 2 := by
    simp [witnessX0, PiLp.inner_apply, EuclideanSpace.single]
  linarith

private lemma ofLp_two_eq_zero_of_mem_rowSpace {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hcol : ∀ i : Fin 3, A i 2 = 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ rowSpace A) :
    v.ofLp 2 = 0 := by
  rw [rowSpace_def, LinearMap.mem_range] at hv
  obtain ⟨w, rfl⟩ := hv
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hcol]

private lemma witnessX0_sub_ls_notMem_rowSpace :
    witnessX0 - leastSquaresSol witnessA witnessB ∉ rowSpace witnessATilde := by
  intro hmem
  have hcolA : ∀ i : Fin 3, witnessA i 2 = 0 := fun i ↦ by fin_cases i <;> simp [witnessA]
  have hcolT : ∀ i : Fin 3, witnessATilde i 2 = 0 :=
    fun i ↦ by fin_cases i <;> simp [witnessATilde]
  have hls2 : (leastSquaresSol witnessA witnessB).ofLp 2 = 0 :=
    ofLp_two_eq_zero_of_mem_rowSpace hcolA (leastSquaresSol_mem_rowSpace witnessA witnessB)
  have hmem2 : (witnessX0 - leastSquaresSol witnessA witnessB).ofLp 2 = 0 :=
    ofLp_two_eq_zero_of_mem_rowSpace hcolT hmem
  have hx02 : witnessX0.ofLp 2 = 2 := by simp [witnessX0]
  rw [PiLp.sub_apply, hx02, hls2, sub_zero] at hmem2
  norm_num at hmem2

/-- **Joint intended-domain witness on a `3 × 3` rank-deficient doubly-noisy system**:
exhibits concrete matrices `A_tilde`, `A` and vectors `b_tilde`, `b`, `x₀` satisfying
`A_tilde ≠ 0`, `A_tilde.rank = 2`, non-injectivity of `A_tilde`, nonzero rows, inconsistency of
`(A_tilde, b_tilde)`, consistency of `(A, b)`, nonzero matrix and vector perturbations,
`nullProj A_tilde x₀ ≠ 0`, failure of `x₀ - A⁺ b ∈ rowSpace A_tilde`, existence of a positive
singular index, and a strictly positive minimum convergence horizon radius. -/
theorem exists_rank_deficient_doubly_noisy_witness :
    ∃ (A_tilde A : Matrix (Fin 3) (Fin 3) ℝ)
      (b_tilde b : EuclideanSpace ℝ (Fin 3))
      (x₀ : EuclideanSpace ℝ (Fin 3)),
      A_tilde ≠ 0 ∧
      A_tilde.rank = 2 ∧
      ¬ Function.Injective A_tilde.toEuclideanLin ∧
      (∀ i, rowVec A_tilde i ≠ 0) ∧
      ¬ IsConsistent A_tilde b_tilde ∧
      IsConsistent A b ∧
      A_tilde - A ≠ 0 ∧
      b_tilde - b ≠ 0 ∧
      nullProj A_tilde x₀ ≠ 0 ∧
      x₀ - leastSquaresSol A b ∉ rowSpace A_tilde ∧
      (∃ j : Fin 3, (j : ℕ) < A_tilde.rank) ∧
      0 < ‖A_tilde.toEuclideanLin (leastSquaresSol A_tilde b_tilde) - b_tilde‖ /
        A_tilde.minPosSingularValue := by
  refine ⟨witnessATilde, witnessA, witnessBTilde, witnessB, witnessX0,
    witnessATilde_ne_zero, witnessATilde_rank, witnessATilde_not_injective,
    witnessATilde_rows_ne_zero, not_isConsistent_witnessATilde, isConsistent_witnessA,
    witnessATilde_sub_witnessA_ne_zero, witnessBTilde_sub_witnessB_ne_zero,
    nullProj_witnessX0_ne_zero, witnessX0_sub_ls_notMem_rowSpace, ?_, ?_⟩
  · exact ⟨0, by simp [witnessATilde_rank]⟩
  · have hσ : 0 < witnessATilde.minPosSingularValue :=
      Matrix.minPosSingularValue_pos_iff.mpr witnessATilde_ne_zero
    have hres_ne : witnessATilde.toEuclideanLin (leastSquaresSol witnessATilde witnessBTilde) -
        witnessBTilde ≠ 0 := by
      intro h0
      exact not_isConsistent_witnessATilde ((isConsistent_def _ _).mpr
        ⟨leastSquaresSol witnessATilde witnessBTilde, sub_eq_zero.mp h0⟩)
    exact div_pos (norm_pos_iff.mpr hres_ne) hσ

end JointWitness

end Papers.arxiv_2510_08563
