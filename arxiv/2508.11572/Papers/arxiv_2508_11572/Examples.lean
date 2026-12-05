/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Vijay, Kartik A. Pant, Minhyun Cho,
   Inseok Hwang, "A Dynamically Weighted ADMM Framework for Byzantine Resilience",
   arXiv:2508.11572 (v1), https://arxiv.org/abs/2508.11572, DOI:
   https://doi.org/10.1109/LCSYS.2025.3635522. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11572.ByzantineResilience

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section VI Trust Weights, Joint Non-Vacuity, and Errata Counterexamples

This module formalizes the Section VI thresholded dynamic trust weight properties and constructor,
intended-domain joint non-vacuity witnesses on `K_3` (for Theorem 1) and `K_4` with one Byzantine
node (for Theorem 2), and the formal counterexamples documenting the two source discrepancies in
Vijay, Pant, Cho, and Hwang, "A Dynamically Weighted ADMM Framework for Byzantine Resilience"
(`arXiv:2508.11572v1`).

## Main declarations

- **Section VI dynamic trust weight rule**: `trustWeight_pos`, `trustWeight_le_one`,
  `trustWeight_le_threshold_of_norm_gt`, `norm_toLp_sub_comm`, `dynamicEdgeWeightsOfThreshold`,
  `dynamicEdgeWeightsOfThreshold_weight`.
- **Intended-domain joint non-vacuity**: `triangleGraph`, `isNonBipartiteGraph_triangleGraph`,
  `isHonestSubgraphConnected_triangleGraph`, `quadLocalObj`, `quadLocalObj_def`,
  `isConvexSmoothLocalObj_quadLocalObj`, `hasBoundedOptimalSolution_quadLocalObj`,
  `triangle_satisfies_all_assumptions`, `byzantine_theorem2_nonvacuous_on_K4`.
- **Source discrepancy counterexamples**: `not_exists_posDef_and_mulVec_one_eq_zero`,
  `not_exists_shared_laplacian_multiplier_with_byzantine_isolation`.

## Source correspondence

Corresponds to `sections/6_sim_results.tex` and
`README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2508_11572

/-! ### 1. Section VI Dynamic Trust Weight Properties and Constructor -/

section DynamicTrustWeights

variable {V : Type*} {n : ℕ}

/-- Positivity of the continuous trust function `g(α, φ) = α / (‖φ‖ + α) > 0` for `α > 0`. -/
theorem trustWeight_pos {α : ℝ} (hα : 0 < α) (phi : Fin n → ℝ) : 0 < trustWeight α phi := by
  rw [trustWeight_def]; have hn : 0 ≤ ‖WithLp.toLp 2 phi‖ := norm_nonneg _; positivity

/-- Upper bound `g(α, φ) ≤ 1` for `α > 0`. -/
theorem trustWeight_le_one {α : ℝ} (hα : 0 < α) (phi : Fin n → ℝ) : trustWeight α phi ≤ 1 := by
  rw [trustWeight_def]; have hn : 0 ≤ ‖WithLp.toLp 2 phi‖ := norm_nonneg _
  rw [div_le_one (by linarith)]; linarith

/-- Threshold isolation criterion: once cumulative deviation satisfies `‖φ‖ > α(1 - τ)/τ`,
trust drops below `τ` (`g(α, φ) ≤ τ`), triggering edge-weight zeroing. -/
theorem trustWeight_le_threshold_of_norm_gt {α τ : ℝ} (hα : 0 < α) (hτ0 : 0 < τ) (_hτ1 : τ < 1)
    {phi : Fin n → ℝ} (hphi : α * (1 - τ) / τ < ‖WithLp.toLp 2 phi‖) :
    trustWeight α phi ≤ τ := by
  rw [trustWeight_def]; have hn : 0 ≤ ‖WithLp.toLp 2 phi‖ := norm_nonneg _
  rw [div_le_iff₀ (by linarith)]
  have hmul : α * (1 - τ) < ‖WithLp.toLp 2 phi‖ * τ := (div_lt_iff₀ hτ0).mp hphi
  linarith

/-- Symmetry of the Euclidean norm of row differences `‖φ_i - φ_j‖_2 = ‖φ_j - φ_i‖_2`. -/
theorem norm_toLp_sub_comm (u v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (u - v)‖ = ‖WithLp.toLp 2 (v - u)‖ := by
  have hneg : WithLp.toLp 2 (u - v) = -WithLp.toLp 2 (v - u) := by ext r; simp
  rw [hneg, norm_neg]

/-- Construct a concrete `DynamicEdgeWeights G` from the Section 6 thresholded trust rule
`dynamicEdgeWeight G α τ Phi` for `α > 0` and `τ ≥ 0`. -/
noncomputable def dynamicEdgeWeightsOfThreshold (G : SimpleGraph V) [DecidableRel G.Adj]
    {α τ : ℝ} (hα : 0 < α) (_hτ : 0 ≤ τ) (Phi : ℕ → Matrix V (Fin n) ℝ) :
    DynamicEdgeWeights G where
  weight := dynamicEdgeWeight G α τ Phi
  nonneg k i j := by
    simp only [dynamicEdgeWeight_def]; split_ifs
    · exact (trustWeight_pos hα _).le
    · exact le_rfl
    · exact le_rfl
  diag_zero k i := by rw [dynamicEdgeWeight_def]; simp
  support_adj k i j hij := by rw [dynamicEdgeWeight_def]; simp [hij]
  symm k i j := by
    simp only [dynamicEdgeWeight_def, G.adj_comm, trustWeight_def, norm_toLp_sub_comm]

/-- Weight accessor for `dynamicEdgeWeightsOfThreshold`. -/
@[simp]
theorem dynamicEdgeWeightsOfThreshold_weight (G : SimpleGraph V) [DecidableRel G.Adj]
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (Phi : ℕ → Matrix V (Fin n) ℝ) :
    (dynamicEdgeWeightsOfThreshold G hα hτ Phi).weight = dynamicEdgeWeight G α τ Phi := by
  unfold dynamicEdgeWeightsOfThreshold; rfl

end DynamicTrustWeights

/-! ### 2. Intended-Domain Joint Non-Vacuity and Source Discrepancy Counterexamples -/

section NonVacuityAndErrata

/-- Complete 3-vertex triangle network `K_3` (`triangleGraph : SimpleGraph (Fin 3) := ⊤`). -/
def triangleGraph : SimpleGraph (Fin 3) := ⊤

/-- The triangle network `K_3` satisfies Assumption 1 (`IsNonBipartiteGraph`). -/
theorem isNonBipartiteGraph_triangleGraph : IsNonBipartiteGraph triangleGraph := by
  rw [isNonBipartiteGraph_iff]; rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by simp [triangleGraph])
  have h02 : c 0 ≠ c 2 := c.valid (by simp [triangleGraph])
  have h12 : c 1 ≠ c 2 := c.valid (by simp [triangleGraph])
  omega

/-- With one Byzantine node (`ℬ = {2}`), the honest subgraph `{0, 1}` in `K_3` is connected
(Assumption 2, `IsHonestSubgraphConnected`). -/
theorem isHonestSubgraphConnected_triangleGraph :
    IsHonestSubgraphConnected triangleGraph ⟨{2}⟩ := by
  rw [isHonestSubgraphConnected_iff]
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨0, by simp⟩⟩ }
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl a
  · exact (show (triangleGraph.induce (⟨{2}⟩ : ByzantineModel (Fin 3)).honest).Adj a b from
      fun h ↦ hab (Subtype.ext h)).reachable

/-- Quadratic local objective `f_i(x_i) = ‖y_i - N_i x_i‖_2^2` from Section 6. -/
noncomputable def quadLocalObj {V : Type*} {n : ℕ}
    (y : V → EuclideanSpace ℝ (Fin n)) (N : V → Matrix (Fin n) (Fin n) ℝ)
    (i : V) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y i - WithLp.toLp 2 (N i *ᵥ x.ofLp)‖ ^ 2

/-- Definitional expansion of `quadLocalObj`. -/
theorem quadLocalObj_def {V : Type*} {n : ℕ}
    (y : V → EuclideanSpace ℝ (Fin n)) (N : V → Matrix (Fin n) (Fin n) ℝ)
    (i : V) (x : EuclideanSpace ℝ (Fin n)) :
    quadLocalObj y N i x = ‖y i - WithLp.toLp 2 (N i *ᵥ x.ofLp)‖ ^ 2 := by
  unfold quadLocalObj; rfl

/-- Every family of quadratic local objectives `f_i(x_i) = ‖y_i - N_i x_i‖_2^2` satisfies
Assumption 4 (`IsConvexSmoothLocalObj`). -/
theorem isConvexSmoothLocalObj_quadLocalObj {V : Type*} {n : ℕ}
    (y : V → EuclideanSpace ℝ (Fin n)) (N : V → Matrix (Fin n) (Fin n) ℝ) :
    IsConvexSmoothLocalObj (quadLocalObj y N) := by
  rw [isConvexSmoothLocalObj_iff]
  intro i
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (N i *ᵥ x.ofLp)
      map_add' := fun u v ↦ by ext r; simp [WithLp.ofLp_add, Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext r; simp [WithLp.ofLp_smul, Matrix.mulVec_smul] }
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · have haff : y i - T (a • u + b • v) = a • (y i - T u) + b • (y i - T v) := by
      rw [map_add, map_smul, map_smul]
      calc
        y i - (a • T u + b • T v)
          = (a + b) • y i - (a • T u + b • T v) := by rw [hab, one_smul]
        _ = a • (y i - T u) + b • (y i - T v) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hnorm : ‖a • (y i - T u) + b • (y i - T v)‖ ≤ a * ‖y i - T u‖ + b * ‖y i - T v‖ := by
      simpa only [smul_eq_mul] using
        (convexOn_norm convex_univ).2 (Set.mem_univ (y i - T u)) (Set.mem_univ (y i - T v))
          ha hb hab
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hid : (a + b) * (a * ‖y i - T u‖ ^ 2 + b * ‖y i - T v‖ ^ 2) -
        (a * ‖y i - T u‖ + b * ‖y i - T v‖) ^ 2 = a * b * (‖y i - T u‖ - ‖y i - T v‖) ^ 2 := by
      ring
    rw [hab, one_mul] at hid
    have hnn : 0 ≤ a * b * (‖y i - T u‖ - ‖y i - T v‖) ^ 2 := by positivity
    simp only [quadLocalObj_def, smul_eq_mul]
    change ‖y i - T (a • u + b • v)‖ ^ 2 ≤ a * ‖y i - T u‖ ^ 2 + b * ‖y i - T v‖ ^ 2
    rw [haff]; linarith
  · have hcd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖y i - T x‖ ^ 2) :=
      (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_const.sub T.toContinuousLinearMap.contDiff)
    rwa [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖y i - T x‖ ^ 2) = quadLocalObj y N i from
      funext fun x ↦ (quadLocalObj_def y N i x).symm] at hcd

/-- Every finite network of quadratic local objectives `f_i(x_i) = ‖y_i - N_i x_i‖_2^2` admits a
consensual global minimizer (Assumption 3, `HasBoundedOptimalSolution`). -/
theorem hasBoundedOptimalSolution_quadLocalObj {V : Type*} [Fintype V] {n : ℕ}
    (y : V → EuclideanSpace ℝ (Fin n)) (N : V → Matrix (Fin n) (Fin n) ℝ) :
    HasBoundedOptimalSolution (quadLocalObj y N) := by
  rw [hasBoundedOptimalSolution_iff]
  let H := PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin n))
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] H :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (N i *ᵥ x.ofLp)
      map_add' := fun u v ↦ by
        ext i r; change (N i *ᵥ (u.ofLp + v.ofLp)) r = (N i *ᵥ u.ofLp) r + (N i *ᵥ v.ofLp) r
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext i r; change (N i *ᵥ (c • u.ofLp)) r = c * (N i *ᵥ u.ofLp) r
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  let K : Submodule ℝ H := LinearMap.range A
  have : CompleteSpace K := (Submodule.isComplete_of_finiteDimensional K).completeSpace_coe
  let yVec : H := WithLp.toLp 2 y
  let proj : H := K.starProjection yVec
  obtain ⟨xStar, hxStar⟩ : proj ∈ K := K.starProjection_apply_mem yVec
  refine ⟨matrixOfRows fun _ ↦ xStar, ?_⟩
  rw [isOptimalConsensual_iff, isConsensual_def]
  refine ⟨fun i j ↦ by simp, fun X hcons ↦ ?_⟩
  by_cases hV : Nonempty V
  · obtain ⟨i₀⟩ := hV
    have hrow : ∀ i : V, rowVec X i = rowVec X i₀ := fun i ↦ (isConsensual_def X).mp hcons i i₀
    have horth : ⟪yVec - proj, proj - A (rowVec X i₀)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero yVec (proj - A (rowVec X i₀))
        (sub_mem (K.starProjection_apply_mem yVec) ⟨rowVec X i₀, rfl⟩)
    have hpyth : ‖yVec - A (rowVec X i₀)‖ ^ 2 =
        ‖yVec - proj‖ ^ 2 + ‖proj - A (rowVec X i₀)‖ ^ 2 := by
      rw [show yVec - A (rowVec X i₀) = (yVec - proj) + (proj - A (rowVec X i₀)) by abel,
        norm_add_sq_real, horth]; ring
    have hle_norm : ‖yVec - A xStar‖ ^ 2 ≤ ‖yVec - A (rowVec X i₀)‖ ^ 2 := by
      rw [hxStar]; have hnn : 0 ≤ ‖proj - A (rowVec X i₀)‖ ^ 2 := sq_nonneg _; linarith
    have hsum_eq : ∀ z : EuclideanSpace ℝ (Fin n),
        ‖yVec - A z‖ ^ 2 = ∑ i : V, quadLocalObj y N i z := fun z ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ (quadLocalObj_def y N i z).symm
    simp only [collectiveObj_def, rowVec_matrixOfRows, hrow, ← hsum_eq]
    exact hle_norm
  · have hemp : IsEmpty V := not_nonempty_iff.mp hV; simp [collectiveObj_def]

/-- Joint intended-domain non-vacuity: the triangle network `K_3` with Byzantine set `ℬ = {2}`
and quadratic local objectives simultaneously satisfies Assumptions 1–4. -/
theorem triangle_satisfies_all_assumptions
    (y : Fin 3 → EuclideanSpace ℝ (Fin 3)) (N : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    IsNonBipartiteGraph triangleGraph ∧
      IsHonestSubgraphConnected triangleGraph ⟨{2}⟩ ∧
      HasBoundedOptimalSolution (quadLocalObj y N) ∧
      IsConvexSmoothLocalObj (quadLocalObj y N) :=
  ⟨isNonBipartiteGraph_triangleGraph, isHonestSubgraphConnected_triangleGraph,
    hasBoundedOptimalSolution_quadLocalObj y N, isConvexSmoothLocalObj_quadLocalObj y N⟩

/-- Source erratum counterexample (`README.md#formalization-notes`, Section 1): no positive-definite
matrix
`M ∈ ℝ^{3 × 3}` can have `1` in its kernel (`M \succ 0` and `M \mathbf{1} = 0` are mutually
inconsistent). -/
theorem not_exists_posDef_and_mulVec_one_eq_zero :
    ¬ ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.PosDef ∧ M *ᵥ (1 : Fin 3 → ℝ) = 0 := by
  rintro ⟨M, hpos, hzero⟩
  rw [Matrix.PosDef] at hpos
  let x : Finsupp (Fin 3) ℝ := Finsupp.equivFunOnFinite.symm (1 : Fin 3 → ℝ)
  have hx : x ≠ 0 := fun hx0 ↦ by
    have h0 := congrFun (congrArg Finsupp.equivFunOnFinite hx0) 0; simp [x] at h0
  have hlt := hpos.2 hx
  have hdot : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
      (1 : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ (1 : Fin 3 → ℝ)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, x,
      Finsupp.equivFunOnFinite_symm_apply_apply, Pi.one_apply, one_mul, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Pi.one_apply, mul_one]
  rw [hdot, hzero, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Source erratum counterexample (`README.md#formalization-notes`, Section 2): on the complete
4-vertex network `K_4`
with Byzantine node `ℬ = {3}`, isolating node `3` (`IsByzantineIsolatedAt m w k'`) zeros the
`(3, 3)` diagonal entry of the full-graph signless Laplacian `L_+^{k'}`, so no `beta > 0` can
satisfy `L_+^{k'} - beta • I ≽ 0` on the full vertex set `Fin 4` (requiring Theorem 2's spectral
lower bound to be restricted to the induced honest subgraph `ℋ = G[𝒱 \ ℬ]`). -/
theorem not_exists_shared_laplacian_multiplier_with_byzantine_isolation :
    let G : SimpleGraph (Fin 4) := ⊤
    let m : ByzantineModel (Fin 4) := ⟨{3}⟩
    ¬ ∃ (w : DynamicEdgeWeights G) (k' : ℕ) (beta : ℝ),
      0 < beta ∧
      IsByzantineIsolatedAt m w k' ∧
      (signlessLaplacian w k' - beta • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef := by
  intro G m
  rintro ⟨w, k', beta, hbeta, hiso, hpsd⟩
  have h33 : signlessLaplacian w k' 3 3 = 0 := by
    rw [signlessLaplacian_def, Matrix.add_apply, weightedDegMatrix_apply_eq,
      weightedDeg_eq_zero_of_isByzantineIsolatedAt hiso (by simp [m]),
      weightedAdjMatrix_apply, w.diag_zero, add_zero]
  let e3 : Finsupp (Fin 4) ℝ := Finsupp.single 3 1
  have hquad := hpsd.2 e3
  dsimp only [e3] at hquad
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at hquad
  simp only [star_one, one_mul, mul_one, Matrix.sub_apply, h33, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, zero_sub] at hquad
  linarith

/-- Joint intended-domain non-vacuity of Theorem 2 (`byzantine_honest_step_diff_tendsto_zero`):
on the complete 4-vertex network `K_4` (`Fin 4`) with Byzantine node `ℬ = {3}`, honest subgraph
`ℋ ≅ K_3` (`{0, 1, 2}`), quadratic local objectives `f_i(x) = ‖y_i - x‖_2^2` with
`y = (0, 3, 6, 100)`, dynamic edge weights isolating node `3` while keeping unit weights on
`ℋ`, and a trajectory where node `3` injects nonzero Byzantine error `e_3^k = 999` at every
step `k`, all hypotheses of `byzantine_honest_step_diff_tendsto_zero` are jointly inhabited and
yield the true honest optimal consensus `X^*_ℋ = (3, 3, 3)^T`. -/
theorem byzantine_theorem2_nonvacuous_on_K4 :
    let G : SimpleGraph (Fin 4) := ⊤
    let y : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 3 then 100 else 3 * (i : ℝ)
    let f : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ ‖y i - x‖ ^ 2
    let w : DynamicEdgeWeights G :=
      { weight := fun _ i j ↦ if i ≠ 3 ∧ j ≠ 3 ∧ i ≠ j then 1 else 0
        nonneg := fun _ _ _ ↦ by split_ifs <;> norm_num
        diag_zero := fun _ i ↦ by simp
        support_adj := fun _ i j hij ↦ by
          have heq : i = j := by simpa [G] using hij
          simp [heq]
        symm := fun _ i j ↦ by
          by_cases h : i ≠ 3 ∧ j ≠ 3 ∧ i ≠ j
          · have h' : j ≠ 3 ∧ i ≠ 3 ∧ j ≠ i := ⟨h.2.1, h.1, h.2.2.symm⟩
            simp [h, h']
          · have h' : ¬ (j ≠ 3 ∧ i ≠ 3 ∧ j ≠ i) := fun hc ↦ h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
            simp [h, h'] }
    let M_H : ℕ → Matrix (⟨{3}⟩ : ByzantineModel (Fin 4)).honest
        (⟨{3}⟩ : ByzantineModel (Fin 4)).honest ℝ := fun _ ↦ 1
    let P_H : ℕ → Matrix (⟨{3}⟩ : ByzantineModel (Fin 4)).honest
        (⟨{3}⟩ : ByzantineModel (Fin 4)).honest ℝ := fun _ ↦ 1
    ∃ traj : DWADMMTraj (Fin 4) 1,
      (∀ k : ℕ, traj.error k 3 0 = 999) ∧
      IsNonBipartiteGraph (honestSubgraph G ⟨{3}⟩) ∧
      IsHonestSubgraphConnected G ⟨{3}⟩ ∧
      HasBoundedOptimalSolution (honestObj f ⟨{3}⟩) ∧
      IsConvexSmoothLocalObj f ∧
      IsValidByzantineTrajectory ⟨{3}⟩ traj ∧
      IsMatrixLevelDWADMM f w traj ∧
      (∀ k ≥ 0, IsByzantineIsolatedAt ⟨{3}⟩ w k) ∧
      IsLaplacianUpdateRule (honestSubgraph G ⟨{3}⟩) (honestWeightsFrom ⟨{3}⟩ w 0) M_H ∧
      (∀ j : ℕ,
        M_H j *ᵥ (1 : (⟨{3}⟩ : ByzantineModel (Fin 4)).honest → ℝ) =
          (1 : ℝ) • (1 : (⟨{3}⟩ : ByzantineModel (Fin 4)).honest → ℝ)) ∧
      honestRows ⟨{3}⟩ (traj.dual 0) =
        signedLapSqrt (honestSubgraph G ⟨{3}⟩) * (0 : Matrix _ _ ℝ) ∧
      (∀ t : ℕ, (P_H t).IsSymm) ∧
      (∀ t : ℕ,
        P_H t * (signedLapSqrt (honestSubgraph G ⟨{3}⟩) * prevCumUpdate M_H t) =
          signedLapSqrt (honestSubgraph G ⟨{3}⟩)) ∧
      (∀ t : ℕ, (P_H t - P_H (t + 1)).PosSemidef) ∧
      (∀ t : ℕ,
        (signlessLaplacian (honestWeightsFrom ⟨{3}⟩ w 0) t -
          signlessLaplacian (honestWeightsFrom ⟨{3}⟩ w 0) (t + 1)).PosSemidef) ∧
      (∀ t : ℕ,
        (P_H t -
          (1 : ℝ) •
            (1 : Matrix (⟨{3}⟩ : ByzantineModel (Fin 4)).honest
              (⟨{3}⟩ : ByzantineModel (Fin 4)).honest ℝ)).PosSemidef) ∧
      (∀ t : ℕ,
        (signlessLaplacian (honestWeightsFrom ⟨{3}⟩ w 0) t -
          (1 : ℝ) •
            (1 : Matrix (⟨{3}⟩ : ByzantineModel (Fin 4)).honest
              (⟨{3}⟩ : ByzantineModel (Fin 4)).honest ℝ)).PosSemidef) ∧
      IsOptimalConsensual (honestObj f ⟨{3}⟩)
        (matrixOfRows fun _ : (⟨{3}⟩ : ByzantineModel (Fin 4)).honest ↦
          WithLp.toLp 2 fun _ ↦ 3) := by
  intro G y f w M_H P_H
  let m : ByzantineModel (Fin 4) := ⟨{3}⟩
  let YMat : Matrix (Fin 4) (Fin 1) ℝ := matrixOfRows y
  let errMat : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 3 then 999 else 0
  let step : Matrix (Fin 4) (Fin 1) ℝ × Matrix (Fin 4) (Fin 1) ℝ →
      Matrix (Fin 4) (Fin 1) ℝ × Matrix (Fin 4) (Fin 1) ℝ := fun prev ↦
    let Zprev := prev.1 + errMat
    let Xnext : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i r ↦
      if i = 3 then YMat i r
      else (1 / 6 : ℝ) * (2 * YMat i r - prev.2 i r + (signlessLaplacian w 0 * Zprev) i r)
    let Znext := Xnext + errMat
    (Xnext, prev.2 + signedLaplacian w 0 * Znext)
  let state : ℕ → Matrix (Fin 4) (Fin 1) ℝ × Matrix (Fin 4) (Fin 1) ℝ :=
    Nat.rec (0, 0) (fun _ ↦ step)
  have hstate_zero : state 0 = (0, 0) := rfl
  have hstate_succ : ∀ k : ℕ, state (k + 1) = step (state k) := fun _ ↦ rfl
  have herrMat_apply : ∀ (i : Fin 4) (r : Fin 1), errMat i r = if i = 3 then 999 else 0 :=
    fun _ _ ↦ rfl
  let traj : DWADMMTraj (Fin 4) 1 :=
    { primal := fun k ↦ (state k).1
      received := fun k ↦ (state k).1 + errMat
      error := fun _ ↦ errMat
      dual := fun k ↦ (state k).2 }
  have hf : IsConvexSmoothLocalObj f := by
    rw [isConvexSmoothLocalObj_iff]
    intro i
    refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, ?_⟩
    · have haff : y i - (a • u + b • v) = a • (y i - u) + b • (y i - v) := by
        calc y i - (a • u + b • v) = (a + b) • y i - (a • u + b • v) := by rw [hab, one_smul]
          _ = a • (y i - u) + b • (y i - v) := by rw [add_smul, smul_sub, smul_sub]; abel
      have hnorm : ‖a • (y i - u) + b • (y i - v)‖ ≤ a * ‖y i - u‖ + b * ‖y i - v‖ := by
        simpa only [smul_eq_mul] using
          (convexOn_norm convex_univ).2 (Set.mem_univ (y i - u)) (Set.mem_univ (y i - v))
            ha hb hab
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hid : (a + b) * (a * ‖y i - u‖ ^ 2 + b * ‖y i - v‖ ^ 2) -
          (a * ‖y i - u‖ + b * ‖y i - v‖) ^ 2 = a * b * (‖y i - u‖ - ‖y i - v‖) ^ 2 := by ring
      rw [hab, one_mul] at hid
      have hnn : 0 ≤ a * b * (‖y i - u‖ - ‖y i - v‖) ^ 2 := by positivity
      simp only [f, smul_eq_mul]; rw [haff]; linarith
    · exact (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_const.sub contDiff_id)
  have hgrad_f : ∀ (X : Matrix (Fin 4) (Fin 1) ℝ),
      collectiveGrad f X = (2 : ℝ) • (X - YMat) := by
    intro X
    ext i r
    have hgrad_i : HasGradientAt (f i) ((2 : ℝ) • (rowVec X i - y i)) (rowVec X i) := by
      have hid : f i = fun x ↦ ‖x - y i‖ ^ 2 :=
        funext fun x ↦ by simp only [f, norm_sub_rev]
      rw [hid, hasGradientAt_iff_hasFDerivAt]
      have h1 := ((hasFDerivAt_id (rowVec X i)).sub_const (y i)).norm_sq
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have h := congrFun (congrArg WithLp.ofLp hgrad_i.gradient) r
    fin_cases r; fin_cases i <;>
      simp [collectiveGrad_apply, YMat, y, rowVec_ofLp_apply] at h ⊢ <;> linarith
  let i0 : m.honest := ⟨0, by simp [ByzantineModel.mem_honest_iff, m]⟩
  let i1 : m.honest := ⟨1, by simp [ByzantineModel.mem_honest_iff, m]⟩
  let i2 : m.honest := ⟨2, by simp [ByzantineModel.mem_honest_iff, m]⟩
  have hG_adj : ∀ a b : Fin 4, G.Adj a b ↔ a ≠ b := fun _ _ ↦ Iff.rfl
  have sum_honest : ∀ (inst : Fintype m.honest) (g : m.honest → ℝ),
      @Finset.sum m.honest ℝ _ (@Finset.univ m.honest inst) g = g i0 + g i1 + g i2 := by
    intro inst g
    have hu : @Finset.univ m.honest inst = {i0, i1, i2} := by
      ext ⟨v, hv⟩
      fin_cases v
      · simp [i0]
      · simp [i1]
      · simp [i2]
      · exfalso; simp [ByzantineModel.mem_honest_iff, m] at hv
    rw [hu, Finset.sum_insert (by simp [i0, i1, i2]), Finset.sum_insert (by simp [i1, i2]),
      Finset.sum_singleton]
    ring
  have hdeg_H : ∀ i : m.honest, (honestSubgraph G m).degree i = 2 := by
    rintro ⟨iv, hiv⟩
    have hcard : ((honestSubgraph G m).degree ⟨iv, hiv⟩ : ℝ) = 2 := by
      rw [SimpleGraph.degree_eq_sum_if_adj, sum_honest]
      fin_cases iv
      · simp [hG_adj, i0, i1, i2]; norm_num
      · simp [hG_adj, i0, i1, i2]; norm_num
      · simp [hG_adj, i0, i1, i2]; norm_num
      · exfalso; simp [ByzantineModel.mem_honest_iff, m] at hiv
    exact Nat.cast_injective hcard
  have hLminus_H : ∀ t : ℕ,
      signedLaplacian (honestWeightsFrom m w 0) t = (honestSubgraph G m).lapMatrix ℝ := by
    intro t; ext ⟨iv, hiv⟩ ⟨jv, hjv⟩
    rw [signedLaplacian_def, Matrix.sub_apply]
    fin_cases iv <;> fin_cases jv
    all_goals
      try (exfalso; simp [ByzantineModel.mem_honest_iff, m] at hiv hjv; done)
    all_goals
      first
      | (simp [weightedDeg_def, honestWeightsFrom_weight, sum_honest, w, i0, i1, i2,
          SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg_H,
          hG_adj]; done)
      | (simp [weightedDeg_def, honestWeightsFrom_weight, sum_honest, w, i0, i1, i2,
          SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg_H,
          hG_adj]; norm_num)
  have hLplus_H : ∀ t : ℕ,
      signlessLaplacian (honestWeightsFrom m w 0) t = (honestSubgraph G m).signlessLapMatrix ℝ := by
    intro t; ext ⟨iv, hiv⟩ ⟨jv, hjv⟩
    rw [signlessLaplacian_def, SimpleGraph.signlessLapMatrix_def, Matrix.add_apply]
    fin_cases iv <;> fin_cases jv
    all_goals
      try (exfalso; simp [ByzantineModel.mem_honest_iff, m] at hiv hjv; done)
    all_goals
      first
      | (simp [weightedDeg_def, honestWeightsFrom_weight, sum_honest, w, i0, i1, i2,
          SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg_H, hG_adj]; done)
      | (simp [weightedDeg_def, honestWeightsFrom_weight, sum_honest, w, i0, i1, i2,
          SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg_H, hG_adj]; norm_num)
  have hopt_witness : IsOptimalConsensual (honestObj f m)
      (matrixOfRows fun _ : m.honest ↦ WithLp.toLp 2 fun _ ↦ 3) := by
    rw [isOptimalConsensual_iff, isConsensual_def]
    refine ⟨fun i j ↦ by simp, fun X hcons ↦ ?_⟩
    have hcons' := (isConsensual_def X).mp hcons
    have h01 : X i1 0 = X i0 0 := by
      have h := congrFun (congrArg WithLp.ofLp (hcons' i1 i0)) 0
      simpa only [rowVec_ofLp_apply] using h
    have h02 : X i2 0 = X i0 0 := by
      have h := congrFun (congrArg WithLp.ofLp (hcons' i2 i0)) 0
      simpa only [rowVec_ofLp_apply] using h
    rw [collectiveObj_def, sum_honest, collectiveObj_def, sum_honest]
    simp only [honestObj_def, f, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, rowVec_matrixOfRows, rowVec_ofLp_apply, WithLp.ofLp_sub,
      Pi.sub_apply, y, i0, i1, i2]
    norm_num
    nlinarith [sq_nonneg (X i0 0 - 3), h01, h02]
  have hcum_one : ∀ t : ℕ, prevCumUpdate M_H t = 1 := by
    intro t; induction t with
    | zero => simp
    | succ t ih => simp [prevCumUpdate_succ, ih, M_H]
  have hD_const : ∀ k : ℕ, weightedDegMatrix w k = weightedDegMatrix w 0 := by
    intro k; ext i j
    by_cases hij : i = j
    · subst hij; simp [weightedDeg_def, w]
    · simp [hij]
  have hA_const : ∀ k : ℕ, weightedAdjMatrix w k = weightedAdjMatrix w 0 := by
    intro k; ext i j; simp [w]
  have hLminus_const : ∀ k : ℕ, signedLaplacian w k = signedLaplacian w 0 := by
    intro k; rw [signedLaplacian_def, signedLaplacian_def, hD_const k, hA_const k]
  have hLplus_const : ∀ k : ℕ, signlessLaplacian w k = signlessLaplacian w 0 := by
    intro k; rw [signlessLaplacian_def, signlessLaplacian_def, hD_const k, hA_const k]
  have hdual3 : ∀ k : ℕ, (state k).2 3 0 = 0 := by
    intro k; induction k with
    | zero => simp [hstate_zero]
    | succ k ih =>
      rw [hstate_succ]
      simp only [step, Matrix.add_apply, signedLaplacian_def, Matrix.sub_apply,
        weightedDegMatrix_apply_eq, ne_eq, Matrix.mul_apply,
        Fin.sum_univ_four, weightedDeg_def, weightedAdjMatrix_apply, w]
      norm_num [ih]
  have hstep0 : ∀ k : ℕ, (state (k + 1)).1 0 0 =
      (1 / 6 : ℝ) * (2 * 0 - (state k).2 0 0 +
        (2 * (state k).1 0 0 + (state k).1 1 0 + (state k).1 2 0)) := fun k ↦ by
    rw [hstate_succ]
    simp only [step, Matrix.of_apply, Fin.reduceEq, ↓reduceIte, YMat, matrixOfRows_apply, y,
      Matrix.add_apply, signlessLaplacian_def, weightedDegMatrix_apply_eq,
      weightedDegMatrix_apply_ne, ne_eq, not_false_eq_true, Matrix.mul_apply,
      Fin.sum_univ_four, weightedDeg_def, weightedAdjMatrix_apply, herrMat_apply, w]
    norm_num
  have hstep1 : ∀ k : ℕ, (state (k + 1)).1 1 0 =
      (1 / 6 : ℝ) * (2 * 3 - (state k).2 1 0 +
        ((state k).1 0 0 + 2 * (state k).1 1 0 + (state k).1 2 0)) := fun k ↦ by
    rw [hstate_succ]
    simp only [step, Matrix.of_apply, Fin.reduceEq, ↓reduceIte, YMat, matrixOfRows_apply, y,
      Matrix.add_apply, signlessLaplacian_def, weightedDegMatrix_apply_eq,
      weightedDegMatrix_apply_ne, ne_eq, not_false_eq_true, Matrix.mul_apply,
      Fin.sum_univ_four, weightedDeg_def, weightedAdjMatrix_apply, herrMat_apply, w]
    norm_num
  have hstep2 : ∀ k : ℕ, (state (k + 1)).1 2 0 =
      (1 / 6 : ℝ) * (2 * 6 - (state k).2 2 0 +
        ((state k).1 0 0 + (state k).1 1 0 + 2 * (state k).1 2 0)) := fun k ↦ by
    rw [hstate_succ]
    simp only [step, Matrix.of_apply, Fin.reduceEq, ↓reduceIte, YMat, matrixOfRows_apply, y,
      Matrix.add_apply, signlessLaplacian_def, weightedDegMatrix_apply_eq,
      weightedDegMatrix_apply_ne, ne_eq, not_false_eq_true, Matrix.mul_apply,
      Fin.sum_univ_four, weightedDeg_def, weightedAdjMatrix_apply, herrMat_apply, w]
    norm_num
  have hstep3 : ∀ k : ℕ, (state (k + 1)).1 3 0 = 100 := fun k ↦ by
    rw [hstate_succ]
    simp only [step, Matrix.of_apply, ↓reduceIte, YMat, matrixOfRows_apply, y]
  refine ⟨traj, fun _ ↦ by simp [traj, errMat], ?_, ?_,
    (hasBoundedOptimalSolution_iff (honestObj f m)).mpr ⟨_, hopt_witness⟩, hf, ?_, ?_, ?_, ?_,
    fun _ ↦ by simp [M_H], ?_, fun _ ↦ Matrix.isSymm_one,
    fun t ↦ by rw [hcum_one, Matrix.mul_one, Matrix.one_mul],
    fun _ ↦ by rw [sub_self]; exact Matrix.PosSemidef.zero,
    fun t ↦ by rw [hLplus_H t, hLplus_H (t + 1), sub_self]; exact Matrix.PosSemidef.zero,
    fun _ ↦ by rw [one_smul, sub_self]; exact Matrix.PosSemidef.zero,
    ?_, hopt_witness⟩
  · rw [isNonBipartiteGraph_iff]; rintro ⟨c⟩
    have h01 : c i0 ≠ c i1 := c.valid (by simp [hG_adj, i0, i1])
    have h02 : c i0 ≠ c i2 := c.valid (by simp [hG_adj, i0, i2])
    have h12 : c i1 ≠ c i2 := c.valid (by simp [hG_adj, i1, i2])
    omega
  · rw [isHonestSubgraphConnected_iff]
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨i0⟩ }
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact (show (honestSubgraph G m).Adj a b from fun h ↦ hab (Subtype.ext h)).reachable
  · rw [isValidByzantineTrajectory_iff]
    refine ⟨fun _ ↦ rfl, fun _ i hi ↦ ?_⟩
    have hi3 : i ≠ 3 := by simpa [m] using hi
    ext r
    rw [rowVec_ofLp_apply]
    dsimp only [traj]
    rw [herrMat_apply]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hi3
  · rw [isMatrixLevelDWADMM_iff]
    refine ⟨rfl, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hgrad_f, hD_const k, hLplus_const k]
      have hrow0 : ((2 : ℝ) • (traj.primal (k + 1) - YMat) + traj.dual k +
          (2 : ℝ) • (weightedDegMatrix w 0 * traj.primal (k + 1))) 0 0 =
          (signlessLaplacian w 0 * traj.received k) 0 0 := by
        dsimp only [traj]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Fin.sum_univ_four, signlessLaplacian_def, weightedDegMatrix_apply_eq,
          weightedDegMatrix_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          weightedDeg_def, weightedAdjMatrix_apply, smul_eq_mul, YMat, matrixOfRows_apply,
          y, herrMat_apply, w]
        norm_num [hstep0 k]; ring
      have hrow1 : ((2 : ℝ) • (traj.primal (k + 1) - YMat) + traj.dual k +
          (2 : ℝ) • (weightedDegMatrix w 0 * traj.primal (k + 1))) 1 0 =
          (signlessLaplacian w 0 * traj.received k) 1 0 := by
        dsimp only [traj]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Fin.sum_univ_four, signlessLaplacian_def, weightedDegMatrix_apply_eq,
          weightedDegMatrix_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          weightedDeg_def, weightedAdjMatrix_apply, smul_eq_mul, YMat, matrixOfRows_apply,
          y, herrMat_apply, w]
        norm_num [hstep1 k]; ring
      have hrow2 : ((2 : ℝ) • (traj.primal (k + 1) - YMat) + traj.dual k +
          (2 : ℝ) • (weightedDegMatrix w 0 * traj.primal (k + 1))) 2 0 =
          (signlessLaplacian w 0 * traj.received k) 2 0 := by
        dsimp only [traj]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Fin.sum_univ_four, signlessLaplacian_def, weightedDegMatrix_apply_eq,
          weightedDegMatrix_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          weightedDeg_def, weightedAdjMatrix_apply, smul_eq_mul, YMat, matrixOfRows_apply,
          y, herrMat_apply, w]
        norm_num [hstep2 k]; ring
      have hrow3 : ((2 : ℝ) • (traj.primal (k + 1) - YMat) + traj.dual k +
          (2 : ℝ) • (weightedDegMatrix w 0 * traj.primal (k + 1))) 3 0 =
          (signlessLaplacian w 0 * traj.received k) 3 0 := by
        dsimp only [traj]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Fin.sum_univ_four, signlessLaplacian_def, weightedDegMatrix_apply_eq,
          weightedDegMatrix_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          weightedDeg_def, weightedAdjMatrix_apply, smul_eq_mul, YMat, matrixOfRows_apply,
          y, herrMat_apply, w]
        norm_num [hstep3 k, hdual3 k]
      ext i r; fin_cases r; fin_cases i
      · exact hrow0
      · exact hrow1
      · exact hrow2
      · exact hrow3
    · rw [hLminus_const k]
  · intro k _
    rw [isByzantineIsolatedAt_iff]
    intro i j hij
    rcases hij with hi | hj
    · have hi3 : i = 3 := by simpa [m] using hi
      simp [w, hi3]
    · have hj3 : j = 3 := by simpa [m] using hj
      simp [w, hj3]
  · rw [isLaplacianUpdateRule_iff]
    exact ⟨fun t ↦ by rw [hLminus_H t, hcum_one, Matrix.mul_one],
      fun t ↦ by rw [hLplus_H t, hcum_one, Matrix.mul_one]⟩
  · ext i r; simp [honestRows_apply, traj, hstate_zero]
  · intro t
    rw [hLplus_H t, one_smul]
    let H := honestSubgraph G m
    refine ⟨(H.isHermitian_signlessLapMatrix ℝ).sub Matrix.isHermitian_one, fun x ↦ ?_⟩
    have hinner : ∀ i : m.honest,
        (x.sum fun j xj ↦ star (x i) * (H.signlessLapMatrix ℝ - 1) i j * xj) =
        x i * (H.signlessLapMatrix ℝ - 1) i i0 * x i0 +
        x i * (H.signlessLapMatrix ℝ - 1) i i1 * x i1 +
        x i * (H.signlessLapMatrix ℝ - 1) i i2 * x i2 := fun i ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sum_honest]
      simp only [star_trivial]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sum_honest, hinner, hinner, hinner,
      SimpleGraph.signlessLapMatrix_def]
    simp only [Matrix.sub_apply, SimpleGraph.adjMatrix, SimpleGraph.degMatrix,
      Matrix.one_apply, hdeg_H, H, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      hG_adj, ne_eq, Subtype.mk.injEq, Fin.reduceEq, i0, i1, i2]
    norm_num
    nlinarith [sq_nonneg (x i0 + x i1 + x i2)]

end NonVacuityAndErrata

end Papers.arxiv_2508_11572
