module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdelmouamin Messilem, Guido
   Carnevale, Ruggero Carli, "Distributed Constraint-Coupled Optimization: Harnessing
   ADMM-consensus for robustness", arXiv:2502.06763, https://arxiv.org/abs/2502.06763. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope
public import PaperLib.Optimization.FirstOrder.ConvexGradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Problem Formulation and Consensus Lagrangian

Formalization of the distributed constraint-coupled optimization problem over a connected agent
network, block Euclidean spaces and projections, consensus replication, averaging, and disagreement
operators on agent-replicated Lagrange multipliers, coupling matrices and their block adjoints,
the aggregate objective and its Lipschitz gradient, the standard Lagrangian and KKT saddle-point
well-posedness, and the consensus Lagrangian saddle-point equivalence.

## Main declarations

* Network graph helpers: `neZero_of_connected`, `agentNeighbors`, `agentDegree`, `totalDegree`,
  `totalDegree_eq_two_mul_card_edges`.
* Block Euclidean spaces and projections: `LocalPrimal`, `PrimalIdx`, `PrimalSpace`,
  `ConsensusDual`, `AgentDual`, `blockProj`, `blockAssemble`, `blockProjCLM`, `blockInjectCLM`,
  `inner_primalSpace_eq_sum`, `norm_sq_primalSpace_eq_sum`.
* Consensus operators on `AgentDual N m`: `agentDualBlock`, `consensusLift`, `consensusAvg`,
  `consensusDisagree`, `consensusAvg_consensusLift`, `consensusDisagree_consensusLift`,
  `consensusAvg_consensusDisagree`, `consensusDisagree_idempotent`,
  `consensusDisagree_selfAdjoint`, `inner_consensusLift_eq`, `norm_sq_consensusLift`,
  `norm_sq_agentDual_decomp`, `consensusDisagree_eq_zero_iff`.
* Coupling matrices and block adjoints: `coupledMatrix`, `localCoupledLin`, `coupledLin`,
  `coupledLin_apply_eq_sum`, `blockProj_coupledLin_adjoint`.
* Aggregate cost and gradient: `totalCost`, `totalGrad`, `hasGradientAt_totalCost`,
  `lipschitzWith_totalGrad_of_forall`, `hasLipschitzGrad_totalCost`.
* Constrained optimization problem and standing assumptions: `primalFeasibleSet`,
  `IsProblemAssumptions`, `surjective_coupledLin_iff_rank_eq`.
* Standard Lagrangian: `stdLagrangian`, `IsStdSaddlePoint`, `existsUnique_stdSaddlePoint`,
  `isMinOn_primalFeasibleSet_of_stdSaddlePoint`, `existsUnique_primalMin`.
* Consensus Lagrangian: `consensusLagrangian`, `consensusLagrangian_eq_sum`,
  `consensusLagrangianPrimalGrad`, `consensusLagrangianDualGrad`,
  `hasGradientAt_consensusLagrangian_primal`, `hasGradientAt_consensusLagrangian_dual`,
  `IsConsensusSaddlePoint`, `isConsensusSaddlePoint_iff`, `isConsensusSaddlePoint_iff_kkt`,
  `existsUnique_consensusSaddlePoint`, `consensusSaddlePoint_eq_consensusLift`.
* Non-vacuity and sharpness witnesses: `twoAgent_problemAssumptions_witness`,
  `not_exists_consensusSaddlePoint_of_neg`.

## Source correspondence

Formalizes the problem formulation section of `main_.tex`
(connected communication graph, constraint-coupled minimization problem, strong convexity,
Lipschitz gradients, full row-rank coupling matrix, standard Lagrangian, and consensus
Lagrangian saddle-point characterization).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology PaperLib
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal Matrix

namespace Papers.arxiv_2502_06763

/-! ### Communication network helpers -/

section NetworkGraph

/-- A connected graph on `Fin N` forces `N` to be nonzero. -/
theorem neZero_of_connected {N : ℕ} {G : SimpleGraph (Fin N)} (hG : G.Connected) : NeZero N := by
  obtain ⟨i⟩ := hG.nonempty
  exact ⟨(Fin.pos i).ne'⟩

/-- Neighbor set of agent `i` in the communication graph `G`. -/
def agentNeighbors {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) :
    Finset (Fin N) :=
  G.neighborFinset i

/-- Membership characterization for `agentNeighbors`. -/
@[simp, grind =]
theorem mem_agentNeighbors_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) : j ∈ agentNeighbors G i ↔ G.Adj i j :=
  G.mem_neighborFinset i j

/-- Degree of agent `i` in the communication graph `G`. -/
def agentDegree {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) : ℕ :=
  G.degree i

/-- `agentDegree G i` equals the cardinality of `agentNeighbors G i`. -/
@[simp, grind =]
theorem agentDegree_eq_card_neighbors {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) : agentDegree G i = (agentNeighbors G i).card := rfl

/-- Sum of agent degrees across the network. -/
def totalDegree {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : ℕ :=
  ∑ i : Fin N, agentDegree G i

/-- Handshaking identity: the sum of agent degrees equals twice the number of edges. -/
theorem totalDegree_eq_two_mul_card_edges {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    totalDegree G = 2 * G.edgeFinset.card := by
  simpa [totalDegree, agentDegree] using G.sum_degrees_eq_twice_card_edges

end NetworkGraph

/-! ### Block Euclidean spaces and projections -/

section SpacesAndBlocks

/-- Local primal decision space for agent `i`. -/
abbrev LocalPrimal {N : ℕ} (n : Fin N → ℕ) (i : Fin N) : Type :=
  EuclideanSpace ℝ (Fin (n i))

/-- Dependent coordinate index type `(i, j)` for stacked primal decision vectors. -/
abbrev PrimalIdx {N : ℕ} (n : Fin N → ℕ) : Type :=
  Σ i : Fin N, Fin (n i)

/-- Stacked global primal decision space across all `N` agents. -/
abbrev PrimalSpace {N : ℕ} (n : Fin N → ℕ) : Type :=
  EuclideanSpace ℝ (PrimalIdx n)

/-- Global Lagrange multiplier space of dimension `m`. -/
abbrev ConsensusDual (m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m)

/-- Stacked agent-replicated Lagrange multiplier space of dimension `N * m`. -/
abbrev AgentDual (N m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N × Fin m)

/-- Projection of a stacked primal vector `x : PrimalSpace n` onto agent `i`'s local block. -/
def blockProj {N : ℕ} {n : Fin N → ℕ} (x : PrimalSpace n) (i : Fin N) : LocalPrimal n i :=
  WithLp.toLp 2 fun j : Fin (n i) ↦ x ⟨i, j⟩

/-- Definitional formula for `blockProj`. -/
theorem blockProj_def {N : ℕ} {n : Fin N → ℕ} (x : PrimalSpace n) (i : Fin N) :
    blockProj x i = WithLp.toLp 2 fun j : Fin (n i) ↦ x ⟨i, j⟩ := rfl

/-- Coordinate evaluation of `blockProj`. -/
@[simp, grind =]
theorem blockProj_apply {N : ℕ} {n : Fin N → ℕ} (x : PrimalSpace n) (i : Fin N)
    (j : Fin (n i)) : blockProj x i j = x ⟨i, j⟩ := rfl

/-- Column stacking of local primal vectors into `PrimalSpace n`. -/
def blockAssemble {N : ℕ} {n : Fin N → ℕ} (x : ∀ i : Fin N, LocalPrimal n i) : PrimalSpace n :=
  WithLp.toLp 2 fun p : PrimalIdx n ↦ x p.1 p.2

/-- Definitional formula for `blockAssemble`. -/
theorem blockAssemble_def {N : ℕ} {n : Fin N → ℕ} (x : ∀ i : Fin N, LocalPrimal n i) :
    blockAssemble x = WithLp.toLp 2 fun p : PrimalIdx n ↦ x p.1 p.2 := rfl

/-- Coordinate evaluation of `blockAssemble`. -/
@[simp, grind =]
theorem blockAssemble_apply {N : ℕ} {n : Fin N → ℕ} (x : ∀ i : Fin N, LocalPrimal n i)
    (p : PrimalIdx n) : blockAssemble x p = x p.1 p.2 := rfl

/-- Projecting a stacked vector onto block `i` recovers the `i`-th local vector. -/
@[simp, grind =]
theorem blockProj_blockAssemble {N : ℕ} {n : Fin N → ℕ}
    (x : ∀ i : Fin N, LocalPrimal n i) (i : Fin N) :
    blockProj (blockAssemble x) i = x i := by ext j; rfl

/-- Stacking all block projections of `x : PrimalSpace n` recovers `x`. -/
@[simp, grind =]
theorem blockAssemble_blockProj {N : ℕ} {n : Fin N → ℕ} (x : PrimalSpace n) :
    blockAssemble (blockProj x) = x := by ext ⟨i, j⟩; rfl

/-- `blockProj` sends `0` to `0`. -/
@[simp]
theorem blockProj_zero {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    blockProj (0 : PrimalSpace n) i = 0 := by ext j; rfl

/-- `blockProj` preserves addition. -/
@[simp]
theorem blockProj_add {N : ℕ} {n : Fin N → ℕ} (x y : PrimalSpace n) (i : Fin N) :
    blockProj (x + y) i = blockProj x i + blockProj y i := by ext j; rfl

/-- `blockProj` preserves subtraction. -/
@[simp]
theorem blockProj_sub {N : ℕ} {n : Fin N → ℕ} (x y : PrimalSpace n) (i : Fin N) :
    blockProj (x - y) i = blockProj x i - blockProj y i := by ext j; rfl

/-- `blockProj` preserves scalar multiplication. -/
@[simp]
theorem blockProj_smul {N : ℕ} {n : Fin N → ℕ} (c : ℝ) (x : PrimalSpace n) (i : Fin N) :
    blockProj (c • x) i = c • blockProj x i := by ext j; rfl

/-- Inner product on `PrimalSpace n` decomposes as the sum of local block inner products. -/
theorem inner_primalSpace_eq_sum {N : ℕ} {n : Fin N → ℕ} (x y : PrimalSpace n) :
    ⟪x, y⟫_ℝ = ∑ i : Fin N, ⟪blockProj x i, blockProj y i⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_sigma]
  rfl

/-- Squared norm on `PrimalSpace n` decomposes as the sum of squared local block norms. -/
theorem norm_sq_primalSpace_eq_sum {N : ℕ} {n : Fin N → ℕ} (x : PrimalSpace n) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖blockProj x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_primalSpace_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (blockProj x i)

/-- Continuous linear projection from `PrimalSpace n` onto agent `i`'s local space. -/
def blockProjCLM {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    PrimalSpace n →L[ℝ] LocalPrimal n i :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ blockProj x i
       map_add' := fun x y ↦ blockProj_add x y i
       map_smul' := fun c x ↦ blockProj_smul c x i } : PrimalSpace n →ₗ[ℝ] LocalPrimal n i)
    1
    fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_primalSpace_eq_sum x]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖blockProj x j‖) (Finset.mem_univ i)

/-- Evaluation of `blockProjCLM` agrees with `blockProj`. -/
@[simp, grind =]
theorem blockProjCLM_apply {N : ℕ} (n : Fin N → ℕ) (i : Fin N) (x : PrimalSpace n) :
    blockProjCLM n i x = blockProj x i := rfl

/-- Injection of agent `i`'s local vector into `PrimalSpace n` (zero on other blocks). -/
def blockInject {N : ℕ} (n : Fin N → ℕ) (i : Fin N) (xi : LocalPrimal n i) :
    PrimalSpace n :=
  blockAssemble fun j ↦ if h : i = j then h ▸ xi else 0

/-- Projecting `blockInject n i xi` onto block `j` yields `xi` for `j = i` and `0` otherwise. -/
theorem blockProj_blockInject {N : ℕ} (n : Fin N → ℕ) (i j : Fin N) (xi : LocalPrimal n i) :
    blockProj (blockInject n i xi) j = if h : i = j then h ▸ xi else 0 := by
  simp [blockInject]

lemma norm_blockInject_le {N : ℕ} (n : Fin N → ℕ) (i : Fin N) (xi : LocalPrimal n i) :
    ‖blockInject n i xi‖ ≤ 1 * ‖xi‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_primalSpace_eq_sum, Finset.sum_eq_single i]
  · rw [blockProj_blockInject]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro j _ hji
    rw [blockProj_blockInject, dite_eq_right fun h ↦ absurd h hji.symm, norm_zero, sq, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Continuous linear injection of agent `i`'s local vector into `PrimalSpace n`. -/
def blockInjectCLM {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    LocalPrimal n i →L[ℝ] PrimalSpace n :=
  LinearMap.mkContinuous
    ({ toFun := blockInject n i
       map_add' := fun xi yi ↦ by
         ext ⟨j, k⟩
         simp only [blockInject, blockAssemble_apply, PiLp.add_apply]
         split_ifs with h
         · subst h; rfl
         · simp
       map_smul' := fun c xi ↦ by
         ext ⟨j, k⟩
         simp only [blockInject, blockAssemble_apply, RingHom.id_apply, PiLp.smul_apply,
           smul_eq_mul]
         split_ifs with h
         · subst h; rfl
         · simp } : LocalPrimal n i →ₗ[ℝ] PrimalSpace n)
    1
    (fun xi ↦ norm_blockInject_le n i xi)

/-- Projecting `blockInjectCLM n i xi` onto the same block `i` yields `xi`. -/
@[simp, grind =]
theorem blockProj_blockInjectCLM_same {N : ℕ} (n : Fin N → ℕ) (i : Fin N)
    (xi : LocalPrimal n i) :
    blockProj (blockInjectCLM n i xi) i = xi := by
  rw [blockInjectCLM, LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [blockProj_blockInject]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Projecting `blockInjectCLM n i xi` onto a distinct block `j ≠ i` yields `0`. -/
@[simp, grind =]
theorem blockProj_blockInjectCLM_ne {N : ℕ} (n : Fin N → ℕ) {i j : Fin N} (hij : j ≠ i)
    (xi : LocalPrimal n i) :
    blockProj (blockInjectCLM n i xi) j = 0 := by
  rw [blockInjectCLM, LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [blockProj_blockInject, dite_eq_right fun h ↦ absurd h hij.symm]

/-- Norm preservation of `blockInjectCLM`. -/
theorem norm_blockInjectCLM {N : ℕ} (n : Fin N → ℕ) (i : Fin N) (xi : LocalPrimal n i) :
    ‖blockInjectCLM n i xi‖ = ‖xi‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_primalSpace_eq_sum, Finset.sum_eq_single i]
  · rw [blockProj_blockInjectCLM_same]
  · intro j _ hji
    rw [blockProj_blockInjectCLM_ne n hji, norm_zero, sq, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Decomposition of any stacked primal vector into the sum of its block injections. -/
@[simp]
theorem sum_blockInjectCLM_blockProj {N : ℕ} (n : Fin N → ℕ) (x : PrimalSpace n) :
    ∑ i : Fin N, blockInjectCLM n i (blockProj x i) = x := by
  ext ⟨j, k⟩
  have hproj : ∀ y : PrimalSpace n, y ⟨j, k⟩ = blockProjCLM n j y k := fun _ ↦ rfl
  rw [hproj, map_sum]
  simp only [blockProjCLM_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [blockProj_blockInjectCLM_ne n hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Inner product with an injected local block equals the local inner product with the
corresponding block projection. -/
theorem inner_blockInjectCLM_left {N : ℕ} (n : Fin N → ℕ) (i : Fin N)
    (xi : LocalPrimal n i) (y : PrimalSpace n) :
    ⟪blockInjectCLM n i xi, y⟫_ℝ = ⟪xi, blockProj y i⟫_ℝ := by
  rw [inner_primalSpace_eq_sum, Finset.sum_eq_single i]
  · rw [blockProj_blockInjectCLM_same]
  · intro j _ hji
    rw [blockProj_blockInjectCLM_ne n hji, inner_zero_left]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Symmetric inner product identity for `blockInjectCLM`. -/
theorem inner_blockInjectCLM_right {N : ℕ} (n : Fin N → ℕ) (i : Fin N)
    (x : PrimalSpace n) (yi : LocalPrimal n i) :
    ⟪x, blockInjectCLM n i yi⟫_ℝ = ⟪blockProj x i, yi⟫_ℝ := by
  rw [real_inner_comm, inner_blockInjectCLM_left, real_inner_comm]

/-- The Hilbert-space adjoint of `blockProjCLM n i` is `blockInjectCLM n i`. -/
theorem adjoint_blockProjCLM {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    (blockProjCLM n i).adjoint = blockInjectCLM n i := by
  ext1 xi
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, blockProjCLM_apply, inner_blockInjectCLM_left]

end SpacesAndBlocks

/-! ### Consensus replication, averaging, and disagreement projector -/

section ConsensusOperators

/-- Local agent block `lam_i : ConsensusDual m` extracted from `lam : AgentDual N m`. -/
def agentDualBlock {N m : ℕ} (lam : AgentDual N m) (i : Fin N) : ConsensusDual m :=
  WithLp.toLp 2 fun k : Fin m ↦ lam (i, k)

/-- Coordinate evaluation of `agentDualBlock`. -/
@[simp, grind =]
theorem agentDualBlock_apply {N m : ℕ} (lam : AgentDual N m) (i : Fin N) (k : Fin m) :
    agentDualBlock lam i k = lam (i, k) := rfl

/-- Underlying linear map for `consensusLift`. -/
def consensusLiftLM (N m : ℕ) : ConsensusDual m →ₗ[ℝ] AgentDual N m where
  toFun := fun lamBar ↦ WithLp.toLp 2 fun p : Fin N × Fin m ↦ lamBar p.2
  map_add' := fun u v ↦ by ext ⟨i, k⟩; rfl
  map_smul' := fun c u ↦ by ext ⟨i, k⟩; rfl

/-- Norm bound for `consensusLiftLM`. -/
theorem norm_consensusLiftLM_le (N m : ℕ) (lamBar : ConsensusDual m) :
    ‖consensusLiftLM N m lamBar‖ ≤ (N : ℝ) * ‖lamBar‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type]
  change ∑ _ : Fin N, ∑ k : Fin m, (lamBar k) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ k : Fin m, (lamBar k) ^ 2
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    rcases eq_or_ne N 0 with rfl | h0
    · simp
    · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      nlinarith
  exact mul_le_mul_of_nonneg_right hN (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Consensus replication operator `(1_N ⊗ I_m)` lifting `lamBar : ConsensusDual m` to
`AgentDual N m` by copying `lamBar` across all `N` agents. -/
def consensusLift (N m : ℕ) : ConsensusDual m →L[ℝ] AgentDual N m :=
  (consensusLiftLM N m).mkContinuous (N : ℝ) (norm_consensusLiftLM_le N m)

/-- Coordinate evaluation of `consensusLift`. -/
@[simp, grind =]
theorem consensusLift_apply (N m : ℕ) (lamBar : ConsensusDual m) (p : Fin N × Fin m) :
    consensusLift N m lamBar p = lamBar p.2 := rfl

/-- Local block evaluation of `consensusLift`. -/
@[simp, grind =]
theorem agentDualBlock_consensusLift (N m : ℕ) (lamBar : ConsensusDual m) (i : Fin N) :
    agentDualBlock (consensusLift N m lamBar) i = lamBar := by
  ext k; rfl

/-- Squared norm of `consensusLift N m lamBar` equals `N * ‖lamBar‖ ^ 2`. -/
theorem norm_sq_consensusLift (N m : ℕ) (lamBar : ConsensusDual m) :
    ‖consensusLift N m lamBar‖ ^ 2 = (N : ℝ) * ‖lamBar‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Underlying linear map for `consensusAvg`. -/
def consensusAvgLM (N m : ℕ) : AgentDual N m →ₗ[ℝ] ConsensusDual m where
  toFun := fun lam ↦ WithLp.toLp 2 fun k : Fin m ↦ (1 / (N : ℝ)) * ∑ i : Fin N, lam (i, k)
  map_add' := fun u v ↦ by ext k; simp [Finset.sum_add_distrib, mul_add]
  map_smul' := fun c u ↦ by
    ext k
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]; ring

/-- Norm bound for `consensusAvgLM`. -/
theorem norm_consensusAvgLM_le (N m : ℕ) (lam : AgentDual N m) :
    ‖consensusAvgLM N m lam‖ ≤ 1 * ‖lam‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    Finset.sum_comm]
  change ∑ k : Fin m, ((1 / (N : ℝ)) * ∑ i : Fin N, lam (i, k)) ^ 2 ≤
    ∑ k : Fin m, ∑ i : Fin N, (lam (i, k)) ^ 2
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hcs : ((1 / (N : ℝ)) * ∑ i : Fin N, lam (i, k)) ^ 2 ≤
        (1 / (N : ℝ)) * ∑ i : Fin N, (lam (i, k)) ^ 2 := by
      simpa [Finset.mul_sum] using
        (Real.pow_arith_mean_le_arith_mean_pow_of_even (Finset.univ : Finset (Fin N))
          (fun _ ↦ 1 / (N : ℝ)) (fun i ↦ lam (i, k))
          (fun _ _ ↦ by positivity) (by simp [hNne]) even_two)
    have h1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀
      (by exact_mod_cast Nat.pos_of_ne_zero hN) (Nat.cast_nonneg N)
    exact hcs.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1)

/-- Consensus averaging operator mapping `lam : AgentDual N m` to the agent average
`k ↦ (1 / N) * ∑ i, lam (i, k)`. -/
def consensusAvg (N m : ℕ) : AgentDual N m →L[ℝ] ConsensusDual m :=
  (consensusAvgLM N m).mkContinuous 1 (norm_consensusAvgLM_le N m)

/-- Coordinate evaluation of `consensusAvg`. -/
@[simp, grind =]
theorem consensusAvg_apply (N m : ℕ) (lam : AgentDual N m) (k : Fin m) :
    consensusAvg N m lam k = (1 / (N : ℝ)) * ∑ i : Fin N, lam (i, k) := rfl

/-- Orthogonal disagreement projector `I - (1 / N) 1_N 1_N^T` on `AgentDual N m`. -/
def consensusDisagree (N m : ℕ) : AgentDual N m →L[ℝ] AgentDual N m :=
  ContinuousLinearMap.id ℝ (AgentDual N m) - consensusLift N m ∘L consensusAvg N m

/-- Definitional formula for `consensusDisagree`. -/
theorem consensusDisagree_def (N m : ℕ) :
    consensusDisagree N m =
      ContinuousLinearMap.id ℝ (AgentDual N m) - consensusLift N m ∘L consensusAvg N m := rfl

/-- Action of `consensusDisagree` on `lam : AgentDual N m`. -/
theorem consensusDisagree_apply (N m : ℕ) (lam : AgentDual N m) :
    consensusDisagree N m lam = lam - consensusLift N m (consensusAvg N m lam) := rfl

/-- Averaging a replicated consensus vector recovers it when `N ≠ 0`. -/
@[simp, grind =]
theorem consensusAvg_consensusLift (N m : ℕ) [NeZero N] (lamBar : ConsensusDual m) :
    consensusAvg N m (consensusLift N m lamBar) = lamBar := by
  ext k
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN]

/-- The disagreement projector annihilates replicated consensus vectors. -/
@[simp, grind =]
theorem consensusDisagree_consensusLift (N m : ℕ) (lamBar : ConsensusDual m) :
    consensusDisagree N m (consensusLift N m lamBar) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext ⟨i, _⟩; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩; simp [consensusDisagree_apply]

/-- The consensus average of any disagreement component vanishes. -/
@[simp, grind =]
theorem consensusAvg_consensusDisagree (N m : ℕ) (lam : AgentDual N m) :
    consensusAvg N m (consensusDisagree N m lam) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext k; simp
  · have : NeZero N := ⟨hN⟩
    rw [consensusDisagree_apply, map_sub, consensusAvg_consensusLift, sub_self]

/-- `consensusDisagree N m` is idempotent. -/
@[simp, grind =]
theorem consensusDisagree_idempotent (N m : ℕ) (lam : AgentDual N m) :
    consensusDisagree N m (consensusDisagree N m lam) = consensusDisagree N m lam := by
  rw [consensusDisagree_apply, consensusAvg_consensusDisagree, map_zero, sub_zero]

/-- Operator composition form of idempotency of `consensusDisagree N m`. -/
theorem consensusDisagree_comp_self (N m : ℕ) :
    consensusDisagree N m ∘L consensusDisagree N m = consensusDisagree N m := by
  ext1 lam; exact consensusDisagree_idempotent N m lam

/-- Inner product with `consensusLift N m lamBar` equals `N` times the inner product with
`consensusAvg N m lam`. -/
theorem inner_consensusLift_eq (N m : ℕ) (lamBar : ConsensusDual m) (lam : AgentDual N m) :
    ⟪consensusLift N m lamBar, lam⟫_ℝ = (N : ℝ) * ⟪lamBar, consensusAvg N m lam⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, consensusLift_apply,
    consensusAvg_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul]; field_simp [hNne]

/-- Right-hand inner product identity for `consensusLift`. -/
theorem inner_consensusLift_right (N m : ℕ) (lam : AgentDual N m) (lamBar : ConsensusDual m) :
    ⟪lam, consensusLift N m lamBar⟫_ℝ = (N : ℝ) * ⟪consensusAvg N m lam, lamBar⟫_ℝ := by
  rw [real_inner_comm, inner_consensusLift_eq, real_inner_comm lamBar]

/-- `consensusDisagree N m` is symmetric with respect to the Hilbert-space inner product. -/
theorem consensusDisagree_selfAdjoint (N m : ℕ) (lam₁ lam₂ : AgentDual N m) :
    ⟪consensusDisagree N m lam₁, lam₂⟫_ℝ = ⟪lam₁, consensusDisagree N m lam₂⟫_ℝ := by
  simp only [consensusDisagree_apply, inner_sub_left, inner_sub_right]
  rw [inner_consensusLift_eq, inner_consensusLift_right]

/-- `consensusDisagree N m` is a self-adjoint operator on `AgentDual N m`. -/
theorem isSelfAdjoint_consensusDisagree (N m : ℕ) :
    IsSelfAdjoint (consensusDisagree N m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext1 lam₂
  refine ext_inner_left ℝ fun lam₁ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, consensusDisagree_selfAdjoint]

/-- Orthogonality of the consensus and disagreement subspaces in `AgentDual N m`. -/
theorem inner_consensusLift_consensusDisagree (N m : ℕ) (lamBar : ConsensusDual m)
    (lam : AgentDual N m) :
    ⟪consensusLift N m lamBar, consensusDisagree N m lam⟫_ℝ = 0 := by
  rw [inner_consensusLift_eq, consensusAvg_consensusDisagree, inner_zero_right, mul_zero]

/-- Quadratic form of the disagreement projector equals the squared norm of the disagreement
component: `⟪lam, consensusDisagree N m lam⟫_ℝ = ‖consensusDisagree N m lam‖ ^ 2`. -/
theorem inner_self_consensusDisagree (N m : ℕ) (lam : AgentDual N m) :
    ⟪lam, consensusDisagree N m lam⟫_ℝ = ‖consensusDisagree N m lam‖ ^ 2 := by
  have hdecomp : lam = consensusLift N m (consensusAvg N m lam) + consensusDisagree N m lam := by
    simp [consensusDisagree_apply]
  nth_rw 1 [hdecomp]
  rw [inner_add_left, inner_consensusLift_consensusDisagree, zero_add,
    real_inner_self_eq_norm_sq]

/-- Orthogonal Pythagorean decomposition of squared norm on `AgentDual N m` into consensus and
disagreement components. -/
theorem norm_sq_agentDual_decomp (N m : ℕ) (lam : AgentDual N m) :
    ‖lam‖ ^ 2 = (N : ℝ) * ‖consensusAvg N m lam‖ ^ 2 + ‖consensusDisagree N m lam‖ ^ 2 := by
  have hdecomp : lam = consensusLift N m (consensusAvg N m lam) + consensusDisagree N m lam := by
    simp [consensusDisagree_apply]
  have h0 : ⟪consensusDisagree N m lam, consensusLift N m (consensusAvg N m lam)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_consensusLift_consensusDisagree]
  conv_lhs => rw [← real_inner_self_eq_norm_sq, hdecomp]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_consensusLift_consensusDisagree, h0, add_zero, zero_add, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_sq_consensusLift]

/-- Vanishing disagreement is equivalent to `lam` being a replicated consensus vector. -/
theorem consensusDisagree_eq_zero_iff (N m : ℕ) (lam : AgentDual N m) :
    consensusDisagree N m lam = 0 ↔
      ∃ lamBar : ConsensusDual m, lam = consensusLift N m lamBar := by
  refine ⟨fun h ↦ ⟨consensusAvg N m lam, ?_⟩, ?_⟩
  · rw [consensusDisagree_apply, sub_eq_zero] at h; exact h
  · rintro ⟨lamBar, rfl⟩; exact consensusDisagree_consensusLift N m lamBar

/-- Vanishing disagreement is equivalent to `lam = consensusLift N m (consensusAvg N m lam)`. -/
theorem consensusDisagree_eq_zero_iff_eq_avg (N m : ℕ) (lam : AgentDual N m) :
    consensusDisagree N m lam = 0 ↔ lam = consensusLift N m (consensusAvg N m lam) := by
  rw [consensusDisagree_apply, sub_eq_zero]

/-- Vanishing disagreement is equivalent to all agents holding identical multiplier vectors. -/
theorem consensusDisagree_eq_zero_iff_forall_eq (N m : ℕ) (lam : AgentDual N m) :
    consensusDisagree N m lam = 0 ↔
      ∀ i j : Fin N, ∀ k : Fin m, lam (i, k) = lam (j, k) := by
  rw [consensusDisagree_eq_zero_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨lamBar, hlam⟩ i j k; rw [hlam]; simp
  · rcases eq_or_ne N 0 with rfl | hN
    · refine ⟨0, ?_⟩; ext ⟨i, _⟩; exact Fin.elim0 i
    · let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
      refine ⟨agentDualBlock lam i₀, ?_⟩; ext ⟨i, k⟩; simp [h i i₀ k]

end ConsensusOperators

/-! ### Coupling matrices and block adjoints -/

section CouplingMatrices

/-- Horizontal block concatenation `A = [A_1 ... A_N] ∈ ℝ^{m × n}` of local coupling
matrices. -/
def coupledMatrix {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ) :
    Matrix (Fin m) (PrimalIdx n) ℝ :=
  Matrix.of fun k p ↦ A_loc p.1 k p.2

/-- Entry evaluation of `coupledMatrix`. -/
@[simp, grind =]
theorem coupledMatrix_apply {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (k : Fin m) (p : PrimalIdx n) :
    coupledMatrix A_loc k p = A_loc p.1 k p.2 := rfl

/-- Continuous linear map induced by a local coupling matrix `A_i : Matrix (Fin m) (Fin n_i) ℝ`. -/
def localCoupledLin {m ni : ℕ} (Ai : Matrix (Fin m) (Fin ni) ℝ) :
    EuclideanSpace ℝ (Fin ni) →L[ℝ] ConsensusDual m :=
  (Matrix.toEuclideanLin Ai).toContinuousLinearMap

/-- Coordinate evaluation of `localCoupledLin`. -/
@[simp, grind =]
theorem localCoupledLin_apply {m ni : ℕ} (Ai : Matrix (Fin m) (Fin ni) ℝ)
    (xi : EuclideanSpace ℝ (Fin ni)) (k : Fin m) :
    localCoupledLin Ai xi k = ∑ j : Fin ni, Ai k j * xi j := by
  simp [localCoupledLin, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Continuous linear map induced by the global coupling matrix `A = [A_1 ... A_N]`. -/
def coupledLin {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ) :
    PrimalSpace n →L[ℝ] ConsensusDual m :=
  (Matrix.toEuclideanLin (coupledMatrix A_loc)).toContinuousLinearMap

/-- Coordinate evaluation of `coupledLin`. -/
@[simp, grind =]
theorem coupledLin_apply {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (x : PrimalSpace n) (k : Fin m) :
    coupledLin A_loc x k = ∑ p : PrimalIdx n, coupledMatrix A_loc k p * x p := by
  simp [coupledLin, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Block sum decomposition `A x = ∑ i, A_i x_i` of the global coupling operator. -/
theorem coupledLin_apply_eq_sum {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ) (x : PrimalSpace n) :
    coupledLin A_loc x = ∑ i : Fin N, localCoupledLin (A_loc i) (blockProj x i) := by
  ext k
  have heval : ∀ v : ConsensusDual m, v k = EuclideanSpace.proj k v := fun _ ↦ rfl
  simp_rw [heval]; rw [map_sum]
  change coupledLin A_loc x k = ∑ i : Fin N, localCoupledLin (A_loc i) (blockProj x i) k
  rw [coupledLin_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [localCoupledLin_apply]

/-- The `i`-th local block of the Hilbert-space adjoint `(coupledLin A_loc).adjoint lamBar`
equals `(localCoupledLin (A_loc i)).adjoint lamBar`. -/
theorem blockProj_coupledLin_adjoint {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (lamBar : ConsensusDual m) (i : Fin N) :
    blockProj ((coupledLin A_loc).adjoint lamBar) i =
      (localCoupledLin (A_loc i)).adjoint lamBar := by
  refine ext_inner_left ℝ fun xi ↦ ?_
  rw [← inner_blockInjectCLM_left, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, coupledLin_apply_eq_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [blockProj_blockInjectCLM_same]
  · intro j _ hji; rw [blockProj_blockInjectCLM_ne n hji, map_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The Hilbert-space adjoint of `localCoupledLin Ai` is induced by the transpose matrix `Aiᵀ`. -/
theorem localCoupledLin_adjoint_eq_transpose {m ni : ℕ} (Ai : Matrix (Fin m) (Fin ni) ℝ) :
    (localCoupledLin Ai).adjoint = localCoupledLin Aiᵀ := by
  ext1 lamBar
  refine ext_inner_left ℝ fun xi ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, localCoupledLin_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

end CouplingMatrices

/-! ### Aggregate cost and gradient -/

section AggregateCost

/-- Aggregate network cost `f(x) = ∑ i, f_i(x_i)` over all `N` agents. -/
def totalCost {N : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ) (x : PrimalSpace n) : ℝ :=
  ∑ i : Fin N, f_loc i (blockProj x i)

/-- Definitional formula for `totalCost`. -/
theorem totalCost_def {N : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ) (x : PrimalSpace n) :
    totalCost f_loc x = ∑ i : Fin N, f_loc i (blockProj x i) := rfl

/-- Stacked aggregate gradient `∇f(x) = col(∇f_1(x_1), ..., ∇f_N(x_N))`. -/
def totalGrad {N : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ) (x : PrimalSpace n) : PrimalSpace n :=
  blockAssemble fun i ↦ gradient (f_loc i) (blockProj x i)

/-- Definitional formula for `totalGrad`. -/
theorem totalGrad_def {N : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ) (x : PrimalSpace n) :
    totalGrad f_loc x = blockAssemble fun i ↦ gradient (f_loc i) (blockProj x i) := rfl

/-- Local block evaluation of `totalGrad`. -/
@[simp, grind =]
theorem blockProj_totalGrad {N : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ) (x : PrimalSpace n) (i : Fin N) :
    blockProj (totalGrad f_loc x) i = gradient (f_loc i) (blockProj x i) := by
  simp [totalGrad_def]

/-- When each local cost `f_i` is differentiable, `totalCost f_loc` has Hilbert-space gradient
`totalGrad f_loc x` at every `x : PrimalSpace n`. -/
theorem hasGradientAt_totalCost {N : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    (hf : ∀ i : Fin N, Differentiable ℝ (f_loc i)) (x : PrimalSpace n) :
    HasGradientAt (totalCost f_loc) (totalGrad f_loc x) x := by
  have hterm : ∀ i : Fin N, HasFDerivAt (fun z : PrimalSpace n ↦ f_loc i (blockProj z i))
      ((innerSL ℝ (gradient (f_loc i) (blockProj x i))).comp (blockProjCLM n i)) x := fun i ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i (blockProj x i)).hasGradientAt).comp x
      (blockProjCLM n i).hasFDerivAt
  have hsum : HasFDerivAt (totalCost f_loc)
      (∑ i : Fin N, (innerSL ℝ (gradient (f_loc i) (blockProj x i))).comp (blockProjCLM n i))
      x := by
    convert HasFDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
      (A := fun i (z : PrimalSpace n) ↦ f_loc i (blockProj z i)) fun i _ ↦ hterm i using 1
    ext z; simp [totalCost_def]
  have hclm : (∑ i : Fin N,
      (innerSL ℝ (gradient (f_loc i) (blockProj x i))).comp (blockProjCLM n i)) =
      innerSL ℝ (totalGrad f_loc x) := by
    ext v
    simp only [sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, blockProjCLM_apply]
    rw [inner_primalSpace_eq_sum (totalGrad f_loc x) v]
    simp
  rw [hclm] at hsum
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsum

/-- Global differentiability of `totalCost f_loc` when each local cost `f_i` is differentiable. -/
theorem differentiable_totalCost {N : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    (hf : ∀ i : Fin N, Differentiable ℝ (f_loc i)) :
    Differentiable ℝ (totalCost f_loc) :=
  fun x ↦ (hasGradientAt_totalCost hf x).differentiableAt

/-- If every local gradient `gradient (f_loc i)` is `c`-Lipschitz, then `totalGrad f_loc` is
globally `c`-Lipschitz on `PrimalSpace n`. -/
theorem lipschitzWith_totalGrad_of_forall {N : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ} {c : ℝ≥0}
    (hc : ∀ i : Fin N, LipschitzWith c (gradient (f_loc i))) :
    LipschitzWith c (totalGrad f_loc) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c.2 (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_sq_primalSpace_eq_sum (totalGrad f_loc x - totalGrad f_loc y),
    norm_sq_primalSpace_eq_sum (x - y), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖gradient (f_loc i) (blockProj x i) - gradient (f_loc i) (blockProj y i)‖ ≤
      (c : ℝ) * ‖blockProj x i - blockProj y i‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hc i).dist_le_mul (blockProj x i) (blockProj y i)
  rw [blockProj_sub, blockProj_sub, blockProj_totalGrad, blockProj_totalGrad, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c.2 (norm_nonneg _))).mpr hi

/-- Global `c`-smoothness (`TauCeti.HasLipschitzGrad`) of `totalCost f_loc` when each local cost is
differentiable with `c`-Lipschitz gradient. -/
theorem hasLipschitzGrad_totalCost {N : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hf : ∀ i : Fin N, Differentiable ℝ (f_loc i))
    (hc : ∀ i : Fin N, LipschitzWith ⟨c, hc0⟩ (gradient (f_loc i))) :
    TauCeti.HasLipschitzGrad c (totalCost f_loc) (totalGrad f_loc) :=
  ⟨hc0,
   fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_totalCost hf x),
   fun x y ↦ (lipschitzWith_totalGrad_of_forall hc).dist_le_mul x y⟩

end AggregateCost

/-! ### Constrained optimization problem and standing assumptions -/

section ProblemFormulation

/-- Affine feasible set `{x : PrimalSpace n | coupledLin A_loc x = b}` of the coupled equality
constraint `∑ i, A_i x_i = b`. -/
def primalFeasibleSet {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ) (b : ConsensusDual m) :
    Set (PrimalSpace n) :=
  {x | coupledLin A_loc x = b}

/-- Membership characterization for `primalFeasibleSet`. -/
@[simp, grind =]
theorem mem_primalFeasibleSet_iff {N m : ℕ} {n : Fin N → ℕ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ} {b : ConsensusDual m}
    {x : PrimalSpace n} :
    x ∈ primalFeasibleSet A_loc b ↔ coupledLin A_loc x = b := Iff.rfl

/-- Standing problem assumptions: local differentiability, global `μ`-strong convexity of the
aggregate cost `totalCost f_loc` (`0 < μ`), global `c`-Lipschitz continuity of each local gradient
(`0 < c`), and surjectivity (full row rank) of the coupled linear constraint `coupledLin A_loc`. -/
structure IsProblemAssumptions {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ) : Prop where
  differentiable : ∀ i : Fin N, Differentiable ℝ (f_loc i)
  strongConvex : ∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (totalCost f_loc)
  lipschitzGrad : ∃ c : ℝ, ∃ hc : 0 < c,
    ∀ i : Fin N, LipschitzWith ⟨c, hc.le⟩ (gradient (f_loc i))
  surjective : Function.Surjective (coupledLin A_loc)

/-- Characterization of `IsProblemAssumptions`. -/
theorem isProblemAssumptions_iff {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ) :
    IsProblemAssumptions f_loc A_loc ↔
      (∀ i : Fin N, Differentiable ℝ (f_loc i)) ∧
      (∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (totalCost f_loc)) ∧
      (∃ c : ℝ, ∃ hc : 0 < c, ∀ i : Fin N, LipschitzWith ⟨c, hc.le⟩ (gradient (f_loc i))) ∧
      Function.Surjective (coupledLin A_loc) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Surjectivity of the coupled linear constraint map `coupledLin A_loc` is equivalent to the
global coupling matrix `coupledMatrix A_loc` having full row rank `m`. -/
theorem surjective_coupledLin_iff_rank_eq {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ) :
    Function.Surjective (coupledLin A_loc) ↔ (coupledMatrix A_loc).rank = m := by
  let T : PrimalSpace n →ₗ[ℝ] ConsensusDual m := Matrix.toEuclideanLin (coupledMatrix A_loc)
  have hsurj : Function.Surjective (coupledLin A_loc) ↔ LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.symm
  have htop : LinearMap.range T = ⊤ ↔
      Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (ConsensusDual m) :=
    ⟨fun h ↦ by rw [h, finrank_top], fun h ↦ Submodule.eq_top_of_finrank_eq h⟩
  have hrank : (coupledMatrix A_loc).rank = Module.finrank ℝ (LinearMap.range T) :=
    (coupledMatrix A_loc).rank_eq_finrank_range_toLin
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (PrimalIdx n) ℝ).toBasis
  rw [hsurj, htop, hrank, finrank_euclideanSpace_fin]

end ProblemFormulation

/-! ### Standard Lagrangian and KKT saddle-point well-posedness -/

section StandardLagrangian

/-- Standard Lagrangian `L(x, lamBar) = ∑ i, f_i(x_i) + ⟪lamBar, A x - b⟫_ℝ` for the
constraint-coupled minimization problem. -/
def stdLagrangian {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (x : PrimalSpace n) (lamBar : ConsensusDual m) : ℝ :=
  totalCost f_loc x + ⟪lamBar, coupledLin A_loc x - b⟫_ℝ

/-- Definitional formula for `stdLagrangian`. -/
theorem stdLagrangian_def {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (x : PrimalSpace n) (lamBar : ConsensusDual m) :
    stdLagrangian f_loc A_loc b x lamBar =
      totalCost f_loc x + ⟪lamBar, coupledLin A_loc x - b⟫_ℝ := rfl

/-- Bridge between `stdLagrangian` and `Optimization.eqLagrangian` via multiplier sign
reversal `lamBar ↦ -lamBar`. -/
theorem stdLagrangian_eq_eqLagrangian {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (x : PrimalSpace n) (lamBar : ConsensusDual m) :
    stdLagrangian f_loc A_loc b x lamBar =
      Optimization.eqLagrangian (totalCost f_loc) (coupledLin A_loc) b x (-lamBar) := by
  simp [stdLagrangian_def, Optimization.eqLagrangian_def, sub_eq_add_neg]

/-- Global saddle-point condition for the standard Lagrangian: `x` minimizes
`x' ↦ stdLagrangian f_loc A_loc b x' lamBar` and `lamBar` maximizes
`lamBar' ↦ stdLagrangian f_loc A_loc b x lamBar'`. -/
def IsStdSaddlePoint {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (x : PrimalSpace n) (lamBar : ConsensusDual m) : Prop :=
  (∀ x' : PrimalSpace n,
    stdLagrangian f_loc A_loc b x lamBar ≤ stdLagrangian f_loc A_loc b x' lamBar) ∧
  (∀ lamBar' : ConsensusDual m,
    stdLagrangian f_loc A_loc b x lamBar' ≤ stdLagrangian f_loc A_loc b x lamBar)

/-- Definitional formula for `IsStdSaddlePoint`. -/
theorem isStdSaddlePoint_def {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (x : PrimalSpace n) (lamBar : ConsensusDual m) :
    IsStdSaddlePoint f_loc A_loc b x lamBar =
      ((∀ x' : PrimalSpace n,
        stdLagrangian f_loc A_loc b x lamBar ≤ stdLagrangian f_loc A_loc b x' lamBar) ∧
      (∀ lamBar' : ConsensusDual m,
        stdLagrangian f_loc A_loc b x lamBar' ≤ stdLagrangian f_loc A_loc b x lamBar)) := rfl

/-- Characterization of `IsStdSaddlePoint` in terms of `Optimization.IsEqSaddlePoint`. -/
theorem isStdSaddlePoint_iff_isEqSaddlePoint {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (x : PrimalSpace n) (lamBar : ConsensusDual m) :
    IsStdSaddlePoint f_loc A_loc b x lamBar ↔
      Optimization.IsEqSaddlePoint (totalCost f_loc) (coupledLin A_loc) b x (-lamBar) := by
  rw [isStdSaddlePoint_def, Optimization.isEqSaddlePoint_def]
  simp_rw [stdLagrangian_eq_eqLagrangian]
  refine and_congr_right fun _ ↦ ⟨fun h lam' ↦ ?_, fun h lamBar' ↦ h (-lamBar')⟩
  simpa using h (-lam')

/-- KKT characterization of `IsStdSaddlePoint` under convexity and differentiability: `(x, lamBar)`
is a saddle point of `stdLagrangian` if and only if `totalGrad f_loc x + A^T lamBar = 0` and
`A x = b`. -/
theorem isStdSaddlePoint_iff_kkt {N m : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hf_conv : ConvexOn ℝ Set.univ (totalCost f_loc))
    (hf_diff : ∀ i : Fin N, Differentiable ℝ (f_loc i))
    (b : ConsensusDual m) (x : PrimalSpace n) (lamBar : ConsensusDual m) :
    IsStdSaddlePoint f_loc A_loc b x lamBar ↔
      totalGrad f_loc x + (coupledLin A_loc).adjoint lamBar = 0 ∧ coupledLin A_loc x = b := by
  rw [isStdSaddlePoint_iff_isEqSaddlePoint]
  have hg : ∀ z : PrimalSpace n, HasFDerivAt (totalCost f_loc) (innerSL ℝ (totalGrad f_loc z)) z :=
    fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_totalCost hf_diff z)
  rw [Optimization.isEqSaddlePoint_iff_isEqKKTPoint hf_conv hg x (-lamBar),
    Optimization.isEqKKTPoint_iff]
  refine and_congr_left fun _ ↦ ?_
  have hstat : (∀ v : PrimalSpace n,
      ⟪totalGrad f_loc x, v⟫_ℝ - ⟪-lamBar, coupledLin A_loc v⟫_ℝ = 0) ↔
      ∀ v : PrimalSpace n, ⟪totalGrad f_loc x + (coupledLin A_loc).adjoint lamBar, v⟫_ℝ = 0 := by
    refine forall_congr' fun v ↦ ?_
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_neg_left, sub_neg_eq_add]
  rw [hstat]
  exact ⟨fun h ↦ ext_inner_right ℝ fun v ↦ by simpa using h v, fun h v ↦ by simp [h]⟩

/-- Any standard Lagrangian saddle point yields a primal feasible constrained minimizer of
`totalCost f_loc` on `primalFeasibleSet A_loc b`. -/
theorem isMinOn_primalFeasibleSet_of_stdSaddlePoint {N m : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hf_conv : ConvexOn ℝ Set.univ (totalCost f_loc))
    (hf_diff : ∀ i : Fin N, Differentiable ℝ (f_loc i))
    {b : ConsensusDual m} {x : PrimalSpace n} {lamBar : ConsensusDual m}
    (hsaddle : IsStdSaddlePoint f_loc A_loc b x lamBar) :
    x ∈ primalFeasibleSet A_loc b ∧
      IsMinOn (totalCost f_loc) (primalFeasibleSet A_loc b) x := by
  have hg : ∀ z : PrimalSpace n, HasFDerivAt (totalCost f_loc) (innerSL ℝ (totalGrad f_loc z)) z :=
    fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_totalCost hf_diff z)
  have hkkt : Optimization.IsEqKKTPoint (totalGrad f_loc) (coupledLin A_loc) b x (-lamBar) :=
    (Optimization.isEqSaddlePoint_iff_isEqKKTPoint hf_conv hg x (-lamBar)).1
      ((isStdSaddlePoint_iff_isEqSaddlePoint f_loc A_loc b x lamBar).1 hsaddle)
  exact Optimization.isMinOn_eqFeasibleSet_of_isEqKKTPoint hf_conv hg hkkt

/-- Under the standing problem assumptions, the standard Lagrangian admits a unique saddle point
`(xStar, lamStar) : PrimalSpace n × ConsensusDual m`. -/
theorem existsUnique_stdSaddlePoint {N m : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc) (b : ConsensusDual m) :
    ∃! p : PrimalSpace n × ConsensusDual m, IsStdSaddlePoint f_loc A_loc b p.1 p.2 := by
  obtain ⟨μ, hμ, hconv⟩ := hAssump.strongConvex
  have hg : ∀ z : PrimalSpace n, HasFDerivAt (totalCost f_loc) (innerSL ℝ (totalGrad f_loc z)) z :=
    fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_totalCost hAssump.differentiable z)
  obtain ⟨⟨xStar, negLamStar⟩, hp, huniq⟩ :=
    Optimization.existsUnique_isEqSaddlePoint hμ hconv hg hAssump.surjective b
  refine ⟨(xStar, -negLamStar), ?_, fun ⟨x', lamBar'⟩ h' ↦ ?_⟩
  · dsimp only; rw [isStdSaddlePoint_iff_isEqSaddlePoint, neg_neg]; exact hp
  · dsimp only at h'
    have hEq : (x', -lamBar') = (xStar, negLamStar) :=
      huniq (x', -lamBar') ((isStdSaddlePoint_iff_isEqSaddlePoint f_loc A_loc b x' lamBar').1 h')
    rcases Prod.ext_iff.1 hEq with ⟨hx, hlam⟩
    exact Prod.ext hx (neg_eq_iff_eq_neg.1 hlam)

/-- Under the standing problem assumptions, the constraint-coupled optimization problem admits a
unique optimal primal solution `xStar ∈ primalFeasibleSet A_loc b`. -/
theorem existsUnique_primalMin {N m : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc) (b : ConsensusDual m) :
    ∃! x : PrimalSpace n,
      x ∈ primalFeasibleSet A_loc b ∧
        IsMinOn (totalCost f_loc) (primalFeasibleSet A_loc b) x := by
  obtain ⟨μ, hμ, hconv⟩ := hAssump.strongConvex
  have hlsc : LowerSemicontinuous (totalCost f_loc) :=
    (differentiable_totalCost hAssump.differentiable).continuous.lowerSemicontinuous
  exact Optimization.existsUnique_isMinOn_eqFeasibleSet hμ hconv hlsc hAssump.surjective b

end StandardLagrangian

/-! ### Consensus Lagrangian and saddle-point equivalence -/

section ConsensusLagrangian

/-- Consensus Lagrangian with agent-replicated multipliers `lam : AgentDual N m` and penalty
parameter `κ : ℝ`. -/
def consensusLagrangian {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) : ℝ :=
  totalCost f_loc x + ⟪consensusAvg N m lam, coupledLin A_loc x - b⟫_ℝ -
    (κ / 2) * ⟪lam, consensusDisagree N m lam⟫_ℝ

/-- Definitional formula for `consensusLagrangian`. -/
theorem consensusLagrangian_def {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) :
    consensusLagrangian f_loc A_loc b κ x lam =
      totalCost f_loc x + ⟪consensusAvg N m lam, coupledLin A_loc x - b⟫_ℝ -
        (κ / 2) * ⟪lam, consensusDisagree N m lam⟫_ℝ := rfl

/-- Sum-over-agents expression for `consensusLagrangian`. -/
theorem consensusLagrangian_eq_sum {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) :
    consensusLagrangian f_loc A_loc b κ x lam =
      (∑ i : Fin N, f_loc i (blockProj x i)) +
        (1 / (N : ℝ)) * ∑ i : Fin N, ⟪agentDualBlock lam i, coupledLin A_loc x - b⟫_ℝ -
        (κ / 2) * ⟪lam, consensusDisagree N m lam⟫_ℝ := by
  rw [consensusLagrangian_def, totalCost_def]
  congr 1; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, consensusAvg_apply,
    agentDualBlock_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Squared-norm disagreement form of `consensusLagrangian`. -/
theorem consensusLagrangian_eq_norm_sq {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) :
    consensusLagrangian f_loc A_loc b κ x lam =
      totalCost f_loc x + ⟪consensusAvg N m lam, coupledLin A_loc x - b⟫_ℝ -
        (κ / 2) * ‖consensusDisagree N m lam‖ ^ 2 := by
  rw [consensusLagrangian_def, inner_self_consensusDisagree]

/-- On consensus multiplier profiles `lam = consensusLift N m lamBar` (`N ≠ 0`),
`consensusLagrangian` reduces to `stdLagrangian`. -/
@[simp]
theorem consensusLagrangian_consensusLift {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lamBar : ConsensusDual m) :
    consensusLagrangian f_loc A_loc b κ x (consensusLift N m lamBar) =
      stdLagrangian f_loc A_loc b x lamBar := by
  simp [consensusLagrangian_def, stdLagrangian_def]

/-- Primal partial gradient of `consensusLagrangian` with respect to `x`. -/
def consensusLagrangianPrimalGrad {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (x : PrimalSpace n) (lam : AgentDual N m) : PrimalSpace n :=
  totalGrad f_loc x + (coupledLin A_loc).adjoint (consensusAvg N m lam)

/-- Local `i`-th block of the primal partial gradient of `consensusLagrangian`. -/
theorem blockProj_consensusLagrangianPrimalGrad {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (x : PrimalSpace n) (lam : AgentDual N m) (i : Fin N) :
    blockProj (consensusLagrangianPrimalGrad f_loc A_loc x lam) i =
      gradient (f_loc i) (blockProj x i) +
        (localCoupledLin (A_loc i)).adjoint (consensusAvg N m lam) := by
  rw [consensusLagrangianPrimalGrad, blockProj_add, blockProj_totalGrad,
    blockProj_coupledLin_adjoint]

/-- Dual partial gradient of `consensusLagrangian` with respect to `lam` (for `N ≠ 0`). -/
def consensusLagrangianDualGrad {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) : AgentDual N m :=
  -κ • consensusDisagree N m lam + (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc x - b)

/-- Local `i`-th block of the dual partial gradient of `consensusLagrangian`. -/
theorem agentDualBlock_consensusLagrangianDualGrad {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) (i : Fin N) :
    agentDualBlock (consensusLagrangianDualGrad A_loc b κ x lam) i =
      κ • (consensusAvg N m lam - agentDualBlock lam i) +
        (1 / (N : ℝ)) • (coupledLin A_loc x - b) := by
  ext k
  simp only [agentDualBlock_apply, consensusLagrangianDualGrad, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, consensusDisagree_apply, PiLp.sub_apply, consensusLift_apply, consensusAvg_apply]
  ring

/-- Primal partial gradient theorem for `consensusLagrangian`. -/
theorem hasGradientAt_consensusLagrangian_primal {N m : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    (hf : ∀ i : Fin N, Differentiable ℝ (f_loc i))
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) :
    HasGradientAt (fun z ↦ consensusLagrangian f_loc A_loc b κ z lam)
      (consensusLagrangianPrimalGrad f_loc A_loc x lam) x := by
  have hf_fd : HasFDerivAt (totalCost f_loc) (innerSL ℝ (totalGrad f_loc x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_totalCost hf x)
  have hlin_fd :
      HasFDerivAt (fun z : PrimalSpace n ↦ ⟪consensusAvg N m lam, coupledLin A_loc z - b⟫_ℝ)
        ((innerSL ℝ (consensusAvg N m lam)).comp (coupledLin A_loc)) x :=
    (innerSL ℝ (consensusAvg N m lam)).hasFDerivAt.comp x
      ((coupledLin A_loc).hasFDerivAt.sub_const b)
  have htot := (hf_fd.add hlin_fd).sub_const ((κ / 2) * ⟪lam, consensusDisagree N m lam⟫_ℝ)
  have hclm : innerSL ℝ (totalGrad f_loc x) +
      (innerSL ℝ (consensusAvg N m lam)).comp (coupledLin A_loc) =
      innerSL ℝ (consensusLagrangianPrimalGrad f_loc A_loc x lam) := by
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      consensusLagrangianPrimalGrad, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
  rw [hclm] at htot
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr htot

/-- Dual partial gradient theorem for `consensusLagrangian` (for `N ≠ 0`). -/
theorem hasGradientAt_consensusLagrangian_dual {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) :
    HasGradientAt (fun μ ↦ consensusLagrangian f_loc A_loc b κ x μ)
      (consensusLagrangianDualGrad A_loc b κ x lam) lam := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hquad_fn : (fun μ : AgentDual N m ↦ ⟪μ, consensusDisagree N m μ⟫_ℝ) =
      fun μ ↦ ‖consensusDisagree N m μ‖ ^ 2 :=
    funext (inner_self_consensusDisagree N m)
  have hquad : HasFDerivAt (fun μ : AgentDual N m ↦ ⟪μ, consensusDisagree N m μ⟫_ℝ)
      (2 • innerSL ℝ (consensusDisagree N m lam)) lam := by
    rw [hquad_fn]
    have hcomp : (innerSL ℝ (consensusDisagree N m lam)).comp (consensusDisagree N m) =
        innerSL ℝ (consensusDisagree N m lam) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [consensusDisagree_selfAdjoint N m lam (consensusDisagree N m v),
        consensusDisagree_idempotent, ← consensusDisagree_selfAdjoint N m lam v]
    have h := ((consensusDisagree N m).hasFDerivAt (x := lam)).norm_sq
    rwa [hcomp] at h
  have hpen := hquad.const_mul (κ / 2)
  have hfull := ((hasFDerivAt_const (totalCost f_loc x) lam).add
    (innerSL ℝ ((1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc x - b))).hasFDerivAt).sub hpen
  have hclm : (0 : AgentDual N m →L[ℝ] ℝ) +
      innerSL ℝ ((1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc x - b)) -
      (κ / 2) • (2 • innerSL ℝ (consensusDisagree N m lam)) =
      innerSL ℝ (consensusLagrangianDualGrad A_loc b κ x lam) := by
    ext v
    simp only [sub_apply, zero_add, smul_apply, smul_eq_mul, innerSL_apply_apply,
      consensusLagrangianDualGrad, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hclm] at hfull
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  convert hfull using 1
  ext μ
  simp only [Pi.sub_apply, Pi.add_apply, consensusLagrangian_def, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, inner_consensusLift_eq,
    real_inner_comm (coupledLin A_loc x - b)]
  rw [← mul_assoc, one_div_mul_cancel hN, one_mul]

/-- Global saddle-point condition for the consensus Lagrangian
`consensusLagrangian f_loc A_loc b κ`. -/
def IsConsensusSaddlePoint {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) : Prop :=
  (∀ x' : PrimalSpace n,
    consensusLagrangian f_loc A_loc b κ x lam ≤ consensusLagrangian f_loc A_loc b κ x' lam) ∧
  (∀ lam' : AgentDual N m,
    consensusLagrangian f_loc A_loc b κ x lam' ≤ consensusLagrangian f_loc A_loc b κ x lam)

/-- Definitional formula for `IsConsensusSaddlePoint`. -/
theorem isConsensusSaddlePoint_def {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m) :
    IsConsensusSaddlePoint f_loc A_loc b κ x lam =
      ((∀ x' : PrimalSpace n,
        consensusLagrangian f_loc A_loc b κ x lam ≤
          consensusLagrangian f_loc A_loc b κ x' lam) ∧
      (∀ lam' : AgentDual N m,
        consensusLagrangian f_loc A_loc b κ x lam' ≤
          consensusLagrangian f_loc A_loc b κ x lam)) := rfl

private lemma coupledLin_sub_eq_zero_of_dual_max {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    {b : ConsensusDual m} {κ : ℝ} {x : PrimalSpace n} {lam : AgentDual N m}
    (hlam : ∀ lam' : AgentDual N m,
      consensusLagrangian f_loc A_loc b κ x lam' ≤ consensusLagrangian f_loc A_loc b κ x lam) :
    coupledLin A_loc x - b = 0 := by
  let r : ConsensusDual m := coupledLin A_loc x - b
  have htest := hlam (lam + consensusLift N m r)
  rw [consensusLagrangian_eq_norm_sq, consensusLagrangian_eq_norm_sq, map_add, map_add,
    consensusAvg_consensusLift, consensusDisagree_consensusLift, add_zero, inner_add_left,
    real_inner_self_eq_norm_sq] at htest
  have hsq : ‖r‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))

/-- Characterization of `IsConsensusSaddlePoint` for `κ > 0` and `N ≠ 0`: `(x, lam)` is a
consensus Lagrangian saddle point if and only if `(x, consensusAvg N m lam)` is a standard
Lagrangian saddle point and `consensusDisagree N m lam = 0`. -/
theorem isConsensusSaddlePoint_iff {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    (x : PrimalSpace n) (lam : AgentDual N m) :
    IsConsensusSaddlePoint f_loc A_loc b κ x lam ↔
      IsStdSaddlePoint f_loc A_loc b x (consensusAvg N m lam) ∧
        consensusDisagree N m lam = 0 := by
  rw [isConsensusSaddlePoint_def, isStdSaddlePoint_def]
  have hprim : (∀ x' : PrimalSpace n,
      consensusLagrangian f_loc A_loc b κ x lam ≤ consensusLagrangian f_loc A_loc b κ x' lam) ↔
      (∀ x' : PrimalSpace n,
        stdLagrangian f_loc A_loc b x (consensusAvg N m lam) ≤
          stdLagrangian f_loc A_loc b x' (consensusAvg N m lam)) := by
    refine forall_congr' fun x' ↦ ?_
    simp only [consensusLagrangian_def, stdLagrangian_def, sub_le_sub_iff_right]
  refine ⟨fun ⟨hx, hlam⟩ ↦ ⟨⟨hprim.1 hx, ?_⟩, ?_⟩, fun ⟨⟨hx, hlamBar⟩, hdis⟩ ↦ ⟨hprim.2 hx, ?_⟩⟩
  · have hfeas := coupledLin_sub_eq_zero_of_dual_max hlam
    intro lamBar'
    simp [stdLagrangian_def, hfeas]
  · have hfeas := coupledLin_sub_eq_zero_of_dual_max hlam
    have hzero := hlam 0
    rw [consensusLagrangian_eq_norm_sq, consensusLagrangian_eq_norm_sq] at hzero
    simp only [map_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, hfeas, inner_zero_right] at hzero
    have hsq : ‖consensusDisagree N m lam‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  · have hfeas : coupledLin A_loc x - b = 0 := by
      let r : ConsensusDual m := coupledLin A_loc x - b
      have htest := hlamBar (consensusAvg N m lam + r)
      rw [stdLagrangian_def, stdLagrangian_def, inner_add_left,
        real_inner_self_eq_norm_sq] at htest
      have hsq : ‖r‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
    intro lam'
    rw [consensusLagrangian_eq_norm_sq, consensusLagrangian_eq_norm_sq, hfeas, hdis]
    simp only [inner_zero_right, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
    have hnn : 0 ≤ (κ / 2) * ‖consensusDisagree N m lam'‖ ^ 2 := by positivity
    linarith

/-- KKT / first-order gradient characterization of `IsConsensusSaddlePoint`. -/
theorem isConsensusSaddlePoint_iff_kkt {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hf_conv : ConvexOn ℝ Set.univ (totalCost f_loc))
    (hf_diff : ∀ i : Fin N, Differentiable ℝ (f_loc i))
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    (x : PrimalSpace n) (lam : AgentDual N m) :
    IsConsensusSaddlePoint f_loc A_loc b κ x lam ↔
      totalGrad f_loc x + (coupledLin A_loc).adjoint (consensusAvg N m lam) = 0 ∧
        coupledLin A_loc x = b ∧ consensusDisagree N m lam = 0 := by
  rw [isConsensusSaddlePoint_iff hκ, isStdSaddlePoint_iff_kkt hf_conv hf_diff, and_assoc]

/-- On consensus multiplier profiles `lam = consensusLift N m lamBar` (`N ≠ 0`, `κ > 0`),
`IsConsensusSaddlePoint` reduces to `IsStdSaddlePoint`. -/
theorem isConsensusSaddlePoint_consensusLift_iff {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    (x : PrimalSpace n) (lamBar : ConsensusDual m) :
    IsConsensusSaddlePoint f_loc A_loc b κ x (consensusLift N m lamBar) ↔
      IsStdSaddlePoint f_loc A_loc b x lamBar := by
  rw [isConsensusSaddlePoint_iff hκ]
  simp

/-- Under the standing problem assumptions, for every `κ > 0` and `N ≠ 0`, `consensusLagrangian`
admits a unique saddle point `p : PrimalSpace n × AgentDual N m`. -/
theorem existsUnique_consensusSaddlePoint {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc) (b : ConsensusDual m)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃! p : PrimalSpace n × AgentDual N m,
      IsConsensusSaddlePoint f_loc A_loc b κ p.1 p.2 := by
  obtain ⟨⟨xStar, lamStar⟩, hstd, huniq⟩ := existsUnique_stdSaddlePoint hAssump b
  refine ⟨(xStar, consensusLift N m lamStar),
    (isConsensusSaddlePoint_consensusLift_iff hκ xStar lamStar).2 hstd,
    fun ⟨x', lam'⟩ h' ↦ ?_⟩
  dsimp only at h'
  rw [isConsensusSaddlePoint_iff hκ] at h'
  have hEq : (x', consensusAvg N m lam') = (xStar, lamStar) := huniq _ h'.1
  rcases Prod.ext_iff.1 hEq with ⟨hx, havg⟩
  dsimp only at hx havg
  have hlam : lam' = consensusLift N m lamStar := by
    rw [← havg]
    exact (consensusDisagree_eq_zero_iff_eq_avg N m lam').1 h'.2
  exact Prod.ext hx hlam

/-- If `(xStar, lamStar)` is the unique standard Lagrangian saddle point under
`IsProblemAssumptions`, then for every `κ > 0`, `(xStar, consensusLift N m lamStar)` is the unique
saddle point of `consensusLagrangian`. -/
theorem consensusSaddlePoint_eq_consensusLift {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc) (b : ConsensusDual m)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar) :
    ∀ κ : ℝ, 0 < κ →
      IsConsensusSaddlePoint f_loc A_loc b κ xStar (consensusLift N m lamStar) ∧
        ∀ x : PrimalSpace n, ∀ lam : AgentDual N m,
          IsConsensusSaddlePoint f_loc A_loc b κ x lam →
            x = xStar ∧ lam = consensusLift N m lamStar := by
  intro κ hκ
  refine ⟨(isConsensusSaddlePoint_consensusLift_iff hκ xStar lamStar).2 hstd,
    fun x lam hcons ↦ ?_⟩
  obtain ⟨⟨x₀, lam₀⟩, _, huniq⟩ := existsUnique_stdSaddlePoint hAssump b
  have h0 : (xStar, lamStar) = (x₀, lam₀) := huniq (xStar, lamStar) hstd
  rw [isConsensusSaddlePoint_iff hκ] at hcons
  have h1 : (x, consensusAvg N m lam) = (x₀, lam₀) := huniq (x, consensusAvg N m lam) hcons.1
  have hEq : (x, consensusAvg N m lam) = (xStar, lamStar) := h1.trans h0.symm
  rcases Prod.ext_iff.1 hEq with ⟨hx, havg⟩
  dsimp only at hx havg
  refine ⟨hx, ?_⟩
  rw [← havg]
  exact (consensusDisagree_eq_zero_iff_eq_avg N m lam).1 hcons.2

end ConsensusLagrangian

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive heterogeneous two-agent network witness (`N = 2`, `m = 1`, local dimensions `2` and
`1`, connected complete graph on `2` vertices): `IsProblemAssumptions` holds, the coupled matrix
has full row rank `1`, and for `b = WithLp.toLp 2 ![3]` and every `κ > 0`, the unique standard
and consensus saddle points are explicitly realized and yield the unique constrained minimizer. -/
theorem twoAgent_problemAssumptions_witness :
    let f_loc : (i : Fin 2) → LocalPrimal ![2, 1] i → ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => fun x ↦ ‖x‖ ^ 2
      | ⟨1, _⟩ => fun x ↦ 2 * ‖x‖ ^ 2
    let A_loc : (i : Fin 2) → Matrix (Fin 1) (Fin (![2, 1] i)) ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => !![(1 : ℝ), 0]
      | ⟨1, _⟩ => !![(1 : ℝ)]
    let G : SimpleGraph (Fin 2) := ⊤
    let b : ConsensusDual 1 := WithLp.toLp 2 ![(3 : ℝ)]
    let xStar : PrimalSpace ![2, 1] :=
      blockAssemble fun i : Fin 2 ↦
        match i with
        | ⟨0, _⟩ => (WithLp.toLp 2 ![(2 : ℝ), 0] : LocalPrimal ![2, 1] 0)
        | ⟨1, _⟩ => (WithLp.toLp 2 ![(1 : ℝ)] : LocalPrimal ![2, 1] 1)
    let lamStar : ConsensusDual 1 := WithLp.toLp 2 ![(-4 : ℝ)]
    G.Connected ∧ IsProblemAssumptions f_loc A_loc ∧ (coupledMatrix A_loc).rank = 1 ∧
      IsStdSaddlePoint f_loc A_loc b xStar lamStar ∧
      (xStar ∈ primalFeasibleSet A_loc b ∧
        IsMinOn (totalCost f_loc) (primalFeasibleSet A_loc b) xStar) ∧
      ∀ κ : ℝ, 0 < κ →
        IsConsensusSaddlePoint f_loc A_loc b κ xStar (consensusLift 2 1 lamStar) := by
  intro f_loc A_loc G b xStar lamStar
  let g_loc : (i : Fin 2) → LocalPrimal ![2, 1] i → LocalPrimal ![2, 1] i := fun i ↦
    match i with
    | ⟨0, _⟩ => fun x ↦ (2 : ℝ) • x
    | ⟨1, _⟩ => fun x ↦ (4 : ℝ) • x
  have hg_at : ∀ (i : Fin 2) (x : LocalPrimal ![2, 1] i),
      HasGradientAt (f_loc i) (g_loc i x) x := by
    intro i x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    fin_cases i
    · convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
      ext v; simp [g_loc, two_smul]
    · convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 : ℝ) using 1
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, g_loc, inner_smul_left,
        RCLike.conj_to_real]
      ring
  have hgrad_eq : ∀ i : Fin 2, gradient (f_loc i) = g_loc i := fun i ↦ by
    ext x j; exact congrArg (fun v ↦ v j) (hg_at i x).gradient
  have hconn : G.Connected := SimpleGraph.connected_top
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (f_loc i) := fun i x ↦ (hg_at i x).differentiableAt
  have hconv : StrongConvexOn Set.univ (2 : ℝ) (totalCost f_loc) := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hasGradientAt_totalCost hdiff x)]
    intro x _ y _
    rw [inner_primalSpace_eq_sum, norm_sq_primalSpace_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [blockProj_sub, blockProj_sub, blockProj_totalGrad, blockProj_totalGrad, hgrad_eq]
    fin_cases i
    · simp only [g_loc, ← smul_sub, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖blockProj y 0 - blockProj x 0‖]
    · simp only [g_loc, ← smul_sub, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖blockProj y 1 - blockProj x 1‖]
  have hlip : ∀ i : Fin 2, LipschitzWith ⟨(4 : ℝ), by norm_num⟩ (gradient (f_loc i)) := by
    intro i; rw [hgrad_eq]
    refine lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_
    change ‖g_loc i u - g_loc i v‖ ≤ (4 : ℝ) * ‖u - v‖
    fin_cases i
    · simp only [g_loc, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [norm_nonneg (u - v)]
    · simp only [g_loc, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      rfl
  have hsum0 : ∀ g : Fin (![2, 1] 0) → ℝ,
      (∑ j, g j) = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := fun g ↦ by
    rw [Fin.sum_univ_def]
    change ([(⟨0, by decide⟩ : Fin (![2, 1] 0)), ⟨1, by decide⟩].map g).sum =
      g ⟨0, by decide⟩ + g ⟨1, by decide⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum1 : ∀ g : Fin (![2, 1] 1) → ℝ, (∑ j, g j) = g ⟨0, by decide⟩ := fun g ↦ by
    rw [Fin.sum_univ_def]
    change ([(⟨0, by decide⟩ : Fin (![2, 1] 1))].map g).sum = g ⟨0, by decide⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hj2 : ∀ P : Fin (![2, 1] 0) → Prop,
      (∀ j, P j) ↔ P ⟨0, by decide⟩ ∧ P ⟨1, by decide⟩ :=
    fun P ↦ ⟨fun h ↦ ⟨h _, h _⟩, fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> assumption⟩
  have hj1 : ∀ P : Fin (![2, 1] 1) → Prop, (∀ j, P j) ↔ P ⟨0, by decide⟩ :=
    fun P ↦ ⟨fun h ↦ h _, fun h0 j ↦ by fin_cases j; exact h0⟩
  have hsurj : Function.Surjective (coupledLin A_loc) := by
    intro y
    refine ⟨blockAssemble fun i : Fin 2 ↦
      match i with
      | ⟨0, _⟩ => (WithLp.toLp 2 ![y 0, (0 : ℝ)] : LocalPrimal ![2, 1] 0)
      | ⟨1, _⟩ => (WithLp.toLp 2 ![(0 : ℝ)] : LocalPrimal ![2, 1] 1), ?_⟩
    ext k; fin_cases k
    rw [coupledLin_apply_eq_sum, Fin.sum_univ_two]
    change localCoupledLin (A_loc 0) (WithLp.toLp 2 ![y 0, (0 : ℝ)]) 0 +
      localCoupledLin (A_loc 1) (WithLp.toLp 2 ![(0 : ℝ)]) 0 = y 0
    rw [localCoupledLin_apply, localCoupledLin_apply, hsum0, hsum1]
    change (1 : ℝ) * y 0 + (0 : ℝ) * 0 + (1 : ℝ) * 0 = y 0; ring
  have hassump : IsProblemAssumptions f_loc A_loc :=
    ⟨hdiff, ⟨2, by norm_num, hconv⟩, ⟨4, by norm_num, hlip⟩, hsurj⟩
  have hrank : (coupledMatrix A_loc).rank = 1 :=
    (surjective_coupledLin_iff_rank_eq A_loc).1 hsurj
  have hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar := by
    rw [isStdSaddlePoint_iff_kkt (hconv.convexOn (fun _ ↦ by positivity)) hdiff]
    refine ⟨?_, ?_⟩
    · rw [← blockAssemble_blockProj (totalGrad f_loc xStar + (coupledLin A_loc).adjoint lamStar),
        ← blockAssemble_blockProj (0 : PrimalSpace ![2, 1])]
      congr 1; ext i j
      rw [blockProj_zero, blockProj_add, blockProj_totalGrad, hgrad_eq,
        blockProj_coupledLin_adjoint, localCoupledLin_adjoint_eq_transpose,
        PiLp.add_apply, localCoupledLin_apply, Fin.sum_univ_one]
      revert i j; rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [hj2]
        change ((2 : ℝ) * 2 + (1 : ℝ) * (-4) = 0) ∧ ((2 : ℝ) * 0 + (0 : ℝ) * (-4) = 0)
        norm_num
      · rw [hj1]; change (4 : ℝ) * 1 + (1 : ℝ) * (-4) = 0; norm_num
    · ext k; fin_cases k
      rw [coupledLin_apply_eq_sum, Fin.sum_univ_two]
      change localCoupledLin (A_loc 0) (blockProj xStar 0) 0 +
        localCoupledLin (A_loc 1) (blockProj xStar 1) 0 = b 0
      rw [localCoupledLin_apply, localCoupledLin_apply, hsum0, hsum1]
      change (1 : ℝ) * 2 + (0 : ℝ) * 0 + (1 : ℝ) * 1 = 3; norm_num
  have hmin := isMinOn_primalFeasibleSet_of_stdSaddlePoint
    (hconv.convexOn (fun _ ↦ by positivity)) hdiff hstd
  exact ⟨hconn, hassump, hrank, hstd, hmin, fun κ hκ ↦
    (isConsensusSaddlePoint_consensusLift_iff hκ xStar lamStar).2 hstd⟩

/-- Negative sharpness witness for the penalty parameter condition `0 < κ`: when `κ < 0` on the
two-agent instance, `consensusLagrangian` admits no saddle point because the dual objective is
unbounded above along disagreement directions. -/
theorem not_exists_consensusSaddlePoint_of_neg {κ : ℝ} (hκ : κ < 0) (b : ConsensusDual 1) :
    let f_loc : (i : Fin 2) → LocalPrimal ![2, 1] i → ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => fun x ↦ ‖x‖ ^ 2
      | ⟨1, _⟩ => fun x ↦ 2 * ‖x‖ ^ 2
    let A_loc : (i : Fin 2) → Matrix (Fin 1) (Fin (![2, 1] i)) ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => !![(1 : ℝ), 0]
      | ⟨1, _⟩ => !![(1 : ℝ)]
    ¬ ∃ p : PrimalSpace ![2, 1] × AgentDual 2 1,
      IsConsensusSaddlePoint f_loc A_loc b κ p.1 p.2 := by
  intro f_loc A_loc
  rintro ⟨⟨x, lam⟩, _, hmax⟩
  let δ : AgentDual 2 1 := WithLp.toLp 2 fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else -1
  have havg_δ : consensusAvg 2 1 δ = 0 := by ext k; fin_cases k; simp [δ, Fin.sum_univ_two]
  have hdis_δ : consensusDisagree 2 1 δ = δ := by
    rw [consensusDisagree_apply, havg_δ, map_zero, sub_zero]
  have hnorm_δ : ‖δ‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; simp [δ]
  have h1 : ⟪δ, consensusDisagree 2 1 lam⟫_ℝ = ⟪consensusDisagree 2 1 lam, δ⟫_ℝ :=
    real_inner_comm _ _
  have h2 : ⟪lam, δ⟫_ℝ = ⟪consensusDisagree 2 1 lam, δ⟫_ℝ := by
    rw [consensusDisagree_selfAdjoint 2 1 lam δ, hdis_δ]
  have hquad : ∀ t : ℝ, ⟪lam + t • δ, consensusDisagree 2 1 (lam + t • δ)⟫_ℝ =
      ⟪lam, consensusDisagree 2 1 lam⟫_ℝ + 2 * t * ⟪consensusDisagree 2 1 lam, δ⟫_ℝ +
        2 * t ^ 2 := fun t ↦ by
    rw [map_add, map_smul, hdis_δ, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm_δ, h1, h2]
    simp only [conj_trivial]; ring
  have hbound : ∀ t : ℝ,
      -(κ / 2) * (2 * t ^ 2 + 2 * t * ⟪consensusDisagree 2 1 lam, δ⟫_ℝ) ≤ 0 := fun t ↦ by
    have ht := hmax (lam + t • δ)
    rw [consensusLagrangian_def, consensusLagrangian_def, map_add, map_smul,
      havg_δ, smul_zero, add_zero, hquad t] at ht
    linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, ⟪consensusDisagree 2 1 lam, δ⟫_ℝ = α := ⟨_, rfl⟩
  rw [hα] at hbound
  have hM2 := hbound (|α| + 1)
  have hneg : 0 < -(κ / 2) := by linarith
  have hquad_pos : 0 < 2 * (|α| + 1) ^ 2 + 2 * (|α| + 1) * α := by
    rcases le_or_gt 0 α with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  linarith [mul_pos hneg hquad_pos]

end Witnesses

end Papers.arxiv_2502_06763

end
