module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lau, Filippo Pecci, Jesse D.
   Jenkins, "A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to
   Generate Alternatives", arXiv:2510.26029, https://arxiv.org/abs/2510.26029v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26029.CutSharing

/-!
# Local Cut Accuracy, Objective Partitioning, and End-to-End CGA Correctness

This module formalizes local Benders cut accuracy and subgradient/Lipschitz capacity-deviation
bounds, pairwise-disjoint directional objective partitioning across MGA weight clusters, end-to-end
exact and approximate correctness of the Parallelized Cutting-Plane to Generate Alternatives (CGA)
algorithm, and a two-period, two-technology strict cut-sharing improvement witness from Subsections
2.2–2.3 of Michael Lau, Filippo Pecci, and Jesse D. Jenkins, *A Parallelized Cutting-Plane
Algorithm for Computationally Efficient Modelling to Generate Alternatives* (`arXiv:2510.26029v1`).

## Main declarations

- **Local cut accuracy and capacity-deviation bounds**:
  `SharedCut.abs_eval_sub_value_le`,
  `IsValidSharedCut.eval_eq_subproblemCost_of_eq_point`,
  `subproblemCost_sub_eval_le_of_lagrangeMultiplier`,
  `exists_lagrange_deviation_bound_of_polyhedron`,
  `subproblemCost_sub_eval_le_of_lipschitz`,
  `subproblemCost_le_theta_of_mem_pool`,
  `decomposedMGACost_le_of_forall_period_cut_at_point`,
  `isDecomposedMGAOptimal_of_forall_period_cut_at_point`.
- **Directional objective partitioning**:
  `IsObjectivePartition`, `isObjectivePartition_fibers`,
  `IsObjectivePartition.pairwise_disjoint`, `IsObjectivePartition.iUnion_eq`,
  `IsObjectivePartition.mem_iff`, `IsObjectivePartition.existsUnique_cluster`,
  `IsObjectivePartition.cluster_subset`,
  `IsObjectivePartition.forall_existsUnique_isDecomposedMGAOptimal`,
  `IsObjectivePartition.forall_exists_isDecomposedMGAOptimal`,
  `IsObjectivePartition.forall_exists_approx_certificate`.
- **End-to-end CGA correctness and strict improvement witness**:
  `exists_forall_isMonolithicMGAOptimal_of_cga`,
  `exists_forall_monolithicMGA_approx_of_cga`,
  `IsObjectivePartition.forall_existsUnique_isDecomposedMGAOptimal_of_isCompact_finite_pool`,
  `IsObjectivePartition.forall_exists_approx_certificate_of_isCompact_finite_pool`,
  `exists_forall_isMonolithicMGAOptimal_of_cga_of_isCompact_finite_pool`,
  `exists_forall_isMonolithicMGAOptimal_of_cga_of_isBounded_isConvexPolyhedron_finite_pool`,
  `exists_forall_monolithicMGA_approx_of_cga_of_isCompact_finite_pool`,
  `exists_forall_monolithicMGA_approx_of_cga_of_isBounded_isConvexPolyhedron_finite_pool`,
  `IsObjectivePartition.exists_forall_monolithicMGA_approx_of_cga_of_isCompact_finite_pool`,
  and bounded convex polyhedral counterparts in `IsObjectivePartition`,
  `exists_twoPeriod_cutSharing_strict_improvement_witness`,
  `exists_twoPeriod_partitioned_cga_finite_pool_witness`.

## Source correspondence

Corresponds to `Sections/Section2.tex` (`arXiv:2510.26029v1`):
- Subsection 2.2 (`\label{sec:BendersMGA}`, lines 178–192):
  `exists_forall_isMonolithicMGAOptimal_of_cga`,
  `exists_forall_monolithicMGA_approx_of_cga`,
  `exists_forall_isMonolithicMGAOptimal_of_cga_of_isCompact_finite_pool`,
  `exists_forall_isMonolithicMGAOptimal_of_cga_of_isBounded_isConvexPolyhedron_finite_pool`,
  `exists_forall_monolithicMGA_approx_of_cga_of_isCompact_finite_pool`,
  `exists_forall_monolithicMGA_approx_of_cga_of_isBounded_isConvexPolyhedron_finite_pool`.
- Subsection 2.3.1 (Cut Sharing strict lower-bound tightening, lines 205–212):
  `exists_twoPeriod_cutSharing_strict_improvement_witness`.
- Subsection 2.3.2 (Objective Partitioning and cut accuracy vs. capacity deviation, lines 213–216):
  `SharedCut.abs_eval_sub_value_le`,
  `IsValidSharedCut.eval_eq_subproblemCost_of_eq_point`,
  `subproblemCost_sub_eval_le_of_lagrangeMultiplier`,
  `exists_lagrange_deviation_bound_of_polyhedron`,
  `subproblemCost_sub_eval_le_of_lipschitz`,
  `subproblemCost_le_theta_of_mem_pool`,
  `decomposedMGACost_le_of_forall_period_cut_at_point`,
  `isDecomposedMGAOptimal_of_forall_period_cut_at_point`,
  `IsObjectivePartition`, `isObjectivePartition_fibers`,
  `IsObjectivePartition.mem_iff`, `IsObjectivePartition.existsUnique_cluster`,
  `IsObjectivePartition.forall_existsUnique_isDecomposedMGAOptimal`,
  `IsObjectivePartition.forall_exists_isDecomposedMGAOptimal`,
  `IsObjectivePartition.forall_exists_approx_certificate`,
  `IsObjectivePartition.forall_existsUnique_isDecomposedMGAOptimal_of_isCompact_finite_pool`,
  `IsObjectivePartition.forall_exists_approx_certificate_of_isCompact_finite_pool`,
  `IsObjectivePartition.exists_forall_monolithicMGA_approx_of_cga_of_isCompact_finite_pool`,
  and bounded convex polyhedral counterparts in `IsObjectivePartition`,
  `exists_twoPeriod_partitioned_cga_finite_pool_witness`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_26029

open Optimization

/-! ### 1. Local cut accuracy and capacity-deviation error bounds -/

section CutDrift
variable {P n : Type*} [Fintype n]

/-- Hölder sensitivity bound on affine cut drift: for any `cut : SharedCut P n` and planning vector
`x : n → ℝ`, `|cut.eval x - cut.value| ≤ (∑ i : n, |cut.multiplier i|) * ‖x - cut.point‖`. -/
theorem SharedCut.abs_eval_sub_value_le (cut : SharedCut P n) (x : n → ℝ) :
    |cut.eval x - cut.value| ≤ (∑ i : n, |cut.multiplier i|) * ‖x - cut.point‖ := by
  have hDiff : cut.eval x - cut.value = ∑ i : n, (x i - cut.point i) * cut.multiplier i := by
    rw [SharedCut.eval_apply, add_sub_cancel_left]; rfl
  rw [hDiff]
  calc
    |∑ i : n, (x i - cut.point i) * cut.multiplier i| ≤
        ∑ i : n, |(x i - cut.point i) * cut.multiplier i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : n, |x i - cut.point i| * |cut.multiplier i| :=
      Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : n, ‖x - cut.point‖ * |cut.multiplier i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hCoord : |x i - cut.point i| ≤ ‖x - cut.point‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - cut.point) i
      exact mul_le_mul_of_nonneg_right hCoord (abs_nonneg _)
    _ = (∑ i : n, |cut.multiplier i|) * ‖x - cut.point‖ := by rw [← Finset.mul_sum, mul_comm]

end CutDrift

section SingleCutAccuracy
variable {P n m r : Type*} [Fintype n] [Fintype m]
  {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {Y : P → Set (m → ℝ)} {cut : SharedCut P n} {p : P} {L : ℝ} {x : n → ℝ}

/-- Exactness at sampled capacity decisions: if `cut` is a valid shared cut for period `p`
generated at `x`, then `cut.eval x = subproblemCost d A B b Y p x`. -/
theorem IsValidSharedCut.eval_eq_subproblemCost_of_eq_point
    (hCut : IsValidSharedCut d A B b Y cut) (hp : cut.period = p) (hx : cut.point = x) :
    cut.eval x = subproblemCost d A B b Y p x := by
  subst hp hx; rw [SharedCut.eval_point, hCut.value_eq]

/-- Intrinsic subgradient deviation bound on cut underestimation error: if `cut` is a valid shared
cut, period `cut.period` has nonempty operational recourse at both `x` and `cut.point`, and `lam`
is any subproblem Lagrangian multiplier at `x`, then the approximation error
`subproblemCost d A B b Y cut.period x - cut.eval x` lies between `0` and
`(x - cut.point) ⬝ᵥ (lam - cut.multiplier) ≤ (∑ i : n, |lam i - cut.multiplier i|) *
‖x - cut.point‖`. -/
theorem subproblemCost_sub_eval_le_of_lagrangeMultiplier {lam : n → ℝ}
    (hCut : IsValidSharedCut d A B b Y cut)
    (hNeX : (subproblemFeasibleSet A B b Y cut.period x).Nonempty)
    (hNePt : (subproblemFeasibleSet A B b Y cut.period cut.point).Nonempty)
    (hLam : IsSubproblemLagrangeMultiplier d A B b Y cut.period x lam) :
    0 ≤ subproblemCost d A B b Y cut.period x - cut.eval x ∧
      subproblemCost d A B b Y cut.period x - cut.eval x ≤
        (x - cut.point) ⬝ᵥ (lam - cut.multiplier) ∧
      subproblemCost d A B b Y cut.period x - cut.eval x ≤
        (∑ i : n, |lam i - cut.multiplier i|) * ‖x - cut.point‖ := by
  have hNonneg : 0 ≤ subproblemCost d A B b Y cut.period x - cut.eval x :=
    sub_nonneg.mpr (hCut.eval_le_subproblemCost hNeX)
  have hUpperCut := bendersAffineCut_le_subproblemCost hLam hNePt
  rw [bendersAffineCut_apply, ← hCut.value_eq] at hUpperCut
  have hNeg : (cut.point - x) ⬝ᵥ lam = -((x - cut.point) ⬝ᵥ lam) := by
    rw [← neg_sub x cut.point, neg_dotProduct]
  rw [hNeg] at hUpperCut
  have hDotBound :
      subproblemCost d A B b Y cut.period x - cut.eval x ≤
        (x - cut.point) ⬝ᵥ (lam - cut.multiplier) := by
    rw [SharedCut.eval_apply, dotProduct_sub]
    linarith
  have hHolder :
      (x - cut.point) ⬝ᵥ (lam - cut.multiplier) ≤
        (∑ i : n, |lam i - cut.multiplier i|) * ‖x - cut.point‖ := by
    calc
      (x - cut.point) ⬝ᵥ (lam - cut.multiplier) ≤
          |(x - cut.point) ⬝ᵥ (lam - cut.multiplier)| := le_abs_self _
      _ = |∑ i : n, (x i - cut.point i) * (lam i - cut.multiplier i)| := rfl
      _ ≤ ∑ i : n, |(x i - cut.point i) * (lam i - cut.multiplier i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : n, |x i - cut.point i| * |lam i - cut.multiplier i| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ i : n, ‖x - cut.point‖ * |lam i - cut.multiplier i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hCoord : |x i - cut.point i| ≤ ‖x - cut.point‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - cut.point) i
          exact mul_le_mul_of_nonneg_right hCoord (abs_nonneg _)
      _ = (∑ i : n, |lam i - cut.multiplier i|) * ‖x - cut.point‖ := by
          rw [← Finset.mul_sum, mul_comm]
  exact ⟨hNonneg, hDotBound, hDotBound.trans hHolder⟩

/-- Polyhedral cut approximation error bound without external regularity assumptions: when
`Y cut.period` is a convex polyhedron and the operational subproblem is nonempty at `cut.point` and
nonempty and bounded below at `x`, there exists a subproblem Lagrangian multiplier `lam` at `x`
controlling `subproblemCost ... x - cut.eval x` linearly in `‖x - cut.point‖`. -/
theorem exists_lagrange_deviation_bound_of_polyhedron [Finite r]
    (hPoly : TauCeti.IsConvexPolyhedron (Y cut.period))
    (hCut : IsValidSharedCut d A B b Y cut)
    (hNeX : (subproblemFeasibleSet A B b Y cut.period x).Nonempty)
    (hBddX : BddBelow ((d cut.period ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y cut.period x))
    (hNePt : (subproblemFeasibleSet A B b Y cut.period cut.point).Nonempty) :
    ∃ lam : n → ℝ,
      IsSubproblemLagrangeMultiplier d A B b Y cut.period x lam ∧
      0 ≤ subproblemCost d A B b Y cut.period x - cut.eval x ∧
      subproblemCost d A B b Y cut.period x - cut.eval x ≤
        (∑ i : n, |lam i - cut.multiplier i|) * ‖x - cut.point‖ := by
  obtain ⟨lam, hLam⟩ := exists_isSubproblemLagrangeMultiplier_of_polyhedron hPoly hNeX hBddX
  have hBound := subproblemCost_sub_eval_le_of_lagrangeMultiplier hCut hNeX hNePt hLam
  exact ⟨lam, hLam, hBound.1, hBound.2.2⟩

/-- Subproblem cut approximation error bound as a function of capacity deviation
`‖x - cut.point‖`: if `cut` is a valid shared cut, period `cut.period` has nonempty operational
recourse at `x`, and `subproblemCost` satisfies the local Lipschitz variation bound
`|subproblemCost ... x - subproblemCost ... cut.point| ≤ L * ‖x - cut.point‖`, then the
underestimation error `subproblemCost ... x - cut.eval x` lies in
`[0, (L + ∑ i : n, |cut.multiplier i|) * ‖x - cut.point‖]`. -/
theorem subproblemCost_sub_eval_le_of_lipschitz
    (hCut : IsValidSharedCut d A B b Y cut)
    (hNe : (subproblemFeasibleSet A B b Y cut.period x).Nonempty)
    (hLip : |subproblemCost d A B b Y cut.period x -
      subproblemCost d A B b Y cut.period cut.point| ≤ L * ‖x - cut.point‖) :
    0 ≤ subproblemCost d A B b Y cut.period x - cut.eval x ∧
      subproblemCost d A B b Y cut.period x - cut.eval x ≤
        (L + ∑ i : n, |cut.multiplier i|) * ‖x - cut.point‖ := by
  refine ⟨sub_nonneg.mpr (hCut.eval_le_subproblemCost hNe), ?_⟩
  have hCostDiff := (le_abs_self _).trans hLip
  have hCutDrift := (neg_le_abs _).trans (cut.abs_eval_sub_value_le x)
  have hSplit : subproblemCost d A B b Y cut.period x - cut.eval x =
      (subproblemCost d A B b Y cut.period x - subproblemCost d A B b Y cut.period cut.point) -
        (cut.eval x - cut.value) := by rw [hCut.value_eq]; ring
  rw [hSplit, add_mul]; linarith

end SingleCutAccuracy

section PoolSampledExactness
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {pool : List (SharedCut P n)} {cut : SharedCut P n} {p : P}
  {w : n → ℝ} {ε : ℝ} {x : n → ℝ} {θ : P → ℝ}

/-- If `pool` contains a valid shared cut for period `p` generated at `x`, then any pool-feasible
master pair `(x, θ)` satisfies `subproblemCost d A B b Y p x ≤ θ p`. -/
theorem subproblemCost_le_theta_of_mem_pool (hMem : cut ∈ pool)
    (hCut : IsValidSharedCut d A B b Y cut) (hp : cut.period = p) (hx : cut.point = x)
    (hFeas : IsPoolApproxMGAFeasible c X pool ε x θ) :
    subproblemCost d A B b Y p x ≤ θ p := by
  have hLe := hFeas.eval_le hMem
  rw [hCut.eval_eq_subproblemCost_of_eq_point hp hx, hp] at hLe
  exact hLe

/-- When a valid shared cut pool `pool` contains a cut generated at `x` for every period `p : P`,
any pool-feasible pair `(x, θ)` satisfies `decomposedMGACost c d A B b Y x ≤ c ⬝ᵥ x + ∑ p, θ p`
and `IsDecomposedMGAFeasible` at budget `ε`. -/
theorem decomposedMGACost_le_of_forall_period_cut_at_point
    (hPool : IsValidCutPool d A B b Y pool) (hFeas : IsPoolApproxMGAFeasible c X pool ε x θ)
    (hSampled : ∀ p : P, ∃ cut ∈ pool, cut.period = p ∧ cut.point = x) :
    decomposedMGACost c d A B b Y x ≤ c ⬝ᵥ x + ∑ p : P, θ p ∧
      IsDecomposedMGAFeasible c d A B b X Y ε x := by
  have hPer (q : P) : subproblemCost d A B b Y q x ≤ θ q := by
    obtain ⟨cut_q, hMem_q, hp_q, hx_q⟩ := hSampled q
    exact subproblemCost_le_theta_of_mem_pool hMem_q (hPool cut_q hMem_q) hp_q hx_q hFeas
  have hCostLe : decomposedMGACost c d A B b Y x ≤ c ⬝ᵥ x + ∑ q : P, θ q := by
    rw [decomposedMGACost_apply]
    exact add_le_add_right (Finset.sum_le_sum fun q _ ↦ hPer q) (c ⬝ᵥ x)
  exact ⟨hCostLe, hCostLe.trans hFeas.budget_le, hFeas.mem_plan⟩

/-- Immediate exact MGA optimality at fully sampled capacity vectors: if `pool` is valid,
operational recourse holds on `X`, `(x, θ)` solves the pool-initialized approximated MGA master
problem, and `pool` contains a cut generated at `x` for every period `p : P`, then `x` solves the
decomposed MGA master problem. -/
theorem isDecomposedMGAOptimal_of_forall_period_cut_at_point
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε x θ)
    (hSampled : ∀ p : P, ∃ cut ∈ pool, cut.period = p ∧ cut.point = x) :
    IsDecomposedMGAOptimal c d A B b X Y w ε x :=
  isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal hPool hRec hOpt
    (decomposedMGACost_le_of_forall_period_cut_at_point hPool hOpt.isPoolApproxMGAFeasible
      hSampled).2.decomposedMGACost_le

end PoolSampledExactness

/-! ### 2. Directional objective partitioning across MGA weight clusters -/

section ObjectivePartitioning
variable {κ P n m r : Type*}

/-- Directional objective partitioning of a set `W : Set (n → ℝ)` of MGA weight vectors into
pairwise-disjoint indexed clusters `clusters : κ → Set (n → ℝ)` whose union equals `W`. -/
def IsObjectivePartition (W : Set (n → ℝ)) (clusters : κ → Set (n → ℝ)) : Prop :=
  Pairwise (Function.onFun Disjoint clusters) ∧ (⋃ q : κ, clusters q) = W

lemma isObjectivePartition_def (W : Set (n → ℝ)) (clusters : κ → Set (n → ℝ)) :
    IsObjectivePartition W clusters =
      (Pairwise (Function.onFun Disjoint clusters) ∧ (⋃ q : κ, clusters q) = W) := rfl
@[simp, grind =] lemma isObjectivePartition_iff {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)} :
    IsObjectivePartition W clusters ↔
      Pairwise (Function.onFun Disjoint clusters) ∧ (⋃ q : κ, clusters q) = W := Iff.rfl

/-- Any clustering assignment map `assign : (n → ℝ) → κ` partitions `W` into its pairwise-disjoint
fibers `fun q ↦ {w ∈ W | assign w = q}`. -/
theorem isObjectivePartition_fibers (W : Set (n → ℝ)) (assign : (n → ℝ) → κ) :
    IsObjectivePartition W (fun q ↦ {w ∈ W | assign w = q}) := by
  refine ⟨fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun w ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (h₁.symm.trans h₂),
    ?_⟩
  ext w
  simp

/-- Pairwise disjointness of the clusters in an objective partition. -/
theorem IsObjectivePartition.pairwise_disjoint {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    (hPart : IsObjectivePartition W clusters) : Pairwise (Function.onFun Disjoint clusters) :=
  hPart.1

/-- Union identity `(⋃ q : κ, clusters q) = W` of an objective partition. -/
theorem IsObjectivePartition.iUnion_eq {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    (hPart : IsObjectivePartition W clusters) : (⋃ q : κ, clusters q) = W :=
  hPart.2

/-- Membership characterization under `IsObjectivePartition`: an MGA weight `w` belongs to `W` if
and only if `w` belongs to some directional cluster `clusters q`. -/
theorem IsObjectivePartition.mem_iff {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    (hPart : IsObjectivePartition W clusters) {w : n → ℝ} :
    w ∈ W ↔ ∃ q : κ, w ∈ clusters q := by
  rw [← hPart.iUnion_eq, Set.mem_iUnion]

/-- Unique cluster assignment under `IsObjectivePartition`: every MGA weight `w ∈ W` belongs to
exactly one cluster `clusters q`. -/
theorem IsObjectivePartition.existsUnique_cluster {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    (hPart : IsObjectivePartition W clusters) {w : n → ℝ} (hw : w ∈ W) :
    ∃! q : κ, w ∈ clusters q := by
  obtain ⟨q, hq⟩ := hPart.mem_iff.mp hw
  refine ⟨q, hq, fun q' hq' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hPart.pairwise_disjoint (Ne.symm hne)) hq hq'

/-- Every directional cluster of an objective partition is contained in `W`. -/
theorem IsObjectivePartition.cluster_subset {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    (hPart : IsObjectivePartition W clusters) (q : κ) : clusters q ⊆ W := by
  rw [← hPart.iUnion_eq]; exact Set.subset_iUnion clusters q

/-- Unique-cluster exact completeness of objective-partitioned CGA: if `clusters` partitions `W`,
operational recourse holds on `X`, and running CGA independently on each cluster `clusters q`
terminates on valid cluster-specific cut pools `pools q w` with exact budget satisfaction
`decomposedMGACost c d A B b Y (xSol q w) ≤ ε`, then every `w ∈ W` is solved in a unique cluster
`q` certifying an exact decomposed MGA optimal solution `xSol q w`. -/
theorem IsObjectivePartition.forall_existsUnique_isDecomposedMGAOptimal
    [Fintype P] [Fintype n] [Fintype m]
    {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {ε : ℝ}
    {pools : κ → (n → ℝ) → List (SharedCut P n)}
    {xSol : κ → (n → ℝ) → n → ℝ} {θSol : κ → (n → ℝ) → P → ℝ}
    (hPart : IsObjectivePartition W clusters)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hPools : ∀ q : κ, ∀ w ∈ clusters q, IsValidCutPool d A B b Y (pools q w))
    (hClusterOpt : ∀ q : κ, ∀ w ∈ clusters q,
      IsPoolApproxMGAOptimal c X (pools q w) w ε (xSol q w) (θSol q w) ∧
        decomposedMGACost c d A B b Y (xSol q w) ≤ ε) :
    ∀ w ∈ W, ∃! q : κ, w ∈ clusters q ∧
      IsDecomposedMGAOptimal c d A B b X Y w ε (xSol q w) := by
  intro w hw
  obtain ⟨q, hq, hUniq⟩ := hPart.existsUnique_cluster hw
  obtain ⟨hOpt, hBud⟩ := hClusterOpt q w hq
  refine ⟨q, ⟨hq, isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal (hPools q w hq) hRec hOpt hBud⟩,
    fun q' hq' ↦ hUniq q' hq'.1⟩

/-- Exact completeness of objective-partitioned CGA across all target weights `w ∈ W`. -/
theorem IsObjectivePartition.forall_exists_isDecomposedMGAOptimal
    [Fintype P] [Fintype n] [Fintype m]
    {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {ε : ℝ}
    {pools : κ → (n → ℝ) → List (SharedCut P n)}
    {xSol : κ → (n → ℝ) → n → ℝ} {θSol : κ → (n → ℝ) → P → ℝ}
    (hPart : IsObjectivePartition W clusters)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hPools : ∀ q : κ, ∀ w ∈ clusters q, IsValidCutPool d A B b Y (pools q w))
    (hClusterOpt : ∀ q : κ, ∀ w ∈ clusters q,
      IsPoolApproxMGAOptimal c X (pools q w) w ε (xSol q w) (θSol q w) ∧
        decomposedMGACost c d A B b Y (xSol q w) ≤ ε) :
    ∀ w ∈ W, ∃ q : κ, w ∈ clusters q ∧
      IsDecomposedMGAOptimal c d A B b X Y w ε (xSol q w) :=
  fun w hw ↦ (hPart.forall_existsUnique_isDecomposedMGAOptimal hRec hPools hClusterOpt w hw).exists

/-- Approximate (`δMGA`) completeness of objective-partitioned CGA: if `clusters` partitions `W`,
operational recourse holds on `X`, and each cluster CGA instance terminates on valid cluster cut
pools `pools q w` at tolerance `decomposedMGACost c d A B b Y (xSol q w) ≤ ε * (1 + δMGA)`, then
each `w ∈ W` belongs to a cluster certifying a `δMGA`-relaxed feasible MGA solution dominating all
nominal budget-`ε` competitors. -/
theorem IsObjectivePartition.forall_exists_approx_certificate
    [Fintype P] [Fintype n] [Fintype m]
    {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
    {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {ε δMGA : ℝ}
    {pools : κ → (n → ℝ) → List (SharedCut P n)}
    {xSol : κ → (n → ℝ) → n → ℝ} {θSol : κ → (n → ℝ) → P → ℝ}
    (hPart : IsObjectivePartition W clusters)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hPools : ∀ q : κ, ∀ w ∈ clusters q, IsValidCutPool d A B b Y (pools q w))
    (hClusterOpt : ∀ q : κ, ∀ w ∈ clusters q,
      IsPoolApproxMGAOptimal c X (pools q w) w ε (xSol q w) (θSol q w) ∧
        decomposedMGACost c d A B b Y (xSol q w) ≤ ε * (1 + δMGA)) :
    ∀ w ∈ W, ∃ q : κ, w ∈ clusters q ∧
      IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) (xSol q w) ∧
      (∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' →
        mgaObj w (xSol q w) ≤ mgaObj w x') := by
  intro w hw
  obtain ⟨q, hq⟩ := hPart.mem_iff.mp hw
  obtain ⟨hOpt, hBud⟩ := hClusterOpt q w hq
  have hCert := approx_certificate_of_isPoolApproxMGAOptimal (hPools q w hq) hRec hOpt hBud
  exact ⟨q, hq, hCert.1, hCert.2⟩

end ObjectivePartitioning

/-! ### 3. End-to-end Parallelized Cutting-Plane to Generate Alternatives (CGA) correctness -/

section EndToEndCGA
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m] [Finite r]

/-- Exact end-to-end correctness of the Parallelized Cutting-Plane to Generate Alternatives (CGA)
algorithm across a family `W` of MGA weight vectors: given a least-cost optimal solution
`(xLS, yLS)` defining the relative cost budget `decomposedMGABudget c d A B b Y β xLS`, valid
least-cost Benders cuts `lsCuts`, valid per-iterate MGA cut history `mgaHistory` dispatched via
`sharedCutPool strat`, and valid cutting-plane cuts `mgaCuts w` on which the approximated MGA
master problem terminates with exact budget satisfaction for every `w ∈ W`, each `w ∈ W` admits
periodwise optimal operational dispatches `ySol` forming both a decomposed MGA optimum at
`decomposedMGABudget` and a monolithic MGA optimum at `mgaBudget`. -/
theorem exists_forall_isMonolithicMGAOptimal_of_cga
    {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
    {W : Set (n → ℝ)} {xLS : n → ℝ} {yLS : P → m → ℝ} {β : ℝ}
    {strat : CutSharingStrategy} {lsCuts : List (SharedCut P n)}
    {mgaHistory : List (List (SharedCut P n))} {idx : (n → ℝ) → ℕ}
    {mgaCuts : (n → ℝ) → List (SharedCut P n)}
    {xSol : (n → ℝ) → n → ℝ} {θSol : (n → ℝ) → P → ℝ}
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hLSCuts : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    (hMGACuts : ∀ w ∈ W, IsValidCutPool d A B b Y (mgaCuts w))
    (hRun : ∀ w ∈ W,
      IsPoolApproxMGAOptimal c X
        (sharedCutPool strat lsCuts mgaHistory (idx w) ++ mgaCuts w)
        w (decomposedMGABudget c d A B b Y β xLS) (xSol w) (θSol w) ∧
      decomposedMGACost c d A B b Y (xSol w) ≤ decomposedMGABudget c d A B b Y β xLS) :
    ∀ w ∈ W, ∃ ySol : P → m → ℝ,
      (∀ p : P, IsSubproblemOptimal d A B b Y p (xSol w) (ySol p)) ∧
      IsDecomposedMGAOptimal c d A B b X Y w
        (decomposedMGABudget c d A B b Y β xLS) (xSol w) ∧
      IsMonolithicMGAOptimal c d A B b X Y w (mgaBudget c d β xLS yLS) (xSol w) ySol := by
  intro w hw
  have hPoolValid : IsValidCutPool d A B b Y
      (sharedCutPool strat lsCuts mgaHistory (idx w) ++ mgaCuts w) :=
    isValidCutPool_append.mpr ⟨isValidCutPool_sharedCutPool strat hLSCuts hHist (idx w),
      hMGACuts w hw⟩
  obtain ⟨hOpt, hBud⟩ := hRun w hw
  have hDecOpt : IsDecomposedMGAOptimal c d A B b X Y w
      (decomposedMGABudget c d A B b Y β xLS) (xSol w) :=
    isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal hPoolValid hRec hOpt hBud
  obtain ⟨ySol, hySub, hMonoOpt⟩ :=
    exists_isMonolithicMGAOptimal_of_isDecomposedMGAOptimal_and_leastCost hPoly hRec
      ⟨xLS, yLS, hLS⟩ hDecOpt
  rw [decomposedMGABudget_eq_mgaBudget hLS] at hMonoOpt
  exact ⟨ySol, hySub, hDecOpt, hMonoOpt⟩

/-- Approximate (`δMGA`) end-to-end correctness of the Parallelized Cutting-Plane to Generate
Alternatives (CGA) algorithm across a family `W` of MGA weight vectors: when each approximated MGA
run terminates at relative budget tolerance `decomposedMGACost c d A B b Y (xSol w) ≤
decomposedMGABudget c d A B b Y β xLS * (1 + δMGA)`, every `w ∈ W` admits periodwise optimal
operational dispatches `ySol` forming a `(1 + δMGA)`-budget monolithic MGA feasible solution whose
MGA objective `mgaObj w (xSol w)` lower-bounds all nominal `mgaBudget` monolithic MGA solutions. -/
theorem exists_forall_monolithicMGA_approx_of_cga
    {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
    {W : Set (n → ℝ)} {xLS : n → ℝ} {yLS : P → m → ℝ} {β δMGA : ℝ}
    {strat : CutSharingStrategy} {lsCuts : List (SharedCut P n)}
    {mgaHistory : List (List (SharedCut P n))} {idx : (n → ℝ) → ℕ}
    {mgaCuts : (n → ℝ) → List (SharedCut P n)}
    {xSol : (n → ℝ) → n → ℝ} {θSol : (n → ℝ) → P → ℝ}
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hLSCuts : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    (hMGACuts : ∀ w ∈ W, IsValidCutPool d A B b Y (mgaCuts w))
    (hRun : ∀ w ∈ W,
      IsPoolApproxMGAOptimal c X
        (sharedCutPool strat lsCuts mgaHistory (idx w) ++ mgaCuts w)
        w (decomposedMGABudget c d A B b Y β xLS) (xSol w) (θSol w) ∧
      decomposedMGACost c d A B b Y (xSol w) ≤
        decomposedMGABudget c d A B b Y β xLS * (1 + δMGA)) :
    ∀ w ∈ W, ∃ ySol : P → m → ℝ,
      (∀ p : P, IsSubproblemOptimal d A B b Y p (xSol w) (ySol p)) ∧
      IsMonolithicMGAFeasible c d A B b X Y
        (mgaBudget c d β xLS yLS * (1 + δMGA)) (xSol w) ySol ∧
      (∀ x' y', IsMonolithicMGAFeasible c d A B b X Y (mgaBudget c d β xLS yLS) x' y' →
        mgaObj w (xSol w) ≤ mgaObj w x') := by
  have hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) :=
    fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS hx (hRec x hx) p
  intro w hw
  have hPoolValid : IsValidCutPool d A B b Y
      (sharedCutPool strat lsCuts mgaHistory (idx w) ++ mgaCuts w) :=
    isValidCutPool_append.mpr ⟨isValidCutPool_sharedCutPool strat hLSCuts hHist (idx w),
      hMGACuts w hw⟩
  obtain ⟨hOpt, hBud⟩ := hRun w hw
  have hCert := approx_certificate_of_isPoolApproxMGAOptimal hPoolValid hRec hOpt hBud
  have hxMem : xSol w ∈ X := hCert.1.mem_plan
  choose ySol hySol using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPoly p) (hRec (xSol w) hxMem p)
      (hBdd (xSol w) hxMem p)
  have hMonoFeas : IsMonolithicMGAFeasible c d A B b X Y
      (mgaBudget c d β xLS yLS * (1 + δMGA)) (xSol w) ySol := by
    rw [← decomposedMGABudget_eq_mgaBudget hLS]
    exact isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hCert.1 hySol
  refine ⟨ySol, hySol, hMonoFeas, fun x' y' hFeas' ↦ ?_⟩
  rw [← decomposedMGABudget_eq_mgaBudget hLS] at hFeas'
  exact hCert.2 x' (isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hFeas'
    (hBdd x' hFeas'.isLeastCostFeasible.mem_plan))

end EndToEndCGA

/-! ### 4. Unconditional end-to-end objective partitioning and Algorithm 3 CGA guarantees -/

section UnconditionalEndToEnd

private lemma continuous_finset_sum_op {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    exact hEq ▸ (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_isSubproblemOptimal_of_isCompact {P n m r : Type*} [Fintype n] [Fintype m]
    {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {Y : P → Set (m → ℝ)} {p : P} {x : n → ℝ}
    (hCompactY : IsCompact (Y p))
    (hNe : (subproblemFeasibleSet A B b Y p x).Nonempty) :
    ∃ y_p : m → ℝ, IsSubproblemOptimal d A B b Y p x y_p := by
  have hEq : subproblemFeasibleSet A B b Y p x =
      Y p ∩ ⋂ i : r, {y_p : m → ℝ | (A p *ᵥ x + B p *ᵥ y_p) i ≤ b p i} := by
    ext y_p; simp [Pi.le_def]
  have hContRow (i : r) : Continuous (fun y_p : m → ℝ ↦ (A p *ᵥ x + B p *ᵥ y_p) i) := by
    have hRowEq : (fun y_p : m → ℝ ↦ (A p *ᵥ x + B p *ᵥ y_p) i) =
        fun y_p ↦ (A p *ᵥ x) i + ∑ j : m, B p i j * y_p j := by
      ext y_p; simp [Matrix.mulVec, dotProduct]
    rw [hRowEq]
    exact continuous_const.add (continuous_finset_sum_op Finset.univ _ fun j _ ↦
      continuous_const.mul (continuous_apply j))
  have hCompSub : IsCompact (subproblemFeasibleSet A B b Y p x) :=
    hEq ▸ hCompactY.inter_right (isClosed_iInter fun i ↦ isClosed_le (hContRow i) continuous_const)
  have hContObj : Continuous (fun y_p : m → ℝ ↦ d p ⬝ᵥ y_p) := by
    have hObjEq : (fun y_p : m → ℝ ↦ d p ⬝ᵥ y_p) = fun y_p ↦ ∑ j : m, d p j * y_p j := by
      ext y_p; simp [dotProduct]
    rw [hObjEq]
    exact continuous_finset_sum_op Finset.univ _ fun j _ ↦
      continuous_const.mul (continuous_apply j)
  obtain ⟨y_p, hyMem, hyMin⟩ := hCompSub.exists_isMinOn hNe hContObj.continuousOn
  exact ⟨y_p, isSubproblemOptimal_iff_isMinOn.mpr ⟨hyMem, hyMin⟩⟩

section PartitionTermination
variable {κ P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]
  {W : Set (n → ℝ)} {clusters : κ → Set (n → ℝ)}
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {ε δMGA : ℝ}
  {initPools : κ → (n → ℝ) → List (SharedCut P n)}
  {C : κ → Set (SharedCut P n)}

/-- Unconditional unique-cluster exact completeness of objective-partitioned CGA over a compact
planning domain `X` with finite covering valid cut pools `C q`: constructs for every `w ∈ W` a
unique cluster `q` containing `w`, a cut batch `extraCuts ⊆ C q` of length at most `(C q).ncard`,
and an optimal master pair `(xSol, θSol)` on `initPools q w ++ extraCuts` such that `xSol` solves
the decomposed MGA problem exactly. -/
theorem IsObjectivePartition.forall_existsUnique_isDecomposedMGAOptimal_of_isCompact_finite_pool
    (hPart : IsObjectivePartition W clusters)
    (hCompactX : IsCompact X)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hInit : ∀ q : κ, ∀ w ∈ clusters q, IsValidCutPool d A B b Y (initPools q w))
    (hC : ∀ q : κ, (C q).Finite)
    (hCValid : ∀ q : κ, ∀ cut ∈ C q, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ q : κ, ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C q, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∀ w ∈ W, ∃! q : κ, w ∈ clusters q ∧
      ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
        extraCuts.length ≤ (C q).ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C q) ∧
        IsValidCutPool d A B b Y (initPools q w ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (initPools q w ++ extraCuts) w ε xSol θSol ∧
        IsDecomposedMGAOptimal c d A B b X Y w ε xSol := by
  intro w hw
  obtain ⟨q, hq, hUniq⟩ := hPart.existsUnique_cluster hw
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, hDecomp⟩ :=
    exists_poolApproxMGA_exact_termination_of_isCompact_finite_pool hCompactX hRec hNe
      (hInit q w hq) (hC q) (hCValid q) (hCCover q)
  exact ⟨q, ⟨hq, extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, hDecomp⟩,
    fun q' hq' ↦ hUniq q' hq'.1⟩

namespace IsObjectivePartition

/-- Unconditional unique-cluster exact completeness of objective-partitioned CGA over a bounded
convex polyhedral planning domain `X` with finite covering valid cut pools `C q`. -/
theorem
    forall_existsUnique_isDecomposedMGAOptimal_of_isBounded_isConvexPolyhedron_finite_pool
    (hPart : IsObjectivePartition W clusters)
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hInit : ∀ q : κ, ∀ w ∈ clusters q, IsValidCutPool d A B b Y (initPools q w))
    (hC : ∀ q : κ, (C q).Finite)
    (hCValid : ∀ q : κ, ∀ cut ∈ C q, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ q : κ, ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C q, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∀ w ∈ W, ∃! q : κ, w ∈ clusters q ∧
      ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
        extraCuts.length ≤ (C q).ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C q) ∧
        IsValidCutPool d A B b Y (initPools q w ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (initPools q w ++ extraCuts) w ε xSol θSol ∧
        IsDecomposedMGAOptimal c d A B b X Y w ε xSol :=
  hPart.forall_existsUnique_isDecomposedMGAOptimal_of_isCompact_finite_pool
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    hRec hNe hInit hC hCValid hCCover

end IsObjectivePartition

/-- Unconditional approximate (`δMGA`) completeness of objective-partitioned CGA over a compact
planning domain `X` with finite covering valid cut pools `C q`: constructs for every `w ∈ W` a
cluster `q` containing `w`, a cut batch `extraCuts ⊆ C q` of length at most `(C q).ncard`, and an
optimal master pair `(xSol, θSol)` on `initPools q w ++ extraCuts` certifying `δMGA`-relaxed
decomposed MGA feasibility and objective dominance over all `ε`-feasible competitors. -/
theorem IsObjectivePartition.forall_exists_approx_certificate_of_isCompact_finite_pool
    (hPart : IsObjectivePartition W clusters)
    (hCompactX : IsCompact X) (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hInit : ∀ q : κ, ∀ w ∈ clusters q, IsValidCutPool d A B b Y (initPools q w))
    (hC : ∀ q : κ, (C q).Finite)
    (hCValid : ∀ q : κ, ∀ cut ∈ C q, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ q : κ, ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C q, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∀ w ∈ W, ∃ q : κ, w ∈ clusters q ∧
      ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
        extraCuts.length ≤ (C q).ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C q) ∧
        IsValidCutPool d A B b Y (initPools q w ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (initPools q w ++ extraCuts) w ε xSol θSol ∧
        decomposedMGACost c d A B b Y xSol ≤ ε * (1 + δMGA) ∧
        IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xSol ∧
        (∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w xSol ≤ mgaObj w x') := by
  intro w hw
  obtain ⟨q, hq⟩ := hPart.mem_iff.mp hw
  exact ⟨q, hq, exists_poolApproxMGA_termination_of_isCompact_finite_pool hCompactX hε hδ hRec hNe
    (hInit q w hq) (hC q) (hCValid q) (hCCover q)⟩

namespace IsObjectivePartition

/-- Unconditional approximate (`δMGA`) completeness of objective-partitioned CGA over a bounded
convex polyhedral planning domain `X` with finite covering valid cut pools `C q`. -/
theorem
    forall_exists_approx_certificate_of_isBounded_isConvexPolyhedron_finite_pool
    (hPart : IsObjectivePartition W clusters)
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hInit : ∀ q : κ, ∀ w ∈ clusters q, IsValidCutPool d A B b Y (initPools q w))
    (hC : ∀ q : κ, (C q).Finite)
    (hCValid : ∀ q : κ, ∀ cut ∈ C q, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ q : κ, ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C q, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∀ w ∈ W, ∃ q : κ, w ∈ clusters q ∧
      ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
        extraCuts.length ≤ (C q).ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C q) ∧
        IsValidCutPool d A B b Y (initPools q w ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (initPools q w ++ extraCuts) w ε xSol θSol ∧
        decomposedMGACost c d A B b Y xSol ≤ ε * (1 + δMGA) ∧
        IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xSol ∧
        (∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w xSol ≤ mgaObj w x') :=
  hPart.forall_exists_approx_certificate_of_isCompact_finite_pool
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    hε hδ hRec hNe hInit hC hCValid hCCover

end IsObjectivePartition

end PartitionTermination

section Algorithm3EndToEnd
variable {κ P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {W : Set (n → ℝ)} {β δMGA : ℝ}

private lemma decomposedMGABudget_nonneg_of_leastCostOptimalValue
    {xLS : n → ℝ} {yLS : P → m → ℝ}
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hβ : 0 ≤ β) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y) :
    0 ≤ decomposedMGABudget c d A B b Y β xLS := by
  rw [decomposedMGABudget_apply, hLS.decomposedMGACost_eq_leastCostObj]
  exact mul_nonneg (by linarith) (hLS.leastCostObj_eq_leastCostOptimalValue ▸ hCostNonneg)

private lemma nonempty_decomposedMGAFeasibleSet_of_leastCostOptimalValue
    {xLS : n → ℝ} {yLS : P → m → ℝ}
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hβ : 0 ≤ β) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y) :
    (decomposedMGAFeasibleSet c d A B b X Y
      (decomposedMGABudget c d A B b Y β xLS)).Nonempty :=
  nonempty_decomposedMGAFeasibleSet_of_leastCost hLS hβ
    (hLS.leastCostObj_eq_leastCostOptimalValue ▸ hCostNonneg)

/-- Unconditional exact end-to-end Algorithm 3 CGA theorem over compact planning and operational
domains `X` and `Y p` with a finite covering valid cut pool `C`: constructs a least-cost optimal
solution `(xLS, yLS)` and, for every MGA weight `w ∈ W`, constructs a finite cut batch
`extraCuts ⊆ C`, an optimal approximated MGA master pair `(xSol, θSol)` on
`sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts`, and periodwise optimal operational
dispatches `ySol` solving both the decomposed and monolithic MGA problems at budget
`mgaBudget c d β xLS yLS`. -/
theorem exists_forall_isMonolithicMGAOptimal_of_cga_of_isCompact_finite_pool
    {strat : CutSharingStrategy} {lsCuts : List (SharedCut P n)}
    {mgaHistory : List (List (SharedCut P n))} {idx : (n → ℝ) → ℕ}
    (hCompactX : IsCompact X) (hCompactY : ∀ p : P, IsCompact (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hβ : 0 ≤ β) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y)
    (hLSCuts : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (xLS : n → ℝ) (yLS : P → m → ℝ),
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ∀ w ∈ W, ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ)
        (ySol : P → m → ℝ),
        extraCuts.length ≤ C.ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C) ∧
        IsValidCutPool d A B b Y (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts)
          w (decomposedMGABudget c d A B b Y β xLS) xSol θSol ∧
        (∀ p : P, IsSubproblemOptimal d A B b Y p xSol (ySol p)) ∧
        IsDecomposedMGAOptimal c d A B b X Y w (decomposedMGABudget c d A B b Y β xLS) xSol ∧
        IsMonolithicMGAOptimal c d A B b X Y w (mgaBudget c d β xLS yLS) xSol ySol := by
  classical
  obtain ⟨xLS, yLS, hLS⟩ := exists_isLeastCostOptimal_of_isCompact hCompactX hCompactY hNeLC
  have hNe := nonempty_decomposedMGAFeasibleSet_of_leastCostOptimalValue hLS hβ hCostNonneg
  refine ⟨xLS, yLS, hLS, fun w _ ↦ ?_⟩
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, hDecOpt⟩ :=
    exists_poolApproxMGA_exact_termination_of_isCompact_finite_pool (w := w) hCompactX hRec hNe
      (isValidCutPool_sharedCutPool strat hLSCuts hHist (idx w)) hC hCValid hCCover
  choose ySol hySub using fun p : P ↦
    exists_isSubproblemOptimal_of_isCompact (hCompactY p) (hRec xSol hDecOpt.1.mem_plan p)
  have hMonoOpt :=
    isMonolithicMGAOptimal_of_isDecomposedMGAOptimal_and_leastCost hRec ⟨xLS, yLS, hLS⟩ hDecOpt
      hySub
  rw [decomposedMGABudget_eq_mgaBudget hLS] at hMonoOpt
  exact ⟨extraCuts, xSol, θSol, ySol, hLen, hMem, hValid, hOpt, hySub, hDecOpt, hMonoOpt⟩

/-- Unconditional exact end-to-end Algorithm 3 CGA theorem over a bounded convex polyhedral
planning domain `X` and convex polyhedral operational domains `Y p` with a finite covering valid
cut pool `C`. -/
theorem
    exists_forall_isMonolithicMGAOptimal_of_cga_of_isBounded_isConvexPolyhedron_finite_pool
    [Finite r]
    {strat : CutSharingStrategy} {lsCuts : List (SharedCut P n)}
    {mgaHistory : List (List (SharedCut P n))} {idx : (n → ℝ) → ℕ}
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hBddLC : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y))
    (hβ : 0 ≤ β) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y)
    (hLSCuts : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (xLS : n → ℝ) (yLS : P → m → ℝ),
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ∀ w ∈ W, ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ)
        (ySol : P → m → ℝ),
        extraCuts.length ≤ C.ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C) ∧
        IsValidCutPool d A B b Y (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts)
          w (decomposedMGABudget c d A B b Y β xLS) xSol θSol ∧
        (∀ p : P, IsSubproblemOptimal d A B b Y p xSol (ySol p)) ∧
        IsDecomposedMGAOptimal c d A B b X Y w (decomposedMGABudget c d A B b Y β xLS) xSol ∧
        IsMonolithicMGAOptimal c d A B b X Y w (mgaBudget c d β xLS yLS) xSol ySol := by
  obtain ⟨xLS, yLS, hLS⟩ :=
    exists_isLeastCostOptimal_of_isConvexPolyhedron hPolyX hPolyY hNeLC hBddLC
  have hNe := nonempty_decomposedMGAFeasibleSet_of_leastCostOptimalValue hLS hβ hCostNonneg
  refine ⟨xLS, yLS, hLS, fun w _ ↦ ?_⟩
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, hDecOpt⟩ :=
    exists_poolApproxMGA_exact_termination_of_isBounded_isConvexPolyhedron_finite_pool
      (w := w) hPolyX hBddX hRec hNe (isValidCutPool_sharedCutPool strat hLSCuts hHist (idx w))
      hC hCValid hCCover
  obtain ⟨ySol, hySub, hMonoOpt⟩ :=
    exists_isMonolithicMGAOptimal_of_isDecomposedMGAOptimal_and_leastCost hPolyY hRec
      ⟨xLS, yLS, hLS⟩ hDecOpt
  rw [decomposedMGABudget_eq_mgaBudget hLS] at hMonoOpt
  exact ⟨extraCuts, xSol, θSol, ySol, hLen, hMem, hValid, hOpt, hySub, hDecOpt, hMonoOpt⟩

/-- Unconditional approximate (`δMGA`) end-to-end Algorithm 3 CGA theorem over compact planning and
operational domains `X` and `Y p` with a finite covering valid cut pool `C`: constructs a least-cost
optimal solution `(xLS, yLS)` and, for every MGA weight `w ∈ W`, constructs a finite cut batch
`extraCuts ⊆ C`, an optimal approximated MGA master pair `(xSol, θSol)`, and periodwise optimal
operational dispatches `ySol` forming a `(1 + δMGA)`-budget monolithic MGA feasible solution that
dominates all nominal `mgaBudget` monolithic MGA feasible competitors. -/
theorem exists_forall_monolithicMGA_approx_of_cga_of_isCompact_finite_pool
    {strat : CutSharingStrategy} {lsCuts : List (SharedCut P n)}
    {mgaHistory : List (List (SharedCut P n))} {idx : (n → ℝ) → ℕ}
    (hCompactX : IsCompact X) (hCompactY : ∀ p : P, IsCompact (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δMGA) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y)
    (hLSCuts : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (xLS : n → ℝ) (yLS : P → m → ℝ),
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ∀ w ∈ W, ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ)
        (ySol : P → m → ℝ),
        extraCuts.length ≤ C.ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C) ∧
        IsValidCutPool d A B b Y (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts)
          w (decomposedMGABudget c d A B b Y β xLS) xSol θSol ∧
        (∀ p : P, IsSubproblemOptimal d A B b Y p xSol (ySol p)) ∧
        IsMonolithicMGAFeasible c d A B b X Y
          (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol ∧
        (∀ x' y', IsMonolithicMGAFeasible c d A B b X Y (mgaBudget c d β xLS yLS) x' y' →
          mgaObj w xSol ≤ mgaObj w x') := by
  classical
  obtain ⟨xLS, yLS, hLS⟩ := exists_isLeastCostOptimal_of_isCompact hCompactX hCompactY hNeLC
  have hEpsNonneg := decomposedMGABudget_nonneg_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hNe := nonempty_decomposedMGAFeasibleSet_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) :=
    fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS hx (hRec x hx) p
  refine ⟨xLS, yLS, hLS, fun w _ ↦ ?_⟩
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, _, hDecompFeas, hDom⟩ :=
    exists_poolApproxMGA_termination_of_isCompact_finite_pool (w := w) hCompactX hEpsNonneg hδ hRec
      hNe (isValidCutPool_sharedCutPool strat hLSCuts hHist (idx w)) hC hCValid hCCover
  choose ySol hySub using fun p : P ↦
    exists_isSubproblemOptimal_of_isCompact (hCompactY p) (hRec xSol hDecompFeas.mem_plan p)
  have hMonoFeas : IsMonolithicMGAFeasible c d A B b X Y
      (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol := by
    rw [← decomposedMGABudget_eq_mgaBudget hLS]
    exact isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hDecompFeas hySub
  refine ⟨extraCuts, xSol, θSol, ySol, hLen, hMem, hValid, hOpt, hySub, hMonoFeas,
    fun x' y' hFeas' ↦ ?_⟩
  rw [← decomposedMGABudget_eq_mgaBudget hLS] at hFeas'
  exact hDom x' (isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hFeas'
    (hBdd x' hFeas'.isLeastCostFeasible.mem_plan))

/-- Unconditional approximate (`δMGA`) end-to-end Algorithm 3 CGA theorem over a bounded convex
polyhedral planning domain `X` and convex polyhedral operational domains `Y p` with a finite
covering valid cut pool `C`. -/
theorem
    exists_forall_monolithicMGA_approx_of_cga_of_isBounded_isConvexPolyhedron_finite_pool
    [Finite r]
    {strat : CutSharingStrategy} {lsCuts : List (SharedCut P n)}
    {mgaHistory : List (List (SharedCut P n))} {idx : (n → ℝ) → ℕ}
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hBddLC : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y))
    (hβ : 0 ≤ β) (hδ : 0 ≤ δMGA) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y)
    (hLSCuts : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (xLS : n → ℝ) (yLS : P → m → ℝ),
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ∀ w ∈ W, ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ)
        (ySol : P → m → ℝ),
        extraCuts.length ≤ C.ncard ∧
        (∀ cut ∈ extraCuts, cut ∈ C) ∧
        IsValidCutPool d A B b Y (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts) ∧
        IsPoolApproxMGAOptimal c X (sharedCutPool strat lsCuts mgaHistory (idx w) ++ extraCuts)
          w (decomposedMGABudget c d A B b Y β xLS) xSol θSol ∧
        (∀ p : P, IsSubproblemOptimal d A B b Y p xSol (ySol p)) ∧
        IsMonolithicMGAFeasible c d A B b X Y
          (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol ∧
        (∀ x' y', IsMonolithicMGAFeasible c d A B b X Y (mgaBudget c d β xLS yLS) x' y' →
          mgaObj w xSol ≤ mgaObj w x') := by
  obtain ⟨xLS, yLS, hLS⟩ :=
    exists_isLeastCostOptimal_of_isConvexPolyhedron hPolyX hPolyY hNeLC hBddLC
  have hEpsNonneg := decomposedMGABudget_nonneg_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hNe := nonempty_decomposedMGAFeasibleSet_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) :=
    fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS hx (hRec x hx) p
  refine ⟨xLS, yLS, hLS, fun w _ ↦ ?_⟩
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, _, hDecompFeas, hDom⟩ :=
    exists_poolApproxMGA_termination_of_isBounded_isConvexPolyhedron_finite_pool
      (w := w) hPolyX hBddX hEpsNonneg hδ hRec hNe
      (isValidCutPool_sharedCutPool strat hLSCuts hHist (idx w)) hC hCValid hCCover
  choose ySol hySub using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPolyY p) (hRec xSol hDecompFeas.mem_plan p)
      (hBdd xSol hDecompFeas.mem_plan p)
  have hMonoFeas : IsMonolithicMGAFeasible c d A B b X Y
      (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol := by
    rw [← decomposedMGABudget_eq_mgaBudget hLS]
    exact isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hDecompFeas hySub
  refine ⟨extraCuts, xSol, θSol, ySol, hLen, hMem, hValid, hOpt, hySub, hMonoFeas,
    fun x' y' hFeas' ↦ ?_⟩
  rw [← decomposedMGABudget_eq_mgaBudget hLS] at hFeas'
  exact hDom x' (isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hFeas'
    (hBdd x' hFeas'.isLeastCostFeasible.mem_plan))

/-- Unconditional objective-partitioned approximate (`δMGA`) end-to-end Algorithm 3 CGA theorem
over compact planning and operational domains `X` and `Y p`: constructs a least-cost optimal
solution `(xLS, yLS)` and, for every MGA weight `w ∈ W`, constructs a unique cluster `q` containing
`w`, a cut batch `extraCuts ⊆ C q` of length at most `(C q).ncard`, an optimal approximated MGA
master pair `(xSol, θSol)` initialized from
`sharedCutPool (strat q) (lsCuts q) (mgaHistory q) (idx q w)`, and periodwise optimal operational
dispatches `ySol` forming a `(1 + δMGA)`-budget monolithic MGA feasible solution dominating all
nominal `mgaBudget` monolithic MGA competitors. -/
theorem IsObjectivePartition.exists_forall_monolithicMGA_approx_of_cga_of_isCompact_finite_pool
    {clusters : κ → Set (n → ℝ)}
    {strat : κ → CutSharingStrategy} {lsCuts : κ → List (SharedCut P n)}
    {mgaHistory : κ → List (List (SharedCut P n))} {idx : κ → (n → ℝ) → ℕ}
    {C : κ → Set (SharedCut P n)}
    (hPart : IsObjectivePartition W clusters)
    (hCompactX : IsCompact X) (hCompactY : ∀ p : P, IsCompact (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δMGA) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y)
    (hLSCuts : ∀ q : κ, IsValidCutPool d A B b Y (lsCuts q))
    (hHist : ∀ q : κ, ∀ l ∈ mgaHistory q, IsValidCutPool d A B b Y l)
    (hC : ∀ q : κ, (C q).Finite)
    (hCValid : ∀ q : κ, ∀ cut ∈ C q, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ q : κ, ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C q, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (xLS : n → ℝ) (yLS : P → m → ℝ),
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ∀ w ∈ W, ∃! q : κ, w ∈ clusters q ∧
        ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ)
          (ySol : P → m → ℝ),
          extraCuts.length ≤ (C q).ncard ∧
          (∀ cut ∈ extraCuts, cut ∈ C q) ∧
          IsValidCutPool d A B b Y
            (sharedCutPool (strat q) (lsCuts q) (mgaHistory q) (idx q w) ++ extraCuts) ∧
          IsPoolApproxMGAOptimal c X
            (sharedCutPool (strat q) (lsCuts q) (mgaHistory q) (idx q w) ++ extraCuts)
            w (decomposedMGABudget c d A B b Y β xLS) xSol θSol ∧
          (∀ p : P, IsSubproblemOptimal d A B b Y p xSol (ySol p)) ∧
          IsMonolithicMGAFeasible c d A B b X Y
            (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol ∧
          (∀ x' y', IsMonolithicMGAFeasible c d A B b X Y (mgaBudget c d β xLS yLS) x' y' →
            mgaObj w xSol ≤ mgaObj w x') := by
  classical
  obtain ⟨xLS, yLS, hLS⟩ := exists_isLeastCostOptimal_of_isCompact hCompactX hCompactY hNeLC
  have hEpsNonneg := decomposedMGABudget_nonneg_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hNe := nonempty_decomposedMGAFeasibleSet_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) :=
    fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS hx (hRec x hx) p
  refine ⟨xLS, yLS, hLS, fun w hw ↦ ?_⟩
  obtain ⟨q, hq, hUniq⟩ := hPart.existsUnique_cluster hw
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, _, hDecompFeas, hDom⟩ :=
    exists_poolApproxMGA_termination_of_isCompact_finite_pool (w := w) hCompactX hEpsNonneg hδ hRec
      hNe (isValidCutPool_sharedCutPool (strat q) (hLSCuts q) (hHist q) (idx q w))
      (hC q) (hCValid q) (hCCover q)
  choose ySol hySub using fun p : P ↦
    exists_isSubproblemOptimal_of_isCompact (hCompactY p) (hRec xSol hDecompFeas.mem_plan p)
  have hMonoFeas : IsMonolithicMGAFeasible c d A B b X Y
      (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol := by
    rw [← decomposedMGABudget_eq_mgaBudget hLS]
    exact isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hDecompFeas hySub
  refine ⟨q, ⟨hq, extraCuts, xSol, θSol, ySol, hLen, hMem, hValid, hOpt, hySub, hMonoFeas,
    fun x' y' hFeas' ↦ ?_⟩, fun q' hq' ↦ hUniq q' hq'.1⟩
  rw [← decomposedMGABudget_eq_mgaBudget hLS] at hFeas'
  exact hDom x' (isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hFeas'
    (hBdd x' hFeas'.isLeastCostFeasible.mem_plan))

namespace IsObjectivePartition

/-- Unconditional objective-partitioned approximate (`δMGA`) end-to-end Algorithm 3 CGA theorem
over a bounded convex polyhedral planning domain `X` and convex polyhedral operational domains
`Y p`. -/
theorem
    exists_forall_monolithicMGA_approx_of_cga_of_isBounded_isConvexPolyhedron_finite_pool
    [Finite r]
    {clusters : κ → Set (n → ℝ)}
    {strat : κ → CutSharingStrategy} {lsCuts : κ → List (SharedCut P n)}
    {mgaHistory : κ → List (List (SharedCut P n))} {idx : κ → (n → ℝ) → ℕ}
    {C : κ → Set (SharedCut P n)}
    (hPart : IsObjectivePartition W clusters)
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hBddLC : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y))
    (hβ : 0 ≤ β) (hδ : 0 ≤ δMGA) (hCostNonneg : 0 ≤ leastCostOptimalValue c d A B b X Y)
    (hLSCuts : ∀ q : κ, IsValidCutPool d A B b Y (lsCuts q))
    (hHist : ∀ q : κ, ∀ l ∈ mgaHistory q, IsValidCutPool d A B b Y l)
    (hC : ∀ q : κ, (C q).Finite)
    (hCValid : ∀ q : κ, ∀ cut ∈ C q, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ q : κ, ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C q, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (xLS : n → ℝ) (yLS : P → m → ℝ),
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ∀ w ∈ W, ∃! q : κ, w ∈ clusters q ∧
        ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ)
          (ySol : P → m → ℝ),
          extraCuts.length ≤ (C q).ncard ∧
          (∀ cut ∈ extraCuts, cut ∈ C q) ∧
          IsValidCutPool d A B b Y
            (sharedCutPool (strat q) (lsCuts q) (mgaHistory q) (idx q w) ++ extraCuts) ∧
          IsPoolApproxMGAOptimal c X
            (sharedCutPool (strat q) (lsCuts q) (mgaHistory q) (idx q w) ++ extraCuts)
            w (decomposedMGABudget c d A B b Y β xLS) xSol θSol ∧
          (∀ p : P, IsSubproblemOptimal d A B b Y p xSol (ySol p)) ∧
          IsMonolithicMGAFeasible c d A B b X Y
            (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol ∧
          (∀ x' y', IsMonolithicMGAFeasible c d A B b X Y (mgaBudget c d β xLS yLS) x' y' →
            mgaObj w xSol ≤ mgaObj w x') := by
  obtain ⟨xLS, yLS, hLS⟩ :=
    exists_isLeastCostOptimal_of_isConvexPolyhedron hPolyX hPolyY hNeLC hBddLC
  have hEpsNonneg := decomposedMGABudget_nonneg_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hNe := nonempty_decomposedMGAFeasibleSet_of_leastCostOptimalValue hLS hβ hCostNonneg
  have hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) :=
    fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS hx (hRec x hx) p
  refine ⟨xLS, yLS, hLS, fun w hw ↦ ?_⟩
  obtain ⟨q, hq, hUniq⟩ := hPart.existsUnique_cluster hw
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, _, hDecompFeas, hDom⟩ :=
    exists_poolApproxMGA_termination_of_isBounded_isConvexPolyhedron_finite_pool
      (w := w) hPolyX hBddX hEpsNonneg hδ hRec hNe
      (isValidCutPool_sharedCutPool (strat q) (hLSCuts q) (hHist q) (idx q w))
      (hC q) (hCValid q) (hCCover q)
  choose ySol hySub using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPolyY p) (hRec xSol hDecompFeas.mem_plan p)
      (hBdd xSol hDecompFeas.mem_plan p)
  have hMonoFeas : IsMonolithicMGAFeasible c d A B b X Y
      (mgaBudget c d β xLS yLS * (1 + δMGA)) xSol ySol := by
    rw [← decomposedMGABudget_eq_mgaBudget hLS]
    exact isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hDecompFeas hySub
  refine ⟨q, ⟨hq, extraCuts, xSol, θSol, ySol, hLen, hMem, hValid, hOpt, hySub, hMonoFeas,
    fun x' y' hFeas' ↦ ?_⟩, fun q' hq' ↦ hUniq q' hq'.1⟩
  rw [← decomposedMGABudget_eq_mgaBudget hLS] at hFeas'
  exact hDom x' (isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hFeas'
    (hBdd x' hFeas'.isLeastCostFeasible.mem_plan))

end IsObjectivePartition

end Algorithm3EndToEnd

end UnconditionalEndToEnd

/-! ### 5. Two-period, two-technology cut-sharing strict improvement witness -/

section Witness

private def witDY : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 then -1 else if i = 1 then (if j = 0 then -1 else 0) else (if j = 1 then -1 else 0)

private def witEY : Fin 3 → ℝ := fun i ↦ if i = 0 then -1 else 0
private def witDX : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then -1 else 0)
  else if i = 1 then (if j = 0 then 1 else 0)
  else if i = 2 then (if j = 1 then -1 else 0)
  else (if j = 1 then 1 else 0)
private def witEX : Fin 4 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 2
  else if i = 2 then 0 else 2
private def witC : Fin 2 → ℝ := fun _ ↦ 1
private def witD : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 0 else 2
private def witA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦
  Matrix.of fun i j ↦ if i = 0 ∧ j = p then -1 else 0
private def witB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
private def witRhs : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
private def witX : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2}
private def witY : Fin 2 → Set (Fin 2 → ℝ) := fun _ ↦ witDY.halfspacePolyhedron witEY
private def witXLS : Fin 2 → ℝ := fun _ ↦ 1
private def witYLS : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0

private lemma wit_isConvexPolyhedron_witX : TauCeti.IsConvexPolyhedron witX := by
  have hEq : witX = witDX.halfspacePolyhedron witEX := by
    ext x
    rw [witX, Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine ⟨fun ⟨hx0, hx0u, hx1, hx1u⟩ i ↦ ?_, fun hx ↦ ?_⟩
    · fin_cases i <;>
        simp only [witDX, witEX, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
        linarith
    · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      simp only [witDX, witEX, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hEq]
  exact isConvexPolyhedron_halfspacePolyhedron witDX witEX

private lemma wit_isSubproblemFeasible_iff (p : Fin 2) (x y_p : Fin 2 → ℝ) :
    IsSubproblemFeasible witA witB witRhs witY p x y_p ↔
      (1 ≤ y_p 0 + y_p 1 ∧ 0 ≤ y_p 0 ∧ 0 ≤ y_p 1) ∧ y_p 0 ≤ x p := by
  rw [isSubproblemFeasible_iff, witY, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def,
    Fin.forall_fin_two]
  refine and_congr ?_ ?_
  · refine ⟨fun hv ↦ ?_, fun ⟨hSum, hv0, hv1⟩ i ↦ ?_⟩
    · have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
      simp only [witDY, witEY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · fin_cases i <;>
        simp only [witDY, witEY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
        linarith
  · fin_cases p <;>
      simp only [witA, witB, witRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Pi.add_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq, true_and,
        false_and] <;>
      exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma wit_subproblemCost_eq (p : Fin 2) (x₀ : Fin 2 → ℝ) (hx₀ : 0 ≤ x₀ p) :
    subproblemCost witD witA witB witRhs witY p x₀ = 2 * (1 - min (x₀ p) 1) := by
  let yOpt : Fin 2 → ℝ := fun j ↦ if j = 0 then min (x₀ p) 1 else 1 - min (x₀ p) 1
  have hOpt : IsSubproblemOptimal witD witA witB witRhs witY p x₀ yOpt := by
    rw [isSubproblemOptimal_iff]
    refine ⟨(wit_isSubproblemFeasible_iff p x₀ yOpt).mpr ?_, fun y' hy' ↦ ?_⟩
    · simp only [yOpt, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      exact ⟨⟨by linarith, le_min hx₀ zero_le_one, sub_nonneg.mpr (min_le_right _ _)⟩,
        min_le_left _ _⟩
    · obtain ⟨⟨hSum, _, hy1⟩, hy0⟩ := (wit_isSubproblemFeasible_iff p x₀ y').mp hy'
      simp only [witD, yOpt, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        zero_mul, zero_add]
      by_cases hle : x₀ p ≤ 1
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right (le_of_not_ge hle)]; linarith
  rw [← hOpt.dotProduct_eq_subproblemCost]
  simp [witD, yOpt, dotProduct, Fin.sum_univ_two]

private lemma wit_mkValid {p : Fin 2} {pt lam : Fin 2 → ℝ} {v : ℝ} (hpt : 0 ≤ pt p)
    (hv : 2 * (1 - min (pt p) 1) = v)
    (hLag : ∀ x' y' : Fin 2 → ℝ,
      (1 ≤ y' 0 + y' 1 ∧ 0 ≤ y' 0 ∧ 0 ≤ y' 1) ∧ y' 0 ≤ x' p →
        v ≤ 2 * y' 1 + ((pt 0 - x' 0) * lam 0 + (pt 1 - x' 1) * lam 1)) :
    IsValidSharedCut witD witA witB witRhs witY ⟨p, pt, v, lam⟩ := by
  rw [isValidSharedCut_iff, isSubproblemLagrangeMultiplier_iff, wit_subproblemCost_eq p pt hpt, hv]
  refine ⟨rfl, fun x' y' hFeas' ↦ ?_⟩
  have hBound := hLag x' y' ((wit_isSubproblemFeasible_iff p x' y').mp hFeas')
  simpa [witD, dotProduct, Pi.sub_apply, Fin.sum_univ_two] using hBound

private def witPt02 : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 2
private noncomputable def witPt34 : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 / 4 else 0
private def witLam0 : Fin 2 → ℝ := fun j ↦ if j = 0 then -2 else 0
private def witLam1Half : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else -1
private def witLam1Full : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else -2

private def witCut0Slope : SharedCut (Fin 2) (Fin 2) := ⟨0, witPt02, 2, witLam0⟩
private def witCut0Zero : SharedCut (Fin 2) (Fin 2) := ⟨0, witXLS, 0, 0⟩
private def witCut1Half : SharedCut (Fin 2) (Fin 2) := ⟨1, witXLS, 0, witLam1Half⟩
private def witCut1Zero : SharedCut (Fin 2) (Fin 2) := ⟨1, witXLS, 0, 0⟩
private noncomputable def witCut1Full : SharedCut (Fin 2) (Fin 2) := ⟨1, witPt34, 2, witLam1Full⟩

private def witLsCuts : List (SharedCut (Fin 2) (Fin 2)) :=
  [witCut0Slope, witCut0Zero, witCut1Half, witCut1Zero]
private noncomputable def witMgaHistory : List (List (SharedCut (Fin 2) (Fin 2))) :=
  [[witCut1Full]]

/-- Concrete non-vacuity and strict lower-bound improvement witness on a two-period (`P = Fin 2`),
two-technology (`n = m = r = Fin 2`) polyhedral capacity expansion problem:
1. Both `X = [0, 2]²` and the operational domains `Y p` are convex polyhedra with complete
   operational recourse on `X`;
2. `(xLS, yLS)` is least-cost optimal with relative slack `β = 1 / 8` defining the MGA budget `ε`;
3. `lsCuts` and `mgaHistory` are valid shared cut pools;
4. Across MGA weight `w = (1, 1)`, the initial master lower bounds satisfy the strict two-step
   tightening chain `[] < leastCostOnlyPool lsCuts < allCutsPool lsCuts mgaHistory 1`, reaching
   `decomposedMGAOptimalValue c d A B b X Y w ε` exactly under `allCutsPool`. -/
theorem exists_twoPeriod_cutSharing_strict_improvement_witness :
    ∃ (c : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ)
      (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ)
      (X : Set (Fin 2 → ℝ)) (Y : Fin 2 → Set (Fin 2 → ℝ))
      (lsCuts : List (SharedCut (Fin 2) (Fin 2)))
      (mgaHistory : List (List (SharedCut (Fin 2) (Fin 2))))
      (w xLS xStar : Fin 2 → ℝ) (yLS : Fin 2 → Fin 2 → ℝ) (β ε : ℝ),
      0 < β ∧ β ≤ 1 ∧
      TauCeti.IsConvexPolyhedron X ∧
      (∀ p, TauCeti.IsConvexPolyhedron (Y p)) ∧
      (∀ x ∈ X, ∀ p, (subproblemFeasibleSet A B b Y p x).Nonempty) ∧
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ε = decomposedMGABudget c d A B b Y β xLS ∧
      IsValidCutPool d A B b Y lsCuts ∧
      (∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l) ∧
      IsDecomposedMGAOptimal c d A B b X Y w ε xStar ∧
      poolApproxMGAOptimalValue c X ([] : List (SharedCut (Fin 2) (Fin 2))) w ε <
        poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ∧
      poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε <
        poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory 1) w ε ∧
      poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory 1) w ε =
        decomposedMGAOptimalValue c d A B b X Y w ε := by
  have hPoly : ∀ p : Fin 2, TauCeti.IsConvexPolyhedron (witY p) :=
    fun _ ↦ isConvexPolyhedron_halfspacePolyhedron witDY witEY
  have hRec : ∀ x ∈ witX, ∀ p : Fin 2,
      (subproblemFeasibleSet witA witB witRhs witY p x).Nonempty := by
    intro x hx p
    have hxp : 0 ≤ x p := by
      fin_cases p
      · exact hx.1
      · change 0 ≤ x 1; exact hx.2.2.1
    refine ⟨fun j ↦ if j = 0 then min (x p) 1 else 1 - min (x p) 1, ?_⟩
    rw [mem_subproblemFeasibleSet_iff, wit_isSubproblemFeasible_iff]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    exact ⟨⟨by linarith, le_min hxp zero_le_one, sub_nonneg.mpr (min_le_right _ _)⟩,
      min_le_left _ _⟩
  have hLS : IsLeastCostOptimal witC witD witA witB witRhs witX witY witXLS witYLS := by
    rw [isLeastCostOptimal_iff]
    refine ⟨⟨by norm_num [witX, witXLS], fun p ↦ ?_⟩, fun x' y' hFeas' ↦ ?_⟩
    · exact (wit_isSubproblemFeasible_iff p witXLS (witYLS p)).mpr (by norm_num [witXLS, witYLS])
    · have h0 := (wit_isSubproblemFeasible_iff 0 x' (y' 0)).mp (hFeas'.2 0)
      have h1 := (wit_isSubproblemFeasible_iff 1 x' (y' 1)).mp (hFeas'.2 1)
      simp only [leastCostObj_apply, witC, witD, witXLS, witYLS, dotProduct, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul]
      linarith
  have hLSPool : IsValidCutPool witD witA witB witRhs witY witLsCuts := by
    rw [witLsCuts, isValidCutPool_cons, isValidCutPool_cons, isValidCutPool_cons,
      isValidCutPool_cons]
    refine ⟨?_, ?_, ?_, ?_, isValidCutPool_nil⟩
    · exact wit_mkValid (by norm_num [witPt02]) (by norm_num [witPt02])
        fun x' y' ⟨⟨hSum, _, _⟩, hy0⟩ ↦ by
          simp only [witPt02, witLam0, Fin.isValue, ↓reduceIte, Fin.reduceEq]; linarith
    · exact wit_mkValid (by norm_num [witXLS]) (by norm_num [witXLS])
        fun x' y' ⟨⟨_, _, hy1⟩, _⟩ ↦ by simp only [Pi.zero_apply]; linarith
    · exact wit_mkValid (by norm_num [witXLS]) (by norm_num [witXLS])
        fun x' y' ⟨⟨hSum, _, hy1⟩, hy0⟩ ↦ by
          simp only [witXLS, witLam1Half, Fin.isValue, ↓reduceIte, Fin.reduceEq]; linarith
    · exact wit_mkValid (by norm_num [witXLS]) (by norm_num [witXLS])
        fun x' y' ⟨⟨_, _, hy1⟩, _⟩ ↦ by simp only [Pi.zero_apply]; linarith
  have hHistPool : ∀ l ∈ witMgaHistory, IsValidCutPool witD witA witB witRhs witY l := by
    intro l hl
    simp only [witMgaHistory, List.mem_singleton] at hl; subst hl
    rw [isValidCutPool_cons]
    refine ⟨?_, isValidCutPool_nil⟩
    exact wit_mkValid (by norm_num [witPt34]) (by norm_num [witPt34])
      fun x' y' ⟨⟨hSum, _, _⟩, hy0⟩ ↦ by
        simp only [witPt34, witLam1Full, Fin.isValue, ↓reduceIte, Fin.reduceEq]; linarith
  have hEpsEq : decomposedMGABudget witC witD witA witB witRhs witY (1 / 8) witXLS = 9 / 4 := by
    rw [decomposedMGABudget_eq_mgaBudget hLS]
    norm_num [mgaBudget_apply, leastCostObj_apply, witC, witD, witXLS, witYLS, dotProduct,
      Fin.sum_univ_two]
  have hNilOpt : IsPoolApproxMGAOptimal witC witX
      ([] : List (SharedCut (Fin 2) (Fin 2))) (fun _ ↦ 1) (9 / 4) 0 0 := by
    rw [isPoolApproxMGAOptimal_iff, isPoolApproxMGAFeasible_iff]
    refine ⟨⟨by norm_num [witC], by norm_num [witX], fun _ h ↦ False.elim (List.not_mem_nil h)⟩,
      fun x' θ' hFeas' ↦ ?_⟩
    obtain ⟨_, ⟨hx0, _, hx1, _⟩, _⟩ := isPoolApproxMGAFeasible_iff.mp hFeas'
    simp only [mgaObj_apply, dotProduct, Fin.sum_univ_two, Pi.zero_apply, one_mul]
    linarith
  have hLSOpt : IsPoolApproxMGAOptimal witC witX (leastCostOnlyPool witLsCuts)
      (fun _ ↦ 1) (9 / 4) witPt34 (fun p ↦ if p = 0 then 1 / 2 else 1) := by
    rw [isPoolApproxMGAOptimal_iff, isPoolApproxMGAFeasible_iff]
    refine ⟨⟨by norm_num [witC, witPt34, Fin.sum_univ_two], by norm_num [witX, witPt34], ?_⟩,
      fun x' θ' hFeas' ↦ ?_⟩
    · intro cut hMem
      simp only [leastCostOnlyPool_apply, witLsCuts, List.mem_cons, List.not_mem_nil,
        or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl <;>
        norm_num [SharedCut.eval_apply, witCut0Slope, witCut0Zero, witCut1Half, witCut1Zero,
          witPt02, witXLS, witPt34, witLam0, witLam1Half, dotProduct, Fin.sum_univ_two]
    · obtain ⟨hBud', ⟨_, _, hx1', _⟩, hCuts'⟩ := isPoolApproxMGAFeasible_iff.mp hFeas'
      have hc0 := hCuts' witCut0Slope (by simp [witLsCuts])
      have hc1 := hCuts' witCut1Half (by simp [witLsCuts])
      simp only [SharedCut.eval_apply, witCut0Slope, witCut1Half, witPt02, witXLS, witLam0,
        witLam1Half, dotProduct, Pi.sub_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, mul_zero] at hc0 hc1
      simp only [witC, dotProduct, Fin.sum_univ_two, one_mul] at hBud'
      simp only [mgaObj_apply, witPt34, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, one_mul]
      linarith
  let xStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 3 / 4
  have hAllOpt : IsPoolApproxMGAOptimal witC witX (allCutsPool witLsCuts witMgaHistory 1)
      (fun _ ↦ 1) (9 / 4) xStar (fun p ↦ if p = 0 then 0 else 1 / 2) := by
    rw [isPoolApproxMGAOptimal_iff, isPoolApproxMGAFeasible_iff]
    refine ⟨⟨by norm_num [witC, xStar, Fin.sum_univ_two], by norm_num [witX, xStar], ?_⟩,
      fun x' θ' hFeas' ↦ ?_⟩
    · intro cut hMem
      simp only [allCutsPool_apply, witLsCuts, witMgaHistory, List.take_succ_cons, List.take_zero,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [SharedCut.eval_apply, witCut0Slope, witCut0Zero, witCut1Half, witCut1Zero,
          witCut1Full, witPt02, witXLS, witPt34, xStar, witLam0, witLam1Half, witLam1Full,
          dotProduct, Fin.sum_univ_two]
    · obtain ⟨hBud', _, hCuts'⟩ := isPoolApproxMGAFeasible_iff.mp hFeas'
      have hc0 := hCuts' witCut0Slope (by simp [witLsCuts])
      have hc1 := hCuts' witCut1Full (by simp [witMgaHistory])
      simp only [SharedCut.eval_apply, witCut0Slope, witCut1Full, witPt02, witPt34, witLam0,
        witLam1Full, dotProduct, Pi.sub_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, mul_zero] at hc0 hc1
      simp only [witC, dotProduct, Fin.sum_univ_two, one_mul] at hBud'
      simp only [mgaObj_apply, xStar, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, one_mul]
      linarith
  have hStarBudget : decomposedMGACost witC witD witA witB witRhs witY xStar ≤ 9 / 4 := by
    rw [decomposedMGACost_apply, Fin.sum_univ_two,
      wit_subproblemCost_eq 0 xStar (by norm_num [xStar]),
      wit_subproblemCost_eq 1 xStar (by norm_num [xStar])]
    norm_num [witC, xStar, dotProduct, Fin.sum_univ_two]
  have hAllValid := isValidCutPool_allCutsPool hLSPool hHistPool 1
  have hDecompOpt := isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal hAllValid hRec hAllOpt
    hStarBudget
  have hExactEq := (poolApproxMGAOptimalValue_eq_decomposedMGAOptimalValue_of_exact hAllValid hRec
    hAllOpt hStarBudget).1
  have hValNil : poolApproxMGAOptimalValue witC witX
      ([] : List (SharedCut (Fin 2) (Fin 2))) (fun _ ↦ 1) (9 / 4) = 0 := by
    rw [← hNilOpt.mgaObj_eq_poolApproxMGAOptimalValue]; norm_num [mgaObj_apply]
  have hValLS : poolApproxMGAOptimalValue witC witX (leastCostOnlyPool witLsCuts)
      (fun _ ↦ 1) (9 / 4) = 3 / 4 := by
    rw [← hLSOpt.mgaObj_eq_poolApproxMGAOptimalValue]
    norm_num [mgaObj_apply, witPt34, dotProduct, Fin.sum_univ_two]
  have hValAll : poolApproxMGAOptimalValue witC witX (allCutsPool witLsCuts witMgaHistory 1)
      (fun _ ↦ 1) (9 / 4) = 7 / 4 := by
    rw [← hAllOpt.mgaObj_eq_poolApproxMGAOptimalValue]
    norm_num [mgaObj_apply, xStar, dotProduct, Fin.sum_univ_two]
  refine ⟨witC, witD, witA, witB, witRhs, witX, witY, witLsCuts, witMgaHistory,
    fun _ ↦ 1, witXLS, xStar, witYLS, 1 / 8, 9 / 4, by norm_num, by norm_num,
    wit_isConvexPolyhedron_witX, hPoly, hRec, hLS, hEpsEq.symm, hLSPool, hHistPool, hDecompOpt,
    by linarith, by linarith, hExactEq⟩

/-- Concrete non-vacuity witness jointly inhabiting every hypothesis of the unconditional
finite-pool attainment, Algorithm 2/3 termination, and objective-partitioned CGA theorems on a
two-period (`P = Fin 2`), two-technology (`n = m = r = Fin 2`) compact bounded convex polyhedral
capacity expansion problem (`X = [0, 2]²`) with a nontrivial two-cluster directional objective
partition `W = clusters 0 ⊔ clusters 1`, nonnegative least-cost optimal value `0 < 2`, and an
explicit finite valid covering cut set `C` (and corresponding generator set `CGen`) covering
`subproblemCost witD witA witB witRhs witY p x` at every `x ∈ witX` and `p : Fin 2`. -/
theorem exists_twoPeriod_partitioned_cga_finite_pool_witness :
    ∃ (c : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ)
      (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ)
      (X : Set (Fin 2 → ℝ)) (Y : Fin 2 → Set (Fin 2 → ℝ))
      (W : Set (Fin 2 → ℝ)) (clusters : Fin 2 → Set (Fin 2 → ℝ))
      (xLS : Fin 2 → ℝ) (yLS : Fin 2 → Fin 2 → ℝ) (β : ℝ)
      (C : Set (SharedCut (Fin 2) (Fin 2)))
      (CGen : Set (Fin 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ))),
      0 < β ∧ β ≤ 1 ∧
      IsCompact X ∧
      TauCeti.IsConvexPolyhedron X ∧
      Bornology.IsBounded X ∧
      (∀ p, TauCeti.IsConvexPolyhedron (Y p)) ∧
      (∀ x ∈ X, ∀ p, (subproblemFeasibleSet A B b Y p x).Nonempty) ∧
      (∀ x ∈ X, ∀ p, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)) ∧
      (leastCostFeasibleSet A B b X Y).Nonempty ∧
      BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y) ∧
      0 < leastCostOptimalValue c d A B b X Y ∧
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      (decomposedMGAFeasibleSet c d A B b X Y (decomposedMGABudget c d A B b Y β xLS)).Nonempty ∧
      IsObjectivePartition W clusters ∧
      (clusters 0).Nonempty ∧ (clusters 1).Nonempty ∧
      C.Finite ∧
      (∀ cut ∈ C, IsValidSharedCut d A B b Y cut) ∧
      (∀ x ∈ X, ∀ p : Fin 2, ∃ cut ∈ C,
        cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) ∧
      CGen.Finite ∧
      (∀ g ∈ CGen, IsSubproblemLagrangeMultiplier d A B b Y g.1 g.2.1 g.2.2) ∧
      (∀ x ∈ X, ∀ p : Fin 2, ∃ x₀ lam₀, (p, x₀, lam₀) ∈ CGen ∧
        bendersAffineCut x₀ lam₀ (subproblemCost d A B b Y p x₀) x =
          subproblemCost d A B b Y p x) := by
  have hPolyX : TauCeti.IsConvexPolyhedron witX := wit_isConvexPolyhedron_witX
  have hCompactX : IsCompact witX := by
    have hEq : witX = Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2) := by
      ext x; simp [witX, Pi.le_def, Fin.forall_fin_two]; tauto
    exact hEq ▸ isCompact_Icc
  have hBddX : Bornology.IsBounded witX := hCompactX.isBounded
  have hPolyY : ∀ p : Fin 2, TauCeti.IsConvexPolyhedron (witY p) :=
    fun _ ↦ isConvexPolyhedron_halfspacePolyhedron witDY witEY
  have hRec : ∀ x ∈ witX, ∀ p : Fin 2,
      (subproblemFeasibleSet witA witB witRhs witY p x).Nonempty := by
    intro x hx p
    have hxp : 0 ≤ x p := by
      fin_cases p
      · exact hx.1
      · exact hx.2.2.1
    refine ⟨fun j ↦ if j = 0 then min (x p) 1 else 1 - min (x p) 1, ?_⟩
    rw [mem_subproblemFeasibleSet_iff, wit_isSubproblemFeasible_iff]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    exact ⟨⟨by linarith, le_min hxp zero_le_one, sub_nonneg.mpr (min_le_right _ _)⟩,
      min_le_left _ _⟩
  have hLS : IsLeastCostOptimal witC witD witA witB witRhs witX witY witXLS witYLS := by
    rw [isLeastCostOptimal_iff]
    refine ⟨⟨by norm_num [witX, witXLS], fun p ↦ ?_⟩, fun x' y' hFeas' ↦ ?_⟩
    · exact (wit_isSubproblemFeasible_iff p witXLS (witYLS p)).mpr (by norm_num [witXLS, witYLS])
    · have h0 := (wit_isSubproblemFeasible_iff 0 x' (y' 0)).mp (hFeas'.2 0)
      have h1 := (wit_isSubproblemFeasible_iff 1 x' (y' 1)).mp (hFeas'.2 1)
      simp only [leastCostObj_apply, witC, witD, witXLS, witYLS, dotProduct, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul]
      linarith
  have hNeLC : (leastCostFeasibleSet witA witB witRhs witX witY).Nonempty :=
    ⟨(witXLS, witYLS), hLS.isLeastCostFeasible⟩
  have hBddLC : BddBelow ((fun xy ↦ leastCostObj witC witD xy.1 xy.2) ''
      leastCostFeasibleSet witA witB witRhs witX witY) :=
    ⟨leastCostObj witC witD witXLS witYLS,
      fun _ ⟨⟨_, _⟩, hF, hEq⟩ ↦ hEq ▸ hLS.leastCostObj_le hF⟩
  have hBddSub : ∀ x ∈ witX, ∀ p : Fin 2,
      BddBelow ((witD p ⬝ᵥ ·) '' subproblemFeasibleSet witA witB witRhs witY p x) :=
    fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS hx (hRec x hx) p
  have hOptValPos : 0 < leastCostOptimalValue witC witD witA witB witRhs witX witY := by
    rw [← hLS.leastCostObj_eq_leastCostOptimalValue]
    norm_num [leastCostObj_apply, witC, witD, witXLS, witYLS, dotProduct, Fin.sum_univ_two]
  have hNeDecomp : (decomposedMGAFeasibleSet witC witD witA witB witRhs witX witY
      (decomposedMGABudget witC witD witA witB witRhs witY (1 / 8) witXLS)).Nonempty :=
    nonempty_decomposedMGAFeasibleSet_of_leastCost hLS (by norm_num) (by
      norm_num [leastCostObj_apply, witC, witD, witXLS, witYLS, dotProduct, Fin.sum_univ_two])
  let w₀ : Fin 2 → ℝ := fun _ ↦ 1
  let w₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 1
  let W : Set (Fin 2 → ℝ) := {w₀, w₁}
  let assign : (Fin 2 → ℝ) → Fin 2 := fun w ↦ if w 0 < 0 then 1 else 0
  let clusters : Fin 2 → Set (Fin 2 → ℝ) := fun q ↦ {w ∈ W | assign w = q}
  have hPart : IsObjectivePartition W clusters := isObjectivePartition_fibers W assign
  have hCl0 : (clusters 0).Nonempty :=
    ⟨w₀, Or.inl rfl, by norm_num [assign, w₀]⟩
  have hCl1 : (clusters 1).Nonempty :=
    ⟨w₁, Or.inr rfl, by norm_num [assign, w₁]⟩
  let cut1Slope : SharedCut (Fin 2) (Fin 2) := ⟨1, 0, 2, witLam1Full⟩
  let CList : List (SharedCut (Fin 2) (Fin 2)) :=
    [witCut0Slope, witCut0Zero, cut1Slope, witCut1Zero]
  let C : Set (SharedCut (Fin 2) (Fin 2)) := {cut | cut ∈ CList}
  have hCFin : C.Finite := CList.finite_toSet
  have hCValid : ∀ cut ∈ C, IsValidSharedCut witD witA witB witRhs witY cut := by
    intro cut hMem
    simp only [C, Set.mem_ofPred_eq, CList, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact wit_mkValid (by norm_num [witPt02]) (by norm_num [witPt02])
        fun x' y' ⟨⟨hSum, _, _⟩, hy0⟩ ↦ by
          simp only [witPt02, witLam0, Fin.isValue, ↓reduceIte, Fin.reduceEq]; linarith
    · exact wit_mkValid (by norm_num [witXLS]) (by norm_num [witXLS])
        fun x' y' ⟨⟨_, _, hy1⟩, _⟩ ↦ by simp only [Pi.zero_apply]; linarith
    · exact wit_mkValid (by norm_num) (by norm_num)
        fun x' y' ⟨⟨hSum, _, _⟩, hy0⟩ ↦ by
          simp only [witLam1Full, Pi.zero_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]; linarith
    · exact wit_mkValid (by norm_num [witXLS]) (by norm_num [witXLS])
        fun x' y' ⟨⟨_, _, hy1⟩, _⟩ ↦ by simp only [Pi.zero_apply]; linarith
  have hCCover : ∀ x ∈ witX, ∀ p : Fin 2, ∃ cut ∈ C,
      cut.period = p ∧ cut.eval x = subproblemCost witD witA witB witRhs witY p x := by
    intro x hx p
    fin_cases p
    · change ∃ cut ∈ C, cut.period = 0 ∧ cut.eval x = subproblemCost witD witA witB witRhs witY 0 x
      rw [wit_subproblemCost_eq 0 x hx.1]
      by_cases hle : x 0 ≤ 1
      · refine ⟨witCut0Slope, by simp [C, CList], rfl, ?_⟩
        rw [min_eq_left hle]
        simp only [SharedCut.eval_apply, witCut0Slope, witPt02, witLam0, dotProduct,
          Pi.sub_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        ring
      · refine ⟨witCut0Zero, by simp [C, CList], rfl, ?_⟩
        rw [min_eq_right (le_of_not_ge hle)]
        simp [SharedCut.eval_apply, witCut0Zero]
    · change ∃ cut ∈ C, cut.period = 1 ∧ cut.eval x = subproblemCost witD witA witB witRhs witY 1 x
      rw [wit_subproblemCost_eq 1 x hx.2.2.1]
      by_cases hle : x 1 ≤ 1
      · refine ⟨cut1Slope, by simp [C, CList], rfl, ?_⟩
        rw [min_eq_left hle]
        simp only [SharedCut.eval_apply, cut1Slope, witLam1Full, dotProduct,
          Pi.sub_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        ring
      · refine ⟨witCut1Zero, by simp [C, CList], rfl, ?_⟩
        rw [min_eq_right (le_of_not_ge hle)]
        simp [SharedCut.eval_apply, witCut1Zero]
  let CGen : Set (Fin 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    (fun cut : SharedCut (Fin 2) (Fin 2) ↦ (cut.period, cut.point, cut.multiplier)) '' C
  have hCGenFin : CGen.Finite := hCFin.image _
  have hCGenValid : ∀ g ∈ CGen, IsSubproblemLagrangeMultiplier witD witA witB witRhs witY
      g.1 g.2.1 g.2.2 := by
    rintro _ ⟨cut, hcut, rfl⟩
    exact (hCValid cut hcut).isSubproblemLagrangeMultiplier
  have hCGenCover : ∀ x ∈ witX, ∀ p : Fin 2, ∃ x₀ lam₀, (p, x₀, lam₀) ∈ CGen ∧
      bendersAffineCut x₀ lam₀ (subproblemCost witD witA witB witRhs witY p x₀) x =
        subproblemCost witD witA witB witRhs witY p x := by
    intro x hx p
    obtain ⟨cut, hcut, rfl, hEq⟩ := hCCover x hx p
    refine ⟨cut.point, cut.multiplier, ⟨cut, hcut, rfl⟩, ?_⟩
    rw [← (hCValid cut hcut).value_eq, bendersAffineCut_apply, ← hEq, SharedCut.eval_apply]
  exact ⟨witC, witD, witA, witB, witRhs, witX, witY, W, clusters, witXLS, witYLS, 1 / 8, C, CGen,
    by norm_num, by norm_num, hCompactX, hPolyX, hBddX, hPolyY, hRec, hBddSub, hNeLC, hBddLC,
    hOptValPos, hLS, hNeDecomp, hPart, hCl0, hCl1, hCFin, hCValid, hCCover, hCGenFin,
    hCGenValid, hCGenCover⟩

end Witness

end Papers.arxiv_2510_26029
