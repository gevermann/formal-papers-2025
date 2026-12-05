module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2511_19163.Bregman
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Group-Sparse Problem Formulation, Stationarity, and Outer GIR Iteration

This module defines the constrained nonconvex group-sparse optimization problem (3), the
vectorized concave loss/penalty notations (5), the weighted group-norm subdifferential and its
block-product characterization (Remark 1(ii), eq. (16)), KKT-type stationarity (Definition 2,
eqs. (6)–(8)), the Mangasarian–Fromovitz constraint qualification predicates (Fact 2, eq. (9)),
and the convexly relaxed outer subproblem data (11)–(12), retraction map `P_k`, and Doubly
Iteratively Reweighted (`GIR`) algorithm predicates (Algorithm 1, eqs. (13)–(15)) from Sections
1–3 of Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin Sun, *"A double iteratively reweighted algorithm
for solving group sparse nonconvex optimization models"*, `arXiv:2511.19163v1`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19163.lossPhiSum`, `lossPhiRightDerivVec`, `penaltyPsiSum`,
  `penaltyPsiRightDerivVec`, `groupPenaltyObj`, `residualLoss`, `feasibleSet`:
  vectorized loss/penalty evaluations (5) and Problem (3) objective, constraint, and feasible set.
- `Papers.arxiv_2511_19163.weightedGroupL1`, `weightedGroupSubdiff`,
  `mem_weightedGroupSubdiff_iff`:
  weighted group `ℓ_{2,1}` norm `‖ω ∘ G(x)‖₁`, convex subdifferential `∂(ω ∘ G)(x)`, and exact
  block-Cartesian product characterization `J₁ × ⋯ × J_q` (Remark 1(ii), eq. (16)).
- `Papers.arxiv_2511_19163.constraintGradHalf`, `IsStationaryPoint`, `lossSupEReal`,
  `IsSigmaNonDegenerate`, `HoldsMFCQ`:
  KKT stationarity (Definition 2, eqs. (6)–(8)) and non-degeneracy / MFCQ predicates (Fact 2,
  eq. (9)).
- `Papers.arxiv_2511_19163.girOmega`, `girRes`, `girUpsilon`, `girMatrix`, `girRhs`,
  `girSigma`, `girBall`, `girSubFeasibleSet`, `girRetract`, `girOptimalitySet`,
  `IsGirSubproblemApprox`, `IsGirRun`:
  outer subproblem data (11)–(12), retraction `P_k`, stopping criteria (13)–(15), and Algorithm 1
  runs.

## Source correspondence

- Problem (3) (`\label{Problem}`, `main.tex:293-309`) & Section 3 feasible set (`main.tex:437`):
  `groupPenaltyObj`, `residualLoss`, `feasibleSet`, `zero_notMem_feasibleSet`.
- Notation (5) (`\label{notation1}`, `main.tex:393-399`):
  `lossPhiSum`, `lossPhiRightDerivVec`, `penaltyPsiSum`, `penaltyPsiRightDerivVec`.
- Definition 2, eqs. (6)–(8) (`\label{KKT}`,
  `main.tex:403-410`): `constraintGradHalf`, `IsStationaryPoint`.
- Fact 2 predicates, eq. (9) (`\label{implyMFCQ}`, `main.tex:416-427`):
  `lossSupEReal`, `IsSigmaNonDegenerate`, `HoldsMFCQ`.
- Subproblem (11)–(12), Algorithm 1 stopping criteria (13)–(15), and Remark 1(ii) eq. (16)
  (`\label{zproblem}`, `main.tex:458-535`): `weightedGroupL1`,
  `weightedGroupSubdiff`, `mem_weightedGroupSubdiff_iff`, `girOmega`, `girRes`, `girUpsilon`,
  `girMatrix`, `girRhs`, `girSigma`, `girBall`, `girSubFeasibleSet`, `girRetract`,
  `girOptimalitySet`, `IsGirSubproblemApprox`, `IsGirRun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix Pointwise

noncomputable section

/-! ### Notation (5) and Problem (3) objective, constraint, and feasible set -/

/-- Coordinatewise sum `Φ(y) = ∑ i, φ(y_i)` for `y : EuclideanSpace ℝ (Fin m)`. -/
def lossPhiSum {m : ℕ} (φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, φ (y i)

theorem lossPhiSum_def {m : ℕ} (φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    lossPhiSum φ y = ∑ i : Fin m, φ (y i) := by
  rfl

/-- Vector of right-hand derivatives `Φ_+'(y) = (φ_+'(y_1), …, φ_+'(y_m))^T` within `[0, ∞)`. -/
def lossPhiRightDerivVec {m : ℕ} (φ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ derivWithin φ (Set.Ici 0) (y i))

theorem lossPhiRightDerivVec_def {m : ℕ} (φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    lossPhiRightDerivVec φ y =
      WithLp.toLp 2 (fun i : Fin m ↦ derivWithin φ (Set.Ici 0) (y i)) := by
  rfl

@[simp, grind =]
theorem lossPhiRightDerivVec_apply {m : ℕ} (φ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    lossPhiRightDerivVec φ y i = derivWithin φ (Set.Ici 0) (y i) := by
  rfl

/-- Coordinatewise sum `Ψ(z) = ∑ i, ψ(z_i)` for `z : EuclideanSpace ℝ (Fin q)`. -/
def penaltyPsiSum {q : ℕ} (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ i : Fin q, ψ (z i)

theorem penaltyPsiSum_def {q : ℕ} (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    penaltyPsiSum ψ z = ∑ i : Fin q, ψ (z i) := by
  rfl

/-- Vector of right-hand derivatives `Ψ_+'(z) = (ψ_+'(z_1), …, ψ_+'(z_q))^T` within `[0, ∞)`. -/
def penaltyPsiRightDerivVec {q : ℕ} (ψ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i : Fin q ↦ derivWithin ψ (Set.Ici 0) (z i))

theorem penaltyPsiRightDerivVec_def {q : ℕ} (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    penaltyPsiRightDerivVec ψ z =
      WithLp.toLp 2 (fun i : Fin q ↦ derivWithin ψ (Set.Ici 0) (z i)) := by
  rfl

@[simp, grind =]
theorem penaltyPsiRightDerivVec_apply {q : ℕ} (ψ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    penaltyPsiRightDerivVec ψ z i = derivWithin ψ (Set.Ici 0) (z i) := by
  rfl

/-- Nonconvex group-sparsity objective `Ψ(x_𝒢) = ∑ i, ψ(‖x_{𝒢_i}‖)`. -/
def groupPenaltyObj {n q : ℕ} (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  penaltyPsiSum ψ (groupNormVec 𝒢 x)

theorem groupPenaltyObj_def {n q : ℕ} (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    groupPenaltyObj ψ 𝒢 x = penaltyPsiSum ψ (groupNormVec 𝒢 x) := by
  rfl

theorem groupPenaltyObj_eq_sum {n q : ℕ} (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    groupPenaltyObj ψ 𝒢 x = ∑ i : Fin q, ψ ‖groupBlock 𝒢 i x‖ := by
  rw [groupPenaltyObj_def, penaltyPsiSum_def]
  simp

/-- Nonconvex residual loss `Φ((Ax - b) ∘ (Ax - b)) = ∑ i, φ((a_i^T x - b_i)^2)`. -/
def residualLoss {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lossPhiSum φ (hadamard (matVecLp A x - b) (matVecLp A x - b))

theorem residualLoss_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    residualLoss φ A b x = lossPhiSum φ (hadamard (matVecLp A x - b) (matVecLp A x - b)) := by
  rfl

theorem residualLoss_eq_sum {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    residualLoss φ A b x = ∑ i : Fin m, φ ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2) := by
  rw [residualLoss_def, lossPhiSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- Feasible set `𝔉 = {x ∈ ℝ^n : Φ((Ax - b) ∘ (Ax - b)) ≤ σ}` of the residual constraint. -/
def feasibleSet {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | residualLoss φ A b x ≤ σ}

theorem feasibleSet_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    feasibleSet φ A b σ = {x | residualLoss φ A b x ≤ σ} := by
  rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet φ A b σ ↔ residualLoss φ A b x ≤ σ := by
  rfl

/-- Under `IsModelAssumption ψ φ A b σ`, the origin `x = 0` does not belong to `feasibleSet`. -/
theorem zero_notMem_feasibleSet {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ feasibleSet φ A b σ := by
  rw [mem_feasibleSet_iff, residualLoss_eq_sum]
  simp only [inner_zero_right, zero_sub, neg_sq]
  exact not_le.mpr h.2.2.2.2

/-! ### Weighted group norm `‖ω ∘ G(x)‖₁` and Remark 1(ii) block subdifferential -/

/-- Weighted group `ℓ_{2,1}` norm `‖ω ∘ G(x)‖₁ = ∑ i, |ω_i ‖x_{𝒢_i}‖|`. -/
def weightedGroupL1 {n q : ℕ} (ω : EuclideanSpace ℝ (Fin q)) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin q, |hadamard ω (groupNormVec 𝒢 x) i|

theorem weightedGroupL1_def {n q : ℕ} (ω : EuclideanSpace ℝ (Fin q))
    (𝒢 : Fin q → Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedGroupL1 ω 𝒢 x = ∑ i : Fin q, |hadamard ω (groupNormVec 𝒢 x) i| := by
  rfl

/-- For nonnegative weights `ω_i ≥ 0`, `weightedGroupL1 ω 𝒢 x = ∑ i, ω_i ‖x_{𝒢_i}‖`. -/
theorem weightedGroupL1_eq_sum_of_nonneg {n q : ℕ} {ω : EuclideanSpace ℝ (Fin q)}
    (hω : ∀ i, 0 ≤ ω i) (𝒢 : Fin q → Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedGroupL1 ω 𝒢 x = ∑ i : Fin q, ω i * ‖groupBlock 𝒢 i x‖ := by
  rw [weightedGroupL1_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hadamard_apply, groupNormVec_apply]
  exact abs_of_nonneg (mul_nonneg (hω i) (norm_nonneg _))

/-- For nonnegative weights `ω_i ≥ 0`, `weightedGroupL1 ω 𝒢 x = ⟪ω, G(x)⟫`. -/
theorem weightedGroupL1_eq_inner_of_nonneg {n q : ℕ} {ω : EuclideanSpace ℝ (Fin q)}
    (hω : ∀ i, 0 ≤ ω i) (𝒢 : Fin q → Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedGroupL1 ω 𝒢 x = ⟪ω, groupNormVec 𝒢 x⟫_ℝ := by
  rw [weightedGroupL1_eq_sum_of_nonneg hω, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Convex subdifferential `∂(ω ∘ G)(x) = ω ∘ ∂G(x)` of `u ↦ ∑ i, ω_i ‖u_{𝒢_i}‖` on
`EuclideanSpace ℝ (Fin n)`. -/
def weightedGroupSubdiff {n q : ℕ} (ω : EuclideanSpace ℝ (Fin q))
    (𝒢 : Fin q → Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun u ↦ ((∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖ : ℝ) : EReal)) x

theorem weightedGroupSubdiff_def {n q : ℕ} (ω : EuclideanSpace ℝ (Fin q))
    (𝒢 : Fin q → Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedGroupSubdiff ω 𝒢 x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun u ↦ ((∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖ : ℝ) : EReal)) x := by
  rfl

/-- Unfolding characterization of `ξ ∈ weightedGroupSubdiff ω 𝒢 x` in real inequalities. -/
theorem mem_weightedGroupSubdiff_iff_forall_le {n q : ℕ} (ω : EuclideanSpace ℝ (Fin q))
    (𝒢 : Fin q → Finset (Fin n)) (x ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ weightedGroupSubdiff ω 𝒢 x ↔
      ∀ u : EuclideanSpace ℝ (Fin n),
        (∑ i : Fin q, ω i * ‖groupBlock 𝒢 i x‖) + ⟪u - x, ξ⟫_ℝ ≤
          ∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖ := by
  rw [weightedGroupSubdiff_def, TauCeti.mem_subdifferential_iff]
  constructor
  · intro h u
    have hu := h.2.2 u
    rw [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
    exact hu
  · intro h
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
    rw [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact h u

/-- **Block-Cartesian characterization of `∂(ω ∘ G)(x)`**:
under a group partition `𝒢` and nonnegative weights `ω_i ≥ 0`, `ξ ∈ weightedGroupSubdiff ω 𝒢 x`
holds if and only if for every group `i : Fin q`, `ξ_{𝒢_i} = (ω_i / ‖x_{𝒢_i}‖) x_{𝒢_i}` when
`x_{𝒢_i} ≠ 0` and `‖ξ_{𝒢_i}‖ ≤ ω_i` (i.e. `ξ_{𝒢_i} ∈ Metric.closedBall 0 (ω_i)`) when
`x_{𝒢_i} = 0`. -/
theorem mem_weightedGroupSubdiff_iff {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {ω : EuclideanSpace ℝ (Fin q)} (hω : ∀ i, 0 ≤ ω i)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ weightedGroupSubdiff ω 𝒢 x ↔
      ∀ i : Fin q,
        (groupBlock 𝒢 i x ≠ 0 →
          groupBlock 𝒢 i ξ = (ω i / ‖groupBlock 𝒢 i x‖) • groupBlock 𝒢 i x) ∧
        (groupBlock 𝒢 i x = 0 → ‖groupBlock 𝒢 i ξ‖ ≤ ω i) := by
  classical
  rw [mem_weightedGroupSubdiff_iff_forall_le]
  constructor
  · intro h i
    have hblock : ∀ w : EuclideanSpace ℝ (𝒢 i),
        ω i * ‖groupBlock 𝒢 i x‖ + ⟪w - groupBlock 𝒢 i x, groupBlock 𝒢 i ξ⟫_ℝ ≤ ω i * ‖w‖ := by
      intro w
      let z : PiLp 2 (fun j : Fin q ↦ EuclideanSpace ℝ (𝒢 j)) :=
        WithLp.toLp 2 (Function.update (fun j ↦ groupBlock 𝒢 j x) i w)
      let u : EuclideanSpace ℝ (Fin n) := (toGroupPiLp h𝒢).symm z
      have hu_block : ∀ j : Fin q, groupBlock 𝒢 j u =
          Function.update (fun k ↦ groupBlock 𝒢 k x) i w j := fun j ↦ by
        simp [u, z]
      have hineq := h u
      rw [← sum_inner_groupBlock_eq h𝒢 (u - x) ξ] at hineq
      simp_rw [groupBlock_sub, hu_block] at hineq
      have hdiff_sum : ∑ j : Fin q,
          ⟪Function.update (fun k ↦ groupBlock 𝒢 k x) i w j - groupBlock 𝒢 j x,
            groupBlock 𝒢 j ξ⟫_ℝ = ⟪w - groupBlock 𝒢 i x, groupBlock 𝒢 i ξ⟫_ℝ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Function.update_of_ne hji]
        · simp
      rw [hdiff_sum] at hineq
      have hnorm_sum : (∑ j : Fin q,
          ω j * ‖Function.update (fun k ↦ groupBlock 𝒢 k x) i w j‖) -
          (∑ j : Fin q, ω j * ‖groupBlock 𝒢 j x‖) =
          ω i * ‖w‖ - ω i * ‖groupBlock 𝒢 i x‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Function.update_of_ne hji]
        · simp
      linarith
    have hnorm_ξ : ‖groupBlock 𝒢 i ξ‖ ≤ ω i := by
      have hw := hblock (groupBlock 𝒢 i x + groupBlock 𝒢 i ξ)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hw
      have htri : ω i * ‖groupBlock 𝒢 i x + groupBlock 𝒢 i ξ‖ ≤
          ω i * ‖groupBlock 𝒢 i x‖ + ω i * ‖groupBlock 𝒢 i ξ‖ :=
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hω i)).trans_eq (mul_add _ _ _)
      have hsq : ‖groupBlock 𝒢 i ξ‖ ^ 2 ≤ ω i * ‖groupBlock 𝒢 i ξ‖ := by linarith
      by_cases h0 : ‖groupBlock 𝒢 i ξ‖ = 0
      · rw [h0]; exact hω i
      · have hpos : 0 < ‖groupBlock 𝒢 i ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    refine ⟨fun hx_ne ↦ ?_, fun _ ↦ hnorm_ξ⟩
    have hx_pos : 0 < ‖groupBlock 𝒢 i x‖ := norm_pos_iff.mpr hx_ne
    have hw0 := hblock 0
    simp only [zero_sub, inner_neg_left, norm_zero, mul_zero] at hw0
    have hw2 := hblock ((2 : ℝ) • groupBlock 𝒢 i x)
    have h2sub : (2 : ℝ) • groupBlock 𝒢 i x - groupBlock 𝒢 i x = groupBlock 𝒢 i x := by
      rw [two_smul, add_sub_cancel_left]
    rw [h2sub, norm_smul, Real.norm_of_nonneg zero_le_two] at hw2
    have hinner_eq : ⟪groupBlock 𝒢 i x, groupBlock 𝒢 i ξ⟫_ℝ = ω i * ‖groupBlock 𝒢 i x‖ := by
      linarith
    have hdiff_zero : ‖groupBlock 𝒢 i ξ - (ω i / ‖groupBlock 𝒢 i x‖) • groupBlock 𝒢 i x‖ ^ 2 ≤
        0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg (hω i) hx_pos.le),
        real_inner_smul_right, real_inner_comm (groupBlock 𝒢 i x) (groupBlock 𝒢 i ξ), hinner_eq]
      have hdiv_norm : ω i / ‖groupBlock 𝒢 i x‖ * ‖groupBlock 𝒢 i x‖ = ω i :=
        div_mul_cancel₀ (ω i) hx_pos.ne'
      have hmid : ω i / ‖groupBlock 𝒢 i x‖ * (ω i * ‖groupBlock 𝒢 i x‖) = ω i ^ 2 := by
        field_simp [hx_pos.ne']
      rw [hdiv_norm, hmid]
      have hsq_le : ‖groupBlock 𝒢 i ξ‖ ^ 2 ≤ ω i ^ 2 := by
        nlinarith [hnorm_ξ, norm_nonneg (groupBlock 𝒢 i ξ), hω i]
      linarith
    have hnorm0 : ‖groupBlock 𝒢 i ξ - (ω i / ‖groupBlock 𝒢 i x‖) • groupBlock 𝒢 i x‖ = 0 := by
      nlinarith [sq_nonneg ‖groupBlock 𝒢 i ξ - (ω i / ‖groupBlock 𝒢 i x‖) • groupBlock 𝒢 i x‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro h u
    rw [← sum_inner_groupBlock_eq h𝒢 (u - x) ξ, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [groupBlock_sub, inner_sub_left]
    by_cases hx0 : groupBlock 𝒢 i x = 0
    · have hξ := (h i).2 hx0
      simp only [hx0, norm_zero, mul_zero, inner_zero_left, sub_zero, zero_add]
      exact (real_inner_le_norm _ _).trans
        ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hξ (norm_nonneg _)))
    · have hξ := (h i).1 hx0
      have hx_pos : 0 < ‖groupBlock 𝒢 i x‖ := norm_pos_iff.mpr hx0
      rw [hξ, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hcancel : ω i / ‖groupBlock 𝒢 i x‖ * ‖groupBlock 𝒢 i x‖ ^ 2 =
          ω i * ‖groupBlock 𝒢 i x‖ := by
        field_simp [hx_pos.ne']
      have hcs : ⟪groupBlock 𝒢 i u, groupBlock 𝒢 i x⟫_ℝ ≤
          ‖groupBlock 𝒢 i u‖ * ‖groupBlock 𝒢 i x‖ :=
        real_inner_le_norm _ _
      have hmul : ω i / ‖groupBlock 𝒢 i x‖ * ⟪groupBlock 𝒢 i u, groupBlock 𝒢 i x⟫_ℝ ≤
          ω i * ‖groupBlock 𝒢 i u‖ := by
        calc
          ω i / ‖groupBlock 𝒢 i x‖ * ⟪groupBlock 𝒢 i u, groupBlock 𝒢 i x⟫_ℝ
            ≤ ω i / ‖groupBlock 𝒢 i x‖ * (‖groupBlock 𝒢 i u‖ * ‖groupBlock 𝒢 i x‖) :=
              mul_le_mul_of_nonneg_left hcs (div_nonneg (hω i) hx_pos.le)
          _ = ω i * ‖groupBlock 𝒢 i u‖ := by field_simp [hx_pos.ne']
      linarith

/-! ### Definition 2 (Stationarity) and Fact 2 (MFCQ) predicates -/

/-- Half-gradient `∑ i, φ_+'((a_i^T x - b_i)^2) (a_i^T x - b_i) a_i` of the constraint loss. -/
def constraintGradHalf {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin m,
    (derivWithin φ (Set.Ici 0) ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2) *
      (⟪rowVec A i, x⟫_ℝ - b i)) • rowVec A i

theorem constraintGradHalf_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    constraintGradHalf φ A b x =
      ∑ i : Fin m,
        (derivWithin φ (Set.Ici 0) ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2) *
          (⟪rowVec A i, x⟫_ℝ - b i)) • rowVec A i := by
  rfl

/-- KKT-type stationarity of `x ∈ ℝ^n` for the constrained group-sparse problem: there exists
`λ ≥ 0` satisfying complementary slackness, primal feasibility, and
`0 ∈ Ψ_+'(x_𝒢) ∘ ∂G(x) + 2 λ ∑ i, φ_+'((a_i^T x - b_i)^2) (a_i^T x - b_i) a_i`. -/
def IsStationaryPoint {m n q : ℕ} (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧
    lam * (residualLoss φ A b x - σ) = 0 ∧
    residualLoss φ A b x ≤ σ ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      weightedGroupSubdiff (penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 x)) 𝒢 x +
        {(2 * lam) • constraintGradHalf φ A b x}

theorem isStationaryPoint_def {m n q : ℕ} (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint ψ φ 𝒢 A b σ x =
      (∃ lam : ℝ, 0 ≤ lam ∧
        lam * (residualLoss φ A b x - σ) = 0 ∧
        residualLoss φ A b x ≤ σ ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          weightedGroupSubdiff (penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 x)) 𝒢 x +
            {(2 * lam) • constraintGradHalf φ A b x}) := by
  rfl

@[simp, grind =]
theorem isStationaryPoint_iff {m n q : ℕ} {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint ψ φ 𝒢 A b σ x ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        lam * (residualLoss φ A b x - σ) = 0 ∧
        residualLoss φ A b x ≤ σ ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          weightedGroupSubdiff (penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 x)) 𝒢 x +
            {(2 * lam) • constraintGradHalf φ A b x} := by
  rfl

/-- Extended-real supremum `φ̄ = sup_{t ∈ [0, ∞)} φ(t) ∈ [-∞, +∞]` of `φ` over `[0, ∞)`. -/
def lossSupEReal (φ : ℝ → ℝ) : EReal :=
  ⨆ t ∈ Set.Ici (0 : ℝ), (φ t : EReal)

theorem lossSupEReal_def (φ : ℝ → ℝ) :
    lossSupEReal φ = ⨆ t ∈ Set.Ici (0 : ℝ), (φ t : EReal) := by
  rfl

/-- Constraint-level non-degeneracy condition `σ ∉ {k φ̄ : k = 1, …, m}` in `EReal`. -/
def IsSigmaNonDegenerate (φ : ℝ → ℝ) (m : ℕ) (σ : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 m, (σ : EReal) ≠ (k : EReal) * lossSupEReal φ

theorem isSigmaNonDegenerate_def (φ : ℝ → ℝ) (m : ℕ) (σ : ℝ) :
    IsSigmaNonDegenerate φ m σ =
      (∀ k ∈ Finset.Icc 1 m, (σ : EReal) ≠ (k : EReal) * lossSupEReal φ) := by
  rfl

@[simp, grind =]
theorem isSigmaNonDegenerate_iff {φ : ℝ → ℝ} {m : ℕ} {σ : ℝ} :
    IsSigmaNonDegenerate φ m σ ↔
      ∀ k ∈ Finset.Icc 1 m, (σ : EReal) ≠ (k : EReal) * lossSupEReal φ := by
  rfl

/-- Mangasarian–Fromovitz constraint qualification on the boundary `residualLoss φ A b x = σ`:
`Φ((Ax - b) ∘ (Ax - b)) = σ ⟹ ∑ i, φ_+'((a_i^T x - b_i)^2) (a_i^T x - b_i) a_i ≠ 0`. -/
def HoldsMFCQ {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), residualLoss φ A b x = σ → constraintGradHalf φ A b x ≠ 0

theorem holdsMFCQ_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    HoldsMFCQ φ A b σ =
      (∀ x : EuclideanSpace ℝ (Fin n),
        residualLoss φ A b x = σ → constraintGradHalf φ A b x ≠ 0) := by
  rfl

@[simp, grind =]
theorem holdsMFCQ_iff {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} :
    HoldsMFCQ φ A b σ ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        residualLoss φ A b x = σ → constraintGradHalf φ A b x ≠ 0 := by
  rfl

/-! ### Section 3 subproblem data (12), retraction `P_k`, and Algorithm 1 (`GIR`) -/

/-- Reweighted group penalty vector `ω_𝒢^k = Ψ_+'(x_𝒢^k)` at outer iterate `xk`. -/
def girOmega {n q : ℕ} (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin q) :=
  penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 xk)

theorem girOmega_def {n q : ℕ} (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) :
    girOmega ψ 𝒢 xk = penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 xk) := by
  rfl

@[simp, grind =]
theorem girOmega_apply {n q : ℕ} (ψ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) (i : Fin q) :
    girOmega ψ 𝒢 xk i = derivWithin ψ (Set.Ici 0) ‖groupBlock 𝒢 i xk‖ := by
  rfl

/-- Residual vector `y^k = A x^k - b` at outer iterate `xk`. -/
def girRes {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  matVecLp A xk - b

theorem girRes_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) :
    girRes A b xk = matVecLp A xk - b := by
  rfl

@[simp, grind =]
theorem girRes_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    girRes A b xk i = ⟪rowVec A i, xk⟫_ℝ - b i := by
  rw [girRes_def, PiLp.sub_apply, matVecLp_apply]

/-- Square-root loss-weight vector `υ^k = √(Φ_+'(y^k ∘ y^k))` at outer iterate `xk`. -/
def girUpsilon {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦
    Real.sqrt (derivWithin φ (Set.Ici 0) ((girRes A b xk i) ^ 2)))

theorem girUpsilon_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    girUpsilon φ A b xk =
      WithLp.toLp 2 (fun i : Fin m ↦
        Real.sqrt (derivWithin φ (Set.Ici 0) ((girRes A b xk i) ^ 2))) := by
  rfl

@[simp, grind =]
theorem girUpsilon_apply {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    girUpsilon φ A b xk i =
      Real.sqrt (derivWithin φ (Set.Ici 0) ((girRes A b xk i) ^ 2)) := by
  rfl

/-- Reweighted constraint matrix `A_k = Diag(υ^k) A` at outer iterate `xk`. -/
def girMatrix {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin m ↦ girUpsilon φ A b xk i) * A

theorem girMatrix_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    girMatrix φ A b xk = Matrix.diagonal (fun i : Fin m ↦ girUpsilon φ A b xk i) * A := by
  rfl

@[simp]
theorem girMatrix_apply {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    girMatrix φ A b xk i j = girUpsilon φ A b xk i * A i j := by
  rw [girMatrix_def, Matrix.diagonal_mul]

/-- Reweighted right-hand side `b^k = υ^k ∘ b` at outer iterate `xk`. -/
def girRhs {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  hadamard (girUpsilon φ A b xk) b

theorem girRhs_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    girRhs φ A b xk = hadamard (girUpsilon φ A b xk) b := by
  rfl

@[simp, grind =]
theorem girRhs_apply {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    girRhs φ A b xk i = girUpsilon φ A b xk i * b i := by
  rw [girRhs_def, hadamard_apply]

/-- Row `i` of `girMatrix φ A b xk` equals `υ_i^k • rowVec A i`. -/
@[simp]
theorem rowVec_girMatrix {m n : ℕ} (φ : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    rowVec (girMatrix φ A b xk) i = girUpsilon φ A b xk i • rowVec A i := by
  ext j
  simp

/-- Coordinate formula `(A_k x - b^k)_i = υ_i^k (a_i^T x - b_i)`. -/
theorem matVecLp_girMatrix_sub_girRhs_apply {m n : ℕ} (φ : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk) i =
      girUpsilon φ A b xk i * (⟪rowVec A i, x⟫_ℝ - b i) := by
  rw [PiLp.sub_apply, matVecLp_apply, rowVec_girMatrix, real_inner_smul_left, girRhs_apply]
  ring

/-- Relaxed radius parameter `σ_k = σ + ‖A_k x^k - b^k‖^2 - Φ(y^k ∘ y^k)` at `xk`. -/
def girSigma {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ + ‖matVecLp (girMatrix φ A b xk) xk - girRhs φ A b xk‖ ^ 2 - residualLoss φ A b xk

theorem girSigma_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    girSigma φ A b σ xk =
      σ + ‖matVecLp (girMatrix φ A b xk) xk - girRhs φ A b xk‖ ^ 2 - residualLoss φ A b xk := by
  rfl

/-- Euclidean slack ball `U^k = {u ∈ ℝ^m : ‖u‖^2 ≤ σ_k}` of the relaxed outer subproblem. -/
def girBall {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ‖u‖ ^ 2 ≤ girSigma φ A b σ xk}

theorem girBall_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    girBall φ A b σ xk = {u | ‖u‖ ^ 2 ≤ girSigma φ A b σ xk} := by
  rfl

@[simp, grind =]
theorem mem_girBall_iff {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ girBall φ A b σ xk ↔ ‖u‖ ^ 2 ≤ girSigma φ A b σ xk := by
  rfl

/-- Subproblem feasible set `𝔉_k = {x ∈ ℝ^n : ‖A_k x - b^k‖^2 ≤ σ_k}` at outer iterate `xk`. -/
def girSubFeasibleSet {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖ ^ 2 ≤ girSigma φ A b σ xk}

theorem girSubFeasibleSet_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    girSubFeasibleSet φ A b σ xk =
      {x | ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖ ^ 2 ≤ girSigma φ A b σ xk} := by
  rfl

@[simp, grind =]
theorem mem_girSubFeasibleSet_iff {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk x : EuclideanSpace ℝ (Fin n)} :
    x ∈ girSubFeasibleSet φ A b σ xk ↔
      ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖ ^ 2 ≤ girSigma φ A b σ xk := by
  rfl

/-- Feasibility retraction `P_k : ℝ^n → ℝ^n` radially contracting toward `A^† b` onto `𝔉_k`. -/
def girRetract {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let r := ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖
  let σk := girSigma φ A b σ xk
  if r ^ 2 ≤ σk then x
  else (1 - Real.sqrt σk / r) • pinvVec A b + (Real.sqrt σk / r) • x

theorem girRetract_def {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    girRetract φ A b σ xk x =
      if ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖ ^ 2 ≤ girSigma φ A b σ xk then x
      else
        (1 - Real.sqrt (girSigma φ A b σ xk) /
            ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖) • pinvVec A b +
          (Real.sqrt (girSigma φ A b σ xk) /
            ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖) • x := by
  rfl

/-- Composite KKT residual set `∂(ω_𝒢^k ∘ G)(x̃) + A_k^T N_{U^k}(ũ)` of the outer subproblem. -/
def girOptimalitySet {m n q : ℕ} (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk xTilde : EuclideanSpace ℝ (Fin n)) (uTilde : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  weightedGroupSubdiff (girOmega ψ 𝒢 xk) 𝒢 xTilde +
    (matVecLp (girMatrix φ A b xk)ᵀ) ''
      VariationalAnalysis.convexNormalCone (girBall φ A b σ xk) uTilde

theorem girOptimalitySet_def {m n q : ℕ} (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk xTilde : EuclideanSpace ℝ (Fin n)) (uTilde : EuclideanSpace ℝ (Fin m)) :
    girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde =
      weightedGroupSubdiff (girOmega ψ 𝒢 xk) 𝒢 xTilde +
        (matVecLp (girMatrix φ A b xk)ᵀ) ''
          VariationalAnalysis.convexNormalCone (girBall φ A b σ xk) uTilde := by
  rfl

/-- Inexact outer subproblem termination conditions at iterate `xk`: Bregman optimality-set
distance at most `εk`, linear constraint residual at most `εk`, and retracted objective at most
`‖ω_𝒢^k ∘ G(xk)‖₁ + μk`. -/
def IsGirSubproblemApprox {m n q : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (εk μk : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin n)) (uTilde : EuclideanSpace ℝ (Fin m)) : Prop :=
  bregmanSetDist f (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) 0 ≤ (εk : EReal) ∧
    ‖matVecLp (girMatrix φ A b xk) xTilde - girRhs φ A b xk - uTilde‖ ≤ εk ∧
    weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 (girRetract φ A b σ xk xTilde) ≤
      weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xk + μk

theorem isGirSubproblemApprox_def {m n q : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (εk μk : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin n)) (uTilde : EuclideanSpace ℝ (Fin m)) :
    IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk xTilde uTilde =
      (bregmanSetDist f (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) 0 ≤ (εk : EReal) ∧
        ‖matVecLp (girMatrix φ A b xk) xTilde - girRhs φ A b xk - uTilde‖ ≤ εk ∧
        weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 (girRetract φ A b σ xk xTilde) ≤
          weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xk + μk) := by
  rfl

@[simp, grind =]
theorem isGirSubproblemApprox_iff {m n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {εk μk : ℝ}
    {xTilde : EuclideanSpace ℝ (Fin n)} {uTilde : EuclideanSpace ℝ (Fin m)} :
    IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk xTilde uTilde ↔
      bregmanSetDist f (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) 0 ≤ (εk : EReal) ∧
        ‖matVecLp (girMatrix φ A b xk) xTilde - girRhs φ A b xk - uTilde‖ ≤ εk ∧
        weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 (girRetract φ A b σ xk xTilde) ≤
          weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xk + μk := by
  rfl

/-- Execution trace of the Doubly Iteratively Reweighted (`GIR`) method: positive diminishing
`τ_k → 0`, positive summable `μ_k`, initial iterate `x^0 = A^† b`, and for every `k ≥ 0`,
`ε_k ∈ (0, min{σ_k, √σ_k, τ_k}]`, `(x̃^{k+1}, ũ^{k+1})` satisfies `IsGirSubproblemApprox`, and
`x^{k+1} = P_k(x̃^{k+1})`. -/
def IsGirRun {m n q : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (τSeq μSeq εSeq : ℕ → ℝ)
    (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k, 0 < τSeq k) ∧
    Tendsto τSeq atTop (𝓝 0) ∧
    (∀ k, 0 < μSeq k) ∧
    Summable μSeq ∧
    xSeq 0 = pinvVec A b ∧
    ∀ k,
      0 < εSeq k ∧
      εSeq k ≤ min (girSigma φ A b σ (xSeq k))
        (min (Real.sqrt (girSigma φ A b σ (xSeq k))) (τSeq k)) ∧
      IsGirSubproblemApprox f ψ φ 𝒢 A b σ (xSeq k) (εSeq k) (μSeq k)
        (xTildeSeq (k + 1)) (uTildeSeq (k + 1)) ∧
      xSeq (k + 1) = girRetract φ A b σ (xSeq k) (xTildeSeq (k + 1))

theorem isGirRun_def {m n q : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (τSeq μSeq εSeq : ℕ → ℝ)
    (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq =
      ((∀ k, 0 < τSeq k) ∧
        Tendsto τSeq atTop (𝓝 0) ∧
        (∀ k, 0 < μSeq k) ∧
        Summable μSeq ∧
        xSeq 0 = pinvVec A b ∧
        ∀ k,
          0 < εSeq k ∧
          εSeq k ≤ min (girSigma φ A b σ (xSeq k))
            (min (Real.sqrt (girSigma φ A b σ (xSeq k))) (τSeq k)) ∧
          IsGirSubproblemApprox f ψ φ 𝒢 A b σ (xSeq k) (εSeq k) (μSeq k)
            (xTildeSeq (k + 1)) (uTildeSeq (k + 1)) ∧
          xSeq (k + 1) = girRetract φ A b σ (xSeq k) (xTildeSeq (k + 1))) := by
  rfl

@[simp, grind =]
theorem isGirRun_iff {m n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {τSeq μSeq εSeq : ℕ → ℝ}
    {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq ↔
      (∀ k, 0 < τSeq k) ∧
        Tendsto τSeq atTop (𝓝 0) ∧
        (∀ k, 0 < μSeq k) ∧
        Summable μSeq ∧
        xSeq 0 = pinvVec A b ∧
        ∀ k,
          0 < εSeq k ∧
          εSeq k ≤ min (girSigma φ A b σ (xSeq k))
            (min (Real.sqrt (girSigma φ A b σ (xSeq k))) (τSeq k)) ∧
          IsGirSubproblemApprox f ψ φ 𝒢 A b σ (xSeq k) (εSeq k) (μSeq k)
            (xTildeSeq (k + 1)) (uTildeSeq (k + 1)) ∧
          xSeq (k + 1) = girRetract φ A b σ (xSeq k) (xTildeSeq (k + 1)) := by
  rfl

end

end Papers.arxiv_2511_19163
