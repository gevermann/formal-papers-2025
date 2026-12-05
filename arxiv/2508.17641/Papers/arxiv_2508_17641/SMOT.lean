/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17641.ProblemFormulation

/-!
# Entropic Super-Martingale Optimal Transport (SMOT): Duality, Calculus, and Reduced Hessian

Formalizes SMOT feasibility, Birkhoff expected position, standard-form entropic LP bridge,
decreasing-`W` strict feasibility, Lagrangian/Fang dual, strong duality, Gibbs attainment, Fréchet
calculus, scaling optimality, and reduced Hessian $\nabla^2_{\mathbf{h}} g$ (`arXiv:2508.17641`,
Sections 1, 2, 5, Appendix B.2) in `namespace Papers.arxiv_2508_17641`.

## Formalization Notes
None. (Section 2.2 line 184 writes $p_{ij}$ for product $i$ at position $j$, whereas line 188
writes $\sum_k P_{kj} k$ for product $j$, swapping row/column roles consistently with line 193.)
-/

public section
open Filter LinearProgramming Set Topology
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. SMOT Conditional Expectation, Birkhoff Expected Position, and Monotonicity -/
section SmotPolytopeAndRanking
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] {r : ι → ℝ} {c : κ → ℝ}

/-- Pointwise characterization of `smotFeasible` when `V j k = v j k` and `W i k = r i * w i k`. -/
theorem mem_smotFeasible_pointwise_iff {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ}
    {v : κ → δ → ℝ} {w : ι → δ → ℝ} (hV : ∀ j k, V j k = v j k)
    (hW : ∀ i k, W i k = r i * w i k) (P : Matrix ι κ ℝ) :
    P ∈ smotFeasible r c V W ↔ (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧
      ∀ i k, r i * w i k ≤ ∑ j, P i j * v j k := by
  rw [mem_smotFeasible_iff]; simp only [Matrix.mul_apply, hV, hW]

/-- Conditional expectation inequality `w i k ≤ (∑ j, P i j)⁻¹ * ∑ j, P i j * v j k` (`0 < r i`). -/
theorem condExp_ge_of_mem_smotFeasible {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ}
    {v : κ → δ → ℝ} {w : ι → δ → ℝ} (hV : ∀ j k, V j k = v j k)
    (hW : ∀ i k, W i k = r i * w i k) {P : Matrix ι κ ℝ}
    (hP : P ∈ smotFeasible r c V W) {i : ι} (hri : 0 < r i) (k : δ) :
    w i k ≤ (∑ j, P i j)⁻¹ * ∑ j, P i j * v j k := by
  obtain ⟨_, hmarg, hpt⟩ := (mem_smotFeasible_pointwise_iff hV hW P).mp hP
  rw [((Matrix.hasMarginals_def _ _ _).mp hmarg).1 i]
  have hmul := mul_le_mul_of_nonneg_left (hpt i k) (inv_nonneg.mpr hri.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hri.ne', one_mul] at hmul

/-- One-dimensional specialization of `smotFeasible` to vector constraints `P *ᵥ v ≥ w`. -/
theorem mem_smotFeasible_vec_iff {δ : Type*} [Unique δ] {v : κ → ℝ} {w : ι → ℝ}
    {P : Matrix ι κ ℝ} :
    P ∈ smotFeasible r c (Matrix.of fun j (_ : δ) ↦ v j) (Matrix.of fun i (_ : δ) ↦ w i) ↔
      (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P r c ∧ w ≤ P *ᵥ v := by
  rw [mem_smotFeasible_iff]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h i ↦ by simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h i default,
    fun h i _ ↦ by simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h i⟩

/-- Expected-position formula `∑ i, P i j * pos i = ∑ σ, p σ * pos (σ⁻¹ j)` (line 188). -/
theorem barycenterPos_eq_of_mem_doublyStochastic [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) (pos : ι → ℝ) :
    ∃ p : Equiv.Perm ι → ℝ, (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧ P = ∑ σ, p σ • σ.permMatrix ℝ ∧
      ∀ j : ι, ∑ i, P i j * pos i = ∑ σ, p σ * pos (σ⁻¹ j) := by
  obtain ⟨p, hp0, hp1, hPeq, _⟩ := exists_stochasticRanking_of_mem_doublyStochastic hP 0
  refine ⟨p, hp0, hp1, hPeq, fun j ↦ ?_⟩
  have hperm (σ : Equiv.Perm ι) : ∑ i, (σ.permMatrix ℝ) i j * pos i = pos (σ⁻¹ j) := by
    simpa [Matrix.vecMul, dotProduct, mul_comm] using
      congrFun (Matrix.vecMul_permMatrix (v := pos) (σ := σ)) j
  simp only [hPeq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hperm]

/-- Antitonicity of `smotFeasible` in `W`: decreasing `W` enlarges the feasible set. -/
theorem smotFeasible_mono_W {V : Matrix κ δ ℝ} {W W' : Matrix ι δ ℝ}
    (hW : ∀ i k, W' i k ≤ W i k) : smotFeasible r c V W ⊆ smotFeasible r c V W' := fun _ hP ↦
  let ⟨hnn, hmarg, hPV⟩ := mem_smotFeasible_iff.mp hP
  mem_smotFeasible_iff.mpr ⟨hnn, hmarg, fun i k ↦ (hW i k).trans (hPV i k)⟩
end SmotPolytopeAndRanking

/-! ### 2. Entropic SMOT Standard-Form Bridge & Decreasing-`W` Strict Feasibility -/
/-- Standard-form primal variable index type for SMOT slacks `(P, S)`. -/
abbrev SmotVar (ι κ δ : Type*) := (ι × κ) ⊕ (ι × δ)
/-- Standard-form constraint index type for `P *ᵥ 1 = r`, `Pᵀ *ᵥ 1 = c`, `P * V - S = W`. -/
abbrev SmotCons (ι κ δ : Type*) := ι ⊕ κ ⊕ (ι × δ)
/-- Two-block slack pair `(P, S)` for entropic SMOT. -/
abbrev SmotSlack (ι κ δ : Type*) := Matrix ι κ ℝ × Matrix ι δ ℝ
/-- Three-block dual multiplier tuple `(x, y, A)` for entropic SMOT. -/
abbrev SmotDualTuple (ι κ δ : Type*) := (ι → ℝ) × (κ → ℝ) × Matrix ι δ ℝ

section PackingAndSlack
variable {ι κ δ : Type*}

/-- Pack `(P, S) : SmotSlack ι κ δ` into `SmotVar ι κ δ → ℝ`. -/
def packSmotVar (p : SmotSlack ι κ δ) : SmotVar ι κ δ → ℝ
  | Sum.inl (i, j) => p.1 i j | Sum.inr (i, k) => p.2 i k
theorem packSmotVar_def (p : SmotSlack ι κ δ) : packSmotVar p = fun
    | Sum.inl (i, j) => p.1 i j | Sum.inr (i, k) => p.2 i k := by
  ext v; rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem packSmotVar_inl (p : SmotSlack ι κ δ) (q : ι × κ) :
    packSmotVar p (Sum.inl q) = p.1 q.1 q.2 := by rfl
@[simp, grind =] theorem packSmotVar_inr (p : SmotSlack ι κ δ) (q : ι × δ) :
    packSmotVar p (Sum.inr q) = p.2 q.1 q.2 := by rfl

/-- Unpack `z : SmotVar ι κ δ → ℝ` into `(P, S) : SmotSlack ι κ δ`. -/
def unpackSmotVar (z : SmotVar ι κ δ → ℝ) : SmotSlack ι κ δ :=
  (Matrix.of fun i j ↦ z (Sum.inl (i, j)), Matrix.of fun i k ↦ z (Sum.inr (i, k)))
theorem unpackSmotVar_def (z : SmotVar ι κ δ → ℝ) : unpackSmotVar z =
    (Matrix.of fun i j ↦ z (Sum.inl (i, j)), Matrix.of fun i k ↦ z (Sum.inr (i, k))) := by rfl
@[simp, grind =] theorem unpackSmotVar_fst_apply (z : SmotVar ι κ δ → ℝ) (i : ι) (j : κ) :
    (unpackSmotVar z).1 i j = z (Sum.inl (i, j)) := by rfl
@[simp, grind =] theorem unpackSmotVar_snd_apply (z : SmotVar ι κ δ → ℝ) (i : ι) (k : δ) :
    (unpackSmotVar z).2 i k = z (Sum.inr (i, k)) := by rfl
@[simp, grind =] theorem unpackSmotVar_packSmotVar (p : SmotSlack ι κ δ) :
    unpackSmotVar (packSmotVar p) = p := by rcases p with ⟨_, _⟩; rfl
@[simp, grind =] theorem packSmotVar_unpackSmotVar (z : SmotVar ι κ δ → ℝ) :
    packSmotVar (unpackSmotVar z) = z := by ext v; rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Pack `(x, y, A) : SmotDualTuple ι κ δ` into `SmotCons ι κ δ → ℝ`. -/
def packSmotDual (d : SmotDualTuple ι κ δ) : SmotCons ι κ δ → ℝ
  | Sum.inl i => d.1 i | Sum.inr (Sum.inl j) => d.2.1 j | Sum.inr (Sum.inr (i, k)) => d.2.2 i k
theorem packSmotDual_def (d : SmotDualTuple ι κ δ) : packSmotDual d = fun
    | Sum.inl i => d.1 i | Sum.inr (Sum.inl j) => d.2.1 j
    | Sum.inr (Sum.inr (i, k)) => d.2.2 i k := by ext r; rcases r with _ | _ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem packSmotDual_inl (d : SmotDualTuple ι κ δ) (i : ι) :
    packSmotDual d (Sum.inl i) = d.1 i := by rfl
@[simp, grind =] theorem packSmotDual_inr_inl (d : SmotDualTuple ι κ δ) (j : κ) :
    packSmotDual d (Sum.inr (Sum.inl j)) = d.2.1 j := by rfl
@[simp, grind =] theorem packSmotDual_inr_inr (d : SmotDualTuple ι κ δ) (p : ι × δ) :
    packSmotDual d (Sum.inr (Sum.inr p)) = d.2.2 p.1 p.2 := by rfl
@[simp, grind =] theorem packSmotDual_zero : packSmotDual (0 : SmotDualTuple ι κ δ) = 0 := by
  ext r; rcases r with _ | _ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem packSmotDual_add (d₁ d₂ : SmotDualTuple ι κ δ) :
    packSmotDual (d₁ + d₂) = packSmotDual d₁ + packSmotDual d₂ := by
  ext r; rcases r with _ | _ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem packSmotDual_smul (a : ℝ) (d : SmotDualTuple ι κ δ) :
    packSmotDual (a • d) = a • packSmotDual d := by
  ext r; rcases r with _ | _ | ⟨_, _⟩ <;> rfl

/-- Unpack `lam : SmotCons ι κ δ → ℝ` into `(x, y, A) : SmotDualTuple ι κ δ`. -/
def unpackSmotDual (lam : SmotCons ι κ δ → ℝ) : SmotDualTuple ι κ δ :=
  (fun i ↦ lam (Sum.inl i), fun j ↦ lam (Sum.inr (Sum.inl j)),
    Matrix.of fun i k ↦ lam (Sum.inr (Sum.inr (i, k))))
theorem unpackSmotDual_def (lam : SmotCons ι κ δ → ℝ) : unpackSmotDual lam =
    (fun i ↦ lam (Sum.inl i), fun j ↦ lam (Sum.inr (Sum.inl j)),
      Matrix.of fun i k ↦ lam (Sum.inr (Sum.inr (i, k)))) := by rfl
@[simp, grind =] theorem unpackSmotDual_fst_apply (lam : SmotCons ι κ δ → ℝ) (i : ι) :
    (unpackSmotDual lam).1 i = lam (Sum.inl i) := by rfl
@[simp, grind =] theorem unpackSmotDual_snd_fst_apply (lam : SmotCons ι κ δ → ℝ) (j : κ) :
    (unpackSmotDual lam).2.1 j = lam (Sum.inr (Sum.inl j)) := by rfl
@[simp, grind =] theorem unpackSmotDual_snd_snd_apply (lam : SmotCons ι κ δ → ℝ) (i : ι) (k : δ) :
    (unpackSmotDual lam).2.2 i k = lam (Sum.inr (Sum.inr (i, k))) := by rfl
@[simp, grind =] theorem unpackSmotDual_packSmotDual (d : SmotDualTuple ι κ δ) :
    unpackSmotDual (packSmotDual d) = d := by rcases d with ⟨_, _, _⟩; rfl
@[simp, grind =] theorem packSmotDual_unpackSmotDual (lam : SmotCons ι κ δ → ℝ) :
    packSmotDual (unpackSmotDual lam) = lam := by ext r; rcases r with _ | _ | ⟨_, _⟩ <;> rfl

/-- Standard-form SMOT LP constraint matrix for `P *ᵥ 1 = r`, `Pᵀ *ᵥ 1 = c`, `P * V - S = W`. -/
noncomputable def smotConstraintMatrix (V : Matrix κ δ ℝ) :
    Matrix (SmotCons ι κ δ) (SmotVar ι κ δ) ℝ := by
  classical
  exact Matrix.of fun row col ↦ match row, col with
    | Sum.inl i, Sum.inl (i', _) => if i' = i then 1 else 0
    | Sum.inr (Sum.inl j), Sum.inl (_, j') => if j' = j then 1 else 0
    | Sum.inr (Sum.inr (i, k)), Sum.inl (i', j') => if i' = i then V j' k else 0
    | Sum.inr (Sum.inr p), Sum.inr p' => if p' = p then -1 else 0
    | _, _ => 0
theorem smotConstraintMatrix_def (V : Matrix κ δ ℝ) : smotConstraintMatrix (ι := ι) V =
    (by classical exact Matrix.of fun row col ↦ match row, col with
      | Sum.inl i, Sum.inl (i', _) => if i' = i then 1 else 0
      | Sum.inr (Sum.inl j), Sum.inl (_, j') => if j' = j then 1 else 0
      | Sum.inr (Sum.inr (i, k)), Sum.inl (i', j') => if i' = i then V j' k else 0
      | Sum.inr (Sum.inr p), Sum.inr p' => if p' = p then -1 else 0
      | _, _ => 0) := by rfl
@[simp, grind =] theorem smotConstraintMatrix_apply [DecidableEq ι] [DecidableEq κ]
    [DecidableEq δ] (V : Matrix κ δ ℝ) (row : SmotCons ι κ δ) (col : SmotVar ι κ δ) :
    smotConstraintMatrix V row col = match row, col with
      | Sum.inl i, Sum.inl (i', _) => if i' = i then 1 else 0
      | Sum.inr (Sum.inl j), Sum.inl (_, j') => if j' = j then 1 else 0
      | Sum.inr (Sum.inr (i, k)), Sum.inl (i', j') => if i' = i then V j' k else 0
      | Sum.inr (Sum.inr p), Sum.inr p' => if p' = p then -1 else 0
      | _, _ => 0 := by
  rw [smotConstraintMatrix_def]; dsimp only [Matrix.of_apply]
  rcases row with i | j | ⟨i, k⟩ <;> rcases col with ⟨i', j'⟩ | p' <;>
    first | rfl | exact congrArg (fun d ↦ @ite _ _ d _ _) (Subsingleton.elim _ _)

/-- Right-hand side `(r, c, W)` for the standard-form entropic SMOT LP. -/
def smotRhs (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) : SmotCons ι κ δ → ℝ
  | Sum.inl i => r i | Sum.inr (Sum.inl j) => c j | Sum.inr (Sum.inr (i, k)) => W i k
theorem smotRhs_def (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) : smotRhs r c W = fun
    | Sum.inl i => r i | Sum.inr (Sum.inl j) => c j | Sum.inr (Sum.inr (i, k)) => W i k := by
  ext row; rcases row with _ | _ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem smotRhs_inl (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) (i : ι) :
    smotRhs r c W (Sum.inl i) = r i := by rfl
@[simp, grind =] theorem smotRhs_inr_inl (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) (j : κ) :
    smotRhs r c W (Sum.inr (Sum.inl j)) = c j := by rfl
@[simp, grind =] theorem smotRhs_inr_inr (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) (p : ι × δ) :
    smotRhs r c W (Sum.inr (Sum.inr p)) = W p.1 p.2 := by rfl

/-- Linear cost vector `(C, 0)` on `SmotVar ι κ δ`. -/
def smotCost (C : Matrix ι κ ℝ) : SmotVar ι κ δ → ℝ
  | Sum.inl (i, j) => C i j | Sum.inr _ => 0
theorem smotCost_def (C : Matrix ι κ ℝ) : smotCost (δ := δ) C = fun
    | Sum.inl (i, j) => C i j | Sum.inr _ => 0 := by ext col; rcases col with ⟨_, _⟩ | _ <;> rfl
@[simp, grind =] theorem smotCost_inl (C : Matrix ι κ ℝ) (p : ι × κ) :
    smotCost (δ := δ) C (Sum.inl p) = C p.1 p.2 := by rfl
@[simp, grind =] theorem smotCost_inr (C : Matrix ι κ ℝ) (p : ι × δ) :
    smotCost C (Sum.inr p) = 0 := by rfl
end PackingAndSlack

section SlackFeasibility
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] (r : ι → ℝ) (c : κ → ℝ)
  (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)

/-- Slack feasible set `{(P, S) | 0 ≤ P ∧ 0 ≤ S ∧ HasMarginals P r c ∧ P * V - S = W}`. -/
def smotSlackFeasible : Set (SmotSlack ι κ δ) :=
  {p | (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2 i k) ∧
    Matrix.HasMarginals p.1 r c ∧ p.1 * V - p.2 = W}
theorem smotSlackFeasible_def : smotSlackFeasible r c V W =
    {p | (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2 i k) ∧
      Matrix.HasMarginals p.1 r c ∧ p.1 * V - p.2 = W} := by rfl
@[simp, grind =] theorem mem_smotSlackFeasible_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {p : SmotSlack ι κ δ} : p ∈ smotSlackFeasible r c V W ↔
      (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2 i k) ∧
        Matrix.HasMarginals p.1 r c ∧ p.1 * V - p.2 = W := by exact Iff.rfl

/-- Strictly positive locus of `smotSlackFeasible`. -/
def smotSlackStrictFeasible : Set (SmotSlack ι κ δ) :=
  {p | (∀ i j, 0 < p.1 i j) ∧ (∀ i k, 0 < p.2 i k) ∧
    Matrix.HasMarginals p.1 r c ∧ p.1 * V - p.2 = W}
theorem smotSlackStrictFeasible_def : smotSlackStrictFeasible r c V W =
    {p | (∀ i j, 0 < p.1 i j) ∧ (∀ i k, 0 < p.2 i k) ∧
      Matrix.HasMarginals p.1 r c ∧ p.1 * V - p.2 = W} := by rfl
@[simp, grind =] theorem mem_smotSlackStrictFeasible_iff {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {p : SmotSlack ι κ δ} :
    p ∈ smotSlackStrictFeasible r c V W ↔ (∀ i j, 0 < p.1 i j) ∧ (∀ i k, 0 < p.2 i k) ∧
      Matrix.HasMarginals p.1 r c ∧ p.1 * V - p.2 = W := by exact Iff.rfl

theorem smotSlackStrictFeasible_subset_smotSlackFeasible :
    smotSlackStrictFeasible r c V W ⊆ smotSlackFeasible r c V W := fun _ ⟨hP, hS, hm, hPV⟩ ↦
  ⟨fun i j ↦ (hP i j).le, fun i k ↦ (hS i k).le, hm, hPV⟩
end SlackFeasibility

section SlackFeasibilityTheorems
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ]

/-- Projection equivalence between `smotFeasible` and `smotSlackFeasible`. -/
theorem mem_smotFeasible_iff_exists_mem_smotSlackFeasible {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {P : Matrix ι κ ℝ} :
    P ∈ smotFeasible r c V W ↔ ∃ S : Matrix ι δ ℝ, (P, S) ∈ smotSlackFeasible r c V W := by
  refine ⟨fun hP ↦ ?_, fun ⟨S, hP0, hS0, hm, hPV⟩ ↦ ?_⟩
  · obtain ⟨hP0, hm, hPV⟩ := mem_smotFeasible_iff.mp hP
    exact ⟨P * V - W, hP0, fun i k ↦ sub_nonneg.mpr (hPV i k), hm, by ext i k; simp⟩
  · exact mem_smotFeasible_iff.mpr ⟨hP0, hm, fun i k ↦ by
      have h := congrFun (congrFun hPV i) k; simp only [Matrix.sub_apply] at h; linarith [hS0 i k]⟩

/-- Decreasing `W` preserves nonemptiness of `smotSlackStrictFeasible`. -/
theorem smotSlackStrictFeasible_nonempty_of_le {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W W' : Matrix ι δ ℝ} (hsf : (smotSlackStrictFeasible r c V W).Nonempty)
    (hW : ∀ i k, W' i k ≤ W i k) : (smotSlackStrictFeasible r c V W').Nonempty := by
  obtain ⟨⟨P, S⟩, hPpos, hSpos, hm, hPV⟩ := hsf
  refine ⟨(P, S + (W - W')), hPpos, fun i k ↦ ?_, hm, by rw [← hPV]; ext i k; simp; ring⟩
  simp only [Matrix.add_apply, Matrix.sub_apply]; linarith [hSpos i k, hW i k]

/-- Strict feasibility from `r > 0`, `c > 0`, `∑ r = ∑ c`, and `W < P₀ * V` (product `P₀`). -/
theorem exists_smot_strictFeasible_of_lt {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hmass : ∑ i, r i = ∑ j, c j)
    (hW : ∀ i k, W i k < ((Matrix.of fun i j ↦ r i * c j * (∑ i', r i')⁻¹) * V) i k) :
    (smotSlackStrictFeasible r c V W).Nonempty := by
  by_cases hι : Nonempty ι
  · have hsum : 0 < ∑ i', r i' := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
    let P₀ : Matrix ι κ ℝ := Matrix.of fun i j ↦ r i * c j * (∑ i', r i')⁻¹
    have hm := (Matrix.hasMarginals_def (Matrix.of fun i j ↦ r i * (c j * (∑ k, r k)⁻¹)) r c).mp
      (Matrix.hasMarginals_mul_mul_inv hmass hsum.ne')
    refine ⟨(P₀, P₀ * V - W), fun i j ↦ mul_pos (mul_pos (hr i) (hc j)) (inv_pos.mpr hsum),
      fun i k ↦ sub_pos.mpr (hW i k), (Matrix.hasMarginals_def P₀ r c).mpr
        ⟨fun i ↦ by simpa [P₀, mul_assoc] using hm.1 i,
         fun j ↦ by simpa [P₀, mul_assoc] using hm.2 j⟩, by ext i k; simp⟩
  · have hι' := not_nonempty_iff.mp hι
    have hκ' : IsEmpty κ := ⟨fun j ↦ by
      have h0 : ∑ j', c j' = 0 :=
        hmass.symm.trans (Finset.sum_eq_zero fun i _ ↦ (hι'.false i).elim)
      linarith [Finset.sum_pos (fun j' _ ↦ hc j') ⟨j, Finset.mem_univ j⟩]⟩
    exact ⟨(0, 0), fun i _ ↦ (hι'.false i).elim, fun i _ ↦ (hι'.false i).elim,
      (Matrix.hasMarginals_def _ _ _).mpr
        ⟨fun i ↦ (hι'.false i).elim, fun j ↦ (hκ'.false j).elim⟩,
      by ext i _; exact (hι'.false i).elim⟩

/-- Decreasing-threshold strict feasibility (line 484): any `W ≤ W₀ < P₀ * V`
is strictly feasible. -/
theorem exists_smot_strictFeasible_of_le {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W₀ W : Matrix ι δ ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hmass : ∑ i, r i = ∑ j, c j)
    (hW₀ : ∀ i k, W₀ i k < ((Matrix.of fun i j ↦ r i * c j * (∑ i', r i')⁻¹) * V) i k)
    (hW : ∀ i k, W i k ≤ W₀ i k) : (smotSlackStrictFeasible r c V W).Nonempty :=
  exists_smot_strictFeasible_of_lt hr hc hmass fun i k ↦ (hW i k).trans_lt (hW₀ i k)

/-- Existence of a strictly feasible threshold `W` (preserved by `W' ≤ W`) for balanced
`r, c > 0`. -/
theorem exists_W_smotStrictFeasible {r : ι → ℝ} {c : κ → ℝ} (V : Matrix κ δ ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hmass : ∑ i, r i = ∑ j, c j) :
    ∃ W : Matrix ι δ ℝ, (smotSlackStrictFeasible r c V W).Nonempty ∧
      ∀ W' : Matrix ι δ ℝ, (∀ i k, W' i k ≤ W i k) →
        (smotSlackStrictFeasible r c V W').Nonempty := by
  let P₀ : Matrix ι κ ℝ := Matrix.of fun i j ↦ r i * c j * (∑ i', r i')⁻¹
  let W : Matrix ι δ ℝ := P₀ * V - Matrix.of fun _ _ ↦ 1
  exact ⟨W, exists_smot_strictFeasible_of_lt hr hc hmass (fun i k ↦ by simp [W, P₀]),
    fun W' hW' ↦ exists_smot_strictFeasible_of_le hr hc hmass (fun i k ↦ by simp [W, P₀]) hW'⟩
end SlackFeasibilityTheorems

section EntropicBridge
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

private lemma sum_smotVar (f : SmotVar ι κ δ → ℝ) : ∑ v : SmotVar ι κ δ, f v =
    (∑ i, ∑ j, f (Sum.inl (i, j))) + (∑ i, ∑ k, f (Sum.inr (i, k))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]

private lemma sum_smotCons (f : SmotCons ι κ δ → ℝ) : ∑ row : SmotCons ι κ δ, f row =
    (∑ i, f (Sum.inl i)) + (∑ j, f (Sum.inr (Sum.inl j))) +
      (∑ i, ∑ k, f (Sum.inr (Sum.inr (i, k)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]; ring

/-- Entropic SMOT objective `C · P + η⁻¹ * H(P, S)` on `z : SmotVar ι κ δ → ℝ`. -/
noncomputable def smotEntropicObj (C : Matrix ι κ ℝ) (η : ℝ) (z : SmotVar ι κ δ → ℝ) : ℝ :=
  matrixDot C (unpackSmotVar z).1 + η⁻¹ * lpNegEntropy z
theorem smotEntropicObj_def (C : Matrix ι κ ℝ) (η : ℝ) (z : SmotVar ι κ δ → ℝ) :
    smotEntropicObj C η z = matrixDot C (unpackSmotVar z).1 + η⁻¹ * lpNegEntropy z := by rfl

/-- `smotEntropicObj C η z` coincides with `lpEntropicObj (smotCost C) η z`. -/
theorem smotEntropicObj_eq_lpEntropicObj (C : Matrix ι κ ℝ) (η : ℝ) (z : SmotVar ι κ δ → ℝ) :
    smotEntropicObj C η z = lpEntropicObj (smotCost C) η z := by
  rw [smotEntropicObj_def, lpEntropicObj_def]; congr 1; rw [sum_smotVar, matrixDot_def]; simp

/-- Block expansion of `lpNegEntropy` on `packSmotVar (P, S)`. -/
theorem lpNegEntropy_packSmotVar (P : Matrix ι κ ℝ) (S : Matrix ι δ ℝ) :
    lpNegEntropy (packSmotVar (P, S)) =
      (∑ i, ∑ j, P i j * Real.log (P i j)) + (∑ i, ∑ k, S i k * Real.log (S i k)) := by
  rw [lpNegEntropy_def, sum_smotVar]; simp

private lemma sum_prod_ite_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : α) (b : β) (c : ℝ) (f : α → β → ℝ) :
    (∑ x : α, ∑ y : β, (if (x, y) = (a, b) then c else 0) * f x y = c * f a b) ∧
      (∑ x : α, ∑ y : β, (if (a, b) = (x, y) then c else 0) * f x y = c * f a b) := by
  have h1 : ∑ x : α, ∑ y : β, (if (x, y) = (a, b) then c else 0) * f x y = c * f a b := by
    rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
      Finset.sum_eq_single b (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ b)).elim)]
    simp
  exact ⟨h1, by simp_rw [@eq_comm _ (a, b)]; exact h1⟩

private lemma smotConstraintMatrix_mulVec_apply (V : Matrix κ δ ℝ) (z : SmotVar ι κ δ → ℝ)
    (row : SmotCons ι κ δ) : (smotConstraintMatrix V *ᵥ z) row = match row with
  | Sum.inl i => ∑ j, (unpackSmotVar z).1 i j
  | Sum.inr (Sum.inl j) => ∑ i, (unpackSmotVar z).1 i j
  | Sum.inr (Sum.inr (i, k)) => ((unpackSmotVar z).1 * V - (unpackSmotVar z).2) i k := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_smotVar]; simp_rw [smotConstraintMatrix_apply]
  rcases row with i | j | ⟨i, k⟩
  · simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · rw [Finset.sum_comm]; simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim),
      (sum_prod_ite_eq i k (-1) (fun a b ↦ z (Sum.inr (a, b)))).1]
    simp [Matrix.mul_apply, mul_comm]; ring

private lemma mulVec_eq_smotRhs_iff {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {z : SmotVar ι κ δ → ℝ} :
    smotConstraintMatrix V *ᵥ z = smotRhs r c W ↔ Matrix.HasMarginals (unpackSmotVar z).1 r c ∧
      (unpackSmotVar z).1 * V - (unpackSmotVar z).2 = W := by
  constructor
  · intro h
    refine ⟨(Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · simpa [smotConstraintMatrix_mulVec_apply] using congrFun h (Sum.inl i)
    · simpa [smotConstraintMatrix_mulVec_apply] using congrFun h (Sum.inr (Sum.inl j))
    · ext i k; have h' := congrFun h (Sum.inr (Sum.inr (i, k)))
      rwa [smotConstraintMatrix_mulVec_apply, smotRhs_inr_inr] at h'
  · rintro ⟨hmarg, hPV⟩; have hm := (Matrix.hasMarginals_def _ _ _).mp hmarg; ext row
    rw [smotConstraintMatrix_mulVec_apply]; rcases row with i | j | ⟨i, k⟩
    · simpa using hm.1 i
    · simpa using hm.2 j
    · rw [← hPV]; simp

private lemma forall_rel_smot_iff {ι κ δ : Type*} (R : ℝ → Prop) {z : SmotVar ι κ δ → ℝ} :
    (∀ v, R (z v)) ↔
      (∀ i j, R ((unpackSmotVar z).1 i j)) ∧ (∀ i k, R ((unpackSmotVar z).2 i k)) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h _, fun _ _ ↦ h _⟩,
    fun ⟨hP, hS⟩ v ↦ by rcases v with ⟨i, j⟩ | ⟨i, k⟩; exacts [hP i j, hS i k]⟩

/-- Standard-form LP feasibility for `smotConstraintMatrix V` equals `smotSlackFeasible`. -/
theorem mem_entropicLpFeasible_smotConstraintMatrix_iff {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {z : SmotVar ι κ δ → ℝ} :
    z ∈ entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) ↔
      unpackSmotVar z ∈ smotSlackFeasible r c V W := by
  rw [mem_entropicLpFeasible_iff, mem_smotSlackFeasible_iff,
    forall_rel_smot_iff (0 ≤ ·), mulVec_eq_smotRhs_iff]; tauto

/-- Standard-form strict LP feasibility equals `smotSlackStrictFeasible`. -/
theorem mem_entropicLpStrictFeasible_smotConstraintMatrix_iff {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {z : SmotVar ι κ δ → ℝ} :
    z ∈ entropicLpStrictFeasible (smotConstraintMatrix V) (smotRhs r c W) ↔
      unpackSmotVar z ∈ smotSlackStrictFeasible r c V W := by
  rw [mem_entropicLpStrictFeasible_iff, mem_smotSlackStrictFeasible_iff,
    forall_rel_smot_iff (0 < ·), mulVec_eq_smotRhs_iff]; tauto

private lemma mem_lpFeas_pack {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ}
    {p : SmotSlack ι κ δ} : packSmotVar p ∈ entropicLpFeasible (smotConstraintMatrix V)
      (smotRhs r c W) ↔ p ∈ smotSlackFeasible r c V W := by
  rw [mem_entropicLpFeasible_smotConstraintMatrix_iff, unpackSmotVar_packSmotVar]

private lemma mem_lpStrict_pack {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ}
    {p : SmotSlack ι κ δ} : packSmotVar p ∈ entropicLpStrictFeasible (smotConstraintMatrix V)
      (smotRhs r c W) ↔ p ∈ smotSlackStrictFeasible r c V W := by
  rw [mem_entropicLpStrictFeasible_smotConstraintMatrix_iff, unpackSmotVar_packSmotVar]

/-- Strict LP feasibility from a strictly positive transport plan `P` with `W < P * V`. -/
theorem exists_entropicLpStrictFeasible_smotConstraintMatrix_of_pos {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} (hP : ∃ P : Matrix ι κ ℝ,
      (∀ i j, 0 < P i j) ∧ Matrix.HasMarginals P r c ∧ ∀ i k, W i k < (P * V) i k) :
    (entropicLpStrictFeasible (smotConstraintMatrix V) (smotRhs r c W)).Nonempty :=
  let ⟨P, hPpos, hPmarg, hPW⟩ := hP
  ⟨packSmotVar (P, P * V - W),
    mem_lpStrict_pack.mpr ⟨hPpos, fun i k ↦ sub_pos.mpr (hPW i k), hPmarg, by ext i k; simp⟩⟩

/-- Strict LP feasibility from positive marginals `r, c > 0` and a nonnegative `P₀`
(`W < P₀ * V`). -/
theorem exists_entropicLpStrictFeasible_smotConstraintMatrix_of_nonneg {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hP₀ : ∃ P₀ : Matrix ι κ ℝ, (∀ i j, 0 ≤ P₀ i j) ∧ Matrix.HasMarginals P₀ r c ∧
      ∀ i k, W i k < (P₀ * V) i k) :
    (entropicLpStrictFeasible (smotConstraintMatrix V) (smotRhs r c W)).Nonempty := by
  obtain ⟨P₀, hP₀nn, hP₀marg, hP₀W⟩ := hP₀
  by_cases hι : Nonempty ι
  · have hsum : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
    let P₁ : Matrix ι κ ℝ := Matrix.of fun i j ↦ r i * (c j * (∑ k, r k)⁻¹)
    have hP₁pos : ∀ i j, 0 < P₁ i j := fun i j ↦ mul_pos (hr i) (mul_pos (hc j) (inv_pos.mpr hsum))
    have hP₁marg : Matrix.HasMarginals P₁ r c :=
      Matrix.hasMarginals_mul_mul_inv hP₀marg.sum_eq hsum.ne'
    by_cases hδ : Nonempty δ
    · have hne : (Finset.univ : Finset (ι × δ)).Nonempty := Finset.univ_nonempty
      let Δ := Finset.univ.inf' hne fun p : ι × δ ↦ (P₀ * V - W) p.1 p.2
      have hΔ : 0 < Δ := (Finset.lt_inf'_iff hne).mpr fun p _ ↦ sub_pos.mpr (hP₀W p.1 p.2)
      let D := (∑ p : ι × δ, |(P₁ * V - P₀ * V) p.1 p.2|) + 1; have hD : 0 < D := by positivity
      let t := min (1 / 2) (Δ / (2 * D)); have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      refine exists_entropicLpStrictFeasible_smotConstraintMatrix_of_pos
        ⟨(1 - t) • P₀ + t • P₁, fun i j ↦ ?_, ?_, fun i k ↦ ?_⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [min_le_left (1 / 2) (Δ / (2 * D))])
          (hP₀nn i j)) (mul_pos ht0 (hP₁pos i j))
      · simpa only [Convex.combo_self (sub_add_cancel 1 t)] using
          (hP₀marg.smul (1 - t)).add (hP₁marg.smul t)
      · have h1 : Δ ≤ (P₀ * V) i k - W i k := Finset.inf'_le _ (Finset.mem_univ (i, k))
        have h2 : |(P₁ * V - P₀ * V) i k| ≤ D :=
          (Finset.single_le_sum (f := fun p : ι × δ ↦ |(P₁ * V - P₀ * V) p.1 p.2|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, k))).trans (by dsimp [D]; linarith)
        have h3 : t * |(P₁ * V - P₀ * V) i k| ≤ Δ / 2 := (mul_le_mul_of_nonneg_left h2 ht0.le).trans
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans_eq (by field_simp [hD.ne']))
        have h4 : -(Δ / 2) ≤ t * (P₁ * V - P₀ * V) i k := by
          nlinarith [neg_abs_le ((P₁ * V - P₀ * V) i k)]
        have hexp : (((1 - t) • P₀ + t • P₁) * V) i k - W i k =
            ((P₀ * V) i k - W i k) + t * (P₁ * V - P₀ * V) i k := by
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul]; ring
        linarith
    · exact exists_entropicLpStrictFeasible_smotConstraintMatrix_of_pos
        ⟨P₁, hP₁pos, hP₁marg, fun _ k ↦ ((not_nonempty_iff.mp hδ).false k).elim⟩
  · exact exists_entropicLpStrictFeasible_smotConstraintMatrix_of_pos
      ⟨P₀, fun i _ ↦ ((not_nonempty_iff.mp hι).false i).elim, hP₀marg, hP₀W⟩
end EntropicBridge

/-! ### 3. SMOT Lagrangian, Gibbs Recovery, Fang Dual, Strong Duality & Attainment -/
section GibbsPlan
/-- Gibbs SMOT transport plan `P_{ij} = exp(η * (-C_{ij} + ∑_k A_{ik} V_{jk} + x_i + y_j) - 1)`. -/
noncomputable def smotGibbsPlan {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.exp (η * (-C i j + ∑ k, A i k * V j k + x i + y j) - 1)
theorem smotGibbsPlan_def {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : smotGibbsPlan C V η x y A =
      Matrix.of fun i j ↦ Real.exp (η * (-C i j + ∑ k, A i k * V j k + x i + y j) - 1) := by rfl
@[simp, grind =] theorem smotGibbsPlan_apply {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (i : ι) (j : κ) :
    smotGibbsPlan C V η x y A i j =
      Real.exp (η * (-C i j + ∑ k, A i k * V j k + x i + y j) - 1) := by rfl
theorem smotGibbsPlan_pos {ι κ δ : Type*} [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (i : ι) (j : κ) :
    0 < smotGibbsPlan C V η x y A i j := Real.exp_pos _

/-- Gibbs SMOT slack matrix `S_{ik} = exp(-η A_{ik} - 1)`. -/
noncomputable def smotGibbsS {ι δ : Type*} (η : ℝ) (A : Matrix ι δ ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun i k ↦ Real.exp (-η * A i k - 1)
theorem smotGibbsS_def {ι δ : Type*} (η : ℝ) (A : Matrix ι δ ℝ) :
    smotGibbsS η A = Matrix.of fun i k ↦ Real.exp (-η * A i k - 1) := by rfl
@[simp, grind =] theorem smotGibbsS_apply {ι δ : Type*} (η : ℝ) (A : Matrix ι δ ℝ) (i : ι)
    (k : δ) : smotGibbsS η A i k = Real.exp (-η * A i k - 1) := by rfl
theorem smotGibbsS_pos {ι δ : Type*} (η : ℝ) (A : Matrix ι δ ℝ) (i : ι) (k : δ) :
    0 < smotGibbsS η A i k := Real.exp_pos _
end GibbsPlan

section SmotDualAndAttainment
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

section ExplicitDualParams
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ)

/-- Lagrangian of entropic SMOT (Appendix B.2 Eq. 737). -/
noncomputable def smotLagrangian (η : ℝ) (P : Matrix ι κ ℝ) (S : Matrix ι δ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : ℝ :=
  matrixDot C P +
    η⁻¹ * ((∑ i, ∑ j, P i j * Real.log (P i j)) + (∑ i, ∑ k, S i k * Real.log (S i k))) -
    x ⬝ᵥ (P *ᵥ 1 - r) - y ⬝ᵥ (Pᵀ *ᵥ 1 - c) - matrixDot A (P * V - W - S)
theorem smotLagrangian_def (η : ℝ) (P : Matrix ι κ ℝ) (S : Matrix ι δ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotLagrangian C V W r c η P S x y A = matrixDot C P +
      η⁻¹ * ((∑ i, ∑ j, P i j * Real.log (P i j)) + (∑ i, ∑ k, S i k * Real.log (S i k))) -
      x ⬝ᵥ (P *ᵥ 1 - r) - y ⬝ᵥ (Pᵀ *ᵥ 1 - c) - matrixDot A (P * V - W - S) := by rfl

/-- `smotLagrangian` coincides with `entropicLpLagrangian`. -/
theorem smotLagrangian_eq_entropicLpLagrangian (η : ℝ) (P : Matrix ι κ ℝ) (S : Matrix ι δ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotLagrangian C V W r c η P S x y A = entropicLpLagrangian (smotConstraintMatrix V)
      (smotRhs r c W) (smotCost C) η (packSmotVar (P, S)) (packSmotDual (x, y, A)) := by
  rw [smotLagrangian_def, entropicLpLagrangian_def, ← smotEntropicObj_eq_lpEntropicObj,
    smotEntropicObj_def, unpackSmotVar_packSmotVar, lpNegEntropy_packSmotVar]
  have hdot : packSmotDual (x, y, A) ⬝ᵥ
      (smotConstraintMatrix V *ᵥ packSmotVar (P, S) - smotRhs r c W) =
      x ⬝ᵥ (P *ᵥ 1 - r) + y ⬝ᵥ (Pᵀ *ᵥ 1 - c) + matrixDot A (P * V - W - S) := by
    rw [dotProduct, sum_smotCons]
    simp_rw [Pi.sub_apply, smotConstraintMatrix_mulVec_apply, unpackSmotVar_packSmotVar]
    simp only [smotRhs_inl, smotRhs_inr_inl, smotRhs_inr_inr, packSmotDual_inl,
      packSmotDual_inr_inl, packSmotDual_inr_inr, dotProduct, Pi.sub_apply,
      Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, Pi.one_apply, mul_one, matrixDot_def,
      Matrix.sub_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot]; ring
end ExplicitDualParams

private lemma smotConstraintMatrix_transpose_mulVec_packSmotDual (V : Matrix κ δ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (col : SmotVar ι κ δ) :
    ((smotConstraintMatrix V)ᵀ *ᵥ packSmotDual (x, y, A)) col = match col with
      | Sum.inl (i, j) => x i + y j + ∑ k, A i k * V j k
      | Sum.inr (i, k) => -A i k := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_smotCons]
  simp only [Matrix.transpose_apply, smotConstraintMatrix_apply, packSmotDual_inl,
    packSmotDual_inr_inl, packSmotDual_inr_inr]
  rcases col with ⟨i, j⟩ | ⟨i, k⟩
  · rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single j (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, one_mul, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp only [zero_mul, Finset.sum_const_zero, zero_add]
    exact (sum_prod_ite_eq i k (-1) (fun a b ↦ A a b)).2.trans (by ring)

/-- Unpacking `entropicLpGibbs` yields `(smotGibbsPlan C V η x y A, smotGibbsS η A)`. -/
theorem unpackSmotVar_entropicLpGibbs (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    unpackSmotVar (entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η
        (packSmotDual (x, y, A))) = (smotGibbsPlan C V η x y A, smotGibbsS η A) := by
  rw [unpackSmotVar_def]
  ext <;> simp only [Matrix.of_apply, entropicLpGibbs_apply, Pi.sub_apply,
    smotConstraintMatrix_transpose_mulVec_packSmotDual, smotCost_inl, smotCost_inr,
    smotGibbsPlan_apply, smotGibbsS_apply] <;> exact congrArg Real.exp (by ring)

private lemma entropicLpGibbs_smotConstraintMatrix_eq (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η (packSmotDual (x, y, A)) =
      packSmotVar (smotGibbsPlan C V η x y A, smotGibbsS η A) := by
  rw [← unpackSmotVar_entropicLpGibbs, packSmotVar_unpackSmotVar]

section DualTheorems
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ)

/-- Unconstrained Fang dual `g(x, y, A)` for entropic SMOT (Eqs. 488–496 & 748–756). -/
noncomputable def smotDual (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : ℝ :=
  -η⁻¹ * ∑ i, ∑ j, Real.exp (η * (-C i j + ∑ k, A i k * V j k + x i + y j) - 1) +
    (∑ i, x i * r i) + (∑ j, y j * c j) + (∑ i, ∑ k, A i k * W i k) -
    η⁻¹ * ∑ i, ∑ k, Real.exp (-η * A i k - 1)
theorem smotDual_def (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDual C V W r c η x y A =
      -η⁻¹ * ∑ i, ∑ j, Real.exp (η * (-C i j + ∑ k, A i k * V j k + x i + y j) - 1) +
        (∑ i, x i * r i) + (∑ j, y j * c j) + (∑ i, ∑ k, A i k * W i k) -
        η⁻¹ * ∑ i, ∑ k, Real.exp (-η * A i k - 1) := by rfl

/-- `smotDual` coincides with `entropicLpDual` via `packSmotDual`. -/
theorem smotDual_eq_entropicLpDual (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDual C V W r c η x y A = entropicLpDual (smotConstraintMatrix V) (smotRhs r c W)
      (smotCost C) η (packSmotDual (x, y, A)) := by
  rw [smotDual_def, entropicLpDual_def, entropicLpGibbs_smotConstraintMatrix_eq, dotProduct,
    sum_smotCons, sum_smotVar]
  simp only [smotRhs_inl, smotRhs_inr_inl, smotRhs_inr_inr, packSmotDual_inl,
    packSmotDual_inr_inl, packSmotDual_inr_inr, packSmotVar_inl, packSmotVar_inr,
    smotGibbsPlan_apply, smotGibbsS_apply]
  simp_rw [mul_comm (r _), mul_comm (c _), mul_comm (W _ _)]; ring

private lemma smotDual_tuple_eq (η : ℝ) (d : SmotDualTuple ι κ δ) :
    smotDual C V W r c η d.1 d.2.1 d.2.2 =
      entropicLpDual (smotConstraintMatrix V) (smotRhs r c W) (smotCost C) η (packSmotDual d) :=
  smotDual_eq_entropicLpDual C V W r c η d.1 d.2.1 d.2.2

/-- Dual elimination identity (Eq. 747): `smotDual` equals `smotLagrangian` at Gibbs. -/
theorem smotDual_eq_smotLagrangian_gibbs {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : smotDual C V W r c η x y A =
      smotLagrangian C V W r c η (smotGibbsPlan C V η x y A) (smotGibbsS η A) x y A := by
  have hmin := (isMinOn_entropicLpLagrangian_gibbs (M := smotConstraintMatrix V)
    (b := smotRhs r c W) (c := smotCost C) hη (packSmotDual (x, y, A))).1
  rw [entropicLpGibbs_smotConstraintMatrix_eq, ← smotLagrangian_eq_entropicLpLagrangian,
    ← smotDual_eq_entropicLpDual] at hmin; exact hmin.symm

/-- Pointwise Lagrangian lower bound: `smotDual ≤ smotLagrangian` for `0 < η` and `(P, S) ≥ 0`. -/
theorem smotDual_le_smotLagrangian {η : ℝ} (hη : 0 < η) {P : Matrix ι κ ℝ} {S : Matrix ι δ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hS : ∀ i k, 0 ≤ S i k) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDual C V W r c η x y A ≤ smotLagrangian C V W r c η P S x y A := by
  rw [smotDual_eq_entropicLpDual, smotLagrangian_eq_entropicLpLagrangian]
  exact entropicLpDual_le_entropicLpLagrangian hη
    (fun v ↦ by rcases v with ⟨i, j⟩ | ⟨i, k⟩; exacts [hP i j, hS i k]) _

/-- `(smotGibbsPlan, smotGibbsS)` globally minimizes `smotLagrangian` over nonnegative `(P, S)`. -/
theorem isMinOn_smotLagrangian_gibbs {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    IsMinOn (fun p : SmotSlack ι κ δ ↦ smotLagrangian C V W r c η p.1 p.2 x y A)
      {p : SmotSlack ι κ δ | (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i k, 0 ≤ p.2 i k)}
      (smotGibbsPlan C V η x y A, smotGibbsS η A) := by
  rintro ⟨P, S⟩ ⟨hP, hS⟩
  change smotLagrangian C V W r c η (smotGibbsPlan C V η x y A) (smotGibbsS η A) x y A ≤
    smotLagrangian C V W r c η P S x y A
  rw [← smotDual_eq_smotLagrangian_gibbs C V W r c hη x y A]
  exact smotDual_le_smotLagrangian C V W r c hη hP hS x y A

private lemma isMaxOn_smotDual_iff_entropicLpDual {C : Matrix ι κ ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {r : ι → ℝ} {c : κ → ℝ} {η : ℝ} (dStar : SmotDualTuple ι κ δ) :
    IsMaxOn (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2)
        Set.univ dStar ↔ IsMaxOn (entropicLpDual (smotConstraintMatrix V)
          (smotRhs r c W) (smotCost C) η) Set.univ (packSmotDual dStar) := by
  simp only [isMaxOn_iff, Set.mem_univ, forall_const, smotDual_tuple_eq]
  exact ⟨fun h lam ↦ by simpa only [packSmotDual_unpackSmotDual] using h (unpackSmotDual lam),
    fun h d ↦ h (packSmotDual d)⟩

/-- Global concavity of the SMOT Fang dual `smotDual` on `SmotDualTuple ι κ δ` for `0 < η`. -/
theorem concaveOn_smotDual {η : ℝ} (hη : 0 < η) : ConcaveOn ℝ Set.univ
    (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2) := by
  have hconv := concaveOn_entropicLpDual (smotConstraintMatrix V) (smotRhs r c W) (smotCost C) hη
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smotDual_tuple_eq, packSmotDual_add, packSmotDual_smul]
  exact hconv.2 (Set.mem_univ (packSmotDual d₁)) (Set.mem_univ (packSmotDual d₂)) ha hb hab

/-- Weak duality for entropic SMOT: `smotDual ≤ smotEntropicObj` for `0 < η` and feasible
`(P, S)`. -/
theorem smotDual_le_smotEntropicObj {η : ℝ} (hη : 0 < η) {P : Matrix ι κ ℝ} {S : Matrix ι δ ℝ}
    (hfeas : (P, S) ∈ smotSlackFeasible r c V W) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDual C V W r c η x y A ≤ smotEntropicObj C η (packSmotVar (P, S)) := by
  rw [smotDual_eq_entropicLpDual, smotEntropicObj_eq_lpEntropicObj]
  exact entropicLpDual_le_lpEntropicObj hη (mem_lpFeas_pack.mpr hfeas) _

/-- Zero-gap characterization: `smotDual = smotEntropicObj` iff `(P, S)` is the Gibbs pair. -/
theorem smotDual_eq_smotEntropicObj_iff {η : ℝ} (hη : 0 < η) {P : Matrix ι κ ℝ} {S : Matrix ι δ ℝ}
    (hfeas : (P, S) ∈ smotSlackFeasible r c V W) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDual C V W r c η x y A = smotEntropicObj C η (packSmotVar (P, S)) ↔
      P = smotGibbsPlan C V η x y A ∧ S = smotGibbsS η A := by
  rw [smotDual_eq_entropicLpDual, smotEntropicObj_eq_lpEntropicObj,
    entropicLpDual_eq_lpEntropicObj_iff hη (mem_lpFeas_pack.mpr hfeas) (packSmotDual (x, y, A)),
    entropicLpGibbs_smotConstraintMatrix_eq]
  refine ⟨fun heq ↦ ?_, fun ⟨hP, hS⟩ ↦ by subst hP hS; rfl⟩
  have hu := congrArg unpackSmotVar heq
  rw [unpackSmotVar_packSmotVar, unpackSmotVar_packSmotVar] at hu; simpa [Prod.mk.injEq] using hu

/-- Dual maximization equivalence: `smotDual` attains a global maximum iff strict feasible ≠ ∅. -/
theorem exists_isMaxOn_smotDual_iff {η : ℝ} (hη : 0 < η) :
    (∃ dStar : SmotDualTuple ι κ δ, IsMaxOn (fun d : SmotDualTuple ι κ δ ↦
        smotDual C V W r c η d.1 d.2.1 d.2.2) Set.univ dStar) ↔
      (smotSlackStrictFeasible r c V W).Nonempty := by
  have hsf : (smotSlackStrictFeasible r c V W).Nonempty ↔
      (entropicLpStrictFeasible (smotConstraintMatrix V) (smotRhs r c W)).Nonempty :=
    ⟨fun ⟨p, hp⟩ ↦ ⟨packSmotVar p, mem_lpStrict_pack.mpr hp⟩,
      fun ⟨z, hz⟩ ↦ ⟨unpackSmotVar z, mem_entropicLpStrictFeasible_smotConstraintMatrix_iff.mp hz⟩⟩
  rw [hsf, ← exists_isMaxOn_entropicLpDual_iff (M := smotConstraintMatrix V)
    (b := smotRhs r c W) (c := smotCost C) hη]
  exact ⟨fun ⟨dStar, hd⟩ ↦ ⟨packSmotDual dStar, (isMaxOn_smotDual_iff_entropicLpDual dStar).mp hd⟩,
    fun ⟨lam, hlam⟩ ↦ ⟨unpackSmotDual lam, (isMaxOn_smotDual_iff_entropicLpDual _).mpr
      (by rwa [packSmotDual_unpackSmotDual])⟩⟩
end DualTheorems

/-- **Strong Duality for Entropic SMOT**: primal infimum equals dual supremum when feasible ≠ ∅. -/
theorem sInf_smotEntropicObj_eq_sSup_smotDual (C : Matrix ι κ ℝ) {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hne : (smotSlackFeasible r c V W).Nonempty)
    {η : ℝ} (hη : 0 < η) : sInf ((fun p : SmotSlack ι κ δ ↦ smotEntropicObj C η (packSmotVar p))
      '' smotSlackFeasible r c V W) =
      sSup (Set.range fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2) := by
  have himg : ((fun p : SmotSlack ι κ δ ↦ smotEntropicObj C η (packSmotVar p)) ''
        smotSlackFeasible r c V W) = lpEntropicObj (smotCost C) η ''
        entropicLpFeasible (smotConstraintMatrix V) (smotRhs r c W) := by
    ext v; exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨packSmotVar p, mem_lpFeas_pack.mpr hp,
        (smotEntropicObj_eq_lpEntropicObj C η _).symm.trans hv⟩,
      fun ⟨z, hz, hv⟩ ↦ ⟨unpackSmotVar z, mem_entropicLpFeasible_smotConstraintMatrix_iff.mp hz,
        by simpa [smotEntropicObj_eq_lpEntropicObj] using hv⟩⟩
  have hrng : (Set.range fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2) =
      Set.range (entropicLpDual (smotConstraintMatrix V) (smotRhs r c W) (smotCost C) η) := by
    ext v; exact ⟨fun ⟨d, hv⟩ ↦ ⟨packSmotDual d, (smotDual_tuple_eq _ _ _ _ _ _ d).symm.trans hv⟩,
      fun ⟨lam, hv⟩ ↦ ⟨unpackSmotDual lam, by simpa [smotDual_tuple_eq] using hv⟩⟩
  rw [himg, hrng]; exact sInf_lpEntropicObj_eq_sSup_entropicLpDual
    ⟨packSmotVar hne.some, mem_lpFeas_pack.mpr hne.some_mem⟩ (smotCost C) hη

/-- **Joint Primal–Dual Gibbs Attainment for Entropic SMOT** under strict feasibility and
`0 < η`. -/
theorem exists_isMaxOn_smotDual_and_gibbs_isMinOn (C : Matrix ι κ ℝ) {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {r : ι → ℝ} {c : κ → ℝ} (hsf : (smotSlackStrictFeasible r c V W).Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ xStar yStar AStar,
      IsMaxOn (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2)
        Set.univ (xStar, yStar, AStar) ∧
      let gStar : SmotSlack ι κ δ := (smotGibbsPlan C V η xStar yStar AStar, smotGibbsS η AStar)
      gStar ∈ smotSlackStrictFeasible r c V W ∧
      IsMinOn (fun p : SmotSlack ι κ δ ↦ smotEntropicObj C η (packSmotVar p))
        (smotSlackFeasible r c V W) gStar ∧
      (∀ p ∈ smotSlackFeasible r c V W,
        IsMinOn (fun q : SmotSlack ι κ δ ↦ smotEntropicObj C η (packSmotVar q))
          (smotSlackFeasible r c V W) p → p = gStar) ∧
      smotDual C V W r c η xStar yStar AStar = smotEntropicObj C η (packSmotVar gStar) := by
  obtain ⟨lamStar, hmax, hstrict, hmin, huniq, hgap⟩ :=
    exists_isMaxOn_entropicLpDual_and_gibbs_isMinOn
      ⟨packSmotVar hsf.some, mem_lpStrict_pack.mpr hsf.some_mem⟩ (smotCost C) hη
  rcases hunpack : unpackSmotDual lamStar with ⟨xStar, yStar, AStar⟩
  have hlam : lamStar = packSmotDual (xStar, yStar, AStar) := by
    rw [← hunpack, packSmotDual_unpackSmotDual]
  subst hlam
  have hgibbs := entropicLpGibbs_smotConstraintMatrix_eq C V η xStar yStar AStar
  refine ⟨xStar, yStar, AStar, (isMaxOn_smotDual_iff_entropicLpDual _).mpr hmax,
    mem_lpStrict_pack.mp (hgibbs ▸ hstrict), fun p hp ↦ ?_, fun p hp hpmin ↦ ?_, ?_⟩
  · have hle : lpEntropicObj (smotCost C) η _ ≤ lpEntropicObj (smotCost C) η (packSmotVar p) :=
      hmin (mem_lpFeas_pack.mpr hp)
    rwa [hgibbs, ← smotEntropicObj_eq_lpEntropicObj, ← smotEntropicObj_eq_lpEntropicObj] at hle
  · have hu := huniq (packSmotVar p) (mem_lpFeas_pack.mpr hp) fun w hw ↦ by
      have hpw : smotEntropicObj C η (packSmotVar p) ≤
          smotEntropicObj C η (packSmotVar (unpackSmotVar w)) :=
        hpmin (mem_entropicLpFeasible_smotConstraintMatrix_iff.mp hw)
      rwa [packSmotVar_unpackSmotVar, smotEntropicObj_eq_lpEntropicObj,
        smotEntropicObj_eq_lpEntropicObj] at hpw
    have hu' := congrArg unpackSmotVar (hgibbs ▸ hu)
    rwa [unpackSmotVar_packSmotVar, unpackSmotVar_packSmotVar] at hu'
  · rw [smotDual_eq_entropicLpDual, hgap, hgibbs, ← smotEntropicObj_eq_lpEntropicObj]
end SmotDualAndAttainment

/-! ### 4. SMOT Dual Calculus, Scaling Optimality, Reduced Hessian `∇²_h g`, and Witness -/
private lemma exp_shift_div {η a b m S : ℝ} (hη : η ≠ 0) (hm : 0 < m) (hS : 0 < S) :
    Real.exp (η * (a + (b + (Real.log m - Real.log S) / η)) - 1) =
      Real.exp (η * (a + b) - 1) * (m / S) := by
  rw [show η * (a + (b + (Real.log m - Real.log S) / η)) - 1 =
      (η * (a + b) - 1) + (Real.log m - Real.log S) by field_simp [hη]; ring,
    Real.exp_add, Real.exp_sub (Real.log m), Real.exp_log hm, Real.exp_log hS, div_eq_mul_inv]

section KappaDelta
variable {ι κ δ : Type*} [Fintype κ] [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)

/-- `x`-gradient block `r - P *ᵥ 1` of the Fang SMOT dual. -/
noncomputable def smotDualGradX (r : ι → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    ι → ℝ := fun i ↦ r i - ∑ j, smotGibbsPlan C V η x y A i j
theorem smotDualGradX_def (r : ι → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualGradX C V r η x y A = fun i ↦ r i - ∑ j, smotGibbsPlan C V η x y A i j := by rfl
@[simp, grind =] theorem smotDualGradX_apply (r : ι → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (i : ι) :
    smotDualGradX C V r η x y A i = r i - ∑ j, smotGibbsPlan C V η x y A i j := by rfl

/-- `A`-gradient block `W - (P * V - S)` of the Fang SMOT dual. -/
noncomputable def smotDualGradA (W : Matrix ι δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : Matrix ι δ ℝ :=
  Matrix.of fun i k ↦ W i k - (smotGibbsPlan C V η x y A * V - smotGibbsS η A) i k
theorem smotDualGradA_def (W : Matrix ι δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualGradA C V W η x y A =
      Matrix.of fun i k ↦ W i k - (smotGibbsPlan C V η x y A * V - smotGibbsS η A) i k := by rfl
@[simp, grind =] theorem smotDualGradA_apply (W : Matrix ι δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (i : ι) (k : δ) : smotDualGradA C V W η x y A i k =
      W i k - (smotGibbsPlan C V η x y A * V - smotGibbsS η A) i k := by rfl

/-- Sinkhorn row-scaling update `x'_i = x_i + (log (r_i) - log (∑_j P_{ij})) / η`. -/
noncomputable def smotRowScaleX (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (r : ι → ℝ) :
    ι → ℝ := fun i ↦ x i + (Real.log (r i) - Real.log (∑ j, smotGibbsPlan C V η x y A i j)) / η
theorem smotRowScaleX_def (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (r : ι → ℝ) :
    smotRowScaleX C V η x y A r =
      fun i ↦ x i + (Real.log (r i) - Real.log (∑ j, smotGibbsPlan C V η x y A i j)) / η := by rfl
@[simp, grind =] theorem smotRowScaleX_apply (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ)
    (r : ι → ℝ) (i : ι) : smotRowScaleX C V η x y A r i =
      x i + (Real.log (r i) - Real.log (∑ j, smotGibbsPlan C V η x y A i j)) / η := by rfl

/-- Exact row-sum identity `P' *ᵥ 1 = r` after `smotRowScaleX` (`[Nonempty κ]`, `η ≠ 0`,
`r > 0`). -/
theorem smotGibbsPlan_smotRowScaleX_rowSums [Nonempty κ] {η : ℝ} (hη : η ≠ 0)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    smotGibbsPlan C V η (smotRowScaleX C V η x y A r) y A *ᵥ 1 = r := by
  ext i; let S := ∑ j, smotGibbsPlan C V η x y A i j
  have hS : 0 < S :=
    Finset.sum_pos (fun j _ ↦ smotGibbsPlan_pos C V η x y A i j) Finset.univ_nonempty
  have hplan (j : κ) : smotGibbsPlan C V η (smotRowScaleX C V η x y A r) y A i j =
      smotGibbsPlan C V η x y A i j * (r i / S) := by
    rw [smotGibbsPlan_apply, smotGibbsPlan_apply, smotRowScaleX_apply,
      add_right_comm (-C i j + ∑ k, A i k * V j k) _ (y j),
      add_right_comm (-C i j + ∑ k, A i k * V j k) (x i) (y j)]
    exact exp_shift_div hη (hr i) hS
  rw [Matrix.mulVec, dotProduct]; simp only [Pi.one_apply, mul_one, hplan, ← Finset.sum_mul]
  exact mul_div_cancel₀ _ hS.ne'
end KappaDelta

section IotaDelta
variable {ι κ δ : Type*} [Fintype ι] [Fintype δ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)

/-- `y`-gradient block `c - Pᵀ *ᵥ 1` of the Fang SMOT dual. -/
noncomputable def smotDualGradY (c : κ → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    κ → ℝ := fun j ↦ c j - ∑ i, smotGibbsPlan C V η x y A i j
theorem smotDualGradY_def (c : κ → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualGradY C V c η x y A = fun j ↦ c j - ∑ i, smotGibbsPlan C V η x y A i j := by rfl
@[simp, grind =] theorem smotDualGradY_apply (c : κ → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (j : κ) :
    smotDualGradY C V c η x y A j = c j - ∑ i, smotGibbsPlan C V η x y A i j := by rfl

/-- Sinkhorn column-scaling update `y'_j = y_j + (log (c_j) - log (∑_i P_{ij})) / η` (line 532). -/
noncomputable def smotColScaleY (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (c : κ → ℝ) :
    κ → ℝ := fun j ↦ y j + (Real.log (c j) - Real.log (∑ i, smotGibbsPlan C V η x y A i j)) / η
theorem smotColScaleY_def (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (c : κ → ℝ) :
    smotColScaleY C V η x y A c =
      fun j ↦ y j + (Real.log (c j) - Real.log (∑ i, smotGibbsPlan C V η x y A i j)) / η := by rfl
@[simp, grind =] theorem smotColScaleY_apply (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ)
    (c : κ → ℝ) (j : κ) : smotColScaleY C V η x y A c j =
      y j + (Real.log (c j) - Real.log (∑ i, smotGibbsPlan C V η x y A i j)) / η := by rfl

/-- Exact column-sum identity `(P')ᵀ *ᵥ 1 = c` after `smotColScaleY` (`[Nonempty ι]`, `η ≠ 0`). -/
theorem smotGibbsPlan_smotColScaleY_colSums [Nonempty ι] {η : ℝ} (hη : η ≠ 0)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) {c : κ → ℝ} (hc : ∀ j, 0 < c j) :
    (smotGibbsPlan C V η x (smotColScaleY C V η x y A c) A)ᵀ *ᵥ 1 = c := by
  ext j; let S := ∑ i, smotGibbsPlan C V η x y A i j
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ ↦ smotGibbsPlan_pos C V η x y A i j) Finset.univ_nonempty
  have hplan (i : ι) : smotGibbsPlan C V η x (smotColScaleY C V η x y A c) A i j =
      smotGibbsPlan C V η x y A i j * (c j / S) := by
    rw [smotGibbsPlan_apply, smotGibbsPlan_apply, smotColScaleY_apply]
    exact exp_shift_div hη (hc j) hS
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, Pi.one_apply, mul_one, hplan, ← Finset.sum_mul]
  exact mul_div_cancel₀ _ hS.ne'
end IotaDelta

/-- Reduced constraint index type `h = (x, A)` for the Sinkhorn-Newton SMOT block. -/
abbrev SmotHCons (ι δ : Type*) := ι ⊕ (ι × δ)

section HEquiv
variable {ι κ δ : Type*}

/-- Reindexing equivalence separating the `κ` column-multiplier block from `SmotHCons ι δ`. -/
def smotConsEquivH : SmotCons ι κ δ ≃ SmotHCons ι δ ⊕ κ where
  toFun | Sum.inl i => Sum.inl (Sum.inl i) | Sum.inr (Sum.inl j) => Sum.inr j
        | Sum.inr (Sum.inr p) => Sum.inl (Sum.inr p)
  invFun | Sum.inl (Sum.inl i) => Sum.inl i | Sum.inr j => Sum.inr (Sum.inl j)
         | Sum.inl (Sum.inr p) => Sum.inr (Sum.inr p)
  left_inv row := by rcases row with _ | _ | _ <;> rfl
  right_inv row := by rcases row with (_ | _) | _ <;> rfl
@[simp, grind =] theorem smotConsEquivH_inl (i : ι) :
    (smotConsEquivH (κ := κ) (δ := δ)) (Sum.inl i) = Sum.inl (Sum.inl i) := by rfl
@[simp, grind =] theorem smotConsEquivH_inr_inl (j : κ) :
    (smotConsEquivH (ι := ι) (δ := δ)) (Sum.inr (Sum.inl j)) = Sum.inr j := by rfl
@[simp, grind =] theorem smotConsEquivH_inr_inr (p : ι × δ) :
    (smotConsEquivH (κ := κ)) (Sum.inr (Sum.inr p)) = Sum.inl (Sum.inr p) := by rfl
@[simp, grind =] theorem smotConsEquivH_symm_inl_inl (i : ι) :
    (smotConsEquivH (κ := κ) (δ := δ)).symm (Sum.inl (Sum.inl i)) = Sum.inl i := by rfl
@[simp, grind =] theorem smotConsEquivH_symm_inl_inr (p : ι × δ) :
    (smotConsEquivH (κ := κ)).symm (Sum.inl (Sum.inr p)) = Sum.inr (Sum.inr p) := by rfl
@[simp, grind =] theorem smotConsEquivH_symm_inr (j : κ) :
    (smotConsEquivH (ι := ι) (δ := δ)).symm (Sum.inr j) = Sum.inr (Sum.inl j) := by rfl

/-- Pack `(x, A)` into `SmotHCons ι δ → ℝ`. -/
def packSmotH (x : ι → ℝ) (A : Matrix ι δ ℝ) : SmotHCons ι δ → ℝ
  | Sum.inl i => x i | Sum.inr (i, k) => A i k
theorem packSmotH_def (x : ι → ℝ) (A : Matrix ι δ ℝ) : packSmotH x A = fun
    | Sum.inl i => x i | Sum.inr (i, k) => A i k := by ext h; rcases h with _ | ⟨_, _⟩ <;> rfl
@[simp, grind =] theorem packSmotH_inl (x : ι → ℝ) (A : Matrix ι δ ℝ) (i : ι) :
    packSmotH x A (Sum.inl i) = x i := by rfl
@[simp, grind =] theorem packSmotH_inr (x : ι → ℝ) (A : Matrix ι δ ℝ) (p : ι × δ) :
    packSmotH x A (Sum.inr p) = A p.1 p.2 := by rfl

/-- Reduced constraint matrix on the `h = (x, A)` block `SmotHCons ι δ`. -/
noncomputable def smotHConstraintMatrix (V : Matrix κ δ ℝ) :
    Matrix (SmotHCons ι δ) (SmotVar ι κ δ) ℝ :=
  (smotConstraintMatrix V).submatrix (fun h ↦ smotConsEquivH.symm (Sum.inl h)) id
theorem smotHConstraintMatrix_def (V : Matrix κ δ ℝ) : smotHConstraintMatrix (ι := ι) V =
    (smotConstraintMatrix V).submatrix (fun h ↦ smotConsEquivH.symm (Sum.inl h)) id := by rfl
@[simp, grind =] theorem smotHConstraintMatrix_apply (V : Matrix κ δ ℝ)
    (h : SmotHCons ι δ) (v : SmotVar ι κ δ) : smotHConstraintMatrix V h v =
      smotConstraintMatrix V (smotConsEquivH.symm (Sum.inl h)) v := by rfl
end HEquiv

section CalculusAndHessian
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

section GradCalculus
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c : κ → ℝ)

/-- Full three-block gradient `(∇_x g, ∇_y g, ∇_A g)` of `smotDual`. -/
noncomputable def smotDualGrad (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    SmotDualTuple ι κ δ :=
  (smotDualGradX C V r η x y A, smotDualGradY C V c η x y A, smotDualGradA C V W η x y A)
theorem smotDualGrad_def (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualGrad C V W r c η x y A = (smotDualGradX C V r η x y A,
      smotDualGradY C V c η x y A, smotDualGradA C V W η x y A) := by rfl
@[simp, grind =] theorem smotDualGrad_fst (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    (smotDualGrad C V W r c η x y A).1 = smotDualGradX C V r η x y A := by rfl
@[simp, grind =] theorem smotDualGrad_snd_fst (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) :
    (smotDualGrad C V W r c η x y A).2.1 = smotDualGradY C V c η x y A := by rfl
@[simp, grind =] theorem smotDualGrad_snd_snd (η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) :
    (smotDualGrad C V W r c η x y A).2.2 = smotDualGradA C V W η x y A := by rfl

/-- Packing `smotDualGrad` matches `entropicLpDualGrad`. -/
theorem packSmotDual_smotDualGrad (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    packSmotDual (smotDualGrad C V W r c η x y A) = entropicLpDualGrad
      (smotConstraintMatrix V) (smotRhs r c W) (smotCost C) η (packSmotDual (x, y, A)) := by
  ext row
  rw [entropicLpDualGrad_apply, entropicLpGibbs_smotConstraintMatrix_eq,
    smotConstraintMatrix_mulVec_apply, unpackSmotVar_packSmotVar, smotDualGrad_def]
  rcases row with i | j | ⟨i, k⟩ <;> simp

/-- **Exact Fréchet Derivative of `smotDual`**: `smotDual ∘ unpackSmotDual` is differentiable. -/
theorem hasFDerivAt_smotDual {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    HasFDerivAt (fun lam : SmotCons ι κ δ → ℝ ↦
        let d := unpackSmotDual lam; smotDual C V W r c η d.1 d.2.1 d.2.2)
      (∑ row : SmotCons ι κ δ, packSmotDual (smotDualGrad C V W r c η x y A) row •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SmotCons ι κ δ ↦ ℝ) row)
      (packSmotDual (x, y, A)) := by
  have hfun : (fun lam : SmotCons ι κ δ → ℝ ↦
      let d := unpackSmotDual lam; smotDual C V W r c η d.1 d.2.1 d.2.2) =
      entropicLpDual (smotConstraintMatrix V) (smotRhs r c W) (smotCost C) η := by
    ext lam; dsimp only; rw [smotDual_tuple_eq, packSmotDual_unpackSmotDual]
  rw [hfun, packSmotDual_smotDualGrad]
  exact hasFDerivAt_entropicLpDual (smotConstraintMatrix V) (smotRhs r c W)
    (smotCost C) hη (packSmotDual (x, y, A))

/-- Directional derivative of `smotDual` along `(dx, dy, dA)` at `t = 0`. -/
theorem hasDerivAt_smotDual_line {η : ℝ} (hη : η ≠ 0)
    (x dx : ι → ℝ) (y dy : κ → ℝ) (A dA : Matrix ι δ ℝ) :
    HasDerivAt (fun t : ℝ ↦ smotDual C V W r c η (x + t • dx) (y + t • dy) (A + t • dA))
      (smotDualGradX C V r η x y A ⬝ᵥ dx + smotDualGradY C V c η x y A ⬝ᵥ dy +
        matrixDot (smotDualGradA C V W η x y A) dA) 0 := by
  have hd := hasDerivAt_entropicLpDual_line (smotConstraintMatrix V) (smotRhs r c W) (smotCost C)
    hη (packSmotDual (x, y, A)) (packSmotDual (dx, dy, dA))
  have hline : (fun t : ℝ ↦ entropicLpDual (smotConstraintMatrix V) (smotRhs r c W) (smotCost C)
      η (packSmotDual (x, y, A) + t • packSmotDual (dx, dy, dA))) =
      fun t : ℝ ↦ smotDual C V W r c η (x + t • dx) (y + t • dy) (A + t • dA) := by
    ext t; rw [← packSmotDual_smul, ← packSmotDual_add, ← smotDual_eq_entropicLpDual]; rfl
  have hdot : entropicLpDualGrad (smotConstraintMatrix V) (smotRhs r c W) (smotCost C) η
        (packSmotDual (x, y, A)) ⬝ᵥ packSmotDual (dx, dy, dA) =
      smotDualGradX C V r η x y A ⬝ᵥ dx + smotDualGradY C V c η x y A ⬝ᵥ dy +
        matrixDot (smotDualGradA C V W η x y A) dA := by
    rw [← packSmotDual_smotDualGrad, dotProduct, sum_smotCons, smotDualGrad_def]
    simp [dotProduct, matrixDot_def]
  rwa [hline, hdot] at hd

/-- **First-Order Optimality**: for `0 < η`, `(x, y, A)` maximizes `smotDual` iff `∇g = 0`. -/
theorem isMaxOn_smotDual_iff_grad_eq_zero {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    IsMaxOn (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c η d.1 d.2.1 d.2.2)
        Set.univ (x, y, A) ↔ smotDualGrad C V W r c η x y A = 0 := by
  rw [isMaxOn_smotDual_iff_entropicLpDual, isMaxOn_entropicLpDual_iff_grad_eq_zero hη,
    ← packSmotDual_smotDualGrad]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, packSmotDual_zero]⟩
  have hu := congrArg unpackSmotDual h0; rw [unpackSmotDual_packSmotDual] at hu
  simpa only [← packSmotDual_zero, unpackSmotDual_packSmotDual] using hu

private lemma entropicLpGibbs_reindex_smot {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (e : m₁ ≃ m₂) (M : Matrix m₁ n ℝ) (c : n → ℝ) (η : ℝ) (lam : m₂ → ℝ) :
    entropicLpGibbs (M.submatrix e.symm id) c η lam = entropicLpGibbs M c η (lam ∘ e) := by
  ext j; simp only [entropicLpGibbs_apply, Pi.sub_apply]
  refine congrArg (fun t ↦ Real.exp (η * (t - c j) - 1)) ?_
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp

private lemma isMaxOn_smotDual_right_iff {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    (e : SmotCons ι κ δ ≃ m₁ ⊕ m₂) {η : ℝ} (hη : 0 < η) (u₁ : m₁ → ℝ)
    (f : (m₂ → ℝ) → SmotDualTuple ι κ δ)
    (hf : ∀ v : m₂ → ℝ, Sum.elim u₁ v ∘ e = packSmotDual (f v)) (v₂ : m₂ → ℝ) :
    IsMaxOn (fun v ↦ let d := f v; smotDual C V W r c η d.1 d.2.1 d.2.2) Set.univ v₂ ↔
      ∀ j : m₂, packSmotDual (let d := f v₂; smotDualGrad C V W r c η d.1 d.2.1 d.2.2)
        (e.symm (Sum.inr j)) = 0 := by
  let _inst1 := Fintype.ofFinite m₁; let _inst2 := Fintype.ofFinite m₂
  let M' := (smotConstraintMatrix V).submatrix e.symm id; let b' := smotRhs r c W ∘ e.symm
  have hfun : (fun v ↦ let d := f v; smotDual C V W r c η d.1 d.2.1 d.2.2) =
      fun v ↦ entropicLpDual M' b' (smotCost C) η (Sum.elim u₁ v) := by
    ext v; dsimp only [M', b']; rw [smotDual_tuple_eq, ← hf v, entropicLpDual_def,
      entropicLpDual_def, entropicLpGibbs_reindex_smot]
    congr 1; rw [dotProduct, dotProduct]; exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp).symm
  rw [hfun, isMaxOn_entropicLpDual_sumElim_right_iff hη u₁]
  refine forall_congr' fun j ↦ ?_
  have hg : entropicLpDualGrad M' b' (smotCost C) η (Sum.elim u₁ v₂) (Sum.inr j) =
      packSmotDual (let d := f v₂; smotDualGrad C V W r c η d.1 d.2.1 d.2.2)
        (e.symm (Sum.inr j)) := by
    dsimp only [M', b']; rw [entropicLpDualGrad_apply, entropicLpGibbs_reindex_smot, hf v₂]
    rcases f v₂ with ⟨_, _, _⟩; rw [packSmotDual_smotDualGrad, entropicLpDualGrad_apply]
    simp [Matrix.mulVec, dotProduct]
  rw [hg]
end GradCalculus

/-- Optimality of `smotColScaleY` (Algorithm 4 line 532): maximizes `y' ↦ smotDual` globally. -/
theorem isMaxOn_smotDual_smotColScaleY [Nonempty ι] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) {c : κ → ℝ} (hc : ∀ j, 0 < c j) {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    IsMaxOn (fun y' ↦ smotDual C V W r c η x y' A) Set.univ (smotColScaleY C V η x y A c) := by
  refine (isMaxOn_smotDual_right_iff C V W r c smotConsEquivH hη (packSmotH x A)
    (fun y' ↦ (x, y', A))
    (fun y' ↦ by ext row; rcases row with _ | _ | ⟨_, _⟩ <;> simp) _).mpr fun j ↦ ?_
  have hcol := congrFun (smotGibbsPlan_smotColScaleY_colSums C V hη.ne' x y A hc) j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one] at hcol
  simp only [smotConsEquivH_symm_inr, packSmotDual_inr_inl, smotDualGrad_snd_fst,
    smotDualGradY_apply, hcol, sub_self]

/-- Optimality of `smotRowScaleX`: maximizes `x' ↦ smotDual` globally. -/
theorem isMaxOn_smotDual_smotRowScaleX [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (c : κ → ℝ) {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    IsMaxOn (fun x' ↦ smotDual C V W r c η x' y A) Set.univ (smotRowScaleX C V η x y A r) := by
  refine (isMaxOn_smotDual_right_iff C V W r c (Equiv.sumComm ι (κ ⊕ (ι × δ))) hη
    (fun z ↦ packSmotDual (0, y, A) (Sum.inr z)) (fun x' ↦ (x', y, A))
    (fun x' ↦ by ext row; rcases row with _ | _ | ⟨_, _⟩ <;> simp) _).mpr fun i ↦ ?_
  have hrow := congrFun (smotGibbsPlan_smotRowScaleX_rowSums C V hη.ne' x y A hr) i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at hrow
  rw [show (Equiv.sumComm ι (κ ⊕ (ι × δ))).symm (Sum.inr i) = Sum.inl i from rfl]
  simp only [packSmotDual_inl, smotDualGrad_fst, smotDualGradX_apply, hrow, sub_self]

section HessianH
variable (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)

/-- Reduced Hessian `∇²_h g(x, y, A)` with respect to `h = (x, A)`. -/
noncomputable def smotDualHessianH (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    Matrix (SmotHCons ι δ) (SmotHCons ι δ) ℝ := entropicLpDualHessian (smotHConstraintMatrix V)
  (smotCost (Matrix.of fun i j ↦ C i j - y j)) η (packSmotH x A)
theorem smotDualHessianH_def (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualHessianH C V η x y A = entropicLpDualHessian (smotHConstraintMatrix V)
      (smotCost (Matrix.of fun i j ↦ C i j - y j)) η (packSmotH x A) := by rfl
@[simp, grind =] theorem smotDualHessianH_apply (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ)
    (h₁ h₂ : SmotHCons ι δ) : smotDualHessianH C V η x y A h₁ h₂ =
      -(η * ∑ v : SmotVar ι κ δ, smotHConstraintMatrix V h₁ v *
        entropicLpGibbs (smotHConstraintMatrix V) (smotCost (Matrix.of fun i j ↦ C i j - y j)) η
          (packSmotH x A) v * smotHConstraintMatrix V h₂ v) := by rfl

private lemma smotHConstraintMatrix_transpose_mulVec (h : SmotHCons ι δ → ℝ)
    (col : SmotVar ι κ δ) : ((smotHConstraintMatrix V)ᵀ *ᵥ h) col =
      ((smotConstraintMatrix V)ᵀ *ᵥ (Sum.elim h (0 : κ → ℝ) ∘ smotConsEquivH)) col := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  simp only [Matrix.transpose_apply, smotHConstraintMatrix_apply, Function.comp_apply]
  rw [Fintype.sum_equiv smotConsEquivH _
    (fun p ↦ smotConstraintMatrix V (smotConsEquivH.symm p) col * Sum.elim h (0 : κ → ℝ) p)
    (fun _ ↦ by simp), Fintype.sum_sum_type]; simp

private lemma smotH_gibbs_eq (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    entropicLpGibbs (smotHConstraintMatrix V) (smotCost (Matrix.of fun i j ↦ C i j - y j)) η
        (packSmotH x A) =
      entropicLpGibbs (smotConstraintMatrix V) (smotCost C) η (packSmotDual (x, y, A)) := by
  have h0 : Sum.elim (packSmotH x A) (0 : κ → ℝ) ∘ smotConsEquivH = packSmotDual (x, 0, A) := by
    ext row; rcases row with i | j | ⟨i, k⟩ <;> simp
  ext col; rcases col with ⟨i, j⟩ | ⟨i, k⟩
  · simp only [entropicLpGibbs_apply, Pi.sub_apply, smotHConstraintMatrix_transpose_mulVec, h0,
      smotConstraintMatrix_transpose_mulVec_packSmotDual, smotCost_inl, Matrix.of_apply,
      Pi.zero_apply]
    exact congrArg Real.exp (by ring)
  · simp only [entropicLpGibbs_apply, Pi.sub_apply, smotHConstraintMatrix_transpose_mulVec, h0,
      smotConstraintMatrix_transpose_mulVec_packSmotDual, smotCost_inr]

/-- `smotDualHessianH` is the `SmotHCons` principal submatrix of `entropicLpDualHessian`. -/
theorem smotDualHessianH_eq_submatrix (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualHessianH C V η x y A =
      (entropicLpDualHessian (smotConstraintMatrix V) (smotCost C) η
          (packSmotDual (x, y, A))).submatrix
        (fun h ↦ smotConsEquivH.symm (Sum.inl h)) (fun h ↦ smotConsEquivH.symm (Sum.inl h)) := by
  ext h₁ h₂
  rw [smotDualHessianH_apply, Matrix.submatrix_apply, entropicLpDualHessian_apply, smotH_gibbs_eq]
  rfl

omit [Fintype κ] in
/-- **Full Column Rank of `(smotHConstraintMatrix V)ᵀ`**: injective `vecMul` for `Nonempty κ`. -/
theorem injective_vecMul_smotHConstraintMatrix [Finite κ] [Nonempty κ] :
    Function.Injective (smotHConstraintMatrix (ι := ι) V).vecMul := by
  classical
  let _instκ := Fintype.ofFinite κ; let j₀ : κ := Classical.arbitrary κ; intro h₁ h₂ heq
  let u (h : SmotHCons ι δ → ℝ) := unpackSmotDual (Sum.elim h (0 : κ → ℝ) ∘ smotConsEquivH)
  have hp (h : SmotHCons ι δ → ℝ) :
      Sum.elim h (0 : κ → ℝ) ∘ smotConsEquivH = packSmotDual ((u h).1, 0, (u h).2.2) := by
    ext row; rcases row with _ | _ | ⟨_, _⟩ <;> simp [u]
  have hcol (col : SmotVar ι κ δ) :
      ((smotConstraintMatrix V)ᵀ *ᵥ packSmotDual ((u h₁).1, 0, (u h₁).2.2)) col =
        ((smotConstraintMatrix V)ᵀ *ᵥ packSmotDual ((u h₂).1, 0, (u h₂).2.2)) col := by
    rw [← hp, ← hp, ← smotHConstraintMatrix_transpose_mulVec,
      ← smotHConstraintMatrix_transpose_mulVec]
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      mul_comm] using congrFun heq col
  have hA (i : ι) (k : δ) : h₁ (Sum.inr (i, k)) = h₂ (Sum.inr (i, k)) := by
    simpa [smotConstraintMatrix_transpose_mulVec_packSmotDual, u] using hcol (Sum.inr (i, k))
  have hx (i : ι) : h₁ (Sum.inl i) = h₂ (Sum.inl i) := by
    have hx' := hcol (Sum.inl (i, j₀))
    simp only [smotConstraintMatrix_transpose_mulVec_packSmotDual, Pi.zero_apply, add_zero, u,
      unpackSmotDual_fst_apply, unpackSmotDual_snd_snd_apply, Function.comp_apply,
      smotConsEquivH_inl, smotConsEquivH_inr_inr, Sum.elim_inl] at hx'
    have hsum : ∑ k, h₁ (Sum.inr (i, k)) * V j₀ k = ∑ k, h₂ (Sum.inr (i, k)) * V j₀ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hA i k]
    linarith
  ext h; rcases h with i | ⟨i, k⟩; exacts [hx i, hA i k]

/-- **Strict Negative Definiteness of `∇²_h g`**: `-smotDualHessianH` is `PosDef` for `0 < η`. -/
theorem posDef_neg_smotDualHessianH [Nonempty κ] {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : (-smotDualHessianH C V η x y A).PosDef :=
  posDef_neg_entropicLpDualHessian (injective_vecMul_smotHConstraintMatrix V) _ hη (packSmotH x A)

/-- **Invertibility of `∇²_h g`**: `smotDualHessianH` is `IsUnit` for `0 < η`. -/
theorem isUnit_smotDualHessianH [DecidableEq (SmotHCons ι δ)] [Nonempty κ] {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : IsUnit (smotDualHessianH C V η x y A) :=
  isUnit_entropicLpDualHessian (injective_vecMul_smotHConstraintMatrix V) _ hη (packSmotH x A)
end HessianH
end CalculusAndHessian

/-- **Non-Vacuity Witness on `Fin 2`**: decreasing `W` with `motExactFeasible = ∅`, nonempty SMOT
strict feasibility, dual/Gibbs optimality, `smotColScaleY`, and `(-smotDualHessianH).PosDef`. -/
theorem smot_fin_two_witness {η : ℝ} (hη : 0 < η) :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 16 else 1 / 8
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let y₁ := smotColScaleY C V η 0 0 0 c
    motExactFeasible r c V W = ∅ ∧ (smotFeasible r c V W).Nonempty ∧
      (smotSlackStrictFeasible r c V W).Nonempty ∧
      (∃ xStar yStar AStar,
        IsMaxOn (fun d : SmotDualTuple (Fin 2) (Fin 2) (Fin 1) ↦
            smotDual C V W r c η d.1 d.2.1 d.2.2) Set.univ (xStar, yStar, AStar) ∧
        (smotGibbsPlan C V η xStar yStar AStar, smotGibbsS η AStar) ∈
          smotSlackStrictFeasible r c V W ∧
        IsMinOn (fun p : SmotSlack (Fin 2) (Fin 2) (Fin 1) ↦
            smotEntropicObj C η (packSmotVar p)) (smotSlackFeasible r c V W)
          (smotGibbsPlan C V η xStar yStar AStar, smotGibbsS η AStar) ∧
        (-smotDualHessianH C V η xStar yStar AStar).PosDef) ∧
      (smotGibbsPlan C V η 0 y₁ 0)ᵀ *ᵥ 1 = c ∧
      IsMaxOn (fun y' ↦ smotDual C V W r c η 0 y' 0) Set.univ y₁ ∧
      (-smotDualHessianH C V η 0 y₁ 0).PosDef := by
  intro r c V W C y₁
  have hr : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hc : ∀ j : Fin 2, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hsf : (smotSlackStrictFeasible r c V W).Nonempty := exists_smot_strictFeasible_of_lt hr hc
    (by simp [r, c, Fin.sum_univ_two]) fun i k ↦ by
      fin_cases i <;> fin_cases k <;>
        simp [W, r, c, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have ⟨p₀, hp₀⟩ := hsf
  have hfeas : (smotFeasible r c V W).Nonempty :=
    ⟨p₀.1, mem_smotFeasible_iff_exists_mem_smotSlackFeasible.mpr
      ⟨p₀.2, smotSlackStrictFeasible_subset_smotSlackFeasible r c V W hp₀⟩⟩
  have hempty : motExactFeasible r c V W = ∅ :=
    motExactFeasible_eq_empty_of_barycenter_ne (v := fun j k ↦ V j k)
      (w := fun i k ↦ (r i)⁻¹ * W i k) (fun _ _ ↦ rfl)
      (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [r, W])
      ⟨0, by simp [r, c, V, W, Fin.sum_univ_two]; norm_num⟩
  obtain ⟨xStar, yStar, AStar, hmax, hstrict, hmin, _, _⟩ :=
    exists_isMaxOn_smotDual_and_gibbs_isMinOn C hsf hη
  exact ⟨hempty, hfeas, hsf, ⟨xStar, yStar, AStar, hmax, hstrict, hmin,
      posDef_neg_smotDualHessianH C V hη xStar yStar AStar⟩,
    smotGibbsPlan_smotColScaleY_colSums C V hη.ne' 0 0 0 hc,
    isMaxOn_smotDual_smotColScaleY C V W r hc hη 0 0 0,
    posDef_neg_smotDualHessianH C V hη 0 y₁ 0⟩
end Papers.arxiv_2508_17641
end
