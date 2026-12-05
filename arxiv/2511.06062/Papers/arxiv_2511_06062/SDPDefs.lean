module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.SOSDefs

/-!
# Semidefinite Programming Relaxations, Layer Weights, and Low-Rank Operators

This module defines the block-lifted matrices, primal and dual semidefinite programming
relaxations for exact, reweighted, and noisy rank-one tensor completion, propagation-layer
geometric weight vectors, greedy residual-updating low-rank iterations, and mode-swap symmetry
averaging studied in Cifuentes and Li, *Solving exact and noisy rank-one tensor completion with
semidefinite programming* (`arXiv:2511.06062v1`).

## Main declarations

* `Papers.arxiv_2511_06062.liftedMatrix`, `Papers.arxiv_2511_06062.completedLiftMatrix`,
  `Papers.arxiv_2511_06062.lowerRightBlock`: $(N + 1) \times (N + 1)$ block-lifted matrices.
* `Papers.arxiv_2511_06062.IsFeasibleSDPE`, `Papers.arxiv_2511_06062.IsOptimalSDPE`,
  `Papers.arxiv_2511_06062.IsTightSDPEAt`, `Papers.arxiv_2511_06062.IsTightSDPE`,
  `Papers.arxiv_2511_06062.IsDualFeasibleSDPE`: exact completion SDP relaxation and its dual.
* `Papers.arxiv_2511_06062.weightedDiagObj`, `Papers.arxiv_2511_06062.IsOptimalWeightedSDPE`,
  `Papers.arxiv_2511_06062.IsTightWeightedSDPEAt`,
  `Papers.arxiv_2511_06062.IsTightWeightedSDPE`,
  `Papers.arxiv_2511_06062.IsDualFeasibleWeightedSDPE`, `Papers.arxiv_2511_06062.sPropLayer`,
  `Papers.arxiv_2511_06062.algWeights`: reweighted SDP relaxation and geometric layer weights.
* `Papers.arxiv_2511_06062.sdpNoisyObj`, `Papers.arxiv_2511_06062.IsFeasibleSDPN`,
  `Papers.arxiv_2511_06062.IsOptimalSDPN`, `Papers.arxiv_2511_06062.noisyPenaltyMatrix`,
  `Papers.arxiv_2511_06062.IsDualFeasibleSDPN`, `Papers.arxiv_2511_06062.chiMap`:
  noisy SDP relaxation, dual formulation, and stability growth map.
* `Papers.arxiv_2511_06062.greedyLowRankStep`, `Papers.arxiv_2511_06062.swapModePair`,
  `Papers.arxiv_2511_06062.avgSymMatrix`: greedy low-rank residual updates and constraint
  averaging.

## Source correspondence

* Section 4, equations `\label{eq:sdp2}`, and Algorithm `\label{alg:weights}`:
  `liftedMatrix`, `completedLiftMatrix`, `IsFeasibleSDPE`, `IsOptimalSDPE`, `IsTightSDPE`,
  `IsDualFeasibleSDPE`, `weightedDiagObj`, `IsOptimalWeightedSDPE`, `IsTightWeightedSDPE`,
  `IsDualFeasibleWeightedSDPE`, `sPropCumul`, `sPropLayer`, `sPropLayerIdx`, `algWeights`.
* Section 5, equations `\label{eq:sdp-p}`, Section 6 Algorithm `\label{alg:low-rank}`, and
  Appendix B equation
  `\label{eq:relaxed_sym_cons}`: `sdpNoisyObj`, `IsFeasibleSDPN`, `IsOptimalSDPN`,
  `noisyPenaltyMatrix`, `IsDualFeasibleSDPN`, `chiMap`, `greedyLowRankStep`, `swapModePair`,
  `avgSymMatrix`.

## Formalization notes

None. All definitions in this module match `arXiv:2511.06062v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_06062

open MvPolynomial Matrix
open scoped BigOperators

/-! ### 1. Lifted matrices and exact SDP relaxation -/

/-- Block-lifted $(N + 1) \times (N + 1)$ matrix $\boldsymbol{X} = \begin{pmatrix} 1 & x^T \\ x & X
\end{pmatrix}$ indexed by `Unit ⊕ TensorGrid n`. -/
def liftedMatrix {d : ℕ} {n : Fin d → ℕ} (x : TensorGrid n → ℝ)
    (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) :
    Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1) (Matrix.replicateRow Unit x)
    (Matrix.replicateCol Unit x) X

theorem liftedMatrix_def {d : ℕ} {n : Fin d → ℕ} (x : TensorGrid n → ℝ)
    (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) :
    liftedMatrix x X =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1) (Matrix.replicateRow Unit x)
        (Matrix.replicateCol Unit x) X := by
  rfl

@[simp]
theorem liftedMatrix_inl_inl {d : ℕ} {n : Fin d → ℕ} (x : TensorGrid n → ℝ)
    (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) (u v : Unit) :
    liftedMatrix x X (.inl u) (.inl v) = 1 := by
  rfl

@[simp]
theorem liftedMatrix_inl_inr {d : ℕ} {n : Fin d → ℕ} (x : TensorGrid n → ℝ)
    (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) (u : Unit) (α : TensorGrid n) :
    liftedMatrix x X (.inl u) (.inr α) = x α := by
  rfl

@[simp]
theorem liftedMatrix_inr_inl {d : ℕ} {n : Fin d → ℕ} (x : TensorGrid n → ℝ)
    (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) (α : TensorGrid n) (u : Unit) :
    liftedMatrix x X (.inr α) (.inl u) = x α := by
  rfl

@[simp]
theorem liftedMatrix_inr_inr {d : ℕ} {n : Fin d → ℕ} (x : TensorGrid n → ℝ)
    (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) (α β : TensorGrid n) :
    liftedMatrix x X (.inr α) (.inr β) = X α β := by
  rfl

/-- Rank-one lifted matrix $\bar{\boldsymbol{X}} = [1; \bar{x}][1; \bar{x}]^T$ associated to a
tensor `T : TensorGrid n → ℝ`. -/
def completedLiftMatrix {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) :
    Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ :=
  Matrix.vecMulVec (liftedVec T) (liftedVec T)

theorem completedLiftMatrix_def {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) :
    completedLiftMatrix T = Matrix.vecMulVec (liftedVec T) (liftedVec T) := by
  rfl

@[simp]
theorem completedLiftMatrix_apply {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ)
    (u v : Unit ⊕ TensorGrid n) :
    completedLiftMatrix T u v = liftedVec T u * liftedVec T v := by
  rfl

theorem completedLiftMatrix_eq_liftedMatrix {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) :
    completedLiftMatrix T = liftedMatrix T (Matrix.vecMulVec T T) := by
  ext (i | α) (j | β) <;> simp [completedLiftMatrix, liftedMatrix, Matrix.vecMulVec_apply]

/-- Lower-right $N \times N$ block $X$ of a lifted matrix `M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ`. -/
def lowerRightBlock {σ : Type*} (M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun α β ↦ M (.inr α) (.inr β)

theorem lowerRightBlock_def {σ : Type*} (M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) :
    lowerRightBlock M = Matrix.of fun α β ↦ M (.inr α) (.inr β) := by
  rfl

@[simp]
theorem lowerRightBlock_apply {σ : Type*} (M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) (α β : σ) :
    lowerRightBlock M α β = M (.inr α) (.inr β) := by
  rfl

/-- Primal feasibility of a lifted matrix `M` for the exact completion semidefinite relaxation:
`M` is positive semidefinite with top-left entry `1`, matches `T_hat` and `T_hat ^ 2` on `Ω`, and
is invariant under all square swaps on its lower-right block. -/
def IsFeasibleSDPE {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) : Prop :=
  M.PosSemidef ∧
    M (.inl ()) (.inl ()) = 1 ∧
    (∀ α : Ω, M (.inr α.1) (.inl ()) = T_hat α) ∧
    (∀ α : Ω, M (.inr α.1) (.inr α.1) = T_hat α ^ 2) ∧
    (∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ →
      M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄))

theorem isFeasibleSDPE_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    IsFeasibleSDPE Ω T_hat M =
      (M.PosSemidef ∧
        M (.inl ()) (.inl ()) = 1 ∧
        (∀ α : Ω, M (.inr α.1) (.inl ()) = T_hat α) ∧
        (∀ α : Ω, M (.inr α.1) (.inr α.1) = T_hat α ^ 2) ∧
        (∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ →
          M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄))) := by
  rfl

theorem isFeasibleSDPE_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} :
    IsFeasibleSDPE Ω T_hat M ↔
      M.PosSemidef ∧
        M (.inl ()) (.inl ()) = 1 ∧
        (∀ α : Ω, M (.inr α.1) (.inl ()) = T_hat α) ∧
        (∀ α : Ω, M (.inr α.1) (.inr α.1) = T_hat α ^ 2) ∧
        (∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ →
          M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄)) := by
  rfl

/-- Primal optimality of `M` for the exact completion semidefinite relaxation, minimizing
$\mathrm{tr}(X)$ over feasible lifted matrices. -/
def IsOptimalSDPE {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) : Prop :=
  IsFeasibleSDPE Ω T_hat M ∧
    ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
      IsFeasibleSDPE Ω T_hat M' → (lowerRightBlock M).trace ≤ (lowerRightBlock M').trace

theorem isOptimalSDPE_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    IsOptimalSDPE Ω T_hat M =
      (IsFeasibleSDPE Ω T_hat M ∧
        ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
          IsFeasibleSDPE Ω T_hat M' → (lowerRightBlock M).trace ≤ (lowerRightBlock M').trace) := by
  rfl

theorem isOptimalSDPE_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} :
    IsOptimalSDPE Ω T_hat M ↔
      IsFeasibleSDPE Ω T_hat M ∧
        ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
          IsFeasibleSDPE Ω T_hat M' → (lowerRightBlock M).trace ≤ (lowerRightBlock M').trace := by
  rfl

/-- Tightness of the exact completion SDP relaxation at a ground-truth completion `T`:
`completedLiftMatrix T` is the unique optimal solution and has rank one. -/
def IsTightSDPEAt {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (T : TensorGrid n → ℝ) : Prop :=
  (∀ M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
    IsOptimalSDPE Ω T_hat M ↔ M = completedLiftMatrix T) ∧
    (completedLiftMatrix T).rank = 1

theorem isTightSDPEAt_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (T : TensorGrid n → ℝ) :
    IsTightSDPEAt Ω T_hat T =
      ((∀ M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
        IsOptimalSDPE Ω T_hat M ↔ M = completedLiftMatrix T) ∧
        (completedLiftMatrix T).rank = 1) := by
  rfl

theorem isTightSDPEAt_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
    {T : TensorGrid n → ℝ} :
    IsTightSDPEAt Ω T_hat T ↔
      (∀ M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
        IsOptimalSDPE Ω T_hat M ↔ M = completedLiftMatrix T) ∧
        (completedLiftMatrix T).rank = 1 := by
  rfl

/-- Tightness of the exact completion SDP relaxation: there exists an exact rank-one completion `T`
whose rank-one lifted matrix `completedLiftMatrix T` is the unique optimal solution. -/
def IsTightSDPE {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ) : Prop :=
  ∃ T : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T ∧ IsTightSDPEAt Ω T_hat T

theorem isTightSDPE_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ) :
    IsTightSDPE Ω T_hat =
      (∃ T : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T ∧ IsTightSDPEAt Ω T_hat T) := by
  rfl

theorem isTightSDPE_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ} :
    IsTightSDPE Ω T_hat ↔
      ∃ T : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T ∧ IsTightSDPEAt Ω T_hat T := by
  rfl

/-- Dual feasibility of `(Q, ρ)` for the exact completion SDP relaxation: `Q` is positive
semidefinite and $[1; x]^T Q [1; x] \equiv \sum_\beta x_\beta^2 - \rho \pmod{I_2 + J_2}$. -/
def IsDualFeasibleSDPE {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) (ρ : ℝ) : Prop :=
  Q.PosSemidef ∧
    ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (quadGramPoly Q) ((∑ β : TensorGrid n, X β ^ 2) - C ρ)

theorem isDualFeasibleSDPE_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) (ρ : ℝ) :
    IsDualFeasibleSDPE Ω T_hat Q ρ =
      (Q.PosSemidef ∧
        ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
          (quadGramPoly Q) ((∑ β : TensorGrid n, X β ^ 2) - C ρ)) := by
  rfl

/-! ### 2. Reweighted SDP relaxation and propagation-layer weights -/

/-- Weighted diagonal objective $\mathrm{diag}(w) \bullet X = \sum_{\beta} w_\beta X_{\beta,\beta}$
of the reweighted exact SDP relaxation. -/
def weightedDiagObj {d : ℕ} {n : Fin d → ℕ} (w : TensorGrid n → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) : ℝ :=
  ∑ β : TensorGrid n, w β * M (.inr β) (.inr β)

theorem weightedDiagObj_def {d : ℕ} {n : Fin d → ℕ} (w : TensorGrid n → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    weightedDiagObj w M = ∑ β : TensorGrid n, w β * M (.inr β) (.inr β) := by
  rfl

@[simp]
theorem weightedDiagObj_apply {d : ℕ} {n : Fin d → ℕ} (w : TensorGrid n → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    weightedDiagObj w M = ∑ β : TensorGrid n, w β * M (.inr β) (.inr β) := by
  rfl

/-- Primal optimality of `M` for the reweighted exact SDP relaxation with weight vector `w`. -/
def IsOptimalWeightedSDPE {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (w : TensorGrid n → ℝ) (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) : Prop :=
  IsFeasibleSDPE Ω T_hat M ∧
    ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
      IsFeasibleSDPE Ω T_hat M' → weightedDiagObj w M ≤ weightedDiagObj w M'

theorem isOptimalWeightedSDPE_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (T_hat : Ω → ℝ) (w : TensorGrid n → ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    IsOptimalWeightedSDPE Ω T_hat w M =
      (IsFeasibleSDPE Ω T_hat M ∧
        ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
          IsFeasibleSDPE Ω T_hat M' → weightedDiagObj w M ≤ weightedDiagObj w M') := by
  rfl

theorem isOptimalWeightedSDPE_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} {w : TensorGrid n → ℝ}
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} :
    IsOptimalWeightedSDPE Ω T_hat w M ↔
      IsFeasibleSDPE Ω T_hat M ∧
        ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
          IsFeasibleSDPE Ω T_hat M' → weightedDiagObj w M ≤ weightedDiagObj w M' := by
  rfl

/-- Tightness of the reweighted exact SDP relaxation at a rank-one completion `T`:
`completedLiftMatrix T` is the unique optimal solution and has rank one. -/
def IsTightWeightedSDPEAt {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (w : TensorGrid n → ℝ) (T : TensorGrid n → ℝ) : Prop :=
  (∀ M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
    IsOptimalWeightedSDPE Ω T_hat w M ↔ M = completedLiftMatrix T) ∧
    (completedLiftMatrix T).rank = 1

theorem isTightWeightedSDPEAt_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (T_hat : Ω → ℝ) (w : TensorGrid n → ℝ) (T : TensorGrid n → ℝ) :
    IsTightWeightedSDPEAt Ω T_hat w T =
      ((∀ M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
        IsOptimalWeightedSDPE Ω T_hat w M ↔ M = completedLiftMatrix T) ∧
        (completedLiftMatrix T).rank = 1) := by
  rfl

theorem isTightWeightedSDPEAt_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} {w : TensorGrid n → ℝ} {T : TensorGrid n → ℝ} :
    IsTightWeightedSDPEAt Ω T_hat w T ↔
      (∀ M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
        IsOptimalWeightedSDPE Ω T_hat w M ↔ M = completedLiftMatrix T) ∧
        (completedLiftMatrix T).rank = 1 := by
  rfl

/-- Tightness of the reweighted exact SDP relaxation recovering an exact rank-one completion. -/
def IsTightWeightedSDPE {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (w : TensorGrid n → ℝ) : Prop :=
  ∃ T : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T ∧ IsTightWeightedSDPEAt Ω T_hat w T

theorem isTightWeightedSDPE_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (T_hat : Ω → ℝ) (w : TensorGrid n → ℝ) :
    IsTightWeightedSDPE Ω T_hat w =
      (∃ T : TensorGrid n → ℝ,
        IsExactCompletion Ω T_hat T ∧ IsTightWeightedSDPEAt Ω T_hat w T) := by
  rfl

theorem isTightWeightedSDPE_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} {w : TensorGrid n → ℝ} :
    IsTightWeightedSDPE Ω T_hat w ↔
      ∃ T : TensorGrid n → ℝ,
        IsExactCompletion Ω T_hat T ∧ IsTightWeightedSDPEAt Ω T_hat w T := by
  rfl

/-- Dual feasibility of `(Q, ρ)` for the reweighted exact SDP relaxation with weight vector `w`:
`Q` is positive semidefinite and $[1; x]^T Q [1; x] \equiv \sum_\beta w_\beta x_\beta^2 - \rho
\pmod{I_2 + J_2}$. -/
def IsDualFeasibleWeightedSDPE {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (w : TensorGrid n → ℝ) (Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ)
    (ρ : ℝ) : Prop :=
  Q.PosSemidef ∧
    ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (quadGramPoly Q) ((∑ β : TensorGrid n, C (w β) * X β ^ 2) - C ρ)

theorem isDualFeasibleWeightedSDPE_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (T_hat : Ω → ℝ) (w : TensorGrid n → ℝ)
    (Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) (ρ : ℝ) :
    IsDualFeasibleWeightedSDPE Ω T_hat w Q ρ =
      (Q.PosSemidef ∧
        ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
          (quadGramPoly Q) ((∑ β : TensorGrid n, C (w β) * X β ^ 2) - C ρ)) := by
  rfl

/-- Cumulative square-propagation sets $\mathcal{P}_\ell(\Omega)$ starting at
$\mathcal{P}_0(\Omega) = \mathcal{P}_{SR}(\Omega)$ and adding all squares over
$\mathcal{P}_\ell(\Omega)$ at step $\ell + 1$. -/
def sPropCumul {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : ℕ → Set (TensorGrid n)
  | 0 => srPropSet Ω
  | ℓ + 1 =>
    sPropCumul Ω ℓ ∪
      {β | ∃ α₁ α₂ α₃ : TensorGrid n,
        α₁ ∈ sPropCumul Ω ℓ ∧ α₂ ∈ sPropCumul Ω ℓ ∧ α₃ ∈ sPropCumul Ω ℓ ∧
          IsSquare α₁ α₂ α₃ β}

@[simp]
theorem sPropCumul_zero {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    sPropCumul Ω 0 = srPropSet Ω := by
  rfl

theorem sPropCumul_succ {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (ℓ : ℕ) :
    sPropCumul Ω (ℓ + 1) =
      sPropCumul Ω ℓ ∪
        {β | ∃ α₁ α₂ α₃ : TensorGrid n,
          α₁ ∈ sPropCumul Ω ℓ ∧ α₂ ∈ sPropCumul Ω ℓ ∧ α₃ ∈ sPropCumul Ω ℓ ∧
            IsSquare α₁ α₂ α₃ β} := by
  rfl

/-- Disjoint square-propagation layer $B_\ell$ over $\mathcal{P}_{SR}(\Omega)$:
$B_0 = \mathcal{P}_{SR}(\Omega)$ and $B_{\ell + 1} = \mathcal{P}_{\ell + 1}(\Omega) \setminus
\mathcal{P}_\ell(\Omega)$. -/
def sPropLayer {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : ℕ → Set (TensorGrid n)
  | 0 => srPropSet Ω
  | ℓ + 1 => sPropCumul Ω (ℓ + 1) \ sPropCumul Ω ℓ

@[simp]
theorem sPropLayer_zero {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    sPropLayer Ω 0 = srPropSet Ω := by
  rfl

theorem sPropLayer_succ {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (ℓ : ℕ) :
    sPropLayer Ω (ℓ + 1) = sPropCumul Ω (ℓ + 1) \ sPropCumul Ω ℓ := by
  rfl

/-- Square-propagation layer index of `β` over $\mathcal{P}_{SR}(\Omega)$ (minimal `ℓ` with
`β ∈ sPropCumul Ω ℓ`, defaulting to `0` if unreachable). -/
noncomputable def sPropLayerIdx {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (β : TensorGrid n) : ℕ :=
  by
    classical
    exact if h : ∃ ℓ : ℕ, β ∈ sPropCumul Ω ℓ then Nat.find h else 0

theorem sPropCumul_mono {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) {ℓ₁ ℓ₂ : ℕ}
    (h : ℓ₁ ≤ ℓ₂) : sPropCumul Ω ℓ₁ ⊆ sPropCumul Ω ℓ₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans Set.subset_union_left

theorem srPropSet_subset_sPropCumul {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (ℓ : ℕ) :
    srPropSet Ω ⊆ sPropCumul Ω ℓ :=
  sPropCumul_mono Ω (Nat.zero_le ℓ)

theorem sPropLayer_subset_sPropCumul {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (ℓ : ℕ) :
    sPropLayer Ω ℓ ⊆ sPropCumul Ω ℓ := by
  cases ℓ with
  | zero => exact Set.Subset.rfl
  | succ _ => exact Set.sdiff_subset

theorem mem_sPropCumul_iff_exists_sPropLayer {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (ℓ : ℕ) (β : TensorGrid n) :
    β ∈ sPropCumul Ω ℓ ↔ ∃ r ≤ ℓ, β ∈ sPropLayer Ω r := by
  induction ℓ with
  | zero =>
    simp
  | succ m ih =>
    constructor
    · intro hβ
      by_cases hm : β ∈ sPropCumul Ω m
      · obtain ⟨r, hr, hmr⟩ := ih.mp hm
        exact ⟨r, Nat.le_succ_of_le hr, hmr⟩
      · exact ⟨m + 1, le_rfl, ⟨hβ, hm⟩⟩
    · rintro ⟨r, hr, hβ⟩
      exact sPropCumul_mono Ω hr (sPropLayer_subset_sPropCumul Ω r hβ)

theorem exists_mem_sPropCumul_of_inSProp {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {β : TensorGrid n} (h : InSProp Ω β) : ∃ ℓ : ℕ, β ∈ sPropCumul Ω ℓ := by
  induction h with
  | base hα => exact ⟨0, by simp [InSRProp.base hα]⟩
  | step hsq _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨ℓ₁, h₁⟩ := ih₁
    obtain ⟨ℓ₂, h₂⟩ := ih₂
    obtain ⟨ℓ₃, h₃⟩ := ih₃
    let m := max ℓ₁ (max ℓ₂ ℓ₃)
    refine ⟨m + 1, Or.inr ⟨_, _, _, ?_, ?_, ?_, hsq⟩⟩
    · exact sPropCumul_mono Ω (le_max_left _ _) h₁
    · exact sPropCumul_mono Ω ((le_max_left _ _).trans (le_max_right _ _)) h₂
    · exact sPropCumul_mono Ω ((le_max_right _ _).trans (le_max_right _ _)) h₃

@[simp]
theorem sPropLayerIdx_eq_zero_of_mem_srPropSet {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} {β : TensorGrid n} (hβ : β ∈ srPropSet Ω) :
    sPropLayerIdx Ω β = 0 := by
  classical
  have hex : ∃ ℓ : ℕ, β ∈ sPropCumul Ω ℓ := ⟨0, hβ⟩
  simp only [sPropLayerIdx, hex, ↓reduceDIte]
  exact Nat.le_zero.mp (Nat.find_min' hex hβ)

theorem sPropLayerIdx_eq_iff_mem_sPropLayer {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} {β : TensorGrid n} (hex : ∃ ℓ : ℕ, β ∈ sPropCumul Ω ℓ) (k : ℕ) :
    sPropLayerIdx Ω β = k ↔ β ∈ sPropLayer Ω k := by
  classical
  simp only [sPropLayerIdx, hex, ↓reduceDIte]
  cases k with
  | zero =>
    simp only [Nat.find_eq_zero, sPropCumul_zero, sPropLayer_zero]
  | succ m =>
    rw [Nat.find_eq_iff, sPropLayer_succ]
    refine ⟨fun ⟨hmem, hmin⟩ ↦ ⟨hmem, fun hm ↦ hmin m (Nat.lt_succ_self m) hm⟩, ?_⟩
    rintro ⟨hmem, hnot⟩
    refine ⟨hmem, fun j hj hjmem ↦ hnot (sPropCumul_mono Ω (Nat.le_of_lt_succ hj) hjmem)⟩

/-- Layer-geometric weight vector $w_\beta = \vartheta^{\ell(\beta)}$ decaying by a factor of `ϑ`
across successive square-propagation layers over $\mathcal{P}_{SR}(\Omega)$. -/
noncomputable def algWeights {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (ϑ : ℝ) :
    TensorGrid n → ℝ :=
  fun β ↦ ϑ ^ sPropLayerIdx Ω β

theorem algWeights_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (ϑ : ℝ) :
    algWeights Ω ϑ = fun β ↦ ϑ ^ sPropLayerIdx Ω β := by
  rfl

@[simp]
theorem algWeights_apply {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (ϑ : ℝ)
    (β : TensorGrid n) :
    algWeights Ω ϑ β = ϑ ^ sPropLayerIdx Ω β := by
  rfl

/-! ### 3. Noisy SDP relaxation, greedy low-rank updates, and symmetry averaging -/

/-- Penalized trace objective $\mathrm{tr}(X) + C \sum_{\alpha \in \Omega} (X_{\alpha,\alpha} - 2
T^\epsilon_\alpha x_\alpha + (T^\epsilon_\alpha)^2)$ of the noisy completion SDP relaxation. -/
def sdpNoisyObj {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_eps : Ω → ℝ) (C_pen : ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) : ℝ :=
  (lowerRightBlock M).trace +
    C_pen * ∑ α : Ω,
      (M (.inr α.1) (.inr α.1) - 2 * T_eps α * M (.inr α.1) (.inl ()) + T_eps α ^ 2)

theorem sdpNoisyObj_def {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_eps : Ω → ℝ)
    (C_pen : ℝ) (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    sdpNoisyObj T_eps C_pen M =
      (lowerRightBlock M).trace +
        C_pen * ∑ α : Ω,
          (M (.inr α.1) (.inr α.1) - 2 * T_eps α * M (.inr α.1) (.inl ()) + T_eps α ^ 2) := by
  rfl

@[simp]
theorem sdpNoisyObj_apply {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_eps : Ω → ℝ)
    (C_pen : ℝ) (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    sdpNoisyObj T_eps C_pen M =
      (lowerRightBlock M).trace +
        C_pen * ∑ α : Ω,
          (M (.inr α.1) (.inr α.1) - 2 * T_eps α * M (.inr α.1) (.inl ()) + T_eps α ^ 2) := by
  rfl

/-- Primal feasibility of a lifted matrix `M` for the noisy completion SDP relaxation. -/
def IsFeasibleSDPN {d : ℕ} {n : Fin d → ℕ}
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) : Prop :=
  M.PosSemidef ∧
    M (.inl ()) (.inl ()) = 1 ∧
    ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ →
      M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄)

theorem isFeasibleSDPN_def {d : ℕ} {n : Fin d → ℕ}
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    IsFeasibleSDPN M =
      (M.PosSemidef ∧
        M (.inl ()) (.inl ()) = 1 ∧
        ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ →
          M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄)) := by
  rfl

@[simp]
theorem isFeasibleSDPN_iff {d : ℕ} {n : Fin d → ℕ}
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} :
    IsFeasibleSDPN M ↔
      M.PosSemidef ∧
        M (.inl ()) (.inl ()) = 1 ∧
        ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ →
          M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄) := by
  rfl

/-- Primal optimality of `M` for the noisy completion SDP relaxation. -/
def IsOptimalSDPN {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_eps : Ω → ℝ) (C_pen : ℝ)
    (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) : Prop :=
  IsFeasibleSDPN M ∧
    ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
      IsFeasibleSDPN M' → sdpNoisyObj T_eps C_pen M ≤ sdpNoisyObj T_eps C_pen M'

theorem isOptimalSDPN_def {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_eps : Ω → ℝ)
    (C_pen : ℝ) (M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :
    IsOptimalSDPN T_eps C_pen M =
      (IsFeasibleSDPN M ∧
        ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
          IsFeasibleSDPN M' → sdpNoisyObj T_eps C_pen M ≤ sdpNoisyObj T_eps C_pen M') := by
  rfl

theorem isOptimalSDPN_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_eps : Ω → ℝ}
    {C_pen : ℝ} {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} :
    IsOptimalSDPN T_eps C_pen M ↔
      IsFeasibleSDPN M ∧
        ∀ M' : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
          IsFeasibleSDPN M' → sdpNoisyObj T_eps C_pen M ≤ sdpNoisyObj T_eps C_pen M' := by
  rfl

/-- Rank-one penalty matrix $A_\alpha = [-t ; e_\alpha][-t ; e_\alpha]^T$ in the dual noisy SDP
relaxation. -/
def noisyPenaltyMatrix {d : ℕ} {n : Fin d → ℕ} (t_val : ℝ) (α : TensorGrid n) :
    Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ :=
  let v : Unit ⊕ TensorGrid n → ℝ := Sum.elim (fun _ ↦ -t_val) (Pi.single α 1)
  Matrix.vecMulVec v v

theorem noisyPenaltyMatrix_def {d : ℕ} {n : Fin d → ℕ} (t_val : ℝ) (α : TensorGrid n) :
    noisyPenaltyMatrix t_val α =
      Matrix.vecMulVec (Sum.elim (fun _ ↦ -t_val) (Pi.single α 1))
        (Sum.elim (fun _ ↦ -t_val) (Pi.single α 1)) := by
  rfl

@[simp]
theorem noisyPenaltyMatrix_apply {d : ℕ} {n : Fin d → ℕ} (t_val : ℝ) (α : TensorGrid n)
    (u v : Unit ⊕ TensorGrid n) :
    noisyPenaltyMatrix t_val α u v =
      Sum.elim (fun _ ↦ -t_val) (Pi.single α 1) u *
        Sum.elim (fun _ ↦ -t_val) (Pi.single α 1) v := by
  rfl

/-- Dual feasibility of `(Q, ρ)` for the noisy completion SDP relaxation: `Q` is positive
semidefinite and $[1; x]^T Q [1; x] \equiv \sum_\beta x_\beta^2 - \rho + C \sum_{\alpha \in \Omega}
(x_\alpha - T^\epsilon_\alpha)^2 \pmod{J_2}$. -/
def IsDualFeasibleSDPN {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_eps : Ω → ℝ)
    (C_pen : ℝ) (Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) (ρ : ℝ) : Prop :=
  Q.PosSemidef ∧
    ModEqSubspace (squareSubspaceJ2 n) (quadGramPoly Q)
      ((∑ β : TensorGrid n, X β ^ 2) - C ρ +
        C C_pen * ∑ α : Ω, (X α.1 - C (T_eps α)) ^ 2)

theorem isDualFeasibleSDPN_def {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_eps : Ω → ℝ)
    (C_pen : ℝ) (Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) (ρ : ℝ) :
    IsDualFeasibleSDPN T_eps C_pen Q ρ =
      (Q.PosSemidef ∧
        ModEqSubspace (squareSubspaceJ2 n) (quadGramPoly Q)
          ((∑ β : TensorGrid n, X β ^ 2) - C ρ +
            C C_pen * ∑ α : Ω, (X α.1 - C (T_eps α)) ^ 2)) := by
  rfl

theorem isDualFeasibleSDPN_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_eps : Ω → ℝ}
    {C_pen : ℝ} {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} {ρ : ℝ} :
    IsDualFeasibleSDPN T_eps C_pen Q ρ ↔
      Q.PosSemidef ∧
        ModEqSubspace (squareSubspaceJ2 n) (quadGramPoly Q)
          ((∑ β : TensorGrid n, X β ^ 2) - C ρ +
            C C_pen * ∑ α : Ω, (X α.1 - C (T_eps α)) ^ 2) := by
  rfl

/-- Stability growth map $\chi : \mathbb{R} \to \mathbb{R}$ defined by $\chi(t) = t + \sqrt{t}$. -/
noncomputable def chiMap (t : ℝ) : ℝ :=
  t + Real.sqrt t

theorem chiMap_def (t : ℝ) : chiMap t = t + Real.sqrt t := by
  rfl

@[simp]
theorem chiMap_apply (t : ℝ) : chiMap t = t + Real.sqrt t := by
  rfl

/-- Iterative residual-updating low-rank tensor reconstruction given a rank-one completion map
`solver : (Ω → ℝ) → (TensorGrid n → ℝ)` and observed entries `T_hat : Ω → ℝ`. -/
def greedyLowRankStep {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    (solver : (Ω → ℝ) → (TensorGrid n → ℝ)) (T_hat : Ω → ℝ) : ℕ → (TensorGrid n → ℝ)
  | 0 => 0
  | k + 1 =>
    let T_prev := greedyLowRankStep solver T_hat k
    let R_prev : Ω → ℝ := fun α ↦ T_hat α - T_prev α.1
    T_prev + solver R_prev

@[simp]
theorem greedyLowRankStep_zero {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    (solver : (Ω → ℝ) → (TensorGrid n → ℝ)) (T_hat : Ω → ℝ) :
    greedyLowRankStep solver T_hat 0 = 0 := by
  rfl

theorem greedyLowRankStep_succ {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    (solver : (Ω → ℝ) → (TensorGrid n → ℝ)) (T_hat : Ω → ℝ) (k : ℕ) :
    greedyLowRankStep solver T_hat (k + 1) =
      greedyLowRankStep solver T_hat k +
        solver (fun α ↦ T_hat α - greedyLowRankStep solver T_hat k α.1) := by
  rfl

/-- Mode-$i$ index-swap map $\pi^i(\alpha, \beta)$ swapping the $i$-th coordinate of `α` and `β`. -/
def swapModePair {d : ℕ} {n : Fin d → ℕ} (i : Fin d)
    (α β : TensorGrid n) : TensorGrid n × TensorGrid n :=
  (Function.update α i (β i), Function.update β i (α i))

theorem swapModePair_def {d : ℕ} {n : Fin d → ℕ} (i : Fin d) (α β : TensorGrid n) :
    swapModePair i α β = (Function.update α i (β i), Function.update β i (α i)) := by
  rfl

@[simp]
theorem swapModePair_fst {d : ℕ} {n : Fin d → ℕ} (i : Fin d) (α β : TensorGrid n) :
    (swapModePair i α β).1 = Function.update α i (β i) := by
  rfl

@[simp]
theorem swapModePair_snd {d : ℕ} {n : Fin d → ℕ} (i : Fin d) (α β : TensorGrid n) :
    (swapModePair i α β).2 = Function.update β i (α i) := by
  rfl

/-- Mode-swap symmetry averaging operator $\mathrm{avg}(X)_{\alpha,\beta} = \frac{1}{d}
\sum_{i=1}^d X_{\pi^i(\alpha,\beta)}$. -/
noncomputable def avgSymMatrix {d : ℕ} {n : Fin d → ℕ}
    (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) :
    Matrix (TensorGrid n) (TensorGrid n) ℝ :=
  Matrix.of fun α β ↦ (1 / (d : ℝ)) * ∑ i : Fin d, X (swapModePair i α β).1 (swapModePair i α β).2

theorem avgSymMatrix_def {d : ℕ} {n : Fin d → ℕ} (X : Matrix (TensorGrid n) (TensorGrid n) ℝ) :
    avgSymMatrix X =
      Matrix.of fun α β ↦
        (1 / (d : ℝ)) * ∑ i : Fin d, X (swapModePair i α β).1 (swapModePair i α β).2 := by
  rfl

@[simp]
theorem avgSymMatrix_apply {d : ℕ} {n : Fin d → ℕ} (X : Matrix (TensorGrid n) (TensorGrid n) ℝ)
    (α β : TensorGrid n) :
    avgSymMatrix X α β =
      (1 / (d : ℝ)) * ∑ i : Fin d, X (swapModePair i α β).1 (swapModePair i α β).2 := by
  rfl

end Papers.arxiv_2511_06062
