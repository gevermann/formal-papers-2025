module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Faisal, "Feedback Linearization for
   Replicator Dynamics: A Control Framework for Evolutionary Game Convergence", arXiv:2508.12583
   (v1), https://arxiv.org/abs/2508.12583. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Two-Population Replicator Dynamics, Feedback Linearization, and Lyapunov Candidates

Core definitions and algebraic identities for two-player bimatrix and zero-sum replicator
dynamics, interior mixed Nash equilibria, full-state feedback linearization, and Kullback–Leibler
and quadratic Lyapunov functions.

## Main declarations

- `Papers.arxiv_2508_12583.bimatrixPayoffDiff₁`,
  `Papers.arxiv_2508_12583.bimatrixPayoffDiff₂` (with `bimatrixPayoffDiff₁_def`,
  `bimatrixPayoffDiff₂_def`): excess payoffs over the current mixed-strategy average payoff for
  players 1 and 2.
- `Papers.arxiv_2508_12583.bimatrixReplicatorVecField₁`,
  `Papers.arxiv_2508_12583.bimatrixReplicatorVecField₂` (with `bimatrixReplicatorVecField₁_def`,
  `bimatrixReplicatorVecField₂_def`): two-population replicator vector fields.
- `Papers.arxiv_2508_12583.dotProduct_add_dotProduct_neg_transpose_eq_zero`: zero-sum bilinear
  payoff identity `xᵀ A y + yᵀ (-Aᵀ) x = 0`.
- `Papers.arxiv_2508_12583.sum_bimatrixReplicatorVecField₁_of_sum_eq_one`,
  `Papers.arxiv_2508_12583.sum_bimatrixReplicatorVecField₂_of_sum_eq_one`: simplex tangent
  identities for the two-population replicator vector fields.
- `Papers.arxiv_2508_12583.blockPayoffMatrix`,
  `Papers.arxiv_2508_12583.four_mul_replicatorVecField_blockPayoff_zeroSum_inl`,
  `Papers.arxiv_2508_12583.four_mul_replicatorVecField_blockPayoff_zeroSum_inr`: block
  embedding into single-population `GameTheory.replicatorVecField`.
- `Papers.arxiv_2508_12583.IsInteriorEquilibrium`,
  `Papers.arxiv_2508_12583.IsInteriorEquilibrium.isMixedNashEquilibrium`,
  `Papers.arxiv_2508_12583.IsInteriorEquilibrium.isSaddlePointOn_neg_matrixBilinearPayoff`,
  `Papers.arxiv_2508_12583.isInteriorEquilibrium_iff_isMixedNashEquilibrium`,
  `Papers.arxiv_2508_12583.isInteriorEquilibrium_iff_isSaddlePointOn_neg_matrixBilinearPayoff`:
  interior mixed strategy equilibrium satisfying the indifference equations for `(A, B)`, forward
  implications, and full equivalence on the strict interior to `GameTheory.IsMixedNashEquilibrium`
  and `IsSaddlePointOn`.
- `Papers.arxiv_2508_12583.controlledReplicatorVecField₁`,
  `Papers.arxiv_2508_12583.controlledReplicatorVecField₂` (with
  `controlledReplicatorVecField₁_def`, `controlledReplicatorVecField₂_def`): controlled replicator
  vector fields.
- `Papers.arxiv_2508_12583.flControl₁`, `Papers.arxiv_2508_12583.flControl₂` (with
  `flControl₁_def`, `flControl₂_def`), `Papers.arxiv_2508_12583.closedLoopVecField₁`,
  `Papers.arxiv_2508_12583.closedLoopVecField₂` (with `closedLoopVecField₁_def`,
  `closedLoopVecField₂_def`): feedback-linearizing control laws and decoupled linear closed-loop
  dynamics.
- `Papers.arxiv_2508_12583.klLyapunov`, `Papers.arxiv_2508_12583.quadLyapunov`,
  `Papers.arxiv_2508_12583.quadLyapunovLieDeriv`: Kullback–Leibler and quadratic Lyapunov
  candidate functions and the quadratic Lie derivative along the linearized dynamics.

## Source correspondence

- Equations (2)–(7) (`main.tex`, Section 3): zero-sum payoff
  relation $B = -A^T$, bilinear zero-sum identity $x^T A y + y^T B x = 0$, two-population
  replicator equations, and interior Nash equilibrium indifference conditions.
- Equation (8) (`main.tex`, Section 4): Kullback–Leibler Lyapunov
  candidate $V(x, y) = \sum_i x_i^* \ln(x_i^*/x_i) + \sum_j y_j^* \ln(y_j^*/y_j)$.
- Equations (9)–(15) (`main.tex`, Section 6): controlled replicator
  dynamics, feedback-linearizing control inputs, decoupled linear closed-loop dynamics, and
  quadratic Lyapunov candidate $V(x, y) = \frac{1}{2}\|x - x^*\|_2^2 + \frac{1}{2}\|y - y^*\|_2^2$.

## Formalization notes

Equations (12)–(14) of `arXiv:2508.12583v1` omit parentheses around the payoff difference in
$-x_i(\{Ay\}_i - x^T A y)$ and $-y_j(\{Bx\}_j - y^T B x)$; `flControl₁` and `flControl₂` use the
exact parenthesized replicator drift so that cancellation yields `closedLoopVecField₁` and
`closedLoopVecField₂`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2508_12583

public section

open Matrix GameTheory InformationTheory

section LinearLoop

variable {ι₁ ι₂ : Type*}

/-- Block payoff matrix on `ι₁ ⊕ ι₂` embedding a two-population bimatrix game `(A, B)` into a
symmetric single-population payoff matrix. -/
@[expose, nolint defsWithUnderscore]
def blockPayoffMatrix (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl i, Sum.inr j => A i j
    | Sum.inr j, Sum.inl i => B j i
    | _, _ => 0

lemma blockPayoffMatrix_def (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    blockPayoffMatrix A B = Matrix.of fun p q ↦ match p, q with
      | Sum.inl i, Sum.inr j => A i j
      | Sum.inr j, Sum.inl i => B j i
      | _, _ => 0 := rfl

@[simp]
theorem blockPayoffMatrix_inl_inl (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) (i i' : ι₁) :
    blockPayoffMatrix A B (Sum.inl i) (Sum.inl i') = 0 := rfl

@[simp]
theorem blockPayoffMatrix_inl_inr (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) (i : ι₁) (j : ι₂) :
    blockPayoffMatrix A B (Sum.inl i) (Sum.inr j) = A i j := rfl

@[simp]
theorem blockPayoffMatrix_inr_inl (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) (j : ι₂) (i : ι₁) :
    blockPayoffMatrix A B (Sum.inr j) (Sum.inl i) = B j i := rfl

@[simp]
theorem blockPayoffMatrix_inr_inr (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) (j j' : ι₂) :
    blockPayoffMatrix A B (Sum.inr j) (Sum.inr j') = 0 := rfl

/-- Closed-loop linearized vector field `-k_i (x_i - x_i^*)` for player 1 (Eq. (15)). -/
@[expose, nolint defsWithUnderscore]
def closedLoopVecField₁ (xStar : ι₁ → ℝ) (k : ι₁ → ℝ) (x : ι₁ → ℝ) (i : ι₁) : ℝ :=
  -k i * (x i - xStar i)

lemma closedLoopVecField₁_def (xStar : ι₁ → ℝ) (k : ι₁ → ℝ) (x : ι₁ → ℝ) :
    closedLoopVecField₁ xStar k x = fun i ↦ -k i * (x i - xStar i) := rfl

@[simp]
theorem closedLoopVecField₁_apply (xStar : ι₁ → ℝ) (k : ι₁ → ℝ) (x : ι₁ → ℝ) (i : ι₁) :
    closedLoopVecField₁ xStar k x i = -k i * (x i - xStar i) := rfl

/-- Closed-loop linearized vector field `-c_j (y_j - y_j^*)` for player 2 (Eq. (15)). -/
@[expose, nolint defsWithUnderscore]
def closedLoopVecField₂ (yStar : ι₂ → ℝ) (c : ι₂ → ℝ) (y : ι₂ → ℝ) (j : ι₂) : ℝ :=
  -c j * (y j - yStar j)

lemma closedLoopVecField₂_def (yStar : ι₂ → ℝ) (c : ι₂ → ℝ) (y : ι₂ → ℝ) :
    closedLoopVecField₂ yStar c y = fun j ↦ -c j * (y j - yStar j) := rfl

@[simp]
theorem closedLoopVecField₂_apply (yStar : ι₂ → ℝ) (c : ι₂ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    closedLoopVecField₂ yStar c y j = -c j * (y j - yStar j) := rfl

end LinearLoop

section CoreDefs

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Excess payoff `(A y)_i - xᵀ A y` of pure strategy `i` over mixed strategy `x` for player 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bimatrixPayoffDiff₁ (A : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ)
    (i : ι₁) : ℝ :=
  A.mulVec y i - dotProduct x (A.mulVec y)

lemma bimatrixPayoffDiff₁_def (A : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bimatrixPayoffDiff₁ A x y = fun i ↦ A.mulVec y i - dotProduct x (A.mulVec y) := rfl

@[simp]
theorem bimatrixPayoffDiff₁_apply (A : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    bimatrixPayoffDiff₁ A x y i = A.mulVec y i - dotProduct x (A.mulVec y) := rfl

/-- Excess payoff `(B x)_j - yᵀ B x` of pure strategy `j` over mixed strategy `y` for player 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bimatrixPayoffDiff₂ (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ)
    (j : ι₂) : ℝ :=
  B.mulVec x j - dotProduct y (B.mulVec x)

lemma bimatrixPayoffDiff₂_def (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bimatrixPayoffDiff₂ B x y = fun j ↦ B.mulVec x j - dotProduct y (B.mulVec x) := rfl

@[simp]
theorem bimatrixPayoffDiff₂_apply (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    bimatrixPayoffDiff₂ B x y j = B.mulVec x j - dotProduct y (B.mulVec x) := rfl

/-- Two-population replicator vector field `x_i ((A y)_i - xᵀ A y)` for player 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bimatrixReplicatorVecField₁ (A : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ)
    (y : ι₂ → ℝ) (i : ι₁) : ℝ :=
  x i * bimatrixPayoffDiff₁ A x y i

lemma bimatrixReplicatorVecField₁_def (A : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bimatrixReplicatorVecField₁ A x y = fun i ↦ x i * bimatrixPayoffDiff₁ A x y i := rfl

@[simp]
theorem bimatrixReplicatorVecField₁_apply (A : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ)
    (i : ι₁) :
    bimatrixReplicatorVecField₁ A x y i = x i * (A.mulVec y i - dotProduct x (A.mulVec y)) := rfl

/-- Two-population replicator vector field `y_j ((B x)_j - yᵀ B x)` for player 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bimatrixReplicatorVecField₂ (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ)
    (y : ι₂ → ℝ) (j : ι₂) : ℝ :=
  y j * bimatrixPayoffDiff₂ B x y j

lemma bimatrixReplicatorVecField₂_def (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bimatrixReplicatorVecField₂ B x y = fun j ↦ y j * bimatrixPayoffDiff₂ B x y j := rfl

@[simp]
theorem bimatrixReplicatorVecField₂_apply (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ)
    (j : ι₂) :
    bimatrixReplicatorVecField₂ B x y j = y j * (B.mulVec x j - dotProduct y (B.mulVec x)) := rfl

/-- Zero-sum bilinear payoff identity: when `B = -Aᵀ`, `xᵀ A y + yᵀ B x = 0` for all `x, y`. -/
theorem dotProduct_add_dotProduct_neg_transpose_eq_zero (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    dotProduct x (A.mulVec y) + dotProduct y ((-Aᵀ).mulVec x) = 0 := by
  have h1 : dotProduct y ((-Aᵀ).mulVec x) = -dotProduct y (Aᵀ.mulVec x) := by
    simp [Matrix.neg_mulVec, dotProduct_neg]
  have h2 : dotProduct y (Aᵀ.mulVec x) = dotProduct x (A.mulVec y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith

/-- Sum of player 1 replicator rates equals `(1 - ∑ i, x i) * (xᵀ A y)`. -/
theorem sum_bimatrixReplicatorVecField₁ (A : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ∑ i : ι₁, bimatrixReplicatorVecField₁ A x y i =
      (1 - ∑ i : ι₁, x i) * dotProduct x (A.mulVec y) := by
  simp only [bimatrixReplicatorVecField₁_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, dotProduct]
  ring

/-- Simplex tangent property for player 1: if `∑ i, x i = 1`, then `∑ i, ẋ_i = 0`. -/
theorem sum_bimatrixReplicatorVecField₁_of_sum_eq_one (A : Matrix ι₁ ι₂ ℝ)
    {x : ι₁ → ℝ} (hx : ∑ i : ι₁, x i = 1) (y : ι₂ → ℝ) :
    ∑ i : ι₁, bimatrixReplicatorVecField₁ A x y i = 0 := by
  rw [sum_bimatrixReplicatorVecField₁, hx, sub_self, zero_mul]

/-- Sum of player 2 replicator rates equals `(1 - ∑ j, y j) * (yᵀ B x)`. -/
theorem sum_bimatrixReplicatorVecField₂ (B : Matrix ι₂ ι₁ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ∑ j : ι₂, bimatrixReplicatorVecField₂ B x y j =
      (1 - ∑ j : ι₂, y j) * dotProduct y (B.mulVec x) := by
  simp only [bimatrixReplicatorVecField₂_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, dotProduct]
  ring

/-- Simplex tangent property for player 2: if `∑ j, y j = 1`, then `∑ j, ẏ_j = 0`. -/
theorem sum_bimatrixReplicatorVecField₂_of_sum_eq_one (B : Matrix ι₂ ι₁ ℝ)
    (x : ι₁ → ℝ) {y : ι₂ → ℝ} (hy : ∑ j : ι₂, y j = 1) :
    ∑ j : ι₂, bimatrixReplicatorVecField₂ B x y j = 0 := by
  rw [sum_bimatrixReplicatorVecField₂, hy, sub_self, zero_mul]

private theorem blockPayoffMatrix_zeroSum_mulVec_inl (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    (blockPayoffMatrix A (-Aᵀ)).mulVec ((1 / 2 : ℝ) • Sum.elim x y) (Sum.inl i) =
      (1 / 2 : ℝ) * A.mulVec y i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
    blockPayoffMatrix_inl_inl, zero_mul, Finset.sum_const_zero, blockPayoffMatrix_inl_inr,
    Sum.elim_inr, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem blockPayoffMatrix_zeroSum_mulVec_inr (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    (blockPayoffMatrix A (-Aᵀ)).mulVec ((1 / 2 : ℝ) • Sum.elim x y) (Sum.inr j) =
      (1 / 2 : ℝ) * (-Aᵀ).mulVec x j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
    blockPayoffMatrix_inr_inl, Sum.elim_inl, blockPayoffMatrix_inr_inr, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.neg_apply, Matrix.transpose_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dotProduct_blockPayoffMatrix_zeroSum (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    dotProduct ((1 / 2 : ℝ) • Sum.elim x y)
      ((blockPayoffMatrix A (-Aᵀ)).mulVec ((1 / 2 : ℝ) • Sum.elim x y)) = 0 := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, blockPayoffMatrix_zeroSum_mulVec_inl, blockPayoffMatrix_zeroSum_mulVec_inr]
  have hzs := dotProduct_add_dotProduct_neg_transpose_eq_zero A x y
  simp only [dotProduct] at hzs
  have h1 : ∑ a : ι₁, 1 / 2 * x a * (1 / 2 * A.mulVec y a) =
      (1 / 4 : ℝ) * ∑ a : ι₁, x a * A.mulVec y a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : ∑ b : ι₂, 1 / 2 * y b * (1 / 2 * (-Aᵀ).mulVec x b) =
      (1 / 4 : ℝ) * ∑ b : ι₂, y b * (-Aᵀ).mulVec x b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h1, h2]
  linarith

/-- Player 1 embedding of zero-sum two-population replicator dynamics into
`GameTheory.replicatorVecField` on `ι₁ ⊕ ι₂` via `z = (1 / 2) • Sum.elim x y`. -/
theorem four_mul_replicatorVecField_blockPayoff_zeroSum_inl (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    4 * GameTheory.replicatorVecField (blockPayoffMatrix A (-Aᵀ))
        ((1 / 2 : ℝ) • Sum.elim x y) (Sum.inl i) =
      bimatrixReplicatorVecField₁ A x y i + x i * dotProduct x (A.mulVec y) := by
  rw [GameTheory.replicatorVecField_apply, blockPayoffMatrix_zeroSum_mulVec_inl,
    dotProduct_blockPayoffMatrix_zeroSum]
  simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, sub_zero, bimatrixReplicatorVecField₁_apply]
  ring

/-- Player 2 embedding of zero-sum two-population replicator dynamics into
`GameTheory.replicatorVecField` on `ι₁ ⊕ ι₂` via `z = (1 / 2) • Sum.elim x y`. -/
theorem four_mul_replicatorVecField_blockPayoff_zeroSum_inr (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    4 * GameTheory.replicatorVecField (blockPayoffMatrix A (-Aᵀ))
        ((1 / 2 : ℝ) • Sum.elim x y) (Sum.inr j) =
      bimatrixReplicatorVecField₂ (-Aᵀ) x y j + y j * dotProduct y ((-Aᵀ).mulVec x) := by
  rw [GameTheory.replicatorVecField_apply, blockPayoffMatrix_zeroSum_mulVec_inr,
    dotProduct_blockPayoffMatrix_zeroSum]
  simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inr, sub_zero, bimatrixReplicatorVecField₂_apply]
  ring

/-- Interior mixed equilibrium criterion (Equations (6)–(7)): `(xStar, yStar)` lies in the
strict interior of `simplexSet ι₁ × simplexSet ι₂` and equalizes every pure-strategy payoff. -/
@[expose, nolint defsWithUnderscore]
def IsInteriorEquilibrium (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) : Prop :=
  xStar ∈ GameTheory.simplexSet ι₁ ∧
  yStar ∈ GameTheory.simplexSet ι₂ ∧
  (∀ i : ι₁, 0 < xStar i) ∧
  (∀ j : ι₂, 0 < yStar j) ∧
  (∀ i : ι₁, A.mulVec yStar i = dotProduct xStar (A.mulVec yStar)) ∧
  (∀ j : ι₂, B.mulVec xStar j = dotProduct yStar (B.mulVec xStar))

lemma isInteriorEquilibrium_def (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) :
    IsInteriorEquilibrium A B xStar yStar =
      (xStar ∈ GameTheory.simplexSet ι₁ ∧
       yStar ∈ GameTheory.simplexSet ι₂ ∧
       (∀ i : ι₁, 0 < xStar i) ∧
       (∀ j : ι₂, 0 < yStar j) ∧
       (∀ i : ι₁, A.mulVec yStar i = dotProduct xStar (A.mulVec yStar)) ∧
       (∀ j : ι₂, B.mulVec xStar j = dotProduct yStar (B.mulVec xStar))) := rfl

theorem isInteriorEquilibrium_iff {A : Matrix ι₁ ι₂ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} :
    IsInteriorEquilibrium A B xStar yStar ↔
      xStar ∈ GameTheory.simplexSet ι₁ ∧
      yStar ∈ GameTheory.simplexSet ι₂ ∧
      (∀ i : ι₁, 0 < xStar i) ∧
      (∀ j : ι₂, 0 < yStar j) ∧
      (∀ i : ι₁, A.mulVec yStar i = dotProduct xStar (A.mulVec yStar)) ∧
      (∀ j : ι₂, B.mulVec xStar j = dotProduct yStar (B.mulVec xStar)) := Iff.rfl

/-- Any interior equilibrium is a rest point of the two-population replicator dynamics. -/
theorem IsInteriorEquilibrium.vecField_eq_zero {A : Matrix ι₁ ι₂ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} (h : IsInteriorEquilibrium A B xStar yStar) :
    bimatrixReplicatorVecField₁ A xStar yStar = 0 ∧
      bimatrixReplicatorVecField₂ B xStar yStar = 0 := by
  rcases h with ⟨_, _, _, _, h1, h2⟩
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · simp [h1 i]
  · simp [h2 j]

/-- Every pure-strategy pair `(Pi.single i₀ 1, Pi.single j₀ 1)` is also a stationary point of the
two-population replicator vector field, even when it is not a Nash equilibrium. -/
theorem bimatrixReplicatorVecField_pi_single [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) (i₀ : ι₁) (j₀ : ι₂) :
    bimatrixReplicatorVecField₁ A (Pi.single i₀ 1) (Pi.single j₀ 1) = 0 ∧
      bimatrixReplicatorVecField₂ B (Pi.single i₀ 1) (Pi.single j₀ 1) = 0 := by
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      simp [bimatrixReplicatorVecField₁_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
    · simp [bimatrixReplicatorVecField₁_apply, Pi.single_eq_of_ne hi]
  · by_cases hj : j = j₀
    · subst hj
      simp [bimatrixReplicatorVecField₂_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
    · simp [bimatrixReplicatorVecField₂_apply, Pi.single_eq_of_ne hj]

/-- Converts a simplex vector `x ∈ GameTheory.simplexSet ι` into a canonical
`Convexity.StdSimplex ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simplexSetToStdSimplex {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ GameTheory.simplexSet ι) : Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg i := (GameTheory.mem_simplexSet_iff.mp hx).1 i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact (GameTheory.mem_simplexSet_iff.mp hx).2

@[simp]
theorem simplexSetToStdSimplex_weights_apply {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ GameTheory.simplexSet ι) (i : ι) :
    (simplexSetToStdSimplex hx).weights i = x i := rfl

/-- Controlled replicator vector field `x_i ((A y)_i - xᵀ A y) + u_i` for player 1 (Eq. (9)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def controlledReplicatorVecField₁ (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (u : ι₁ → ℝ) (i : ι₁) : ℝ :=
  bimatrixReplicatorVecField₁ A x y i + u i

lemma controlledReplicatorVecField₁_def (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (u : ι₁ → ℝ) :
    controlledReplicatorVecField₁ A x y u =
      fun i ↦ bimatrixReplicatorVecField₁ A x y i + u i := rfl

@[simp]
theorem controlledReplicatorVecField₁_apply (A : Matrix ι₁ ι₂ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (u : ι₁ → ℝ) (i : ι₁) :
    controlledReplicatorVecField₁ A x y u i =
      x i * (A.mulVec y i - dotProduct x (A.mulVec y)) + u i := rfl

/-- Controlled replicator vector field `y_j ((B x)_j - yᵀ B x) + v_j` for player 2 (Eq. (10)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def controlledReplicatorVecField₂ (B : Matrix ι₂ ι₁ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (v : ι₂ → ℝ) (j : ι₂) : ℝ :=
  bimatrixReplicatorVecField₂ B x y j + v j

lemma controlledReplicatorVecField₂_def (B : Matrix ι₂ ι₁ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (v : ι₂ → ℝ) :
    controlledReplicatorVecField₂ B x y v =
      fun j ↦ bimatrixReplicatorVecField₂ B x y j + v j := rfl

@[simp]
theorem controlledReplicatorVecField₂_apply (B : Matrix ι₂ ι₁ ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (v : ι₂ → ℝ) (j : ι₂) :
    controlledReplicatorVecField₂ B x y v j =
      y j * (B.mulVec x j - dotProduct y (B.mulVec x)) + v j := rfl

/-- Feedback-linearizing control law `-x_i ((A y)_i - xᵀ A y) - k_i (x_i - x_i^*)` for player 1
(corrected Eq. (14)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def flControl₁ (A : Matrix ι₁ ι₂ ℝ) (xStar : ι₁ → ℝ) (k : ι₁ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) : ℝ :=
  -bimatrixReplicatorVecField₁ A x y i - k i * (x i - xStar i)

lemma flControl₁_def (A : Matrix ι₁ ι₂ ℝ) (xStar : ι₁ → ℝ) (k : ι₁ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    flControl₁ A xStar k x y =
      fun i ↦ -bimatrixReplicatorVecField₁ A x y i - k i * (x i - xStar i) := rfl

@[simp]
theorem flControl₁_apply (A : Matrix ι₁ ι₂ ℝ) (xStar : ι₁ → ℝ) (k : ι₁ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) :
    flControl₁ A xStar k x y i =
      -(x i * (A.mulVec y i - dotProduct x (A.mulVec y))) - k i * (x i - xStar i) := rfl

/-- Feedback-linearizing control law `-y_j ((B x)_j - yᵀ B x) - c_j (y_j - y_j^*)` for player 2
(corrected Eq. (14)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def flControl₂ (B : Matrix ι₂ ι₁ ℝ) (yStar : ι₂ → ℝ) (c : ι₂ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) : ℝ :=
  -bimatrixReplicatorVecField₂ B x y j - c j * (y j - yStar j)

lemma flControl₂_def (B : Matrix ι₂ ι₁ ℝ) (yStar : ι₂ → ℝ) (c : ι₂ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    flControl₂ B yStar c x y =
      fun j ↦ -bimatrixReplicatorVecField₂ B x y j - c j * (y j - yStar j) := rfl

@[simp]
theorem flControl₂_apply (B : Matrix ι₂ ι₁ ℝ) (yStar : ι₂ → ℝ) (c : ι₂ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (j : ι₂) :
    flControl₂ B yStar c x y j =
      -(y j * (B.mulVec x j - dotProduct y (B.mulVec x))) - c j * (y j - yStar j) := rfl

/-- Exact feedback cancellation for player 1: inserting `flControl₁` into
`controlledReplicatorVecField₁` yields `closedLoopVecField₁`. -/
theorem controlledReplicatorVecField₁_flControl₁ (A : Matrix ι₁ ι₂ ℝ)
    (xStar : ι₁ → ℝ) (k : ι₁ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    controlledReplicatorVecField₁ A x y (flControl₁ A xStar k x y) =
      closedLoopVecField₁ xStar k x := by
  ext i
  simp only [controlledReplicatorVecField₁_apply, flControl₁_apply, closedLoopVecField₁_apply]
  ring

/-- Exact feedback cancellation for player 2: inserting `flControl₂` into
`controlledReplicatorVecField₂` yields `closedLoopVecField₂`. -/
theorem controlledReplicatorVecField₂_flControl₂ (B : Matrix ι₂ ι₁ ℝ)
    (yStar : ι₂ → ℝ) (c : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    controlledReplicatorVecField₂ B x y (flControl₂ B yStar c x y) =
      closedLoopVecField₂ yStar c y := by
  ext j
  simp only [controlledReplicatorVecField₂_apply, flControl₂_apply, closedLoopVecField₂_apply]
  ring

/-- Kullback–Leibler divergence Lyapunov candidate (Equation (8)):
`V(x, y) = D_KL(x^* ‖ x) + D_KL(y^* ‖ y)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def klLyapunov (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv xStar x + InformationTheory.discreteKLDiv yStar y

lemma klLyapunov_def (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    klLyapunov xStar yStar x y =
      InformationTheory.discreteKLDiv xStar x + InformationTheory.discreteKLDiv yStar y := rfl

@[simp]
theorem klLyapunov_apply (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    klLyapunov xStar yStar x y =
      InformationTheory.discreteKLDiv xStar x + InformationTheory.discreteKLDiv yStar y := rfl

/-- Quadratic Lyapunov candidate (Section 6, Proof 2):
`V_2(x, y) = ∑_i (1/2)(x_i - x_i^*)^2 + ∑_j (1/2)(y_j - y_j^*)^2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadLyapunov (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (∑ i : ι₁, (1 / 2 : ℝ) * (x i - xStar i) ^ 2) +
    (∑ j : ι₂, (1 / 2 : ℝ) * (y j - yStar j) ^ 2)

lemma quadLyapunov_def (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadLyapunov xStar yStar x y =
      (∑ i : ι₁, (1 / 2 : ℝ) * (x i - xStar i) ^ 2) +
        (∑ j : ι₂, (1 / 2 : ℝ) * (y j - yStar j) ^ 2) := rfl

@[simp]
theorem quadLyapunov_apply (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadLyapunov xStar yStar x y =
      (∑ i : ι₁, (1 / 2 : ℝ) * (x i - xStar i) ^ 2) +
        (∑ j : ι₂, (1 / 2 : ℝ) * (y j - yStar j) ^ 2) := rfl

/-- Lie derivative of `quadLyapunov` along the closed-loop linearized dynamics (Eq. (15)):
`-∑_i k_i (x_i - x_i^*)^2 - ∑_j c_j (y_j - y_j^*)^2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadLyapunovLieDeriv (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ)
    (k : ι₁ → ℝ) (c : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  -(∑ i : ι₁, k i * (x i - xStar i) ^ 2) - (∑ j : ι₂, c j * (y j - yStar j) ^ 2)

lemma quadLyapunovLieDeriv_def (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (k : ι₁ → ℝ) (c : ι₂ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadLyapunovLieDeriv xStar yStar k c x y =
      -(∑ i : ι₁, k i * (x i - xStar i) ^ 2) - (∑ j : ι₂, c j * (y j - yStar j) ^ 2) := rfl

@[simp]
theorem quadLyapunovLieDeriv_apply (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (k : ι₁ → ℝ) (c : ι₂ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadLyapunovLieDeriv xStar yStar k c x y =
      -(∑ i : ι₁, k i * (x i - xStar i) ^ 2) - (∑ j : ι₂, c j * (y j - yStar j) ^ 2) := rfl

end CoreDefs

section SameUniverseGame

universe u
variable {ι₁ ι₂ : Type u}

/-- Two-player action type family indexed by `Bool` (`true ↦ ι₁` for player 1, `false ↦ ι₂`
for player 2). -/
@[nolint defsWithUnderscore]
abbrev twoPlayerSpace (ι₁ ι₂ : Type u) : Bool → Type u
  | true => ι₁
  | false => ι₂

/-- Two-player normal-form payoff function associated with payoff matrices `A` for player 1
(`true`) and `B` for player 2 (`false`). -/
@[expose, nolint defsWithUnderscore]
def twoPlayerMatrixPayoff (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    Bool → (∀ b : Bool, twoPlayerSpace ι₁ ι₂ b) → ℝ
  | true, a => A (a true) (a false)
  | false, a => B (a false) (a true)

lemma twoPlayerMatrixPayoff_def (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    twoPlayerMatrixPayoff A B = fun
      | true, a => A (a true) (a false)
      | false, a => B (a false) (a true) := rfl

@[simp]
theorem twoPlayerMatrixPayoff_true (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (a : ∀ b : Bool, twoPlayerSpace ι₁ ι₂ b) :
    twoPlayerMatrixPayoff A B true a = A (a true) (a false) := rfl

@[simp]
theorem twoPlayerMatrixPayoff_false (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (a : ∀ b : Bool, twoPlayerSpace ι₁ ι₂ b) :
    twoPlayerMatrixPayoff A B false a = B (a false) (a true) := rfl

variable [Fintype ι₁] [Fintype ι₂]

/-- Componentwise `Fintype` instance for `twoPlayerSpace ι₁ ι₂`. -/
@[nolint defsWithUnderscore]
local instance instFintypeTwoPlayerSpace : ∀ b : Bool, Fintype (twoPlayerSpace ι₁ ι₂ b)
  | true => inferInstanceAs (Fintype ι₁)
  | false => inferInstanceAs (Fintype ι₂)

/-- Bundle a pair `(x, y)` in `simplexSet ι₁ × simplexSet ι₂` as a two-player mixed strategy
profile `∀ b : Bool, Convexity.StdSimplex ℝ (twoPlayerSpace ι₁ ι₂ b)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoPlayerMixedProfile {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hx : x ∈ GameTheory.simplexSet ι₁) (hy : y ∈ GameTheory.simplexSet ι₂) :
    ∀ b : Bool, Convexity.StdSimplex ℝ (twoPlayerSpace ι₁ ι₂ b)
  | true => simplexSetToStdSimplex hx
  | false => simplexSetToStdSimplex hy

@[simp]
theorem twoPlayerMixedProfile_true {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hx : x ∈ GameTheory.simplexSet ι₁) (hy : y ∈ GameTheory.simplexSet ι₂) :
    twoPlayerMixedProfile hx hy true = simplexSetToStdSimplex hx := rfl

@[simp]
theorem twoPlayerMixedProfile_false {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hx : x ∈ GameTheory.simplexSet ι₁) (hy : y ∈ GameTheory.simplexSet ι₂) :
    twoPlayerMixedProfile hx hy false = simplexSetToStdSimplex hy := rfl

private def twoPlayerProfile {a : ι₁} {b : ι₂} : ∀ p : Bool, twoPlayerSpace ι₁ ι₂ p
  | true => a
  | false => b

/-- Player 1 mixed payoff for `twoPlayerMatrixPayoff A B` equals `xᵀ A y`. -/
theorem mixedPayoff_twoPlayerMatrixPayoff_true (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (σ : ∀ b : Bool, Convexity.StdSimplex ℝ (twoPlayerSpace ι₁ ι₂ b)) :
    GameTheory.mixedPayoff (twoPlayerMatrixPayoff A B) true σ =
      dotProduct (fun i ↦ (σ true).weights i) (A.mulVec (fun j ↦ (σ false).weights j)) := by
  classical
  rw [GameTheory.mixedPayoff_apply]
  have heq : (∑ a : (∀ b : Bool, twoPlayerSpace ι₁ ι₂ b),
      (∏ b : Bool, (σ b).weights (a b)) * twoPlayerMatrixPayoff A B true a) =
      ∑ p : ι₁ × ι₂, ((σ true).weights p.1 * (σ false).weights p.2) * A p.1 p.2 := by
    refine Fintype.sum_equiv
      { toFun := fun a ↦ (a true, a false)
        invFun := fun p ↦ twoPlayerProfile (a := p.1) (b := p.2)
        left_inv := fun a ↦ by ext k; cases k <;> rfl
        right_inv := fun _ ↦ rfl } _ _ fun a ↦ ?_
    simp only [Fintype.prod_bool, twoPlayerMatrixPayoff_true]; rfl
  rw [heq, Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Player 2 mixed payoff for `twoPlayerMatrixPayoff A B` equals `yᵀ B x`. -/
theorem mixedPayoff_twoPlayerMatrixPayoff_false (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (σ : ∀ b : Bool, Convexity.StdSimplex ℝ (twoPlayerSpace ι₁ ι₂ b)) :
    GameTheory.mixedPayoff (twoPlayerMatrixPayoff A B) false σ =
      dotProduct (fun j ↦ (σ false).weights j) (B.mulVec (fun i ↦ (σ true).weights i)) := by
  classical
  rw [GameTheory.mixedPayoff_apply]
  have heq : (∑ a : (∀ b : Bool, twoPlayerSpace ι₁ ι₂ b),
      (∏ b : Bool, (σ b).weights (a b)) * twoPlayerMatrixPayoff A B false a) =
      ∑ p : ι₂ × ι₁, ((σ true).weights p.2 * (σ false).weights p.1) * B p.1 p.2 := by
    refine Fintype.sum_equiv
      { toFun := fun a ↦ (a false, a true)
        invFun := fun p ↦ twoPlayerProfile (a := p.2) (b := p.1)
        left_inv := fun a ↦ by ext k; cases k <;> rfl
        right_inv := fun _ ↦ rfl } _ _ fun a ↦ ?_
    simp only [Fintype.prod_bool, twoPlayerMatrixPayoff_false]; rfl
  rw [heq, Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every interior equilibrium `(xStar, yStar)` satisfying Equations (6)–(7) is a mixed Nash
equilibrium in `GameTheory.IsMixedNashEquilibrium`. -/
theorem IsInteriorEquilibrium.isMixedNashEquilibrium {A : Matrix ι₁ ι₂ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} (h : IsInteriorEquilibrium A B xStar yStar) :
    GameTheory.IsMixedNashEquilibrium (twoPlayerMatrixPayoff A B)
      (twoPlayerMixedProfile h.1 h.2.1) := by
  classical
  rw [GameTheory.isMixedNashEquilibrium_iff, Bool.forall_bool]
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [mixedPayoff_twoPlayerMatrixPayoff_false, mixedPayoff_twoPlayerMatrixPayoff_false]
    have hτ_sum : ∑ j : ι₂, τ.weights j = 1 := τ.total_of_fintype
    simp only [Function.update_self, Function.update_of_ne (by decide : true ≠ false),
      twoPlayerMixedProfile_true, twoPlayerMixedProfile_false,
      simplexSetToStdSimplex_weights_apply]
    have hconst : dotProduct (fun j ↦ τ.weights j) (B.mulVec xStar) =
        dotProduct yStar (B.mulVec xStar) := by
      simp only [dotProduct]
      calc ∑ j : ι₂, τ.weights j * B.mulVec xStar j
          = ∑ j : ι₂, τ.weights j * dotProduct yStar (B.mulVec xStar) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [h.2.2.2.2.2 j]
        _ = (∑ j : ι₂, τ.weights j) * dotProduct yStar (B.mulVec xStar) := by
            rw [← Finset.sum_mul]
        _ = dotProduct yStar (B.mulVec xStar) := by rw [hτ_sum, one_mul]
    exact le_of_eq hconst
  · rw [mixedPayoff_twoPlayerMatrixPayoff_true, mixedPayoff_twoPlayerMatrixPayoff_true]
    have hτ_sum : ∑ i : ι₁, τ.weights i = 1 := τ.total_of_fintype
    simp only [Function.update_self, Function.update_of_ne (by decide : false ≠ true),
      twoPlayerMixedProfile_true, twoPlayerMixedProfile_false,
      simplexSetToStdSimplex_weights_apply]
    have hconst : dotProduct (fun i ↦ τ.weights i) (A.mulVec yStar) =
        dotProduct xStar (A.mulVec yStar) := by
      simp only [dotProduct]
      calc ∑ i : ι₁, τ.weights i * A.mulVec yStar i
          = ∑ i : ι₁, τ.weights i * dotProduct xStar (A.mulVec yStar) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [h.2.2.2.2.1 i]
        _ = (∑ i : ι₁, τ.weights i) * dotProduct xStar (A.mulVec yStar) := by
            rw [← Finset.sum_mul]
        _ = dotProduct xStar (A.mulVec yStar) := by rw [hτ_sum, one_mul]
    exact le_of_eq hconst

/-- For a zero-sum game `(A, -Aᵀ)`, any interior equilibrium `(xStar, yStar)` yields a saddle
point for `GameTheory.matrixBilinearPayoff fun i j ↦ -A i j` (player 1 maximizes `xᵀ A y`,
player 2 minimizes `xᵀ A y`). -/
theorem IsInteriorEquilibrium.isSaddlePointOn_neg_matrixBilinearPayoff {A : Matrix ι₁ ι₂ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} (h : IsInteriorEquilibrium A (-Aᵀ) xStar yStar) :
    IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff fun i j ↦ -A i j)
      (simplexSetToStdSimplex h.1) (simplexSetToStdSimplex h.2.1) := by
  have hne := h.isMixedNashEquilibrium
  classical
  rw [GameTheory.isMixedNashEquilibrium_iff, Bool.forall_bool] at hne
  intro p _ q _
  have h0 := hne.2 p
  rw [mixedPayoff_twoPlayerMatrixPayoff_true, mixedPayoff_twoPlayerMatrixPayoff_true] at h0
  simp only [Function.update_self, Function.update_of_ne (by decide : false ≠ true),
    twoPlayerMixedProfile_true, twoPlayerMixedProfile_false] at h0
  have h1 := hne.1 q
  rw [mixedPayoff_twoPlayerMatrixPayoff_false, mixedPayoff_twoPlayerMatrixPayoff_false] at h1
  simp only [Function.update_self, Function.update_of_ne (by decide : true ≠ false),
    twoPlayerMixedProfile_true, twoPlayerMixedProfile_false] at h1
  simp only [GameTheory.matrixBilinearPayoff_apply]
  have h_py : ∑ i : ι₁, ∑ j : ι₂,
      p.weights i * (-A i j) * (simplexSetToStdSimplex h.2.1).weights j =
      -dotProduct (fun i ↦ p.weights i)
        (A.mulVec (fun j ↦ (simplexSetToStdSimplex h.2.1).weights j)) := by
    simp only [dotProduct, Matrix.mulVec, neg_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h_xy : ∑ i : ι₁, ∑ j : ι₂,
      (simplexSetToStdSimplex h.1).weights i * (-A i j) *
        (simplexSetToStdSimplex h.2.1).weights j =
      -dotProduct (fun i ↦ (simplexSetToStdSimplex h.1).weights i)
        (A.mulVec (fun j ↦ (simplexSetToStdSimplex h.2.1).weights j)) := by
    simp only [dotProduct, Matrix.mulVec, neg_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h_xq : ∑ i : ι₁, ∑ j : ι₂,
      (simplexSetToStdSimplex h.1).weights i * (-A i j) * q.weights j =
      dotProduct (fun j ↦ q.weights j)
        ((-Aᵀ).mulVec (fun i ↦ (simplexSetToStdSimplex h.1).weights i)) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h_xy' : ∑ i : ι₁, ∑ j : ι₂,
      (simplexSetToStdSimplex h.1).weights i * (-A i j) *
        (simplexSetToStdSimplex h.2.1).weights j =
      dotProduct (fun j ↦ (simplexSetToStdSimplex h.2.1).weights j)
        ((-Aᵀ).mulVec (fun i ↦ (simplexSetToStdSimplex h.1).weights i)) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- On the strict interior of `simplexSet ι₁ × simplexSet ι₂`,
`IsInteriorEquilibrium A B xStar yStar` is equivalent to
`GameTheory.IsMixedNashEquilibrium (twoPlayerMatrixPayoff A B) (twoPlayerMixedProfile hx hy)`
(Equations (6)–(7)). -/
theorem isInteriorEquilibrium_iff_isMixedNashEquilibrium
    {A : Matrix ι₁ ι₂ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hx : xStar ∈ GameTheory.simplexSet ι₁) (hy : yStar ∈ GameTheory.simplexSet ι₂)
    (hx_pos : ∀ i : ι₁, 0 < xStar i) (hy_pos : ∀ j : ι₂, 0 < yStar j) :
    IsInteriorEquilibrium A B xStar yStar ↔
      GameTheory.IsMixedNashEquilibrium (twoPlayerMatrixPayoff A B)
        (twoPlayerMixedProfile hx hy) := by
  classical
  refine ⟨fun h ↦ h.isMixedNashEquilibrium, fun hne ↦ ?_⟩
  refine ⟨hx, hy, hx_pos, hy_pos, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hne.mixedPayoff_update_single_eq_of_pos (i := true) (a := i)
      (by simpa [twoPlayerMixedProfile_true, simplexSetToStdSimplex_weights_apply] using hx_pos i)
    rw [mixedPayoff_twoPlayerMatrixPayoff_true, mixedPayoff_twoPlayerMatrixPayoff_true] at hi
    simp only [Function.update_self, Function.update_of_ne (by decide : false ≠ true),
      twoPlayerMixedProfile_true, twoPlayerMixedProfile_false,
      simplexSetToStdSimplex_weights_apply, Convexity.StdSimplex.weights_single,
      Finsupp.single_apply, dotProduct, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    simpa [dotProduct] using hi
  · have hj := hne.mixedPayoff_update_single_eq_of_pos (i := false) (a := j)
      (by simpa [twoPlayerMixedProfile_false, simplexSetToStdSimplex_weights_apply] using hy_pos j)
    rw [mixedPayoff_twoPlayerMatrixPayoff_false, mixedPayoff_twoPlayerMatrixPayoff_false] at hj
    simp only [Function.update_self, Function.update_of_ne (by decide : true ≠ false),
      twoPlayerMixedProfile_true, twoPlayerMixedProfile_false,
      simplexSetToStdSimplex_weights_apply, Convexity.StdSimplex.weights_single,
      Finsupp.single_apply, dotProduct, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    simpa [dotProduct] using hj

/-- On the strict interior of `simplexSet ι₁ × simplexSet ι₂` for a zero-sum game `(A, -Aᵀ)`,
`IsInteriorEquilibrium A (-Aᵀ) xStar yStar` is equivalent to
`IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff fun i j ↦ -A i j)
(simplexSetToStdSimplex hx) (simplexSetToStdSimplex hy)`. -/
theorem isInteriorEquilibrium_iff_isSaddlePointOn_neg_matrixBilinearPayoff
    {A : Matrix ι₁ ι₂ ℝ} {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    (hx : xStar ∈ GameTheory.simplexSet ι₁) (hy : yStar ∈ GameTheory.simplexSet ι₂)
    (hx_pos : ∀ i : ι₁, 0 < xStar i) (hy_pos : ∀ j : ι₂, 0 < yStar j) :
    IsInteriorEquilibrium A (-Aᵀ) xStar yStar ↔
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff fun i j ↦ -A i j)
        (simplexSetToStdSimplex hx) (simplexSetToStdSimplex hy) := by
  classical
  refine ⟨fun h ↦ h.isSaddlePointOn_neg_matrixBilinearPayoff, fun hs ↦ ?_⟩
  refine (isInteriorEquilibrium_iff_isMixedNashEquilibrium hx hy hx_pos hy_pos).mpr ?_
  rw [GameTheory.isMixedNashEquilibrium_iff, Bool.forall_bool]
  refine ⟨fun q ↦ ?_, fun p ↦ ?_⟩
  · rw [mixedPayoff_twoPlayerMatrixPayoff_false, mixedPayoff_twoPlayerMatrixPayoff_false]
    simp only [Function.update_self, Function.update_of_ne (by decide : true ≠ false),
      twoPlayerMixedProfile_true, twoPlayerMixedProfile_false,
      simplexSetToStdSimplex_weights_apply]
    have hq := hs (simplexSetToStdSimplex hx) (Set.mem_univ _) q (Set.mem_univ _)
    simp only [GameTheory.matrixBilinearPayoff_apply, simplexSetToStdSimplex_weights_apply] at hq
    have h_xq : ∑ i : ι₁, ∑ j : ι₂, xStar i * (-A i j) * q.weights j =
        dotProduct (fun j ↦ q.weights j) ((-Aᵀ).mulVec xStar) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have h_xy : ∑ i : ι₁, ∑ j : ι₂, xStar i * (-A i j) * yStar j =
        dotProduct yStar ((-Aᵀ).mulVec xStar) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  · rw [mixedPayoff_twoPlayerMatrixPayoff_true, mixedPayoff_twoPlayerMatrixPayoff_true]
    simp only [Function.update_self, Function.update_of_ne (by decide : false ≠ true),
      twoPlayerMixedProfile_true, twoPlayerMixedProfile_false,
      simplexSetToStdSimplex_weights_apply]
    have hp := hs p (Set.mem_univ _) (simplexSetToStdSimplex hy) (Set.mem_univ _)
    simp only [GameTheory.matrixBilinearPayoff_apply, simplexSetToStdSimplex_weights_apply] at hp
    have h_py : ∑ i : ι₁, ∑ j : ι₂, p.weights i * (-A i j) * yStar j =
        -dotProduct (fun i ↦ p.weights i) (A.mulVec yStar) := by
      simp only [dotProduct, Matrix.mulVec, neg_mul, mul_neg, Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h_xy : ∑ i : ι₁, ∑ j : ι₂, xStar i * (-A i j) * yStar j =
        -dotProduct xStar (A.mulVec yStar) := by
      simp only [dotProduct, Matrix.mulVec, neg_mul, mul_neg, Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith

end SameUniverseGame

end

end Papers.arxiv_2508_12583
