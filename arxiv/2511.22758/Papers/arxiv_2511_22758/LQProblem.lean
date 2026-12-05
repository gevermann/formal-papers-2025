module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Linear-Quadratic Conic Control Problem Setup and Closed-Loop Moment Identities

This module formalizes the linear-quadratic adaptive control problem setup and conic change of
variables from Sections 1, 2, and 5 of Anders Rantzer's preprint *Minimax Optimal Adaptive Control
for Systems on Cones* (`arXiv:2511.22758`, `25cdcArxiv.tex`):

1. **Euclidean block vectors and matrix actions**: `sumPairLp`, `sumTripleLp`, and `eucMulVec`
   with squared-norm and inner-product decomposition lemmas.
2. **Linear-quadratic model and cost matrix**: `LQModel`, `lqCostMatrix`, and the quadratic
   identity `inner_lqCostMatrix_outerSelf` expressing
   $\langle S, (x, u, \xi)(x, u, \xi)^\top \rangle = |(x, u)|_M^2 - \gamma^2 |Ax + Bu - \xi|^2$.
3. **Probability measures with finite second moments**: `HasFiniteSecondMoment`, `probMean`,
   `probSecondMoment`, the positive-semidefinite covariance inequality
   `probSecondMoment_sub_outerSelf_mem_psdCone`, the Jensen norm bound
   `probMean_norm_sq_le_integral_norm_sq`, the symmetric two-point distribution `diracTwoPoint`
   (and `diracTwoPointPMF`), and `exists_probMeasure_mean_norm_sq`.
4. **Randomized causal policies and closed-loop trajectories**: `LQFinitelySupportedLaw`,
   `toProbMeasure`, `pmfFinExpect`, `lqTrajPMF`, prefix marginal consistency, and support
   invariants for $x_0 = 0$ and $x_{t+1} = Ax_t + Bu_t + w_t$.
5. **Closed-loop moment matrices and gain-bound equivalence**: `lqStateMoment`, `lqJointMoment`,
   `lqStepMoment`, `lqHistoryZ`, `lqAccumCost`, `lqGainBound`, positive semidefiniteness of all
   four moment matrices, `lqAccumCost_sub_gain_eq_inner_lqCostMatrix`,
   `lqGainBound_iff_inner_lqCostMatrix_nonpos`, and the `L²` Bellman product space
   `LQBellmanPair`.
6. **Non-degenerate `Fin 2` witnesses**: `witnessLQModelFin2`, `witnessLQPolicyFin2`, and
   `witnessLQModelFin2_checks` verifying `inner_lqCostMatrix_outerSelf`,
   `exists_probMeasure_mean_norm_sq`, and both sides of `lqGainBound_iff_inner_lqCostMatrix_nonpos`.

## Main declarations

- `sumPairLp`, `sumTripleLp`, `eucMulVec`, `LQModel`, `lqCostMatrix`,
  `inner_lqCostMatrix_outerSelf`.
- `HasFiniteSecondMoment`, `probMean`, `probSecondMoment`,
  `probSecondMoment_sub_outerSelf_mem_psdCone`, `probMean_norm_sq_le_integral_norm_sq`,
  `diracTwoPoint`, `diracTwoPointPMF`, `exists_probMeasure_mean_norm_sq`.
- `LQFinitelySupportedLaw`, `toProbMeasure`, `pmfFinExpect`, `lqTrajPMF`, `lqStateMoment`,
  `lqJointMoment`, `lqStepMoment`, `lqHistoryZ`, `lqAccumCost`, `lqGainBound`,
  `lqAccumCost_sub_gain_eq_inner_lqCostMatrix`, `lqGainBound_iff_inner_lqCostMatrix_nonpos`,
  `LQBellmanPair`.

## Source correspondence

- `\label{eqn:state}`: `lqTrajPMF`, `lqTrajPMF_support_zero`, `lqTrajPMF_support_step`.
- `\label{eqn:gainbound}`: `lqAccumCost`, `lqGainBound`,
  `lqAccumCost_sub_gain_eq_inner_lqCostMatrix`, `lqGainBound_iff_inner_lqCostMatrix_nonpos`.
- Section 2 (`Notation` and change of variables): `sumPairLp`, `norm_sq_sumPairLp`,
  `lqStateMoment`, `lqJointMoment`, `lqStepMoment`, `lqStateMoment_mem_psdCone`,
  `lqJointMoment_mem_psdCone`, `lqStepMoment_mem_psdCone`, `lqHistoryZ_mem_psdCone`.
- Section 5 (`\label{sec:solution}`): `LQModel`, `lqCostMatrix`, `inner_lqCostMatrix_outerSelf`,
  `LQBellmanPair`.
-/

@[expose] public section

namespace Papers.arxiv_2511_22758

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal

/-! ### Euclidean block helpers and matrix-vector action -/

section EuclideanBlockHelpers

/-- Concatenates `x : EuclideanSpace ℝ n` and `u : EuclideanSpace ℝ m` into `n ⊕ m`. -/
def sumPairLp {n m : Type*} (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ (n ⊕ m) :=
  WithLp.toLp 2 (Sum.elim x.ofLp u.ofLp)

/-- Definitional formula for `sumPairLp`. -/
lemma sumPairLp_def {n m : Type*} (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    sumPairLp x u = WithLp.toLp 2 (Sum.elim x.ofLp u.ofLp) := rfl

/-- Left-block coordinate evaluation of `sumPairLp`. -/
@[simp, grind =] lemma sumPairLp_apply_inl {n m : Type*} (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (i : n) : (sumPairLp x u).ofLp (.inl i) = x.ofLp i := rfl

/-- Right-block coordinate evaluation of `sumPairLp`. -/
@[simp, grind =] lemma sumPairLp_apply_inr {n m : Type*} (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (j : m) : (sumPairLp x u).ofLp (.inr j) = u.ofLp j := rfl

/-- Concatenating zero vectors with `sumPairLp` gives `0`. -/
@[simp, grind =] lemma sumPairLp_zero (n m : Type*) :
    sumPairLp (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m) = 0 := by
  ext c; rcases c with i | j <;> simp

/-- Additivity of `sumPairLp` in both arguments. -/
@[simp, grind =] lemma sumPairLp_add {n m : Type*} (x₁ x₂ : EuclideanSpace ℝ n)
    (u₁ u₂ : EuclideanSpace ℝ m) :
    sumPairLp (x₁ + x₂) (u₁ + u₂) = sumPairLp x₁ u₁ + sumPairLp x₂ u₂ := by
  ext c; rcases c with i | j <;> simp

/-- Real scalar homogeneity of `sumPairLp`. -/
@[simp, grind =] lemma sumPairLp_smul {n m : Type*} (r : ℝ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) : sumPairLp (r • x) (r • u) = r • sumPairLp x u := by
  ext c; rcases c with i | j <;> simp

/-- Negation compatibility of `sumPairLp`. -/
@[simp] lemma sumPairLp_neg {n m : Type*} (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    sumPairLp (-x) (-u) = -sumPairLp x u := by
  ext c; rcases c with i | j <;> simp

/-- Subtraction compatibility of `sumPairLp`. -/
@[simp] lemma sumPairLp_sub {n m : Type*} (x₁ x₂ : EuclideanSpace ℝ n)
    (u₁ u₂ : EuclideanSpace ℝ m) :
    sumPairLp (x₁ - x₂) (u₁ - u₂) = sumPairLp x₁ u₁ - sumPairLp x₂ u₂ := by
  ext c; rcases c with i | j <;> simp

/-- Injectivity characterization for `sumPairLp`. -/
@[simp] lemma sumPairLp_inj {n m : Type*} {x₁ x₂ : EuclideanSpace ℝ n}
    {u₁ u₂ : EuclideanSpace ℝ m} :
    sumPairLp x₁ u₁ = sumPairLp x₂ u₂ ↔ x₁ = x₂ ∧ u₁ = u₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hu⟩ ↦ by rw [hx, hu]⟩
  · ext i; exact congrArg (fun z : EuclideanSpace ℝ (n ⊕ m) ↦ z.ofLp (.inl i)) h
  · ext j; exact congrArg (fun z : EuclideanSpace ℝ (n ⊕ m) ↦ z.ofLp (.inr j)) h

/-- Pythagorean squared-norm identity `‖sumPairLp x u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2`. -/
@[simp, grind =] theorem norm_sq_sumPairLp {n m : Type*} [Fintype n] [Fintype m]
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    ‖sumPairLp x u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, sumPairLp_apply_inl,
    sumPairLp_apply_inr]

/-- Block inner-product identity `⟪sumPairLp x₁ u₁, sumPairLp x₂ u₂⟫ = ⟪x₁, x₂⟫ + ⟪u₁, u₂⟫`. -/
@[simp, grind =] theorem inner_sumPairLp {n m : Type*} [Fintype n] [Fintype m]
    (x₁ x₂ : EuclideanSpace ℝ n) (u₁ u₂ : EuclideanSpace ℝ m) :
    inner ℝ (sumPairLp x₁ u₁) (sumPairLp x₂ u₂) = inner ℝ x₁ x₂ + inner ℝ u₁ u₂ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, sumPairLp_apply_inl, sumPairLp_apply_inr]

/-- Concatenates `(x, u, ξ)` into `EuclideanSpace ℝ ((n ⊕ m) ⊕ n)`. -/
def sumTripleLp {n m : Type*} (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m)
    (ξ : EuclideanSpace ℝ n) : EuclideanSpace ℝ ((n ⊕ m) ⊕ n) :=
  sumPairLp (sumPairLp x u) ξ

/-- Definitional formula for `sumTripleLp`. -/
lemma sumTripleLp_def {n m : Type*} (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m)
    (ξ : EuclideanSpace ℝ n) : sumTripleLp x u ξ = sumPairLp (sumPairLp x u) ξ := rfl

/-- First-block coordinate evaluation of `sumTripleLp`. -/
@[simp, grind =] lemma sumTripleLp_apply_inl_inl {n m : Type*} (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (ξ : EuclideanSpace ℝ n) (i : n) :
    (sumTripleLp x u ξ).ofLp (.inl (.inl i)) = x.ofLp i := rfl

/-- Second-block coordinate evaluation of `sumTripleLp`. -/
@[simp, grind =] lemma sumTripleLp_apply_inl_inr {n m : Type*} (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (ξ : EuclideanSpace ℝ n) (j : m) :
    (sumTripleLp x u ξ).ofLp (.inl (.inr j)) = u.ofLp j := rfl

/-- Third-block coordinate evaluation of `sumTripleLp`. -/
@[simp, grind =] lemma sumTripleLp_apply_inr {n m : Type*} (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (ξ : EuclideanSpace ℝ n) (k : n) :
    (sumTripleLp x u ξ).ofLp (.inr k) = ξ.ofLp k := rfl

/-- Squared-norm decomposition for `sumTripleLp`. -/
@[simp, grind =] theorem norm_sq_sumTripleLp {n m : Type*} [Fintype n] [Fintype m]
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) (ξ : EuclideanSpace ℝ n) :
    ‖sumTripleLp x u ξ‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 + ‖ξ‖ ^ 2 := by
  rw [sumTripleLp_def, norm_sq_sumPairLp, norm_sq_sumPairLp]

/-- Inner-product decomposition for `sumTripleLp`. -/
@[simp, grind =] theorem inner_sumTripleLp {n m : Type*} [Fintype n] [Fintype m]
    (x₁ x₂ : EuclideanSpace ℝ n) (u₁ u₂ : EuclideanSpace ℝ m) (ξ₁ ξ₂ : EuclideanSpace ℝ n) :
    inner ℝ (sumTripleLp x₁ u₁ ξ₁) (sumTripleLp x₂ u₂ ξ₂) =
      inner ℝ x₁ x₂ + inner ℝ u₁ u₂ + inner ℝ ξ₁ ξ₂ := by
  rw [sumTripleLp_def, sumTripleLp_def, inner_sumPairLp, inner_sumPairLp]

/-- Matrix-vector product `A *ᵥ v` lifted to `EuclideanSpace ℝ p`. -/
def eucMulVec {p q : Type*} [Fintype q] (A : Matrix p q ℝ) (v : EuclideanSpace ℝ q) :
    EuclideanSpace ℝ p :=
  WithLp.toLp 2 (A *ᵥ v.ofLp)

/-- Definitional formula for `eucMulVec`. -/
lemma eucMulVec_def {p q : Type*} [Fintype q] (A : Matrix p q ℝ) (v : EuclideanSpace ℝ q) :
    eucMulVec A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

/-- Coordinate evaluation of `eucMulVec`. -/
@[simp, grind =] lemma eucMulVec_apply {p q : Type*} [Fintype q] (A : Matrix p q ℝ)
    (v : EuclideanSpace ℝ q) (i : p) : (eucMulVec A v).ofLp i = (A *ᵥ v.ofLp) i := rfl

/-- Matrix-vector action of `A` on `0` vanishes. -/
@[simp, grind =] lemma eucMulVec_zero {p q : Type*} [Fintype q] (A : Matrix p q ℝ) :
    eucMulVec A 0 = 0 := by ext i; simp

/-- Additivity of `eucMulVec A`. -/
@[simp, grind =] lemma eucMulVec_add {p q : Type*} [Fintype q] (A : Matrix p q ℝ)
    (v₁ v₂ : EuclideanSpace ℝ q) :
    eucMulVec A (v₁ + v₂) = eucMulVec A v₁ + eucMulVec A v₂ := by
  ext i; simp [Matrix.mulVec_add]

/-- Real scalar homogeneity of `eucMulVec A`. -/
@[simp, grind =] lemma eucMulVec_smul {p q : Type*} [Fintype q] (A : Matrix p q ℝ) (r : ℝ)
    (v : EuclideanSpace ℝ q) : eucMulVec A (r • v) = r • eucMulVec A v := by
  ext i; simp [Matrix.mulVec_smul]

/-- Negation compatibility of `eucMulVec A`. -/
@[simp] lemma eucMulVec_neg {p q : Type*} [Fintype q] (A : Matrix p q ℝ)
    (v : EuclideanSpace ℝ q) : eucMulVec A (-v) = -eucMulVec A v := by
  ext i; simp [Matrix.mulVec_neg]

/-- Subtraction compatibility of `eucMulVec A`. -/
@[simp] lemma eucMulVec_sub {p q : Type*} [Fintype q] (A : Matrix p q ℝ)
    (v₁ v₂ : EuclideanSpace ℝ q) :
    eucMulVec A (v₁ - v₂) = eucMulVec A v₁ - eucMulVec A v₂ := by
  ext i; simp [Matrix.mulVec_sub]

end EuclideanBlockHelpers

/-! ### Linear-quadratic model and cost matrix `S` -/

section CostMatrix

/-- Parameters `(A, B, M)` of a discrete-time linear-quadratic control system
$x_{t+1} = Ax_t + Bu_t + w_t$ with symmetric stage cost matrix $M \in \mathbb{S}^{n \oplus m}$. -/
@[ext]
structure LQModel (n m : Type*) [Fintype n] [Fintype m] where
  /-- State transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix n n ℝ
  /-- Control input matrix $B \in \mathbb{R}^{n \times m}$. -/
  B : Matrix n m ℝ
  /-- Symmetric stage-cost matrix $M \in \mathbb{S}^{n \oplus m}$. -/
  M : Matrix.SymmFrobenius (n ⊕ m)

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Block dynamics-residual matrix `[A  B  -I]` of size `n × ((n ⊕ m) ⊕ n)`. -/
noncomputable def lqDynBlock (mod : LQModel n m) : Matrix n ((n ⊕ m) ⊕ n) ℝ := by
  classical
  exact Matrix.of fun i c ↦ match c with
    | .inl (.inl j) => mod.A i j
    | .inl (.inr k) => mod.B i k
    | .inr j => if i = j then -1 else 0

/-- Definitional formula for `lqDynBlock`. -/
lemma lqDynBlock_def (mod : LQModel n m) :
    let _ := Classical.decEq n
    lqDynBlock mod = Matrix.of fun i c ↦ match c with
      | .inl (.inl j) => mod.A i j
      | .inl (.inr k) => mod.B i k
      | .inr j => if i = j then -1 else 0 := by
  classical
  ext i c
  rcases c with (j | k) | j <;> simp [lqDynBlock]

/-- Zero-padded block stage-cost matrix `diag(M, 0)` on `(n ⊕ m) ⊕ n`. -/
noncomputable def lqPadCost (mod : LQModel n m) : Matrix ((n ⊕ m) ⊕ n) ((n ⊕ m) ⊕ n) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | .inl i, .inl j => mod.M.toMatrix i j
    | _, _ => 0

/-- Definitional formula for `lqPadCost`. -/
lemma lqPadCost_def (mod : LQModel n m) :
    lqPadCost mod = Matrix.of fun a b ↦ match a, b with
      | .inl i, .inl j => mod.M.toMatrix i j
      | _, _ => 0 := rfl

/-- Symmetry of `lqPadCost mod`. -/
theorem isSymm_lqPadCost (mod : LQModel n m) : (lqPadCost mod).IsSymm := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;>
    simp [lqPadCost, mod.M.toMatrix_apply_comm]

/-- Symmetry of `Kᵀ * K` for any real matrix `K`. -/
theorem isSymm_transpose_mul_self {p q : Type*} [Fintype p] (K : Matrix p q ℝ) :
    (Kᵀ * K).IsSymm := by
  change (Kᵀ * K)ᵀ = Kᵀ * K
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The symmetric cost-and-dynamics matrix
$S = \mathrm{diag}\{M, 0\} - \gamma^2 \begin{bmatrix} A & B & -I \end{bmatrix}^\top
\begin{bmatrix} A & B & -I \end{bmatrix} \in \mathbb{S}^{(n \oplus m) \oplus n}$. -/
noncomputable def lqCostMatrix (mod : LQModel n m) (γ : ℝ) :
    Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  Matrix.SymmFrobenius.ofIsSymm
    (lqPadCost mod - (γ ^ 2) • ((lqDynBlock mod)ᵀ * lqDynBlock mod))
    ((isSymm_lqPadCost mod).sub ((isSymm_transpose_mul_self (lqDynBlock mod)).smul (γ ^ 2)))

/-- Definitional formula for `lqCostMatrix mod γ`. -/
lemma lqCostMatrix_def (mod : LQModel n m) (γ : ℝ) :
    lqCostMatrix mod γ =
      Matrix.SymmFrobenius.ofIsSymm
        (lqPadCost mod - (γ ^ 2) • ((lqDynBlock mod)ᵀ * lqDynBlock mod))
        ((isSymm_lqPadCost mod).sub ((isSymm_transpose_mul_self (lqDynBlock mod)).smul (γ ^ 2))) :=
  rfl

/-- Underlying matrix of `lqCostMatrix mod γ`. -/
@[simp, grind =] lemma toMatrix_lqCostMatrix (mod : LQModel n m) (γ : ℝ) :
    (lqCostMatrix mod γ).toMatrix =
      lqPadCost mod - (γ ^ 2) • ((lqDynBlock mod)ᵀ * lqDynBlock mod) := rfl

/-- Quadratic form identity for `lqCostMatrix`: pairing `lqCostMatrix mod γ` with
`outerSelf (sumTripleLp x u ξ)` equals `⟪M, outerSelf (sumPairLp x u)⟫ - γ^2 ‖Ax + Bu - ξ‖^2`. -/
theorem inner_lqCostMatrix_outerSelf (mod : LQModel n m) (γ : ℝ) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) (ξ : EuclideanSpace ℝ n) :
    inner ℝ (lqCostMatrix mod γ) (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ξ)) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) -
        γ ^ 2 * ‖eucMulVec mod.A x + eucMulVec mod.B u - ξ‖ ^ 2 := by
  classical
  let z : EuclideanSpace ℝ ((n ⊕ m) ⊕ n) := sumTripleLp x u ξ
  have hz_pad : z.ofLp ⬝ᵥ (lqPadCost mod *ᵥ z.ofLp) =
      inner ℝ mod.M (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
    rw [Matrix.SymmFrobenius.inner_outerSelf_right]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, z, sumTripleLp_def,
      sumPairLp_apply_inl, sumPairLp_apply_inr, lqPadCost, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, add_zero, zero_mul]
  have hK_mul : WithLp.toLp 2 (lqDynBlock mod *ᵥ z.ofLp) =
      eucMulVec mod.A x + eucMulVec mod.B u - ξ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z, sumTripleLp_def,
      sumPairLp_apply_inl, sumPairLp_apply_inr, lqDynBlock, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, one_mul, WithLp.ofLp_sub,
      WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, eucMulVec_apply]
    ring
  have hz_dyn : z.ofLp ⬝ᵥ (((lqDynBlock mod)ᵀ * lqDynBlock mod) *ᵥ z.ofLp) =
      ‖eucMulVec mod.A x + eucMulVec mod.B u - ξ‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← hK_mul, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  rw [Matrix.SymmFrobenius.inner_outerSelf_right, toMatrix_lqCostMatrix, Matrix.sub_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hz_pad, hz_dyn]

end CostMatrix

/-! ### Probability measures with finite second moments and Jensen variance bound -/

section SecondMoments

/-- Finite second moment predicate `Integrable (fun v ↦ ‖v‖ ^ 2) (P : Measure E)`. -/
def HasFiniteSecondMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : ProbabilityMeasure E) : Prop :=
  Integrable (fun v ↦ ‖v‖ ^ 2) (P : Measure E)

/-- Definitional formula for `HasFiniteSecondMoment`. -/
lemma hasFiniteSecondMoment_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : ProbabilityMeasure E) :
    HasFiniteSecondMoment P = Integrable (fun v ↦ ‖v‖ ^ 2) (P : Measure E) := rfl

/-- Characterization of `HasFiniteSecondMoment`. -/
@[simp, grind =] lemma hasFiniteSecondMoment_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {P : ProbabilityMeasure E} :
    HasFiniteSecondMoment P ↔ Integrable (fun v ↦ ‖v‖ ^ 2) (P : Measure E) := .rfl

/-- Finite second moment implies integrability of the identity map `id : E → E`. -/
theorem HasFiniteSecondMoment.integrable_id {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {P : ProbabilityMeasure E}
    (hP : HasFiniteSecondMoment P) : Integrable (fun v : E ↦ v) (P : Measure E) := by
  refine ((integrable_const (1 : ℝ)).add hP).mono' continuous_id.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun v ↦ ?_
  have h1 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by
    rcases le_or_gt ‖v‖ 1 with hv | hv
    · linarith [sq_nonneg ‖v‖]
    · nlinarith [norm_nonneg v]
  simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)]
    using h1

private lemma continuous_outerSelf {p : Type*} [Fintype p] :
    Continuous (Matrix.SymmFrobenius.outerSelf : EuclideanSpace ℝ p → Matrix.SymmFrobenius p) := by
  have hiso : Isometry (Matrix.SymmFrobenius.toMatrix (n := p)) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [hiso.isUniformInducing.isInducing.continuous_iff]
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun v : EuclideanSpace ℝ p ↦ v.ofLp i * v.ofLp j
  exact (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)

/-- Finite second moment on `EuclideanSpace ℝ p` implies integrability of `outerSelf`. -/
theorem HasFiniteSecondMoment.integrable_outerSelf {p : Type*} [Fintype p]
    {P : ProbabilityMeasure (EuclideanSpace ℝ p)} (hP : HasFiniteSecondMoment P) :
    Integrable (fun v ↦ Matrix.SymmFrobenius.outerSelf v) (P : Measure (EuclideanSpace ℝ p)) := by
  refine hP.mono' continuous_outerSelf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun v ↦ by rw [Matrix.SymmFrobenius.norm_outerSelf]

/-- Expected vector (mean) `∫ v, v ∂P` of a probability measure on `EuclideanSpace ℝ p`. -/
noncomputable def probMean {p : Type*} [Fintype p]
    (P : ProbabilityMeasure (EuclideanSpace ℝ p)) : EuclideanSpace ℝ p :=
  ∫ v, v ∂(P : Measure (EuclideanSpace ℝ p))

/-- Definitional formula for `probMean`. -/
lemma probMean_def {p : Type*} [Fintype p] (P : ProbabilityMeasure (EuclideanSpace ℝ p)) :
    probMean P = ∫ v, v ∂(P : Measure (EuclideanSpace ℝ p)) := rfl

/-- Expected second-moment matrix `∫ v, outerSelf v ∂P` on `EuclideanSpace ℝ p`. -/
noncomputable def probSecondMoment {p : Type*} [Fintype p]
    (P : ProbabilityMeasure (EuclideanSpace ℝ p)) : Matrix.SymmFrobenius p :=
  ∫ v, Matrix.SymmFrobenius.outerSelf v ∂(P : Measure (EuclideanSpace ℝ p))

/-- Definitional formula for `probSecondMoment`. -/
lemma probSecondMoment_def {p : Type*} [Fintype p]
    (P : ProbabilityMeasure (EuclideanSpace ℝ p)) :
    probSecondMoment P =
      ∫ v, Matrix.SymmFrobenius.outerSelf v ∂(P : Measure (EuclideanSpace ℝ p)) := rfl

private lemma inner_outerSelf_outerSelf {p : Type*} [Fintype p] (v w : EuclideanSpace ℝ p) :
    inner ℝ (Matrix.SymmFrobenius.outerSelf v) (Matrix.SymmFrobenius.outerSelf w) =
      (inner ℝ v w) ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_left, PiLp.inner_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    RCLike.inner_apply, conj_trivial]
  calc ∑ i : p, v.ofLp i * ∑ j : p, w.ofLp i * w.ofLp j * v.ofLp j
    _ = ∑ i : p, (v.ofLp i * w.ofLp i) * ∑ j : p, v.ofLp j * w.ofLp j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : p, v.ofLp i * w.ofLp i) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ = (∑ i : p, w.ofLp i * v.ofLp i) ^ 2 := by simp_rw [mul_comm (v.ofLp _)]

private lemma integral_sq_sub_mean_eq {E : Type*} [MeasurableSpace E]
    {P : ProbabilityMeasure E} {f : E → ℝ}
    (hf : Integrable f (P : Measure E))
    (hf2 : Integrable (fun v ↦ f v ^ 2) (P : Measure E))
    {c : ℝ} (hc : ∫ v, f v ∂(P : Measure E) = c) :
    ∫ v, (f v - c) ^ 2 ∂(P : Measure E) =
      ∫ v, f v ^ 2 ∂(P : Measure E) - c ^ 2 := by
  have hint1 : Integrable (fun v ↦ (2 * c) * f v) (P : Measure E) :=
    hf.const_mul (2 * c)
  calc ∫ v, (f v - c) ^ 2 ∂(P : Measure E)
    _ = ∫ v, ((f v ^ 2 - (2 * c) * f v) + c ^ 2) ∂(P : Measure E) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = (∫ v, (f v ^ 2 - (2 * c) * f v) ∂(P : Measure E)) +
        ∫ _, c ^ 2 ∂(P : Measure E) :=
        integral_add (hf2.sub hint1) (integrable_const _)
    _ = (∫ v, f v ^ 2 ∂(P : Measure E) -
          ∫ v, (2 * c) * f v ∂(P : Measure E)) + c ^ 2 := by
        rw [integral_sub hf2 hint1, integral_const, ProbabilityMeasure.measureReal_eq_coe_coeFn,
          ProbabilityMeasure.coeFn_univ, NNReal.coe_one, one_smul]
    _ = ∫ v, f v ^ 2 ∂(P : Measure E) - c ^ 2 := by
        rw [integral_const_mul, hc]; ring

/-- Jensen covariance inequality: for any `P : ProbabilityMeasure (EuclideanSpace ℝ p)` with finite
second moment, `probSecondMoment P - outerSelf (probMean P) ∈ ProperCone.psdCone p`. -/
theorem probSecondMoment_sub_outerSelf_mem_psdCone {p : Type*} [Fintype p]
    {P : ProbabilityMeasure (EuclideanSpace ℝ p)} (hP : HasFiniteSecondMoment P) :
    probSecondMoment P - Matrix.SymmFrobenius.outerSelf (probMean P) ∈ ProperCone.psdCone p := by
  rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
  intro w
  rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp, inner_sub_right]
  have h1 : inner ℝ (Matrix.SymmFrobenius.outerSelf w) (probSecondMoment P) =
      ∫ v, (inner ℝ v w) ^ 2 ∂(P : Measure (EuclideanSpace ℝ p)) := by
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (innerSL ℝ (Matrix.SymmFrobenius.outerSelf w)) hP.integrable_outerSelf
    simp only [innerSL_apply_apply] at hcomm
    rw [probSecondMoment_def, ← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [real_inner_comm, inner_outerSelf_outerSelf]
  have h2 : inner ℝ (Matrix.SymmFrobenius.outerSelf w)
      (Matrix.SymmFrobenius.outerSelf (probMean P)) = (inner ℝ (probMean P) w) ^ 2 := by
    rw [real_inner_comm, inner_outerSelf_outerSelf]
  have hint_lin : Integrable (fun v ↦ inner ℝ v w) (P : Measure (EuclideanSpace ℝ p)) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ w).integrable_comp hP.integrable_id
  have hint_sq : Integrable (fun v ↦ (inner ℝ v w) ^ 2) (P : Measure (EuclideanSpace ℝ p)) := by
    have heq : (fun v ↦ (inner ℝ v w) ^ 2) =
        fun v ↦ inner ℝ (Matrix.SymmFrobenius.outerSelf w) (Matrix.SymmFrobenius.outerSelf v) :=
      funext fun v ↦ (by rw [real_inner_comm, inner_outerSelf_outerSelf])
    rw [heq]
    exact (innerSL ℝ (Matrix.SymmFrobenius.outerSelf w)).integrable_comp hP.integrable_outerSelf
  have hmean : ∫ v, inner ℝ v w ∂(P : Measure (EuclideanSpace ℝ p)) = inner ℝ (probMean P) w := by
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ w) hP.integrable_id
    simp only [innerSL_apply_apply] at hcomm
    rw [probMean_def]
    simpa only [real_inner_comm] using hcomm
  rw [h1, h2, sub_nonneg]
  have hvar := integral_sq_sub_mean_eq hint_lin hint_sq hmean
  have hnonneg : 0 ≤ ∫ v, (inner ℝ v w - inner ℝ (probMean P) w) ^ 2
      ∂(P : Measure (EuclideanSpace ℝ p)) := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Jensen norm-squared inequality: `‖probMean P‖ ^ 2 ≤ ∫ v, ‖v‖ ^ 2 ∂(P : Measure _)` whenever
`P` has finite second moment. -/
theorem probMean_norm_sq_le_integral_norm_sq {p : Type*} [Fintype p]
    {P : ProbabilityMeasure (EuclideanSpace ℝ p)} (hP : HasFiniteSecondMoment P) :
    ‖probMean P‖ ^ 2 ≤ ∫ v, ‖v‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p)) := by
  set μ : EuclideanSpace ℝ p := probMean P
  have hint_lin : Integrable (fun v ↦ 2 * inner ℝ v μ) (P : Measure (EuclideanSpace ℝ p)) := by
    have h0 := ((innerSL ℝ μ).integrable_comp hP.integrable_id).const_mul 2
    simpa only [innerSL_apply_apply, real_inner_comm] using h0
  have hmean : ∫ v, inner ℝ v μ ∂(P : Measure (EuclideanSpace ℝ p)) = ‖μ‖ ^ 2 := by
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ μ) hP.integrable_id
    simp only [innerSL_apply_apply, real_inner_comm] at hcomm
    rw [hcomm, show (∫ x, x ∂(P : Measure (EuclideanSpace ℝ p))) = μ from rfl,
      real_inner_self_eq_norm_sq]
  have hvar : ∫ v, ‖v - μ‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p)) =
      (∫ v, ‖v‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p))) - ‖μ‖ ^ 2 := by
    calc ∫ v, ‖v - μ‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p))
      _ = ∫ v, ((‖v‖ ^ 2 - 2 * inner ℝ v μ) + ‖μ‖ ^ 2) ∂(P : Measure (EuclideanSpace ℝ p)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
            dsimp only; rw [norm_sub_sq_real])
      _ = (∫ v, (‖v‖ ^ 2 - 2 * inner ℝ v μ) ∂(P : Measure (EuclideanSpace ℝ p))) +
          ∫ _, ‖μ‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p)) :=
          integral_add (hP.sub hint_lin) (integrable_const _)
      _ = (∫ v, ‖v‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p)) -
            ∫ v, 2 * inner ℝ v μ ∂(P : Measure (EuclideanSpace ℝ p))) + ‖μ‖ ^ 2 := by
          rw [integral_sub hP hint_lin, integral_const, ProbabilityMeasure.measureReal_eq_coe_coeFn,
            ProbabilityMeasure.coeFn_univ, NNReal.coe_one, one_smul]
      _ = (∫ v, ‖v‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p))) - ‖μ‖ ^ 2 := by
          rw [integral_const_mul, hmean]; ring
  have hnonneg : 0 ≤ ∫ v, ‖v - μ‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ p)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Finitely supported symmetric two-point `PMF` $\frac{1}{2}\delta_{\mu+\delta} +
\frac{1}{2}\delta_{\mu-\delta}$ on `E`. -/
noncomputable def diracTwoPointPMF {E : Type*} [Add E] [Sub E] (μ δ : E) :
    { p : PMF E // p.support.Finite } :=
  ⟨(PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
      (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])).map
      (fun b ↦ cond b (μ + δ) (μ - δ)),
    by rw [PMF.support_map]; exact Set.Finite.image _ (Set.toFinite _)⟩

/-- Definitional formula for `diracTwoPointPMF`. -/
lemma diracTwoPointPMF_def {E : Type*} [Add E] [Sub E] (μ δ : E) :
    (diracTwoPointPMF μ δ).1 =
      (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
        (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])).map
        (fun b ↦ cond b (μ + δ) (μ - δ)) := rfl

/-- Symmetric two-point probability measure $\frac{1}{2}\delta_{\mu+\delta} +
\frac{1}{2}\delta_{\mu-\delta}$ on a measurable normed space `E`. -/
noncomputable def diracTwoPoint {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ δ : E) : ProbabilityMeasure E :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac (μ + δ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (μ - δ),
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Definitional measure formula for `diracTwoPoint`. -/
lemma diracTwoPoint_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ δ : E) :
    (diracTwoPoint μ δ : Measure E) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (μ + δ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (μ - δ) := rfl

/-- `diracTwoPoint μ δ` has finite second moment. -/
theorem hasFiniteSecondMoment_diracTwoPoint {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ δ : E) :
    HasFiniteSecondMoment (diracTwoPoint μ δ) := by
  rw [hasFiniteSecondMoment_iff, diracTwoPoint_def]
  have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  exact ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
    ((integrable_dirac (by simp)).smul_measure hhalf)

/-- Bochner integral against `diracTwoPoint μ δ` equals
`(1 / 2 : ℝ) • (f (μ + δ) + f (μ - δ))`. -/
theorem integral_diracTwoPoint {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ δ : E) (f : E → F) :
    ∫ v, f v ∂(diracTwoPoint μ δ : Measure E) = (1 / 2 : ℝ) • (f (μ + δ) + f (μ - δ)) := by
  have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  rw [diracTwoPoint_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure hhalf)
      ((integrable_dirac (by simp)).smul_measure hhalf),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_eq_one_div, smul_add]

/-- The mean of `diracTwoPoint μ δ` on `EuclideanSpace ℝ p` equals `μ`. -/
@[simp] theorem probMean_diracTwoPoint {p : Type*} [Fintype p] (μ δ : EuclideanSpace ℝ p) :
    probMean (diracTwoPoint μ δ) = μ := by
  rw [probMean_def, integral_diracTwoPoint]; module

/-- The second-moment matrix of `diracTwoPoint μ δ` equals `outerSelf μ + outerSelf δ`. -/
@[simp] theorem probSecondMoment_diracTwoPoint {p : Type*} [Fintype p]
    (μ δ : EuclideanSpace ℝ p) :
    probSecondMoment (diracTwoPoint μ δ) =
      Matrix.SymmFrobenius.outerSelf μ + Matrix.SymmFrobenius.outerSelf δ := by
  rw [probSecondMoment_def, integral_diracTwoPoint]
  ext i j
  simp only [map_smul, map_add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    Pi.add_apply, Pi.sub_apply]
  ring

private lemma integral_norm_sq_diracTwoPoint {p : Type*} [Fintype p]
    (μ δ : EuclideanSpace ℝ p) :
    ∫ v, ‖v‖ ^ 2 ∂(diracTwoPoint μ δ : Measure (EuclideanSpace ℝ p)) = ‖μ‖ ^ 2 + ‖δ‖ ^ 2 := by
  rw [integral_diracTwoPoint, smul_eq_mul, parallelogram_law_with_norm ℝ μ δ]; ring

end SecondMoments

/-! ### Finitely supported expectations, probability-measure bridge, and causal policies -/

section FinitelySupportedPolicies

/-- Expected value `∑ a ∈ p.support, (p a).toReal • f a` for a finitely supported `PMF`. -/
noncomputable def pmfFinExpect {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) (f : α → F) : F :=
  ∑ a ∈ p.2.toFinset, (p.1 a).toReal • f a

/-- Definitional formula for `pmfFinExpect`. -/
lemma pmfFinExpect_def {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) (f : α → F) :
    pmfFinExpect p f = ∑ a ∈ p.2.toFinset, (p.1 a).toReal • f a := rfl

/-- `pmfFinExpect` agrees with summation over any finset containing `p.1.support`. -/
theorem pmfFinExpect_eq_sum_of_subset {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) (s : Finset α)
    (hs : p.1.support ⊆ (s : Set α)) (f : α → F) :
    pmfFinExpect p f = ∑ a ∈ s, (p.1 a).toReal • f a := by
  classical
  rw [pmfFinExpect_def]
  refine Finset.sum_subset (fun a ha ↦ hs (p.2.mem_toFinset.mp ha)) fun a _ ha ↦ ?_
  have hz : p.1 a = 0 := (p.1.apply_eq_zero_iff a).mpr fun hm ↦ ha (p.2.mem_toFinset.mpr hm)
  simp [hz]

/-- Sum of real probability weights `(p.1 a).toReal` over `p.2.toFinset` equals `1`. -/
@[simp] theorem sum_toReal_pmfFin {α : Type*} (p : { p : PMF α // p.support.Finite }) :
    ∑ a ∈ p.2.toFinset, (p.1 a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ p.1.apply_ne_top a]
  have htsum : ∑ a ∈ p.2.toFinset, p.1 a = ∑' a, p.1 a :=
    (tsum_eq_sum fun a ha ↦
      (p.1.apply_eq_zero_iff a).mpr fun hm ↦ ha (p.2.mem_toFinset.mpr hm)).symm
  rw [htsum, p.1.tsum_coe, ENNReal.toReal_one]

/-- Expectation of a constant function under a finitely supported `PMF` equals that constant. -/
@[simp] theorem pmfFinExpect_const {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) (c : F) :
    pmfFinExpect p (fun _ ↦ c) = c := by
  rw [pmfFinExpect_def, ← Finset.sum_smul, sum_toReal_pmfFin, one_smul]

/-- Additivity of `pmfFinExpect`. -/
theorem pmfFinExpect_add {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) (f g : α → F) :
    pmfFinExpect p (fun a ↦ f a + g a) = pmfFinExpect p f + pmfFinExpect p g := by
  simp only [pmfFinExpect_def, smul_add, Finset.sum_add_distrib]

/-- `pmfFinExpect` commutes with finite sums. -/
theorem pmfFinExpect_sum {α ι F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) (s : Finset ι) (f : ι → α → F) :
    pmfFinExpect p (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfFinExpect p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pmfFinExpect_def]
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [pmfFinExpect_add, ih]

/-- Cone invariance of `pmfFinExpect`: if `f a ∈ K` for `a ∈ p.1.support`, then
`pmfFinExpect p f ∈ K`. -/
theorem pmfFinExpect_mem_cone {α F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [Module ℝ F] (K : ProperCone ℝ F) (p : { p : PMF α // p.support.Finite })
    {f : α → F} (hf : ∀ a ∈ p.1.support, f a ∈ K) : pmfFinExpect p f ∈ K := by
  classical
  rw [pmfFinExpect_def]
  have hsum : ∀ s : Finset α, (∀ a ∈ s, f a ∈ K) → ∑ a ∈ s, (p.1 a).toReal • f a ∈ K := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact K.zero_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact K.add_mem (K.smul_mem (hs a (Finset.mem_insert_self a s)) ENNReal.toReal_nonneg)
        (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
  exact hsum p.2.toFinset fun a ha ↦ hf a (p.2.mem_toFinset.mp ha)

/-- `pmfFinExpect` commutes with `inner ℝ S ·`. -/
theorem inner_pmfFinExpect_right {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H) (p : { p : PMF α // p.support.Finite }) (f : α → H) :
    inner ℝ S (pmfFinExpect p f) = pmfFinExpect p (fun a ↦ inner ℝ S (f a)) := by
  simp only [pmfFinExpect_def, inner_sum, inner_smul_right, smul_eq_mul]

/-- Expectation under a Dirac point mass `PMF.pure a` evaluates `f a`. -/
@[simp] theorem pmfFinExpect_pure {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (a : α) (f : α → F) :
    pmfFinExpect ⟨PMF.pure a, by rw [PMF.support_pure]; exact Set.finite_singleton a⟩ f =
      f a := by
  classical
  have hsup : (PMF.pure a).support ⊆ (({a} : Finset α) : Set α) := by
    rw [PMF.support_pure]; simp
  rw [pmfFinExpect_eq_sum_of_subset _ {a} hsup]
  simp

/-- Finitely supported pushforward along `g : α → β`. -/
noncomputable def pmfFinMap {α β : Type*} (g : α → β)
    (p : { p : PMF α // p.support.Finite }) : { q : PMF β // q.support.Finite } :=
  ⟨p.1.map g, by rw [PMF.support_map]; exact p.2.image g⟩

/-- Definitional formula for `pmfFinMap`. -/
lemma pmfFinMap_def {α β : Type*} (g : α → β) (p : { p : PMF α // p.support.Finite }) :
    (pmfFinMap g p).1 = p.1.map g := rfl

/-- Finitely supported monadic bind for `PMF`. -/
noncomputable def pmfFinBind {α β : Type*} (p : { p : PMF α // p.support.Finite })
    (q : α → { r : PMF β // r.support.Finite }) : { r : PMF β // r.support.Finite } :=
  ⟨p.1.bind (fun a ↦ (q a).1), by rw [PMF.support_bind]; exact p.2.biUnion fun a _ ↦ (q a).2⟩

/-- Definitional formula for `pmfFinBind`. -/
lemma pmfFinBind_def {α β : Type*} (p : { p : PMF α // p.support.Finite })
    (q : α → { r : PMF β // r.support.Finite }) :
    (pmfFinBind p q).1 = p.1.bind (fun a ↦ (q a).1) := rfl

/-- Expectation under `pmfFinMap g p` reduces to expectation of `f ∘ g` under `p`. -/
theorem pmfFinExpect_map {α β F : Type*} [AddCommMonoid F] [Module ℝ F]
    (g : α → β) (p : { p : PMF α // p.support.Finite }) (f : β → F) :
    pmfFinExpect (pmfFinMap g p) f = pmfFinExpect p (fun a ↦ f (g a)) := by
  classical
  have hsup : (pmfFinMap g p).1.support ⊆ ((p.2.toFinset.image g : Finset β) : Set β) := by
    intro b hb; rw [pmfFinMap_def, PMF.mem_support_map_iff] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g (p.2.mem_toFinset.mpr ha))
  rw [pmfFinExpect_eq_sum_of_subset (pmfFinMap g p) (p.2.toFinset.image g) hsup, pmfFinExpect_def]
  have hterm : ∀ b : β, ((pmfFinMap g p).1 b).toReal =
      ∑ a ∈ p.2.toFinset with g a = b, (p.1 a).toReal := by
    intro b; rw [pmfFinMap_def, PMF.map_apply]
    have htsum : (∑' a, if b = g a then p.1 a else 0) =
        ∑ a ∈ p.2.toFinset, if b = g a then p.1 a else 0 := by
      refine tsum_eq_sum fun a ha ↦ ?_
      split_ifs with hb
      · exact (p.1.apply_eq_zero_iff a).mpr fun hm ↦ ha (p.2.mem_toFinset.mpr hm)
      · rfl
    rw [htsum, ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.1.apply_ne_top]),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hga : g a = b
    · simp [hga]
    · simp [hga, Ne.symm hga]
  simp_rw [hterm, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := p.2.toFinset) (t := p.2.toFinset.image g)
    (fun a ha ↦ Finset.mem_image_of_mem g ha)]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a ha ↦ by
    rw [(Finset.mem_filter.mp ha).2]

/-- Tower property for `pmfFinBind`:
`pmfFinExpect (pmfFinBind p q) f = pmfFinExpect p (fun a ↦ pmfFinExpect (q a) f)`. -/
theorem pmfFinExpect_bind {α β F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) (q : α → { r : PMF β // r.support.Finite })
    (f : β → F) :
    pmfFinExpect (pmfFinBind p q) f = pmfFinExpect p (fun a ↦ pmfFinExpect (q a) f) := by
  classical
  let T : Finset β := p.2.toFinset.biUnion fun a ↦ (q a).2.toFinset
  have hsup : (pmfFinBind p q).1.support ⊆ (T : Set β) := by
    intro b hb; rw [pmfFinBind_def, PMF.mem_support_bind_iff] at hb
    obtain ⟨a, ha, hba⟩ := hb
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨a, p.2.mem_toFinset.mpr ha, (q a).2.mem_toFinset.mpr hba⟩)
  rw [pmfFinExpect_eq_sum_of_subset (pmfFinBind p q) T hsup, pmfFinExpect_def]
  have hterm : ∀ b : β, ((pmfFinBind p q).1 b).toReal =
      ∑ a ∈ p.2.toFinset, (p.1 a).toReal * ((q a).1 b).toReal := by
    intro b; rw [pmfFinBind_def, PMF.bind_apply]
    have htsum : (∑' a, p.1 a * (q a).1 b) = ∑ a ∈ p.2.toFinset, p.1 a * (q a).1 b := by
      refine tsum_eq_sum fun a ha ↦ ?_
      have hz : p.1 a = 0 := (p.1.apply_eq_zero_iff a).mpr fun hm ↦ ha (p.2.mem_toFinset.mpr hm)
      simp [hz]
    rw [htsum, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (p.1.apply_ne_top a) ((q a).1.apply_ne_top b))]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hterm, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hqa : (q a).1.support ⊆ (T : Set β) := fun b hb ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha, (q a).2.mem_toFinset.mpr hb⟩)
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, ← pmfFinExpect_eq_sum_of_subset (q a) T hqa f]

/-- Converts a finitely supported `PMF` into a `MeasureTheory.ProbabilityMeasure`. -/
noncomputable def toProbMeasure {E : Type*} [MeasurableSpace E]
    (p : { p : PMF E // p.support.Finite }) : ProbabilityMeasure E :=
  ⟨p.1.toMeasure, inferInstance⟩

/-- Definitional formula for `toProbMeasure`. -/
lemma toProbMeasure_def {E : Type*} [MeasurableSpace E]
    (p : { p : PMF E // p.support.Finite }) :
    toProbMeasure p = ⟨p.1.toMeasure, inferInstance⟩ := rfl

/-- Underlying measure of `toProbMeasure p` equals `p.1.toMeasure`. -/
@[simp, grind =] lemma toMeasure_toProbMeasure {E : Type*} [MeasurableSpace E]
    (p : { p : PMF E // p.support.Finite }) : (toProbMeasure p : Measure E) = p.1.toMeasure := rfl

/-- Every function into a normed space is integrable against `toProbMeasure p` when `E` has
measurable singletons. -/
theorem integrable_toProbMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup F] (p : { p : PMF E // p.support.Finite }) (f : E → F) :
    Integrable f (toProbMeasure p : Measure E) := by
  rw [toMeasure_toProbMeasure, ← PMF.restrict_toMeasure_support p.1]
  exact IntegrableOn.of_finite p.2

/-- Every `toProbMeasure p` on a Borel normed space has finite second moment. -/
theorem hasFiniteSecondMoment_toProbMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (p : { p : PMF E // p.support.Finite }) :
    HasFiniteSecondMoment (toProbMeasure p) :=
  integrable_toProbMeasure p (fun v ↦ ‖v‖ ^ 2)

/-- Bochner integral against `toProbMeasure p` equals `pmfFinExpect p f`. -/
theorem integral_toProbMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : { p : PMF E // p.support.Finite }) (f : E → F) :
    ∫ v, f v ∂(toProbMeasure p : Measure E) = pmfFinExpect p f := by
  rw [toMeasure_toProbMeasure, PMF.integral_eq_tsum p.1 f
    (by simpa [toMeasure_toProbMeasure] using integrable_toProbMeasure p f), pmfFinExpect_def]
  refine tsum_eq_sum fun a ha ↦ ?_
  have hz : p.1 a = 0 := (p.1.apply_eq_zero_iff a).mpr fun hm ↦ ha (p.2.mem_toFinset.mpr hm)
  simp [hz]

/-- `toProbMeasure (diracTwoPointPMF μ δ)` coincides with `diracTwoPoint μ δ`. -/
theorem toProbMeasure_diracTwoPointPMF {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ δ : E) : toProbMeasure (diracTwoPointPMF μ δ) = diracTwoPoint μ δ := by
  ext s hs
  rw [toMeasure_toProbMeasure, diracTwoPointPMF_def,
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete hs,
    diracTwoPoint_def, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    PMF.toMeasure_apply_fintype, Fintype.sum_bool]
  by_cases h1 : μ + δ ∈ s <;> by_cases h2 : μ - δ ∈ s <;> simp [h1, h2]

/-- Finitely supported version of `exists_probMeasure_mean_norm_sq`. -/
theorem exists_pmfFin_mean_norm_sq {m : Type*} [Fintype m] [Nonempty m]
    (μ : EuclideanSpace ℝ m) {r : ℝ} (hr : ‖μ‖ ^ 2 ≤ r) :
    ∃ p : { p : PMF (EuclideanSpace ℝ m) // p.support.Finite },
      probMean (toProbMeasure p) = μ ∧
        ∫ v, ‖v‖ ^ 2 ∂(toProbMeasure p : Measure (EuclideanSpace ℝ m)) = r := by
  classical
  let m₀ : m := Classical.arbitrary m
  let δ : EuclideanSpace ℝ m := √(r - ‖μ‖ ^ 2) • EuclideanSpace.single m₀ (1 : ℝ)
  refine ⟨diracTwoPointPMF μ δ, ?_, ?_⟩
  · rw [toProbMeasure_diracTwoPointPMF, probMean_diracTwoPoint]
  · rw [toProbMeasure_diracTwoPointPMF, integral_norm_sq_diracTwoPoint]
    have he : ‖(EuclideanSpace.single m₀ (1 : ℝ) : EuclideanSpace ℝ m)‖ = 1 := by
      have hsq : ‖(EuclideanSpace.single m₀ (1 : ℝ) : EuclideanSpace ℝ m)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg (EuclideanSpace.single m₀ (1 : ℝ) : EuclideanSpace ℝ m)])
    have hδ : ‖δ‖ ^ 2 = r - ‖μ‖ ^ 2 := by
      simp only [δ, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (sub_nonneg.mpr hr)
    linarith

/-- Given `μ : EuclideanSpace ℝ m` (`[Nonempty m]`) and `r ≥ ‖μ‖ ^ 2`, there exists `P` with
finite second moment, `probMean P = μ`, and `∫ v, ‖v‖ ^ 2 ∂P = r`. -/
theorem exists_probMeasure_mean_norm_sq {m : Type*} [Fintype m] [Nonempty m]
    (μ : EuclideanSpace ℝ m) {r : ℝ} (hr : ‖μ‖ ^ 2 ≤ r) :
    ∃ P : ProbabilityMeasure (EuclideanSpace ℝ m),
      HasFiniteSecondMoment P ∧ probMean P = μ ∧
        ∫ v, ‖v‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ m)) = r := by
  obtain ⟨p, hmean, hnorm⟩ := exists_pmfFin_mean_norm_sq μ hr
  exact ⟨toProbMeasure p, hasFiniteSecondMoment_toProbMeasure p, hmean, hnorm⟩

/-- Randomized causal control law with finite support at every stage `t : ℕ`, mapping the state
history `(x₀, …, x_t)` to a finitely supported `PMF` on `EuclideanSpace ℝ m`. -/
abbrev LQFinitelySupportedLaw (n m : Type*) : Type _ :=
  ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → { p : PMF (EuclideanSpace ℝ m) // p.support.Finite }

section Trajectories
variable {n m : Type*} [Fintype n] [Fintype m] (mod : LQModel n m)
  (μ : LQFinitelySupportedLaw n m) (w : ℕ → EuclideanSpace ℝ n)

/-- Closed-loop finite-horizon path distribution of `(x₀, u₀), …, (x_t, u_t)` generated by
`mod`, `μ`, and `w`, initialized at `x₀ = 0` with `x_{k+1} = A x_k + B u_k + w_k`. -/
noncomputable def lqTrajPMF :
    ∀ t : ℕ, { p : PMF (Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) //
      p.support.Finite }
  | 0 => pmfFinMap (fun u₀ _ ↦ (0, u₀)) (μ 0 (fun _ ↦ 0))
  | t + 1 =>
    pmfFinBind (lqTrajPMF t) fun τ ↦
      let xNext := eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t
      let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) xNext
      pmfFinMap (fun uNext ↦ Fin.snoc τ (xNext, uNext)) (μ (t + 1) xHist)

/-- Time-`0` path distribution formula for `lqTrajPMF`. -/
lemma lqTrajPMF_zero :
    lqTrajPMF mod μ w 0 = pmfFinMap (fun u₀ _ ↦ (0, u₀)) (μ 0 (fun _ ↦ 0)) := rfl

/-- Step `t + 1` recursive path distribution formula for `lqTrajPMF`. -/
lemma lqTrajPMF_succ (t : ℕ) :
    lqTrajPMF mod μ w (t + 1) =
      pmfFinBind (lqTrajPMF mod μ w t) fun τ ↦
        let xNext := eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t
        let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) xNext
        pmfFinMap (fun uNext ↦ Fin.snoc τ (xNext, uNext)) (μ (t + 1) xHist) := rfl

/-- Dropping the final step of `lqTrajPMF mod μ w (t + 1)` recovers `lqTrajPMF mod μ w t`. -/
theorem lqTrajPMF_map_init (t : ℕ) :
    (lqTrajPMF mod μ w (t + 1)).1.map Fin.init = (lqTrajPMF mod μ w t).1 := by
  rw [lqTrajPMF_succ, pmfFinBind_def, PMF.map_bind]
  conv_lhs => arg 2; ext τ; rw [pmfFinMap_def, PMF.map_comp]
  have hconst : ∀ τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m,
      Fin.init ∘ (fun uNext ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
        (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t, uNext)) =
      Function.const (EuclideanSpace ℝ m) τ := fun τ ↦ funext fun _ ↦ funext fun i ↦ by
    simp only [Function.comp_apply, Function.const_apply, Fin.init_def, Fin.snoc_castSucc]
  simp_rw [hconst, PMF.map_const, PMF.bind_pure]

/-- Prefix-expectation consistency across horizons `t ≤ s`. -/
theorem pmfFinExpect_lqTrajPMF_castLE {F : Type*} [AddCommMonoid F] [Module ℝ F] {t s : ℕ}
    (hts : t ≤ s) (f : (Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) → F) :
    pmfFinExpect (lqTrajPMF mod μ w s)
        (fun τ ↦ f (fun i : Fin (t + 1) ↦ τ (Fin.castLE (Nat.succ_le_succ hts) i))) =
      pmfFinExpect (lqTrajPMF mod μ w t) f := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hmap : pmfFinExpect (pmfFinMap Fin.init (lqTrajPMF mod μ w (k + 1)))
        (fun τ ↦ f (fun i : Fin (t + 1) ↦ τ (Fin.castLE (Nat.succ_le_succ hk) i))) =
        pmfFinExpect (lqTrajPMF mod μ w k)
        (fun τ ↦ f (fun i : Fin (t + 1) ↦ τ (Fin.castLE (Nat.succ_le_succ hk) i))) := by
      rw [show pmfFinMap Fin.init (lqTrajPMF mod μ w (k + 1)) = lqTrajPMF mod μ w k from
        Subtype.ext (lqTrajPMF_map_init mod μ w k)]
    have hexp := pmfFinExpect_map Fin.init (lqTrajPMF mod μ w (k + 1))
      (fun τ ↦ f (fun i : Fin (t + 1) ↦ τ (Fin.castLE (Nat.succ_le_succ hk) i)))
    have hcomp : (fun τ : Fin (k + 2) → EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        f (fun i : Fin (t + 1) ↦ (Fin.init τ) (Fin.castLE (Nat.succ_le_succ hk) i))) =
        fun τ ↦ f (fun i : Fin (t + 1) ↦
          τ (Fin.castLE (Nat.succ_le_succ (Nat.le_succ_of_le hk)) i)) := rfl
    rw [hcomp] at hexp
    exact hexp.symm.trans (hmap.trans ih)

/-- Every trajectory in the support of `lqTrajPMF mod μ w t` satisfies $x_0 = 0$. -/
theorem lqTrajPMF_support_zero :
    ∀ t : ℕ, ∀ τ ∈ (lqTrajPMF mod μ w t).1.support, (τ 0).1 = 0 := by
  intro t
  induction t with
  | zero =>
    intro τ hτ
    rw [lqTrajPMF_zero, pmfFinMap_def, PMF.mem_support_map_iff] at hτ
    obtain ⟨u₀, _, rfl⟩ := hτ; rfl
  | succ t ih =>
    intro τ hτ
    rw [lqTrajPMF_succ, pmfFinBind_def, PMF.mem_support_bind_iff] at hτ
    obtain ⟨τ₀, hτ₀, hstep⟩ := hτ
    rw [pmfFinMap_def, PMF.mem_support_map_iff] at hstep
    obtain ⟨uNext, _, rfl⟩ := hstep
    simpa only [Fin.snoc_apply_zero] using ih τ₀ hτ₀

/-- Every trajectory in the support of `lqTrajPMF mod μ w t` satisfies
$x_{k+1} = Ax_k + Bu_k + w_k$ for all $k : \mathrm{Fin}\, t$. -/
theorem lqTrajPMF_support_step :
    ∀ t : ℕ, ∀ τ ∈ (lqTrajPMF mod μ w t).1.support, ∀ k : Fin t,
      (τ k.succ).1 = eucMulVec mod.A (τ k.castSucc).1 + eucMulVec mod.B (τ k.castSucc).2 + w k := by
  intro t
  induction t with
  | zero => intro _ _ k; exact k.elim0
  | succ t ih =>
    intro τ hτ k
    rw [lqTrajPMF_succ, pmfFinBind_def, PMF.mem_support_bind_iff] at hτ
    obtain ⟨τ₀, hτ₀, hstep⟩ := hτ
    rw [pmfFinMap_def, PMF.mem_support_map_iff] at hstep
    obtain ⟨uNext, _, rfl⟩ := hstep
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
    · have hi := ih τ₀ hτ₀ i
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
      simpa only [Fin.val_castSucc] using hi

end Trajectories

end FinitelySupportedPolicies

/-! ### Closed-loop moment matrices, gain-bound equivalence, and Bellman pair space -/

section MomentsAndGainBound
variable {n m : Type*} [Fintype n] [Fintype m] (mod : LQModel n m)
  (μ : LQFinitelySupportedLaw n m) (w : ℕ → EuclideanSpace ℝ n)

/-- Expected state outer product $\mathbb{E}(x_t x_t^\top) \in \mathbb{S}^n$ at time `t`. -/
noncomputable def lqStateMoment (t : ℕ) : Matrix.SymmFrobenius n :=
  pmfFinExpect (lqTrajPMF mod μ w t) (fun τ ↦ Matrix.SymmFrobenius.outerSelf (τ (Fin.last t)).1)

/-- Definitional formula for `lqStateMoment`. -/
lemma lqStateMoment_def (t : ℕ) :
    lqStateMoment mod μ w t =
      pmfFinExpect (lqTrajPMF mod μ w t)
        (fun τ ↦ Matrix.SymmFrobenius.outerSelf (τ (Fin.last t)).1) := rfl

/-- At `t = 0`, `lqStateMoment mod μ w 0 = 0` since `x₀ = 0`. -/
@[simp] theorem lqStateMoment_zero : lqStateMoment mod μ w 0 = 0 := by
  rw [lqStateMoment_def, lqTrajPMF_zero, pmfFinExpect_map]
  simp [Matrix.SymmFrobenius.outerSelf_zero]

/-- Expected state-input outer product
$\mathbb{E}((x_t, u_t)(x_t, u_t)^\top) \in \mathbb{S}^{n \oplus m}$ at time `t`. -/
noncomputable def lqJointMoment (t : ℕ) : Matrix.SymmFrobenius (n ⊕ m) :=
  pmfFinExpect (lqTrajPMF mod μ w t)
    (fun τ ↦ Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2))

/-- Definitional formula for `lqJointMoment`. -/
lemma lqJointMoment_def (t : ℕ) :
    lqJointMoment mod μ w t =
      pmfFinExpect (lqTrajPMF mod μ w t)
        (fun τ ↦ Matrix.SymmFrobenius.outerSelf
          (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2)) := rfl

/-- Expected transition outer product
$\mathbb{E}((x_t, u_t, x_{t+1})(x_t, u_t, x_{t+1})^\top) \in \mathbb{S}^{(n \oplus m) \oplus n}$
at time `t`. -/
noncomputable def lqStepMoment (t : ℕ) : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  pmfFinExpect (lqTrajPMF mod μ w (t + 1))
    (fun τ ↦ Matrix.SymmFrobenius.outerSelf
      (sumTripleLp (τ (Fin.last t).castSucc).1 (τ (Fin.last t).castSucc).2
        (τ (Fin.last (t + 1))).1))

/-- Definitional formula for `lqStepMoment`. -/
lemma lqStepMoment_def (t : ℕ) :
    lqStepMoment mod μ w t =
      pmfFinExpect (lqTrajPMF mod μ w (t + 1))
        (fun τ ↦ Matrix.SymmFrobenius.outerSelf
          (sumTripleLp (τ (Fin.last t).castSucc).1 (τ (Fin.last t).castSucc).2
            (τ (Fin.last (t + 1))).1)) := rfl

/-- Accumulated transition moment matrix
$Z_T = \sum_{t=0}^{T-1} \mathbb{E}((x_t, u_t, x_{t+1})(x_t, u_t, x_{t+1})^\top)$. -/
noncomputable def lqHistoryZ (T : ℕ) : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  ∑ t ∈ Finset.range T, lqStepMoment mod μ w t

/-- Definitional formula for `lqHistoryZ`. -/
lemma lqHistoryZ_def (T : ℕ) :
    lqHistoryZ mod μ w T = ∑ t ∈ Finset.range T, lqStepMoment mod μ w t := rfl

/-- `lqHistoryZ` vanishes at horizon `T = 0`. -/
@[simp] theorem lqHistoryZ_zero : lqHistoryZ mod μ w 0 = 0 := by simp [lqHistoryZ_def]

/-- One-step recurrence for `lqHistoryZ`. -/
@[simp] theorem lqHistoryZ_succ (T : ℕ) :
    lqHistoryZ mod μ w (T + 1) = lqHistoryZ mod μ w T + lqStepMoment mod μ w T := by
  simp [lqHistoryZ_def, Finset.sum_range_succ]

/-- Expected finite-horizon quadratic cost $\mathbb{E} \sum_{t=0}^{T-1} |(x_t, u_t)|_M^2$. -/
noncomputable def lqAccumCost (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T,
    pmfFinExpect (lqTrajPMF mod μ w t)
      (fun τ ↦ inner ℝ mod.M
        (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2)))

/-- Definitional formula for `lqAccumCost`. -/
lemma lqAccumCost_def (T : ℕ) :
    lqAccumCost mod μ w T =
      ∑ t ∈ Finset.range T,
        pmfFinExpect (lqTrajPMF mod μ w t)
          (fun τ ↦ inner ℝ mod.M
            (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2))) :=
  rfl

/-- `lqAccumCost` vanishes at horizon `T = 0`. -/
@[simp] theorem lqAccumCost_zero : lqAccumCost mod μ w 0 = 0 := by simp [lqAccumCost_def]

/-- Finite-horizon $\ell_2$-gain bound predicate
$\mathbb{E} \sum_{t=0}^{T-1} |(x_t, u_t)|_M^2 \le \gamma^2 \sum_{t=0}^{T-1} |w_t|^2$. -/
def lqGainBound (γ : ℝ) (T : ℕ) : Prop :=
  lqAccumCost mod μ w T ≤ γ ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2

/-- Definitional formula for `lqGainBound`. -/
lemma lqGainBound_def (γ : ℝ) (T : ℕ) :
    lqGainBound mod μ w γ T =
      (lqAccumCost mod μ w T ≤ γ ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2) := rfl

/-- Characterization of `lqGainBound`. -/
@[simp, grind =] lemma lqGainBound_iff (γ : ℝ) (T : ℕ) :
    lqGainBound mod μ w γ T ↔
      lqAccumCost mod μ w T ≤ γ ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2 := .rfl

/-- Expresses `lqAccumCost mod μ w T` as
`∑ t ∈ Finset.range T, inner ℝ mod.M (lqJointMoment mod μ w t)`. -/
theorem lqAccumCost_eq_sum_inner_lqJointMoment (T : ℕ) :
    lqAccumCost mod μ w T = ∑ t ∈ Finset.range T, inner ℝ mod.M (lqJointMoment mod μ w t) := by
  rw [lqAccumCost_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [lqJointMoment_def, inner_pmfFinExpect_right]

/-- One-step recurrence for `lqAccumCost`. -/
@[simp] theorem lqAccumCost_succ (T : ℕ) :
    lqAccumCost mod μ w (T + 1) =
      lqAccumCost mod μ w T + inner ℝ mod.M (lqJointMoment mod μ w T) := by
  rw [lqAccumCost_eq_sum_inner_lqJointMoment, lqAccumCost_eq_sum_inner_lqJointMoment,
    Finset.sum_range_succ]

/-- Expresses `lqAccumCost mod μ w T` as a single expectation over the horizon-`T` trajectory. -/
theorem lqAccumCost_eq_finExpect_sum (T : ℕ) :
    lqAccumCost mod μ w T =
      pmfFinExpect (lqTrajPMF mod μ w T)
        (fun τ ↦ ∑ t : Fin T, inner ℝ mod.M
          (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ t.castSucc).1 (τ t.castSucc).2))) := by
  rw [lqAccumCost_def, pmfFinExpect_sum]
  have hterm : ∀ t : Fin T,
      pmfFinExpect (lqTrajPMF mod μ w T)
        (fun τ ↦ inner ℝ mod.M
          (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ t.castSucc).1 (τ t.castSucc).2))) =
      pmfFinExpect (lqTrajPMF mod μ w t.1)
        (fun τ ↦ inner ℝ mod.M
          (Matrix.SymmFrobenius.outerSelf
            (sumPairLp (τ (Fin.last t.1)).1 (τ (Fin.last t.1)).2))) := by
    intro t
    have hcast := pmfFinExpect_lqTrajPMF_castLE mod μ w (Nat.le_of_lt t.2)
      (fun τ ↦ inner ℝ mod.M
        (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t.1)).1 (τ (Fin.last t.1)).2)))
    dsimp only at hcast
    have hlast : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt t.2)) (Fin.last t.1) = t.castSucc :=
      Fin.ext rfl
    rw [hlast] at hcast
    exact hcast
  simp_rw [hterm]
  exact (Fin.sum_univ_eq_sum_range (fun t ↦ pmfFinExpect (lqTrajPMF mod μ w t)
    (fun τ ↦ inner ℝ mod.M
      (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2))))
    T).symm

/-- `lqStateMoment mod μ w t` belongs to `ProperCone.psdCone n`. -/
theorem lqStateMoment_mem_psdCone (t : ℕ) : lqStateMoment mod μ w t ∈ ProperCone.psdCone n :=
  pmfFinExpect_mem_cone (ProperCone.psdCone n) _ fun _ _ ↦ ProperCone.outerSelf_mem_psdCone _

/-- `lqJointMoment mod μ w t` belongs to `ProperCone.psdCone (n ⊕ m)`. -/
theorem lqJointMoment_mem_psdCone (t : ℕ) :
    lqJointMoment mod μ w t ∈ ProperCone.psdCone (n ⊕ m) :=
  pmfFinExpect_mem_cone (ProperCone.psdCone (n ⊕ m)) _ fun _ _ ↦ ProperCone.outerSelf_mem_psdCone _

/-- `lqStepMoment mod μ w t` belongs to `ProperCone.psdCone ((n ⊕ m) ⊕ n)`. -/
theorem lqStepMoment_mem_psdCone (t : ℕ) :
    lqStepMoment mod μ w t ∈ ProperCone.psdCone ((n ⊕ m) ⊕ n) :=
  pmfFinExpect_mem_cone (ProperCone.psdCone ((n ⊕ m) ⊕ n)) _
    fun _ _ ↦ ProperCone.outerSelf_mem_psdCone _

/-- `lqHistoryZ mod μ w T` belongs to `ProperCone.psdCone ((n ⊕ m) ⊕ n)`. -/
theorem lqHistoryZ_mem_psdCone (T : ℕ) :
    lqHistoryZ mod μ w T ∈ ProperCone.psdCone ((n ⊕ m) ⊕ n) := by
  induction T with
  | zero => rw [lqHistoryZ_zero]; exact (ProperCone.psdCone ((n ⊕ m) ⊕ n)).zero_mem
  | succ T ih =>
    rw [lqHistoryZ_succ]
    exact (ProperCone.psdCone ((n ⊕ m) ⊕ n)).add_mem ih (lqStepMoment_mem_psdCone mod μ w T)

private lemma pmfFinExpect_congr_support {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : { p : PMF α // p.support.Finite }) {f g : α → F} (h : ∀ a ∈ p.1.support, f a = g a) :
    pmfFinExpect p f = pmfFinExpect p g := by
  rw [pmfFinExpect_def, pmfFinExpect_def]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [h a (p.2.mem_toFinset.mp ha)]

private lemma toMatrix_pmfFinExpect {α q : Type*} (p : { p : PMF α // p.support.Finite })
    (f : α → Matrix.SymmFrobenius q) (i j : q) :
    (pmfFinExpect p f).toMatrix i j = pmfFinExpect p (fun a ↦ (f a).toMatrix i j) := by
  simp only [pmfFinExpect_def, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]

/-- Top-left `(n × n)` block of `lqJointMoment mod μ w t` equals `lqStateMoment mod μ w t`. -/
theorem toMatrix_lqJointMoment_inl_inl (t : ℕ) (i j : n) :
    (lqJointMoment mod μ w t).toMatrix (.inl i) (.inl j) =
      (lqStateMoment mod μ w t).toMatrix i j := by
  rw [lqJointMoment_def, lqStateMoment_def, toMatrix_pmfFinExpect, toMatrix_pmfFinExpect]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl]

/-- Top-left `((n ⊕ m) × (n ⊕ m))` block of `lqStepMoment mod μ w t` equals
`lqJointMoment mod μ w t`. -/
theorem toMatrix_lqStepMoment_inl_inl (t : ℕ) (a b : n ⊕ m) :
    (lqStepMoment mod μ w t).toMatrix (.inl a) (.inl b) =
      (lqJointMoment mod μ w t).toMatrix a b := by
  have hcongr : pmfFinExpect (lqTrajPMF mod μ w (t + 1)) (fun τ ↦ (Matrix.SymmFrobenius.outerSelf
      (sumTripleLp (τ (Fin.last t).castSucc).1 (τ (Fin.last t).castSucc).2
        (τ (Fin.last (t + 1))).1)).toMatrix (.inl a) (.inl b)) =
      pmfFinExpect (lqTrajPMF mod μ w (t + 1)) (fun τ ↦ (Matrix.SymmFrobenius.outerSelf
        (sumPairLp ((Fin.init τ) (Fin.last t)).1 ((Fin.init τ) (Fin.last t)).2)).toMatrix a b) :=
    pmfFinExpect_congr_support _ fun τ _ ↦ by
      simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumTripleLp_def,
        sumPairLp_apply_inl, Fin.init_def]
  have hinit : pmfFinMap Fin.init (lqTrajPMF mod μ w (t + 1)) = lqTrajPMF mod μ w t :=
    Subtype.ext (lqTrajPMF_map_init mod μ w t)
  rw [lqStepMoment_def, lqJointMoment_def, toMatrix_pmfFinExpect, toMatrix_pmfFinExpect,
    hcongr, ← hinit, pmfFinExpect_map]

/-- Bottom-right `(n × n)` block of `lqStepMoment mod μ w t` equals
`lqStateMoment mod μ w (t + 1)`. -/
theorem toMatrix_lqStepMoment_inr_inr (t : ℕ) (i j : n) :
    (lqStepMoment mod μ w t).toMatrix (.inr i) (.inr j) =
      (lqStateMoment mod μ w (t + 1)).toMatrix i j := by
  rw [lqStepMoment_def, lqStateMoment_def, toMatrix_pmfFinExpect, toMatrix_pmfFinExpect]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumTripleLp_apply_inr]

/-- Expresses `lqStepMoment mod μ w t` as an expectation under `lqTrajPMF mod μ w t`. -/
theorem lqStepMoment_eq_pmfFinExpect_prev (t : ℕ) :
    lqStepMoment mod μ w t =
      pmfFinExpect (lqTrajPMF mod μ w t)
        (fun τ ↦ Matrix.SymmFrobenius.outerSelf (sumTripleLp (τ (Fin.last t)).1
          (τ (Fin.last t)).2
          (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + w t))) := by
  rw [lqStepMoment_def]
  have hcongr : pmfFinExpect (lqTrajPMF mod μ w (t + 1))
      (fun τ ↦ Matrix.SymmFrobenius.outerSelf (sumTripleLp (τ (Fin.last t).castSucc).1
        (τ (Fin.last t).castSucc).2 (τ (Fin.last (t + 1))).1)) =
      pmfFinExpect (lqTrajPMF mod μ w (t + 1))
        (fun τ ↦ Matrix.SymmFrobenius.outerSelf (sumTripleLp ((Fin.init τ) (Fin.last t)).1
          ((Fin.init τ) (Fin.last t)).2
          (eucMulVec mod.A ((Fin.init τ) (Fin.last t)).1 +
            eucMulVec mod.B ((Fin.init τ) (Fin.last t)).2 + w t))) := by
    refine pmfFinExpect_congr_support (lqTrajPMF mod μ w (t + 1)) fun τ hτ ↦ ?_
    have hdyn := lqTrajPMF_support_step mod μ w (t + 1) τ hτ (Fin.last t)
    simp only [Fin.succ_last, Fin.val_last] at hdyn
    rw [hdyn]; rfl
  have hinit : pmfFinMap Fin.init (lqTrajPMF mod μ w (t + 1)) = lqTrajPMF mod μ w t :=
    Subtype.ext (lqTrajPMF_map_init mod μ w t)
  rw [hcongr, ← hinit, pmfFinExpect_map]

/-- One-step quadratic pairing identity:
`⟪lqCostMatrix mod γ, lqStepMoment mod μ w t⟫ = ⟪M, lqJointMoment mod μ w t⟫ - γ^2 ‖w t‖^2`. -/
theorem inner_lqCostMatrix_lqStepMoment (γ : ℝ) (t : ℕ) :
    inner ℝ (lqCostMatrix mod γ) (lqStepMoment mod μ w t) =
      inner ℝ mod.M (lqJointMoment mod μ w t) - γ ^ 2 * ‖w t‖ ^ 2 := by
  rw [lqStepMoment_def, inner_pmfFinExpect_right]
  have hcongr : pmfFinExpect (lqTrajPMF mod μ w (t + 1))
      (fun τ ↦ inner ℝ (lqCostMatrix mod γ)
        (Matrix.SymmFrobenius.outerSelf (sumTripleLp (τ (Fin.last t).castSucc).1
          (τ (Fin.last t).castSucc).2 (τ (Fin.last (t + 1))).1))) =
      pmfFinExpect (lqTrajPMF mod μ w (t + 1))
        (fun τ ↦ inner ℝ mod.M
          (Matrix.SymmFrobenius.outerSelf
            (sumPairLp ((Fin.init τ) (Fin.last t)).1 ((Fin.init τ) (Fin.last t)).2)) +
          (-(γ ^ 2 * ‖w t‖ ^ 2))) := by
    refine pmfFinExpect_congr_support (lqTrajPMF mod μ w (t + 1)) fun τ hτ ↦ ?_
    rw [inner_lqCostMatrix_outerSelf]
    have hdyn := lqTrajPMF_support_step mod μ w (t + 1) τ hτ (Fin.last t)
    simp only [Fin.succ_last, Fin.val_last] at hdyn
    have hres : eucMulVec mod.A (τ (Fin.last t).castSucc).1 +
        eucMulVec mod.B (τ (Fin.last t).castSucc).2 - (τ (Fin.last (t + 1))).1 = -w t := by
      rw [hdyn]; abel
    rw [hres, norm_neg, sub_eq_add_neg]; rfl
  have hinit : pmfFinMap Fin.init (lqTrajPMF mod μ w (t + 1)) = lqTrajPMF mod μ w t :=
    Subtype.ext (lqTrajPMF_map_init mod μ w t)
  have hmap := pmfFinExpect_map Fin.init (lqTrajPMF mod μ w (t + 1))
    (fun τ ↦ inner ℝ mod.M
      (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last t)).1 (τ (Fin.last t)).2)))
  rw [hinit] at hmap
  rw [hcongr, pmfFinExpect_add, pmfFinExpect_const, ← hmap, lqJointMoment_def,
    inner_pmfFinExpect_right, sub_eq_add_neg]

/-- Exact horizon-`T` gain-bound identity:
`lqAccumCost mod μ w T - γ^2 * ∑ t ∈ Finset.range T, ‖w t‖^2 = ⟪lqCostMatrix mod γ, Z_T⟫`. -/
theorem lqAccumCost_sub_gain_eq_inner_lqCostMatrix (γ : ℝ) (T : ℕ) :
    lqAccumCost mod μ w T - γ ^ 2 * ∑ t ∈ Finset.range T, ‖w t‖ ^ 2 =
      inner ℝ (lqCostMatrix mod γ) (lqHistoryZ mod μ w T) := by
  rw [lqAccumCost_eq_sum_inner_lqJointMoment, Finset.mul_sum, ← Finset.sum_sub_distrib,
    lqHistoryZ_def, inner_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (inner_lqCostMatrix_lqStepMoment mod μ w γ t).symm

/-- Exact equivalence between `lqGainBound mod μ w γ T` and
`⟪lqCostMatrix mod γ, lqHistoryZ mod μ w T⟫ ≤ 0`. -/
theorem lqGainBound_iff_inner_lqCostMatrix_nonpos (γ : ℝ) (T : ℕ) :
    lqGainBound mod μ w γ T ↔ inner ℝ (lqCostMatrix mod γ) (lqHistoryZ mod μ w T) ≤ 0 := by
  rw [lqGainBound_iff, ← sub_nonpos, lqAccumCost_sub_gain_eq_inner_lqCostMatrix]

end MomentsAndGainBound

section BellmanPair

/-- Hilbert product space `WithLp 2 (SymmFrobenius ((n ⊕ m) ⊕ n) × SymmFrobenius (n ⊕ m))`
hosting `(S, Q)` pairs in the linear-quadratic conic Bellman equation. -/
abbrev LQBellmanPair (n m : Type*) : Type _ :=
  WithLp 2 (Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) × Matrix.SymmFrobenius (n ⊕ m))

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Canonical embedding of `(lqCostMatrix mod γ, 0)` into `LQBellmanPair n m`. -/
noncomputable def lqModelBellmanPair (mod : LQModel n m) (γ : ℝ) : LQBellmanPair n m :=
  WithLp.toLp 2 (lqCostMatrix mod γ, 0)

/-- Definitional formula for `lqModelBellmanPair`. -/
lemma lqModelBellmanPair_def (mod : LQModel n m) (γ : ℝ) :
    lqModelBellmanPair mod γ = WithLp.toLp 2 (lqCostMatrix mod γ, 0) := rfl

/-- First projection of `lqModelBellmanPair mod γ` equals `lqCostMatrix mod γ`. -/
@[simp, grind =] lemma fst_lqModelBellmanPair (mod : LQModel n m) (γ : ℝ) :
    (lqModelBellmanPair mod γ).fst = lqCostMatrix mod γ := rfl

/-- Second projection of `lqModelBellmanPair mod γ` equals `0`. -/
@[simp, grind =] lemma snd_lqModelBellmanPair (mod : LQModel n m) (γ : ℝ) :
    (lqModelBellmanPair mod γ).snd = 0 := rfl

/-- Bellman pairing of `(S, Q) : LQBellmanPair n m` with `(Z, (x, u)(x, u)ᵀ)` equals
`⟪S, Z⟫ + ⟪Q, outerSelf (sumPairLp x u)⟫`. -/
theorem inner_lqBellmanPair_obs (p : LQBellmanPair n m)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    inner ℝ p (WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) =
      inner ℝ p.fst Z + inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
  simp [WithLp.prod_inner_apply]

end BellmanPair

/-! ### Concrete non-degenerate `Fin 2` witnesses -/

section ConcreteWitness

/-- Joint identity stage-cost matrix `I₄` on `(Fin 2) ⊕ (Fin 2)` for the `Fin 2` witness. -/
noncomputable def witnessIdentityCostFin2 : Matrix.SymmFrobenius ((Fin 2) ⊕ (Fin 2)) :=
  Matrix.SymmFrobenius.symmSingle (.inl 0) (.inl 0) +
    Matrix.SymmFrobenius.symmSingle (.inl 1) (.inl 1) +
    Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0) +
    Matrix.SymmFrobenius.symmSingle (.inr 1) (.inr 1)

/-- Concrete non-degenerate `Fin 2` linear-quadratic model with off-diagonal state shift `A`,
identity input matrix `B = I₂`, and positive definite joint quadratic cost `M = I₄`. -/
noncomputable def witnessLQModelFin2 : LQModel (Fin 2) (Fin 2) where
  A := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
  B := Matrix.of fun i j ↦ if i = j then 1 else 0
  M := witnessIdentityCostFin2

/-- Concrete causal feedback policy `u_t = -A x_t` for `witnessLQModelFin2`. -/
noncomputable def witnessLQPolicyFin2 : LQFinitelySupportedLaw (Fin 2) (Fin 2)
  | t, hist =>
    let u : EuclideanSpace ℝ (Fin 2) := -(eucMulVec witnessLQModelFin2.A (hist (Fin.last t)))
    ⟨PMF.pure u, by rw [PMF.support_pure]; exact Set.finite_singleton u⟩

/-- Concrete disturbance sequence with `w 0 = !₂[1, 1]` and `w t = 0` for `t > 0`. -/
noncomputable def witnessDisturbFin2 (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then !₂[1, 1] else 0

private lemma inner_witnessIdentityCostFin2 (x u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ witnessIdentityCostFin2 (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) =
      ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
  simp only [witnessIdentityCostFin2, inner_add_left,
    Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inl, sumPairLp_apply_inr,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

/-- Non-degenerate `Fin 2` verification of `inner_lqCostMatrix_outerSelf`,
`exists_probMeasure_mean_norm_sq`, and both the satisfied (`γ = 2`) and violated (`γ = 1`) cases
of `lqGainBound_iff_inner_lqCostMatrix_nonpos`. -/
theorem witnessLQModelFin2_checks :
    (inner ℝ (lqCostMatrix witnessLQModelFin2 2)
        (Matrix.SymmFrobenius.outerSelf
          (sumTripleLp !₂[0, 2] !₂[1, -1] !₂[2, 0])) = 2) ∧
    (∃ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
      HasFiniteSecondMoment P ∧ probMean P = !₂[1, 0] ∧
        ∫ v, ‖v‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ (Fin 2))) = 5) ∧
    (lqGainBound witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 2 2 ∧
      inner ℝ (lqCostMatrix witnessLQModelFin2 2)
        (lqHistoryZ witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 2) ≤ 0) ∧
    (¬ lqGainBound witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 1 2 ∧
      0 < inner ℝ (lqCostMatrix witnessLQModelFin2 1)
        (lqHistoryZ witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 2)) := by
  have h1 : inner ℝ (lqCostMatrix witnessLQModelFin2 2)
      (Matrix.SymmFrobenius.outerSelf
        (sumTripleLp !₂[0, 2] !₂[1, -1] !₂[2, 0])) = 2 := by
    rw [inner_lqCostMatrix_outerSelf]
    change inner ℝ witnessIdentityCostFin2
      (Matrix.SymmFrobenius.outerSelf (sumPairLp !₂[0, 2] !₂[1, -1])) -
      2 ^ 2 * ‖eucMulVec witnessLQModelFin2.A !₂[0, 2] +
        eucMulVec witnessLQModelFin2.B !₂[1, -1] - !₂[2, 0]‖ ^ 2 = 2
    rw [inner_witnessIdentityCostFin2]
    have hnormx : ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    have hnormu : ‖(!₂[1, -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    have hres : ‖eucMulVec witnessLQModelFin2.A !₂[0, 2] +
        eucMulVec witnessLQModelFin2.B !₂[1, -1] - !₂[2, 0]‖ ^ 2 = 1 := by
      have hvec : eucMulVec witnessLQModelFin2.A !₂[0, 2] +
          eucMulVec witnessLQModelFin2.B !₂[1, -1] - !₂[2, 0] = !₂[0, -1] := by
        ext i; fin_cases i <;>
          simp [eucMulVec_apply, witnessLQModelFin2, Matrix.mulVec, dotProduct]
        norm_num
      rw [hvec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hnormx, hnormu, hres]; norm_num
  have h2 : ∃ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
      HasFiniteSecondMoment P ∧ probMean P = !₂[1, 0] ∧
        ∫ v, ‖v‖ ^ 2 ∂(P : Measure (EuclideanSpace ℝ (Fin 2))) = 5 := by
    refine exists_probMeasure_mean_norm_sq !₂[1, 0] ?_
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hcost :
      lqAccumCost witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 2 = 9 / 4 := by
    rw [lqAccumCost_def, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : pmfFinExpect (lqTrajPMF witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 0)
        (fun τ ↦ inner ℝ witnessLQModelFin2.M
          (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last 0)).1 (τ (Fin.last 0)).2))) =
        0 := by
      rw [lqTrajPMF_zero, pmfFinExpect_map]
      simp [witnessLQPolicyFin2, witnessLQModelFin2]
    have h1step :
        pmfFinExpect (lqTrajPMF witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 1)
          (fun τ ↦ inner ℝ witnessLQModelFin2.M
            (Matrix.SymmFrobenius.outerSelf (sumPairLp (τ (Fin.last 1)).1 (τ (Fin.last 1)).2))) =
          9 / 4 := by
      rw [lqTrajPMF_succ, pmfFinExpect_bind]
      simp_rw [pmfFinExpect_map]
      rw [lqTrajPMF_zero, pmfFinExpect_map]
      have hx1 : eucMulVec witnessLQModelFin2.A 0 +
          eucMulVec witnessLQModelFin2.B
            (-(eucMulVec witnessLQModelFin2.A 0)) + witnessDisturbFin2 0 = !₂[1, 1] := by
        ext i; fin_cases i <;> simp [witnessDisturbFin2]
      have hu1 : -(eucMulVec witnessLQModelFin2.A !₂[1, 1]) = !₂[-1 / 2, 0] := by
        ext i; fin_cases i <;>
          simp [eucMulVec_apply, witnessLQModelFin2, Matrix.mulVec, dotProduct]
        norm_num
      simp only [witnessLQPolicyFin2, pmfFinExpect_pure, Fin.snoc_last]
      rw [hx1, hu1]
      change inner ℝ witnessIdentityCostFin2 (Matrix.SymmFrobenius.outerSelf
        (sumPairLp !₂[1, 1] !₂[-1 / 2, 0])) = 9 / 4
      rw [inner_witnessIdentityCostFin2]
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [h0, h1step, zero_add]
  have hwsum : ∑ t ∈ Finset.range 2, ‖witnessDisturbFin2 t‖ ^ 2 = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [witnessDisturbFin2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hgain2 : lqGainBound witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 2 2 := by
    rw [lqGainBound_iff, hcost, hwsum]; norm_num
  have hnot1 : ¬ lqGainBound witnessLQModelFin2 witnessLQPolicyFin2 witnessDisturbFin2 1 2 := by
    rw [lqGainBound_iff, hcost, hwsum]; norm_num
  refine ⟨h1, h2, ⟨hgain2, (lqGainBound_iff_inner_lqCostMatrix_nonpos _ _ _ 2 2).mp hgain2⟩,
    ⟨hnot1, ?_⟩⟩
  rw [lqGainBound_iff_inner_lqCostMatrix_nonpos] at hnot1
  exact lt_of_not_ge hnot1

end ConcreteWitness

end Papers.arxiv_2511_22758
