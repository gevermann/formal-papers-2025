module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2504_02986.DirectSearch
public import Papers.arxiv_2504_02986.DistanceFormulation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Regression Models, QCQP Search Subproblems, and Quadratic DMS

This module formalizes under standard Lean axioms the symmetric quadratic regression models,
second-order Taylor and gradient calculus, least-squares fitting residual, quadratically constrained
quadratic search subproblems and Remark 6.2 non-quadraticity of composed scalarizations (Section
6.3.1), and the combinatorics of the quadratic DMS search strategy (Section 7.1) from Le Digabel,
Lesage-Landry, Salomon, and Tribes, `arXiv:2504.02986v1`.

## Main declarations

- **Quadratic regression model and QCQP subproblem**:
  `quadParamCount`, `two_mul_quadParamCount`, `one_le_quadParamCount`, `quadParamCount_eq_decomp`,
  `QuadraticModel`, `QuadraticModel.const`, `QuadraticModel.affine`, `exampleQuadModel2`,
  `QuadraticModel.eval`, `QuadraticModel.gradAt`, `QuadraticModel.eval_add`,
  `QuadraticModel.hasFDerivAt`, `QuadraticModel.hasGradientAt`, `quadLeastSquaresResidual`,
  `quadLeastSquaresResidual_eq_zero_iff`, `quadSampleRegion`, `quadSearchSubproblemFeasible`,
  `not_exists_quadraticModel_comp_distFormulationPhi`,
  `not_exists_quadraticModel_comp_domMovePhi`.
- **Quadratic DMS search strategy**:
  `quadDmsLevelSubsets`, `quadDmsMaxObj`, `quadDmsSubproblemCount`, `quadDmsTotalSubproblemCount`,
  `quadDmsSubproblemCount_small`.

## Source correspondence

- Section 6.3.1 (lines 847–892, Remarks 6.1–6.2): `quadParamCount`, `QuadraticModel`,
  `QuadraticModel.eval`, `QuadraticModel.gradAt`, `quadLeastSquaresResidual`, `quadSampleRegion`,
  `quadSearchSubproblemFeasible`, `not_exists_quadraticModel_comp_distFormulationPhi`,
  `not_exists_quadraticModel_comp_domMovePhi`.
- Section 7.1 (Algorithm 6, lines 1005–1045):
  `quadDmsLevelSubsets`, `quadDmsMaxObj`, `quadDmsSubproblemCount`, `quadDmsTotalSubproblemCount`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02986

/-! ### Quadratic regression model and QCQP search subproblem -/

section QuadraticRegression

/-- Number of unknown scalar parameters `p = (n + 1)(n + 2) / 2` in an `n`-dimensional symmetric
quadratic regression model `(α₀, g, H)`. -/
@[expose, nolint defsWithUnderscore]
def quadParamCount (n : ℕ) : ℕ := (n + 1) * (n + 2) / 2

/-- Definitional unfolding of `quadParamCount`. -/
theorem quadParamCount_def (n : ℕ) : quadParamCount n = (n + 1) * (n + 2) / 2 := rfl

/-- At `n = 0`, `quadParamCount 0 = 1`. -/
@[simp, grind =]
theorem quadParamCount_zero : quadParamCount 0 = 1 := rfl

/-- Exact divisibility identity `2 * quadParamCount n = (n + 1) * (n + 2)`. -/
theorem two_mul_quadParamCount (n : ℕ) : 2 * quadParamCount n = (n + 1) * (n + 2) := by
  rw [quadParamCount_def]
  have heven : Even ((n + 1) * (n + 2)) := by
    simpa [Nat.add_assoc] using Nat.even_mul_succ_self (n + 1)
  obtain ⟨k, hk⟩ := heven
  omega

/-- Every quadratic model has at least `1` parameter (`1 ≤ quadParamCount n`). -/
theorem one_le_quadParamCount (n : ℕ) : 1 ≤ quadParamCount n := by
  have h := two_mul_quadParamCount n
  have hpos : 2 ≤ (n + 1) * (n + 2) := by nlinarith
  omega

/-- Recurrence `quadParamCount (n + 1) = quadParamCount n + (n + 2)`. -/
theorem quadParamCount_succ (n : ℕ) : quadParamCount (n + 1) = quadParamCount n + (n + 2) := by
  have h1 := two_mul_quadParamCount n
  have h2 := two_mul_quadParamCount (n + 1)
  linarith

/-- Parameter-count decomposition into `1` constant, `n` gradient entries, and `n * (n + 1) / 2`
upper-triangular symmetric Hessian entries. -/
theorem quadParamCount_eq_decomp (n : ℕ) :
    quadParamCount n = 1 + n + n * (n + 1) / 2 := by
  have h1 := two_mul_quadParamCount n
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have hkdiv : n * (n + 1) / 2 = k := by omega
  rw [hkdiv]
  linarith

/-- Symmetric quadratic regression model `Q(x) = α₀ + ⟪g, x⟫ + (1/2) xᵀ H x` on
`EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure QuadraticModel (n : ℕ) where
  /-- Constant intercept `α₀ ∈ ℝ`. -/
  alpha0 : ℝ
  /-- Linear gradient vector `g ∈ ℝⁿ` at `0`. -/
  grad : EuclideanSpace ℝ (Fin n)
  /-- Symmetric Hessian matrix `H ∈ ℝ^{n × n}`. -/
  hess : Matrix (Fin n) (Fin n) ℝ
  /-- Symmetry proof `Hᵀ = H`. -/
  hess_symm : hess.IsSymm

attribute [nolint defsWithUnderscore]
  QuadraticModel.alpha0 QuadraticModel.grad QuadraticModel.hess

namespace QuadraticModel

variable {n : ℕ}

/-- Constant quadratic model with value `c`, zero gradient, and zero Hessian. -/
@[nolint defsWithUnderscore]
def const (n : ℕ) (c : ℝ) : QuadraticModel n where
  alpha0 := c
  grad := 0
  hess := 0
  hess_symm := Matrix.isSymm_zero

/-- Affine model `c + ⟪g, x⟫` with zero Hessian. -/
@[nolint defsWithUnderscore]
def affine (c : ℝ) (g : EuclideanSpace ℝ (Fin n)) : QuadraticModel n where
  alpha0 := c
  grad := g
  hess := 0
  hess_symm := Matrix.isSymm_zero

/-- Evaluation `Q(x) = α₀ + inner ℝ g x + (1/2) (x ⬝ᵥ H *ᵥ x)` of a `QuadraticModel`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eval (Q : QuadraticModel n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Q.alpha0 + inner ℝ Q.grad x + (1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ Q.hess.mulVec (WithLp.ofLp x))

/-- Definitional unfolding of `QuadraticModel.eval`. -/
theorem eval_def (Q : QuadraticModel n) (x : EuclideanSpace ℝ (Fin n)) :
    Q.eval x = Q.alpha0 + inner ℝ Q.grad x +
      (1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ Q.hess.mulVec (WithLp.ofLp x)) := rfl

/-- At `0`, `Q.eval 0 = Q.alpha0`. -/
@[simp, grind =]
theorem eval_zero (Q : QuadraticModel n) : Q.eval 0 = Q.alpha0 := by
  rw [Q.eval_def]
  simp

/-- Evaluation of `QuadraticModel.const`. -/
@[simp, grind =]
theorem eval_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (const n c).eval x = c := by
  simp [const, eval_def]

/-- Gradient vector `∇Q(x) = g + H x` of `Q` at `x ∈ EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def gradAt (Q : QuadraticModel n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Q.grad + WithLp.toLp 2 (Q.hess.mulVec (WithLp.ofLp x))

/-- Definitional unfolding of `QuadraticModel.gradAt`. -/
theorem gradAt_def (Q : QuadraticModel n) (x : EuclideanSpace ℝ (Fin n)) :
    Q.gradAt x = Q.grad + WithLp.toLp 2 (Q.hess.mulVec (WithLp.ofLp x)) := rfl

/-- At `0`, `Q.gradAt 0 = Q.grad`. -/
@[simp, grind =]
theorem gradAt_zero (Q : QuadraticModel n) : Q.gradAt 0 = Q.grad := by
  simp [gradAt_def]

/-- Exact second-order Taylor expansion `Q(x + d) = Q(x) + inner ℝ (∇Q(x)) d + (1/2) dᵀ H d`. -/
theorem eval_add (Q : QuadraticModel n) (x d : EuclideanSpace ℝ (Fin n)) :
    Q.eval (x + d) = Q.eval x + inner ℝ (Q.gradAt x) d +
      (1 / 2 : ℝ) * (WithLp.ofLp d ⬝ᵥ Q.hess.mulVec (WithLp.ofLp d)) := by
  have hsymm : WithLp.ofLp x ⬝ᵥ Q.hess.mulVec (WithLp.ofLp d) =
      WithLp.ofLp d ⬝ᵥ Q.hess.mulVec (WithLp.ofLp x) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, Q.hess_symm.eq]
  have hinner_hx : inner ℝ (WithLp.toLp 2 (Q.hess.mulVec (WithLp.ofLp x))) d =
      WithLp.ofLp d ⬝ᵥ Q.hess.mulVec (WithLp.ofLp x) := by
    rw [PiLp.inner_apply, dotProduct_comm]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp only [eval_def, gradAt_def, inner_add_left, inner_add_right, hinner_hx, WithLp.ofLp_add,
    Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsymm]
  ring

private lemma abs_dotProduct_hess_mulVec_le (Q : QuadraticModel n)
    (d : EuclideanSpace ℝ (Fin n)) :
    |WithLp.ofLp d ⬝ᵥ Q.hess.mulVec (WithLp.ofLp d)| ≤
      (∑ i : Fin n, ∑ j : Fin n, |Q.hess i j|) * ‖d‖ ^ 2 := by
  have hcoord : ∀ i : Fin n, |WithLp.ofLp d i| ≤ ‖d‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d i
  have hexpand : WithLp.ofLp d ⬝ᵥ Q.hess.mulVec (WithLp.ofLp d) =
      ∑ i : Fin n, ∑ j : Fin n, WithLp.ofLp d i * (Q.hess i j * WithLp.ofLp d j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexpand, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 := hcoord i
  have h2 := hcoord j
  have hmul : |WithLp.ofLp d i| * (|Q.hess i j| * |WithLp.ofLp d j|) ≤
      ‖d‖ * (|Q.hess i j| * ‖d‖) :=
    mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg d)
  exact hmul.trans_eq (by ring)

/-- Every `QuadraticModel` has Fréchet derivative `InnerProductSpace.toDual ℝ _ (Q.gradAt x)` at
every `x`. -/
theorem hasFDerivAt (Q : QuadraticModel n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt Q.eval (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Q.gradAt x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |Q.hess i j|
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with d hd
  have hd_norm : ‖d‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hd
  have hrem : Q.eval (x + d) - Q.eval x -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Q.gradAt x)) d =
      (1 / 2 : ℝ) * (WithLp.ofLp d ⬝ᵥ Q.hess.mulVec (WithLp.ofLp d)) := by
    rw [eval_add, InnerProductSpace.toDual_apply_apply]; ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |WithLp.ofLp d ⬝ᵥ Q.hess.mulVec (WithLp.ofLp d)|
      ≤ C * ‖d‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (abs_dotProduct_hess_mulVec_le Q d)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        simpa only [C, mul_assoc] using h
    _ ≤ (C + 1) * ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖d‖]
    _ = ((C + 1) * ‖d‖) * ‖d‖ := by ring
    _ ≤ ((C + 1) * δ) * ‖d‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd_norm.le (by linarith)) (norm_nonneg d)
    _ = ε * ‖d‖ := by
        have hCp1 : C + 1 ≠ 0 := by linarith
        dsimp only [δ]
        field_simp

/-- Every `QuadraticModel` has gradient `Q.gradAt x` at `x`. -/
theorem hasGradientAt (Q : QuadraticModel n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt Q.eval (Q.gradAt x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (Q.hasFDerivAt x)

/-- Differentiability of `QuadraticModel.eval` across `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable (Q : QuadraticModel n) : Differentiable ℝ Q.eval :=
  fun x ↦ (Q.hasFDerivAt x).differentiableAt

/-- Continuity of `QuadraticModel.eval`. -/
theorem continuous (Q : QuadraticModel n) : Continuous Q.eval :=
  Q.differentiable.continuous

end QuadraticModel

/-- Concrete non-degenerate two-dimensional `QuadraticModel` with nonzero intercept `3`, gradient
`(1, -2)`, and symmetric off-diagonal Hessian `Matrix.of ![![4, 1], ![1, 2]]`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleQuadModel2 : QuadraticModel 2 where
  alpha0 := 3
  grad := WithLp.toLp 2 ![1, -2]
  hess := Matrix.of ![![4, 1], ![1, 2]]
  hess_symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Verification of `exampleQuadModel2` at `(1, 2) ∈ ℝ²`: `Q(1, 2) = 8` and `∇Q(1, 2) = (7, 3)`. -/
theorem exampleQuadModel2_eval_and_gradAt :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    exampleQuadModel2.eval x = 8 ∧
      exampleQuadModel2.gradAt x = WithLp.toLp 2 ![7, 3] := by
  intro x
  constructor
  · simp [exampleQuadModel2, QuadraticModel.eval_def, x, Fin.sum_univ_two, PiLp.inner_apply,
      dotProduct, Matrix.mulVec]
    norm_num
  · ext i
    fin_cases i <;>
      (simp [exampleQuadModel2, QuadraticModel.gradAt_def, x]; norm_num)

/-- Squared `ℓ₂` least-squares regression residual `∑_k (Q(x^k) - y^k)²` over `q` sample points. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadLeastSquaresResidual {n q : ℕ} (Q : QuadraticModel n)
    (sample : Fin q → EuclideanSpace ℝ (Fin n)) (vals : Fin q → ℝ) : ℝ :=
  ∑ k : Fin q, (Q.eval (sample k) - vals k) ^ 2

/-- Definitional unfolding of `quadLeastSquaresResidual`. -/
theorem quadLeastSquaresResidual_def {n q : ℕ} (Q : QuadraticModel n)
    (sample : Fin q → EuclideanSpace ℝ (Fin n)) (vals : Fin q → ℝ) :
    quadLeastSquaresResidual Q sample vals = ∑ k : Fin q, (Q.eval (sample k) - vals k) ^ 2 := rfl

/-- Nonnegativity of `quadLeastSquaresResidual`. -/
theorem quadLeastSquaresResidual_nonneg {n q : ℕ} (Q : QuadraticModel n)
    (sample : Fin q → EuclideanSpace ℝ (Fin n)) (vals : Fin q → ℝ) :
    0 ≤ quadLeastSquaresResidual Q sample vals :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg (Q.eval (sample k) - vals k)

/-- Exact interpolation characterization: `quadLeastSquaresResidual Q sample vals = 0` iff `Q`
matches `vals` at every sample point. -/
@[simp, grind =]
theorem quadLeastSquaresResidual_eq_zero_iff {n q : ℕ} {Q : QuadraticModel n}
    {sample : Fin q → EuclideanSpace ℝ (Fin n)} {vals : Fin q → ℝ} :
    quadLeastSquaresResidual Q sample vals = 0 ↔ ∀ k : Fin q, Q.eval (sample k) = vals k := by
  rw [quadLeastSquaresResidual_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (Q.eval (sample k) - vals k))]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- Sample collection region `X ∩ Vk ∩ B_∞(xkc, ρ * Δk)` around primary frame center `xkc`. -/
@[expose, nolint defsWithUnderscore]
def quadSampleRegion {n : ℕ} (X Vk : Set (EuclideanSpace ℝ (Fin n)))
    (xkc : EuclideanSpace ℝ (Fin n)) (ρ Δk : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  X ∩ Vk ∩ linfClosedBall xkc (ρ * Δk)

/-- Definitional unfolding of `quadSampleRegion`. -/
theorem quadSampleRegion_def {n : ℕ} (X Vk : Set (EuclideanSpace ℝ (Fin n)))
    (xkc : EuclideanSpace ℝ (Fin n)) (ρ Δk : ℝ) :
    quadSampleRegion X Vk xkc ρ Δk = X ∩ Vk ∩ linfClosedBall xkc (ρ * Δk) := rfl

/-- Membership in `quadSampleRegion`. -/
@[simp, grind =]
theorem mem_quadSampleRegion_iff {n : ℕ} {X Vk : Set (EuclideanSpace ℝ (Fin n))}
    {xkc x : EuclideanSpace ℝ (Fin n)} {ρ Δk : ℝ} :
    x ∈ quadSampleRegion X Vk xkc ρ Δk ↔
      x ∈ X ∧ x ∈ Vk ∧ linfNorm (x - xkc) ≤ ρ * Δk := by
  simp only [quadSampleRegion_def, Set.mem_inter_iff, mem_linfClosedBall_iff, and_assoc]

/-- Feasible set `{x ∈ X | x ∈ B_∞(xkc, ρ * Δk) ∧ ∀ j, Qc j x ≤ 0}` of the quadratically
constrained quadratic search subproblem. -/
@[expose, nolint defsWithUnderscore]
def quadSearchSubproblemFeasible {n : ℕ} {J : Type*} (X : Set (EuclideanSpace ℝ (Fin n)))
    (xkc : EuclideanSpace ℝ (Fin n)) (ρ Δk : ℝ)
    (Qc : J → EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | x ∈ linfClosedBall xkc (ρ * Δk) ∧ ∀ j : J, Qc j x ≤ 0}

/-- Definitional unfolding of `quadSearchSubproblemFeasible`. -/
theorem quadSearchSubproblemFeasible_def {n : ℕ} {J : Type*} (X : Set (EuclideanSpace ℝ (Fin n)))
    (xkc : EuclideanSpace ℝ (Fin n)) (ρ Δk : ℝ)
    (Qc : J → EuclideanSpace ℝ (Fin n) → ℝ) :
    quadSearchSubproblemFeasible X xkc ρ Δk Qc =
      {x ∈ X | x ∈ linfClosedBall xkc (ρ * Δk) ∧ ∀ j : J, Qc j x ≤ 0} := rfl

/-- Membership characterization for `quadSearchSubproblemFeasible`. -/
@[simp, grind =]
theorem mem_quadSearchSubproblemFeasible_iff {n : ℕ} {J : Type*}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xkc x : EuclideanSpace ℝ (Fin n)} {ρ Δk : ℝ}
    {Qc : J → EuclideanSpace ℝ (Fin n) → ℝ} :
    x ∈ quadSearchSubproblemFeasible X xkc ρ Δk Qc ↔
      x ∈ X ∧ linfNorm (x - xkc) ≤ ρ * Δk ∧ ∀ j : J, Qc j x ≤ 0 := Iff.rfl

/-- Inclusion of `quadSearchSubproblemFeasible` in `X`. -/
theorem quadSearchSubproblemFeasible_subset_X {n : ℕ} {J : Type*}
    (X : Set (EuclideanSpace ℝ (Fin n))) (xkc : EuclideanSpace ℝ (Fin n)) (ρ Δk : ℝ)
    (Qc : J → EuclideanSpace ℝ (Fin n) → ℝ) :
    quadSearchSubproblemFeasible X xkc ρ Δk Qc ⊆ X :=
  fun _ hx ↦ hx.1

/-- Inclusion of `quadSearchSubproblemFeasible` in `linfClosedBall xkc (ρ * Δk)`. -/
theorem quadSearchSubproblemFeasible_subset_linfClosedBall {n : ℕ} {J : Type*}
    (X : Set (EuclideanSpace ℝ (Fin n))) (xkc : EuclideanSpace ℝ (Fin n)) (ρ Δk : ℝ)
    (Qc : J → EuclideanSpace ℝ (Fin n) → ℝ) :
    quadSearchSubproblemFeasible X xkc ρ Δk Qc ⊆ linfClosedBall xkc (ρ * Δk) :=
  fun _ hx ↦ hx.2.1

/-- Composing `distFormulationPhi ![0]` with the linear component quadratic model `Qf₀(x) = x 0`
on `ℝ¹` is not representable by any `QuadraticModel 1` (justifying direct quadratic regression
`Q_ψ` to preserve a QCQP subproblem). -/
theorem not_exists_quadraticModel_comp_distFormulationPhi :
    let Qf₀ : QuadraticModel 1 := QuadraticModel.affine 0 (EuclideanSpace.single 0 (1 : ℝ))
    ¬ ∃ Qψ : QuadraticModel 1,
      ∀ x : EuclideanSpace ℝ (Fin 1), Qψ.eval x = distFormulationPhi ![0] ![Qf₀.eval x] := by
  intro Qf₀ ⟨Qψ, hQψ⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hQf : ∀ t : ℝ, Qf₀.eval (t • e) = t := fun t ↦ by
    simp [Qf₀, QuadraticModel.affine, QuadraticModel.eval_def, e, PiLp.inner_apply]
  have hQ_eval : ∀ t : ℝ, Qψ.eval (t • e) =
      Qψ.alpha0 + Qψ.grad 0 * t + (1 / 2 : ℝ) * Qψ.hess 0 0 * t ^ 2 := fun t ↦ by
    simp [QuadraticModel.eval_def, e, PiLp.inner_apply, dotProduct, Matrix.mulVec]
    ring
  have h0 := hQψ (0 • e); rw [zero_smul] at h0
  have h1 := hQψ ((1 : ℝ) • e)
  have hm1 := hQψ ((-1 : ℝ) • e)
  have h2 := hQψ ((2 : ℝ) • e)
  rw [hQ_eval 1, hQf 1, distFormulationPhi_eq_closedForm] at h1
  rw [hQ_eval (-1), hQf (-1), distFormulationPhi_eq_closedForm] at hm1
  rw [hQ_eval 2, hQf 2, distFormulationPhi_eq_closedForm] at h2
  rw [QuadraticModel.eval_zero, show Qf₀.eval 0 = 0 by
    simpa using hQf 0, distFormulationPhi_eq_closedForm] at h0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton,
    Matrix.cons_val_zero] at h0 h1 hm1 h2
  norm_num at h0 h1 hm1 h2
  linarith

/-- Composing `domMovePhi {![0, 0]}` with linear component quadratic models
`(Qf₀(x), Qf₁(x)) = (x 0, -x 0)` on `ℝ¹` is not representable by any `QuadraticModel 1`. -/
theorem not_exists_quadraticModel_comp_domMovePhi :
    let Qf₀ : QuadraticModel 1 := QuadraticModel.affine 0 (EuclideanSpace.single 0 (1 : ℝ))
    let Qf₁ : QuadraticModel 1 := QuadraticModel.affine 0 (-EuclideanSpace.single 0 (1 : ℝ))
    ¬ ∃ Qψ : QuadraticModel 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      Qψ.eval x = domMovePhi {![0, 0]} ![Qf₀.eval x, Qf₁.eval x] := by
  intro Qf₀ Qf₁ ⟨Qψ, hQψ⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hQf₀ : ∀ t : ℝ, Qf₀.eval (t • e) = t := fun t ↦ by
    simp [Qf₀, QuadraticModel.affine, QuadraticModel.eval_def, e, PiLp.inner_apply]
  have hQf₁ : ∀ t : ℝ, Qf₁.eval (t • e) = -t := fun t ↦ by
    simp [Qf₁, QuadraticModel.affine, QuadraticModel.eval_def, e, PiLp.inner_apply]
  have hQ_eval : ∀ t : ℝ, Qψ.eval (t • e) =
      Qψ.alpha0 + Qψ.grad 0 * t + (1 / 2 : ℝ) * Qψ.hess 0 0 * t ^ 2 := fun t ↦ by
    simp [QuadraticModel.eval_def, e, PiLp.inner_apply, dotProduct, Matrix.mulVec]
    ring
  have hndom : ∀ t : ℝ, ¬ ∃ r ∈ ({![0, 0]} : Finset (Fin 2 → ℝ)),
      ObjDominates r ![t, -t] := fun t ⟨r, hr, hdom⟩ ↦ by
    rw [Finset.mem_singleton] at hr; subst hr
    obtain ⟨hle, i, hlt⟩ := objDominates_iff.mp hdom
    have hle0 := hle 0; have hle1 := hle 1
    fin_cases i
    · change (0 : ℝ) < t at hlt; change (0 : ℝ) ≤ -t at hle1; linarith
    · change (0 : ℝ) < -t at hlt; change (0 : ℝ) ≤ t at hle0; linarith
  have h0 := hQψ (0 • e); rw [zero_smul] at h0
  have h1 := hQψ ((1 : ℝ) • e)
  have hm1 := hQψ ((-1 : ℝ) • e)
  have h2 := hQψ ((2 : ℝ) • e)
  rw [QuadraticModel.eval_zero, show Qf₀.eval 0 = 0 by simpa using hQf₀ 0,
    show Qf₁.eval 0 = 0 by simpa using hQf₁ 0,
    domMovePhi_of_not_dominated (by simp),
    domMovePhi1_of_nonempty (Finset.singleton_nonempty _)] at h0
  rw [hQ_eval 1, hQf₀ 1, hQf₁ 1, domMovePhi_of_not_dominated (hndom 1),
    domMovePhi1_of_nonempty (Finset.singleton_nonempty _)] at h1
  rw [hQ_eval (-1), hQf₀ (-1), hQf₁ (-1), domMovePhi_of_not_dominated (hndom (-1)),
    domMovePhi1_of_nonempty (Finset.singleton_nonempty _)] at hm1
  rw [hQ_eval 2, hQf₀ 2, hQf₁ 2, domMovePhi_of_not_dominated (hndom 2),
    domMovePhi1_of_nonempty (Finset.singleton_nonempty _)] at h2
  simp only [Finset.inf'_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 hm1 h2
  norm_num at h0 h1 hm1 h2
  linarith

end QuadraticRegression

/-! ### Quadratic DMS search strategy and worst-case subproblem count -/

section QuadDms

/-- Family of all `l`-objective index combinations `I ⊆ Fin m` solved at level `l` of the
quadratic DMS search strategy. -/
@[expose, nolint defsWithUnderscore]
def quadDmsLevelSubsets (m l : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard l

/-- Definitional unfolding of `quadDmsLevelSubsets`. -/
theorem quadDmsLevelSubsets_def (m l : ℕ) :
    quadDmsLevelSubsets m l = (Finset.univ : Finset (Fin m)).powersetCard l := rfl

/-- Membership characterization for `quadDmsLevelSubsets`: `I ∈ quadDmsLevelSubsets m l ↔
I.card = l`. -/
@[simp, grind =]
theorem mem_quadDmsLevelSubsets_iff {m l : ℕ} {I : Finset (Fin m)} :
    I ∈ quadDmsLevelSubsets m l ↔ I.card = l := by
  simp [quadDmsLevelSubsets_def]

/-- Cardinality `(quadDmsLevelSubsets m l).card = m.choose l`. -/
@[simp, grind =]
theorem card_quadDmsLevelSubsets (m l : ℕ) :
    (quadDmsLevelSubsets m l).card = m.choose l := by
  simp [quadDmsLevelSubsets_def]

/-- For every level `1 ≤ l`, each combination `I ∈ quadDmsLevelSubsets m l` is nonempty. -/
theorem nonempty_of_mem_quadDmsLevelSubsets {m l : ℕ} (hl : 1 ≤ l) {I : Finset (Fin m)}
    (hI : I ∈ quadDmsLevelSubsets m l) : I.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hc := mem_quadDmsLevelSubsets_iff.mp hI
  rw [hemp, Finset.card_empty] at hc
  omega

/-- Minimax scalarization `ψ_I(x) = max_{i ∈ I} f_i(x)` modeled by `Q_{ψ_I}` in quadratic DMS. -/
@[expose, nolint defsWithUnderscore]
def quadDmsMaxObj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (I : Finset (Fin m)) (hI : I.Nonempty) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  I.sup' hI fun i ↦ f x i

/-- Definitional unfolding of `quadDmsMaxObj`. -/
theorem quadDmsMaxObj_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (I : Finset (Fin m)) (hI : I.Nonempty) :
    quadDmsMaxObj f I hI = fun x ↦ I.sup' hI fun i ↦ f x i := rfl

/-- Pointwise evaluation of `quadDmsMaxObj`. -/
@[simp, grind =]
theorem quadDmsMaxObj_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (I : Finset (Fin m)) (hI : I.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    quadDmsMaxObj f I hI x = I.sup' hI fun i ↦ f x i := rfl

/-- At level `l = 1` (`I = {i}`), `quadDmsMaxObj` reduces to the individual objective `f · i`. -/
@[simp]
theorem quadDmsMaxObj_singleton {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    quadDmsMaxObj f {i} (Finset.singleton_nonempty i) x = f x i := by
  simp [quadDmsMaxObj_apply]

/-- Upper bound `f x i ≤ quadDmsMaxObj f I hI x` for every `i ∈ I`. -/
theorem le_quadDmsMaxObj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {I : Finset (Fin m)} (hI : I.Nonempty) {i : Fin m} (hi : i ∈ I)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x i ≤ quadDmsMaxObj f I hI x :=
  Finset.le_sup' (fun j ↦ f x j) hi

/-- Total worst-case number of QCQP subproblems solved across all levels `l ∈ {1, ..., m}` of the
quadratic DMS search strategy. -/
@[expose, nolint defsWithUnderscore]
def quadDmsSubproblemCount (m : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 m, (quadDmsLevelSubsets m l).card

/-- Definitional unfolding of `quadDmsSubproblemCount`. -/
theorem quadDmsSubproblemCount_def (m : ℕ) :
    quadDmsSubproblemCount m = ∑ l ∈ Finset.Icc 1 m, (quadDmsLevelSubsets m l).card := rfl

/-- Worst-case subproblem count identity: iterating over all levels `1 ≤ l ≤ m` optimizes exactly
`2 ^ m - 1` quadratically constrained subproblems. -/
theorem quadDmsTotalSubproblemCount (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, (quadDmsLevelSubsets m l).card = 2 ^ m - 1 := by
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  have hsum := Nat.sum_range_choose m
  rw [hrange, Finset.sum_insert h0, Nat.choose_zero_right] at hsum
  simp only [card_quadDmsLevelSubsets]
  omega

/-- Closed-form evaluation `quadDmsSubproblemCount m = 2 ^ m - 1`. -/
@[simp, grind =]
theorem quadDmsSubproblemCount_eq (m : ℕ) :
    quadDmsSubproblemCount m = 2 ^ m - 1 :=
  quadDmsTotalSubproblemCount m

/-- Benchmark subproblem counts for `m ∈ {1, 2, 3, 4}` (`1, 3, 7, 15`). -/
theorem quadDmsSubproblemCount_small :
    quadDmsSubproblemCount 1 = 1 ∧
      quadDmsSubproblemCount 2 = 3 ∧
      quadDmsSubproblemCount 3 = 7 ∧
      quadDmsSubproblemCount 4 = 15 := by
  simp

end QuadDms

end Papers.arxiv_2504_02986
