module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardy Pinto, Tiago Roux Oliveira, Liu Hsu,
   "Sliding Mode Control for Uncertain Systems with Time-Varying Delays via Predictor Feedback
   and Super-Twisting Observer", arXiv:2507.21281, https://arxiv.org/abs/2507.21281. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.PolePlacement
public import Papers.arxiv_2507_21281.PlantAndPredictor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Matrix.Block

/-!
# Sliding Mode Control Law and Closed-Loop Algebraic Reduction

Formalization of Section 4.1 (`Control Law`, Eqs. (16)–(33)) and the closed-loop algebraic
reduction (Eq. (34), `eqn:malha_fechada`) of Pinto, Oliveira, and Hsu (`arXiv:2507.21281` (v1)):

1. **Sliding surface and block coordinate transformation**: sliding matrix
   `slidingMatrix S₂ = [I  S₂]` (Eq. (17)), sliding variable `slidingVar S₂ x₁ xHat₂ = x₁ + S₂ x̂₂`,
   matrix nonsingularity characterization `isUnit_slidingMatrix_mul_fullB_iff` (`S B` nonsingular
   iff `B₁` nonsingular, lines 355, 446), regular block coordinate transformation
   `coordTransform S₂ = [I  S₂; 0  I]` and its inverse `coordTransformInv S₂ = [I  -S₂; 0  I]`
   (Eqs. (22)–(23)), similarity reduction of the partitioned plant matrix `fullA` to
   `fullA aBar11 aBar12 A₂₁ aBar22`, and the differential equation form
   `hasDerivAt_coordTransform_state` (Eq. (24), `eqn:dinamica_SMC`).
2. **Predictor time-derivative identity**: algebraic simplification (`predictor_rhs_reduction`)
   of the differentiated predictor right-hand side to `A₂₁ x₁ + A₂₂ x̂₂ + ζ₂` (Eqs. (18)–(21),
   `eqn:dotxhat2`, `eqn:def_zeta`).
3. **Controllability inheritance and pole placement**: direct proof
   (`isControllable_sub_of_isControllable_full`, line 405 citing Edwards and Spurgeon Prop. 3.3)
   that controllability of `(fullA, fullB)` implies controllability of `(A₂₂, A₂₁)`, together
   with pole-placement existence `exists_slidingMatrix_isHurwitzStable_of_isControllable_full`
   of a sliding-surface gain `S₂` making `aBar22 A₂₂ A₂₁ S₂ = A₂₂ - A₂₁ * S₂` Hurwitz stable.
4. **Composite sliding mode control law and closed-loop reduction**: componentwise signum
   `vecSign` built on canonical `ODE.scalarSgn` with Filippov inclusion
   `vecSign_mem_euclideanSetValuedSgn`, disturbance-rejection term `disturbanceRejectionControl`
   (`u_d = -B₁.pinv ξ̂`, Eq. (28)) using canonical `Matrix.pinv`, nominal equivalent control
   `nominalControl` (`u_nom = -(S B)⁻¹ S A x̄`, Eq. (31)), discontinuous switching control
   `switchingControl` (`u_SM = -ρ (S B)⁻¹ sign(s)`, Eq. (32)), complete control law `smcControlLaw`
   (Eq. (33)), and exact closed-loop algebraic reductions `closedLoop_s_rhs_eq` and
   `closedLoop_xHat2_rhs_eq` (Eq. (34), `eqn:malha_fechada`) under standard Lean axioms.

## Main declarations

- `slidingMatrix`, `slidingVar`, `mulVecE_slidingMatrix_packState`, `slidingMatrix_mul_fullB`,
  `isUnit_slidingMatrix_mul_fullB_iff`.
- `coordTransform`, `coordTransformInv`, `coordTransform_mul_inv`, `coordTransformInv_mul`,
  `mulVecE_coordTransform`, `mulVecE_coordTransformInv`, `aBar11`, `aBar12`, `aBar22`,
  `coordTransform_mul_fullA_mul_inv`, `coordTransform_dynamics_rhs`,
  `hasDerivAt_coordTransform_state`.
- `predictor_rhs_reduction`.
- `isControllable_sub_of_isControllable_full`,
  `exists_slidingMatrix_isHurwitzStable_of_isControllable_full`.
- `vecSign`, `vecSign_mem_euclideanSetValuedSgn`, `pinv_eq_inv_of_isUnit`, `mul_pinv_of_isUnit`,
  `disturbanceRejectionControl`, `nominalControl`, `switchingControl`, `smcControlLaw`.
- `closedLoop_s_rhs_eq`, `closedLoop_xHat2_rhs_eq`.

## Source correspondence

In `main.tex` (`arXiv:2507.21281` (v1)):
- Eqs. (16)–(17), (22)–(24): `slidingMatrix`, `slidingVar`,
  `isUnit_slidingMatrix_mul_fullB_iff`, `coordTransform`, `coordTransformInv`, `aBar11`, `aBar12`,
  `aBar22`, `coordTransform_mul_fullA_mul_inv`, `coordTransform_dynamics_rhs`,
  `hasDerivAt_coordTransform_state`.
- Eqs. (18)–(21): `predictor_rhs_reduction`.
- Line 405 (Edwards and Spurgeon, Prop. 3.3): `isControllable_sub_of_isControllable_full`,
  `exists_slidingMatrix_isHurwitzStable_of_isControllable_full`.
- Eqs. (26)–(34): `vecSign`, `vecSign_mem_euclideanSetValuedSgn`,
  `pinv_eq_inv_of_isUnit`, `mul_pinv_of_isUnit`, `disturbanceRejectionControl`, `nominalControl`,
  `switchingControl`, `smcControlLaw`, `closedLoop_s_rhs_eq`, `closedLoop_xHat2_rhs_eq`.
-/

@[expose] public section

open MeasureTheory WithLp
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2507_21281

/-! ### Section 1: Sliding Surface and Block Coordinate Transformation (Eqs. 19–20, 25–27) -/

section SlidingSurfaceAndTransform

/-- Sliding surface matrix `S = [I  S₂] ∈ ℝ^{n₁ × (n₁ + n₂)}` in Eq. (20). -/
def slidingMatrix {n₁ n₂ : Type*} [DecidableEq n₁] (S₂ : Matrix n₁ n₂ ℝ) :
    Matrix n₁ (n₁ ⊕ n₂) ℝ :=
  fun i k ↦ Sum.elim ((1 : Matrix n₁ n₁ ℝ) i) (S₂ i) k

theorem slidingMatrix_def {n₁ n₂ : Type*} [DecidableEq n₁] (S₂ : Matrix n₁ n₂ ℝ) :
    slidingMatrix S₂ = fun i k ↦ Sum.elim ((1 : Matrix n₁ n₁ ℝ) i) (S₂ i) k := rfl

@[simp]
lemma slidingMatrix_apply_inl {n₁ n₂ : Type*} [DecidableEq n₁]
    (S₂ : Matrix n₁ n₂ ℝ) (i j : n₁) :
    slidingMatrix S₂ i (Sum.inl j) = (1 : Matrix n₁ n₁ ℝ) i j := rfl

@[simp]
lemma slidingMatrix_apply_inr {n₁ n₂ : Type*} [DecidableEq n₁]
    (S₂ : Matrix n₁ n₂ ℝ) (i : n₁) (j : n₂) :
    slidingMatrix S₂ i (Sum.inr j) = S₂ i j := rfl

/-- Sliding variable `s = x₁ + S₂ x̂₂ ∈ ℝ^{n₁}` in Eq. (20). -/
def slidingVar {n₁ n₂ : Type*} [Fintype n₂] (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) : EuclideanSpace ℝ n₁ :=
  x₁ + mulVecE S₂ xHat₂

theorem slidingVar_def {n₁ n₂ : Type*} [Fintype n₂] (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) :
    slidingVar S₂ x₁ xHat₂ = x₁ + mulVecE S₂ xHat₂ := rfl

@[simp]
lemma slidingVar_zero_left {n₁ n₂ : Type*} [Fintype n₂] (S₂ : Matrix n₁ n₂ ℝ)
    (xHat₂ : EuclideanSpace ℝ n₂) :
    slidingVar S₂ 0 xHat₂ = mulVecE S₂ xHat₂ := by
  simp [slidingVar]

@[simp]
lemma slidingVar_zero_right {n₁ n₂ : Type*} [Fintype n₂] (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) :
    slidingVar S₂ x₁ 0 = x₁ := by
  simp [slidingVar]

/-- Action of `slidingMatrix S₂` on the packed state `packState x₁ xHat₂` equals
`slidingVar S₂ x₁ xHat₂` (Eq. (20)). -/
@[simp]
theorem mulVecE_slidingMatrix_packState {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (S₂ : Matrix n₁ n₂ ℝ) (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) :
    mulVecE (slidingMatrix S₂) (packState x₁ xHat₂) = slidingVar S₂ x₁ xHat₂ := by
  ext i
  have h1 : ((1 : Matrix n₁ n₁ ℝ) *ᵥ x₁.ofLp) i = x₁.ofLp i := by simp
  simpa [mulVecE_def, slidingMatrix, slidingVar, packState_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type] using h1

/-- Product identity `S B = [I  S₂] [B₁; 0] = B₁` (Eq. (20), line 355). -/
@[simp]
theorem slidingMatrix_mul_fullB {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (S₂ : Matrix n₁ n₂ ℝ) (B₁ : Matrix n₁ m ℝ) :
    slidingMatrix S₂ * fullB (n₂ := n₂) B₁ = B₁ := by
  ext i j
  have h1 : ((1 : Matrix n₁ n₁ ℝ) * B₁) i j = B₁ i j := by simp
  simpa [Matrix.mul_apply, slidingMatrix, fullB_apply, Fintype.sum_sum_type] using h1

/-- Nonsingularity equivalence `IsUnit (S B) ↔ IsUnit B₁` (lines 355, 446). -/
theorem isUnit_slidingMatrix_mul_fullB_iff {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] (S₂ : Matrix n₁ n₂ ℝ) (B₁ : Matrix n₁ n₁ ℝ) :
    IsUnit (slidingMatrix S₂ * fullB (n₂ := n₂) B₁) ↔ IsUnit B₁ := by
  rw [slidingMatrix_mul_fullB]

/-- Regular block coordinate transformation `T = [I  S₂; 0  I]` mapping `[x₁; x̂₂]` to `[s; x̂₂]`
in Eqs. (25)–(26). -/
def coordTransform {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks 1 S₂ 0 1

theorem coordTransform_def {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂]
    (S₂ : Matrix n₁ n₂ ℝ) :
    coordTransform S₂ = Matrix.fromBlocks 1 S₂ 0 1 := rfl

/-- Inverse coordinate transformation `T⁻¹ = [I  -S₂; 0  I]` mapping `[s; x̂₂]` to `[x₁; x̂₂]`. -/
def coordTransformInv {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks 1 (-S₂) 0 1

theorem coordTransformInv_def {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂]
    (S₂ : Matrix n₁ n₂ ℝ) :
    coordTransformInv S₂ = Matrix.fromBlocks 1 (-S₂) 0 1 := rfl

/-- Right inverse identity `T * T⁻¹ = I` for `coordTransform S₂` (Eq. (25)). -/
@[simp]
theorem coordTransform_mul_inv {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ) :
    coordTransform S₂ * coordTransformInv S₂ = 1 := by
  simp [coordTransform, coordTransformInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Left inverse identity `T⁻¹ * T = I` for `coordTransform S₂` (Eq. (25)). -/
@[simp]
theorem coordTransformInv_mul {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ) :
    coordTransformInv S₂ * coordTransform S₂ = 1 := by
  simp [coordTransform, coordTransformInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- `coordTransform S₂` is invertible in the matrix ring. -/
theorem isUnit_coordTransform {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ) :
    IsUnit (coordTransform S₂) :=
  ⟨⟨coordTransform S₂, coordTransformInv S₂,
    coordTransform_mul_inv S₂, coordTransformInv_mul S₂⟩, rfl⟩

/-- Input matrix invariance `T B = B` under the coordinate transformation `T` (Eq. (27)). -/
@[simp]
theorem coordTransform_mul_fullB {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ) (B₁ : Matrix n₁ m ℝ) :
    coordTransform S₂ * fullB (n₂ := n₂) B₁ = fullB B₁ := by
  ext k j
  cases k with
  | inl i =>
    have h1 : ((1 : Matrix n₁ n₁ ℝ) * B₁) i j = B₁ i j := by simp
    simpa [coordTransform, fullB_apply, Matrix.fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type]
      using h1
  | inr i =>
    simp [coordTransform, fullB_apply, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Vector action of `T` on `[x₁; x̂₂]` yields `[s; x̂₂]` (Eq. (26)). -/
@[simp]
theorem mulVecE_coordTransform {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) :
    mulVecE (coordTransform S₂) (packState x₁ xHat₂) =
      packState (slidingVar S₂ x₁ xHat₂) xHat₂ := by
  ext k
  cases k with
  | inl i =>
    have h1 : ((1 : Matrix n₁ n₁ ℝ) *ᵥ x₁.ofLp) i = x₁.ofLp i := by simp
    simpa [mulVecE_def, coordTransform, packState_def, slidingVar, Matrix.fromBlocks,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h1
  | inr j =>
    have h2 : ((1 : Matrix n₂ n₂ ℝ) *ᵥ xHat₂.ofLp) j = xHat₂.ofLp j := by simp
    simpa [mulVecE_def, coordTransform, packState_def, Matrix.fromBlocks,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h2

/-- Vector action of `T⁻¹` on `[s; x̂₂]` recovers `[s - S₂ x̂₂; x̂₂]`. -/
@[simp]
theorem mulVecE_coordTransformInv {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (S₂ : Matrix n₁ n₂ ℝ)
    (s : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) :
    mulVecE (coordTransformInv S₂) (packState s xHat₂) =
      packState (s - mulVecE S₂ xHat₂) xHat₂ := by
  ext k
  cases k with
  | inl i =>
    have h1 : ((1 : Matrix n₁ n₁ ℝ) *ᵥ s.ofLp) i = s.ofLp i := by simp
    simpa [mulVecE_def, coordTransformInv, packState_def, Matrix.fromBlocks, sub_eq_add_neg,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h1
  | inr j =>
    have h2 : ((1 : Matrix n₂ n₂ ℝ) *ᵥ xHat₂.ofLp) j = xHat₂.ofLp j := by simp
    simpa [mulVecE_def, coordTransformInv, packState_def, Matrix.fromBlocks,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h2

/-- Transformed `(1, 1)`-block `Ā₁₁ = A₁₁ + S₂ A₂₁` in Eq. (27) (`eqn:dinamica_SMC`). -/
def aBar11 {n₁ n₂ : Type*} [Fintype n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) (A₂₁ : Matrix n₂ n₁ ℝ) : Matrix n₁ n₁ ℝ :=
  A₁₁ + S₂ * A₂₁

/-- Transformed `(1, 2)`-block `Ā₁₂ = S₂ A₂₂ + A₁₂ - Ā₁₁ S₂` in Eq. (27) (`eqn:dinamica_SMC`). -/
def aBar12 {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (S₂ : Matrix n₁ n₂ ℝ) : Matrix n₁ n₂ ℝ :=
  S₂ * A₂₂ + A₁₂ - aBar11 A₁₁ S₂ A₂₁ * S₂

/-- Transformed `(2, 2)`-block `Ā₂₂ = A₂₂ - A₂₁ S₂` in Eq. (27) (`eqn:dinamica_SMC`). -/
def aBar22 {n₁ n₂ : Type*} [Fintype n₁]
    (A₂₂ : Matrix n₂ n₂ ℝ) (A₂₁ : Matrix n₂ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) : Matrix n₂ n₂ ℝ :=
  A₂₂ - A₂₁ * S₂

theorem aBar11_def {n₁ n₂ : Type*} [Fintype n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) (A₂₁ : Matrix n₂ n₁ ℝ) :
    aBar11 A₁₁ S₂ A₂₁ = A₁₁ + S₂ * A₂₁ := rfl

theorem aBar12_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (S₂ : Matrix n₁ n₂ ℝ) :
    aBar12 A₁₁ A₁₂ A₂₁ A₂₂ S₂ = S₂ * A₂₂ + A₁₂ - aBar11 A₁₁ S₂ A₂₁ * S₂ := rfl

theorem aBar22_def {n₁ n₂ : Type*} [Fintype n₁]
    (A₂₂ : Matrix n₂ n₂ ℝ) (A₂₁ : Matrix n₂ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) :
    aBar22 A₂₂ A₂₁ S₂ = A₂₂ - A₂₁ * S₂ := rfl

/-- Similarity transformation `T A T⁻¹ = Ā` in Eq. (27) (`eqn:dinamica_SMC`). -/
theorem coordTransform_mul_fullA_mul_inv {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (S₂ : Matrix n₁ n₂ ℝ) :
    coordTransform S₂ * fullA A₁₁ A₁₂ A₂₁ A₂₂ * coordTransformInv S₂ =
      fullA (aBar11 A₁₁ S₂ A₂₁) (aBar12 A₁₁ A₁₂ A₂₁ A₂₂ S₂) A₂₁ (aBar22 A₂₂ A₂₁ S₂) := by
  simp only [coordTransform, coordTransformInv, fullA_def, aBar11, aBar12, aBar22,
    Matrix.fromBlocks_multiply]
  congr 1 <;>
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, Matrix.mul_neg, Matrix.add_mul, sub_eq_add_neg] <;>
    abel

/-- Transformed vector field identity `T [A x̄ + B (u + d) + [ζ₁; ζ₂]] = Ā [s; x̂₂] + B (u + d) +
[ζ₁ + S₂ ζ₂; ζ₂]` in Eq. (27) (`eqn:dinamica_SMC`). -/
theorem coordTransform_dynamics_rhs {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ m ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂)
    (u d : EuclideanSpace ℝ m) (ζ₁ : EuclideanSpace ℝ n₁) (ζ₂ : EuclideanSpace ℝ n₂) :
    mulVecE (coordTransform S₂)
      (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ xHat₂) +
        mulVecE (fullB (n₂ := n₂) B₁) (u + d) + packState ζ₁ ζ₂) =
    mulVecE (fullA (aBar11 A₁₁ S₂ A₂₁) (aBar12 A₁₁ A₁₂ A₂₁ A₂₂ S₂) A₂₁ (aBar22 A₂₂ A₂₁ S₂))
        (packState (slidingVar S₂ x₁ xHat₂) xHat₂) +
      mulVecE (fullB (n₂ := n₂) B₁) (u + d) +
      packState (ζ₁ + mulVecE S₂ ζ₂) ζ₂ := by
  have hA :
      mulVecE (coordTransform S₂) (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ xHat₂)) =
      mulVecE (fullA (aBar11 A₁₁ S₂ A₂₁) (aBar12 A₁₁ A₁₂ A₂₁ A₂₂ S₂) A₂₁ (aBar22 A₂₂ A₂₁ S₂))
        (packState (slidingVar S₂ x₁ xHat₂) xHat₂) := by
    calc
      mulVecE (coordTransform S₂) (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ xHat₂))
        = mulVecE (coordTransform S₂)
            (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂)
              (mulVecE (coordTransformInv S₂) (packState (slidingVar S₂ x₁ xHat₂) xHat₂))) := by
            rw [mulVecE_coordTransformInv, slidingVar_def, add_sub_cancel_right]
      _ = mulVecE (coordTransform S₂ * fullA A₁₁ A₁₂ A₂₁ A₂₂ * coordTransformInv S₂)
            (packState (slidingVar S₂ x₁ xHat₂) xHat₂) := by
            rw [mulVecE_mulVecE, mulVecE_mulVecE]
      _ = mulVecE (fullA (aBar11 A₁₁ S₂ A₂₁) (aBar12 A₁₁ A₁₂ A₂₁ A₂₂ S₂) A₂₁ (aBar22 A₂₂ A₂₁ S₂))
            (packState (slidingVar S₂ x₁ xHat₂) xHat₂) := by
            rw [coordTransform_mul_fullA_mul_inv]
  have hB :
      mulVecE (coordTransform S₂) (mulVecE (fullB (n₂ := n₂) B₁) (u + d)) =
      mulVecE (fullB (n₂ := n₂) B₁) (u + d) := by
    rw [mulVecE_mulVecE, coordTransform_mul_fullB]
  have hZ :
      mulVecE (coordTransform S₂) (packState ζ₁ ζ₂) =
      packState (ζ₁ + mulVecE S₂ ζ₂) ζ₂ := by
    rw [mulVecE_coordTransform, slidingVar_def]
  rw [mulVecE_add, mulVecE_add, hA, hB, hZ]

/-- Differential equation form of Eq. (24): if `x₁` and `xHat₂`
have derivatives at `t` matching the `x₁`-dynamics and the differentiated predictor Eq. (19),
then `r ↦ packState (slidingVar S₂ (x₁ r) (xHat₂ r)) (xHat₂ r)` has derivative equal to the
transformed dynamics RHS at `t`. -/
theorem hasDerivAt_coordTransform_state {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ m ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {u d : EuclideanSpace ℝ m} {ζ₁ : EuclideanSpace ℝ n₁} {ζ₂ : EuclideanSpace ℝ n₂}
    {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (xHat₂ t) + mulVecE B₁ (u + d) + ζ₁) t)
    (hxHat₂ : HasDerivAt xHat₂
      (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) + ζ₂) t) :
    HasDerivAt (fun r ↦ packState (slidingVar S₂ (x₁ r) (xHat₂ r)) (xHat₂ r))
      (mulVecE (fullA (aBar11 A₁₁ S₂ A₂₁) (aBar12 A₁₁ A₁₂ A₂₁ A₂₂ S₂) A₂₁ (aBar22 A₂₂ A₂₁ S₂))
          (packState (slidingVar S₂ (x₁ t) (xHat₂ t)) (xHat₂ t)) +
        mulVecE (fullB (n₂ := n₂) B₁) (u + d) +
        packState (ζ₁ + mulVecE S₂ ζ₂) ζ₂) t := by
  classical
  let inlCLM : EuclideanSpace ℝ n₁ →L[ℝ] EuclideanSpace ℝ (n₁ ⊕ n₂) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ packState v 0
        map_add' := fun a b ↦ by simpa using packState_add a b 0 0
        map_smul' := fun c a ↦ by simpa using packState_smul c a 0 }
  let inrCLM : EuclideanSpace ℝ n₂ →L[ℝ] EuclideanSpace ℝ (n₁ ⊕ n₂) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ packState 0 w
        map_add' := fun a b ↦ by simpa using packState_add 0 0 a b
        map_smul' := fun c a ↦ by simpa using packState_smul c 0 a }
  have hpack_deriv : HasDerivAt (fun r ↦ packState (x₁ r) (xHat₂ r))
      (packState (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (xHat₂ t) + mulVecE B₁ (u + d) + ζ₁)
        (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) + ζ₂)) t := by
    have hsum := (inlCLM.hasFDerivAt.comp_hasDerivAt t hx₁).add
      (inrCLM.hasFDerivAt.comp_hasDerivAt t hxHat₂)
    have hfun : (⇑inlCLM ∘ x₁ + ⇑inrCLM ∘ xHat₂) =
        fun r ↦ packState (x₁ r) (xHat₂ r) := by
      ext r k
      cases k <;> simp [inlCLM, inrCLM, packState_def]
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    ext k
    cases k <;> simp [inlCLM, inrCLM, packState_def]
  have hfn : (mulVecECLM (coordTransform S₂) ∘ fun r ↦ packState (x₁ r) (xHat₂ r)) =
      fun r ↦ packState (slidingVar S₂ (x₁ r) (xHat₂ r)) (xHat₂ r) := by
    ext r k
    simp [mulVecECLM_apply, mulVecE_coordTransform]
  have hT := hasDerivAt_mulVecE (coordTransform S₂) hpack_deriv
  rw [hfn] at hT
  refine hT.congr_deriv ?_
  rw [mulVecECLM_apply, ← coordTransform_dynamics_rhs A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ (x₁ t) (xHat₂ t)
    u d ζ₁ ζ₂]
  have hA : mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState (x₁ t) (xHat₂ t)) =
      packState (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (xHat₂ t))
        (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t)) := by
    rw [← packState_fstState_sndState
          (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState (x₁ t) (xHat₂ t))),
      fstState_mulVecE_fullA, sndState_mulVecE_fullA]
  have hB : mulVecE (fullB (n₂ := n₂) B₁) (u + d) =
      packState (mulVecE B₁ (u + d)) 0 := by
    rw [← packState_fstState_sndState (mulVecE (fullB (n₂ := n₂) B₁) (u + d)),
      fstState_mulVecE_fullB, sndState_mulVecE_fullB]
  have hsum_pack :
      packState (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (xHat₂ t) + mulVecE B₁ (u + d) + ζ₁)
        (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (xHat₂ t) + ζ₂) =
      mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState (x₁ t) (xHat₂ t)) +
        mulVecE (fullB (n₂ := n₂) B₁) (u + d) + packState ζ₁ ζ₂ := by
    rw [hA, hB, ← packState_add, ← packState_add, add_zero]
  rw [hsum_pack]

end SlidingSurfaceAndTransform

/-! ### Section 2: Predictor Derivative Reduction and Perturbation Terms (Eqs. 21–24) -/

section PredictorDynamicsAndZeta

/-- Algebraic simplification of the differentiated predictor equation (Eqs. (21)–(22),
`eqn:dotxhat2`): substituting `ẋ_{τ,2} = A₂₁ x_{τ,1} + A₂₂ x_{τ,2} + D₂ δ_τ` yields
`x̂̇₂ = A₂₁ x₁ + A₂₂ x̂₂ + (1 - τ̇) exp(τ A₂₂) D₂ δ_τ`. -/
theorem predictor_rhs_reduction {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype h] (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    (τ dτ : ℝ) (x₁ xTau₁ : EuclideanSpace ℝ n₁) (xTau₂ predInt : EuclideanSpace ℝ n₂)
    (δTau : EuclideanSpace ℝ h) :
    (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂))
        (mulVecE A₂₁ xTau₁ + mulVecE A₂₂ xTau₂ + mulVecE D₂ δTau) +
      dτ • mulVecE (A₂₂ * NormedSpace.exp (τ • A₂₂)) xTau₂ +
      mulVecE A₂₁ x₁ -
      (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₁) xTau₁ +
      mulVecE A₂₂ predInt =
    mulVecE A₂₁ x₁ +
      mulVecE A₂₂ (mulVecE (NormedSpace.exp (τ • A₂₂)) xTau₂ + predInt) +
      (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * D₂) δTau := by
  have hcomm : Commute A₂₂ (τ • A₂₂) := (Commute.refl A₂₂).smul_right τ
  have hexp_comm : A₂₂ * NormedSpace.exp (τ • A₂₂) = NormedSpace.exp (τ • A₂₂) * A₂₂ :=
    hcomm.exp_right
  simp only [mulVecE_add, mulVecE_mulVecE, smul_add, hexp_comm]
  have hcomb :
      (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ +
        dτ • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ =
      mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ := by
    rw [← add_smul, sub_add_cancel, one_smul]
  calc
    (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₁) xTau₁ +
        (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ +
        (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * D₂) δTau +
        dτ • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ +
        mulVecE A₂₁ x₁ -
        (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₁) xTau₁ +
        mulVecE A₂₂ predInt
      = ((1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ +
          dτ • mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂) +
          mulVecE A₂₁ x₁ + mulVecE A₂₂ predInt +
          (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * D₂) δTau := by abel
    _ = mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ +
          mulVecE A₂₁ x₁ + mulVecE A₂₂ predInt +
          (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * D₂) δTau := by rw [hcomb]
    _ = mulVecE A₂₁ x₁ +
          (mulVecE (NormedSpace.exp (τ • A₂₂) * A₂₂) xTau₂ + mulVecE A₂₂ predInt) +
          (1 - dτ) • mulVecE (NormedSpace.exp (τ • A₂₂) * D₂) δTau := by abel

end PredictorDynamicsAndZeta

/-! ### Section 3: Controllability Inheritance (Edwards & Spurgeon, Prop. 3.3) -/

section ControllabilityInheritance

/-- Controllability inheritance (line 405, citing Edwards and Spurgeon, Prop. 3.3):
if the partitioned pair `(fullA A₁₁ A₁₂ A₂₁ A₂₂, fullB B₁)` is controllable, then the reduced-order
pair `(A₂₂, A₂₁)` is controllable. -/
theorem isControllable_sub_of_isControllable_full {n₁ n₂ m : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype m] [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₁ m ℝ)
    (hctrl : Matrix.IsControllable (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := n₂) B₁)) :
    Matrix.IsControllable A₂₂ A₂₁ := by
  rw [Matrix.isControllable_iff_forall_exists_control] at hctrl ⊢
  intro x₂₀ x₂f
  let z₀ : n₁ ⊕ n₂ → ℝ := Sum.elim 0 x₂₀
  let zf : n₁ ⊕ n₂ → ℝ := Sum.elim 0 x₂f
  obtain ⟨N, u, hu⟩ := hctrl z₀ zf
  let z : ℕ → n₁ ⊕ n₂ → ℝ :=
    Matrix.controlTrajectory (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := n₂) B₁) z₀ u
  let v : ℕ → n₁ → ℝ := fun k i ↦ z k (Sum.inl i)
  have hsub : ∀ k : ℕ, (fun j ↦ z k (Sum.inr j)) = Matrix.controlTrajectory A₂₂ A₂₁ x₂₀ v k := by
    intro k
    induction k with
    | zero =>
      ext j
      simp [z, z₀, Matrix.controlTrajectory_zero]
    | succ k ih =>
      ext j
      have hstep : z (k + 1) (Sum.inr j) =
          ((fullA A₁₁ A₁₂ A₂₁ A₂₂) *ᵥ z k + (fullB (n₂ := n₂) B₁) *ᵥ u k) (Sum.inr j) := by
        simp [z, Matrix.controlTrajectory_succ]
      rw [hstep, Pi.add_apply, Matrix.controlTrajectory_succ, Pi.add_apply, ← ih]
      have hB : ((fullB (n₂ := n₂) B₁) *ᵥ u k) (Sum.inr j) = 0 := by
        simp [Matrix.mulVec, dotProduct]
      rw [hB, add_zero]
      simp [fullA_def, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
  refine ⟨N, v, ?_⟩
  rw [← hsub N]
  ext j
  have hNj : z N (Sum.inr j) = zf (Sum.inr j) := congr_fun hu (Sum.inr j)
  simpa [zf] using hNj

/-- Pole-placement design consequence (line 405, citing Edwards and Spurgeon Prop. 3.3):
if `(fullA A₁₁ A₁₂ A₂₁ A₂₂, fullB B₁)` is controllable, then there exists a sliding-surface
gain matrix `S₂ : Matrix n₁ n₂ ℝ` such that `aBar22 A₂₂ A₂₁ S₂ = A₂₂ - A₂₁ * S₂` is
Hurwitz stable. -/
theorem exists_slidingMatrix_isHurwitzStable_of_isControllable_full
    {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₁ m ℝ)
    (hctrl : Matrix.IsControllable (fullA A₁₁ A₁₂ A₂₁ A₂₂) (fullB (n₂ := n₂) B₁)) :
    ∃ S₂ : Matrix n₁ n₂ ℝ, (aBar22 A₂₂ A₂₁ S₂).IsHurwitzStable := by
  obtain ⟨S₂, hS₂⟩ := Matrix.isHurwitzStabilizable_iff.mp
    (isControllable_sub_of_isControllable_full A₁₁ A₁₂ A₂₁ A₂₂ B₁ hctrl).isHurwitzStabilizable
  refine ⟨S₂, ?_⟩
  rw [aBar22_def]
  exact hS₂

end ControllabilityInheritance

/-! ### Section 4: Sliding Mode Control Components (Eqs. 29–34) -/

section ControlLaw

/-- Componentwise signum vector `sign(s) = [ODE.scalarSgn(s₁), ..., ODE.scalarSgn(s_{n₁})]ᵀ`
(line 457). -/
noncomputable def vecSign {n₁ : Type*} (s : EuclideanSpace ℝ n₁) : EuclideanSpace ℝ n₁ :=
  toLp 2 (fun i ↦ ODE.scalarSgn (s i))

theorem vecSign_def {n₁ : Type*} (s : EuclideanSpace ℝ n₁) :
    vecSign s = toLp 2 (fun i ↦ ODE.scalarSgn (s i)) := rfl

@[simp]
lemma vecSign_apply {n₁ : Type*} (s : EuclideanSpace ℝ n₁) (i : n₁) :
    vecSign s i = ODE.scalarSgn (s i) := rfl

@[simp]
lemma vecSign_zero {n₁ : Type*} :
    vecSign (0 : EuclideanSpace ℝ n₁) = 0 := by
  ext i; simp [vecSign]

@[simp]
lemma vecSign_neg {n₁ : Type*} (s : EuclideanSpace ℝ n₁) :
    vecSign (-s) = -vecSign s := by
  ext i; simp [vecSign]

/-- Pointwise signum vector `vecSign s` belongs to the canonical Filippov set-valued signum map
`ODE.euclideanSetValuedSgn s`. -/
theorem vecSign_mem_euclideanSetValuedSgn {n₁ : Type*} (s : EuclideanSpace ℝ n₁) :
    vecSign s ∈ ODE.euclideanSetValuedSgn s := by
  rw [ODE.mem_euclideanSetValuedSgn_iff]
  intro i
  rw [vecSign_apply]
  exact ODE.scalarSgn_mem_setValuedSgn (s i)

/-- Euclidean inner product `⟪s, sign(s)⟫ = ∑ i, |s i|` (Eq. (37)). -/
theorem inner_self_vecSign {n₁ : Type*} [Fintype n₁] (s : EuclideanSpace ℝ n₁) :
    ⟪s, vecSign s⟫ = ∑ i : n₁, |s i| := by
  rw [inner_eq_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change s i * ODE.scalarSgn (s i) = |s i|
  exact ODE.mul_scalarSgn_eq_abs (s i)

/-- Euclidean-to-`ℓ¹` bound `‖s‖ ≤ ⟪s, sign(s)⟫` (Eq. (37)). -/
theorem norm_le_inner_self_vecSign {n₁ : Type*} [Fintype n₁] (s : EuclideanSpace ℝ n₁) :
    ‖s‖ ≤ ⟪s, vecSign s⟫ := by
  rw [inner_self_vecSign]
  have hrhs : 0 ≤ ∑ i : n₁, |s i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (s i)
  have hsq : ‖s‖ ^ 2 ≤ (∑ i : n₁, |s i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : n₁, ‖s i‖ ^ 2) = ∑ i : n₁, |s i| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
    rw [h1]
    have hle : ∀ i ∈ (Finset.univ : Finset n₁), |s i| ≤ ∑ j : n₁, |s j| :=
      fun i hi ↦ Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) hi
    calc
      ∑ i : n₁, |s i| ^ 2 = ∑ i : n₁, |s i| * |s i| := by
        refine Finset.sum_congr rfl fun i _ ↦ sq _
      _ ≤ ∑ i : n₁, |s i| * (∑ j : n₁, |s j|) := by
        refine Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hle i hi) (abs_nonneg (s i))
      _ = (∑ i : n₁, |s i|) * (∑ j : n₁, |s j|) := (Finset.sum_mul _ _ _).symm
      _ = (∑ i : n₁, |s i|) ^ 2 := (sq _).symm
  nlinarith [norm_nonneg s]

/-- For an invertible square input matrix `B₁`, the canonical Moore–Penrose pseudoinverse
`B₁.pinv` coincides with `B₁⁻¹`. -/
theorem pinv_eq_inv_of_isUnit {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    {B₁ : Matrix n₁ n₁ ℝ} (hB₁ : IsUnit B₁) :
    B₁.pinv = B₁⁻¹ :=
  Matrix.IsUnit.pinv_eq_inv hB₁

/-- Right inverse property `B₁ * B₁.pinv = 1` when `B₁` is square and invertible. -/
theorem mul_pinv_of_isUnit {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    {B₁ : Matrix n₁ n₁ ℝ} (hB₁ : IsUnit B₁) :
    B₁ * B₁.pinv = 1 := by
  rw [pinv_eq_inv_of_isUnit hB₁]
  exact Matrix.mul_nonsing_inv B₁ ((Matrix.isUnit_iff_isUnit_det B₁).mp hB₁)

/-- Disturbance-rejection control component `u_d = -B₁.pinv ξ̂` in Eq. (30) (`eqn:ud`). -/
noncomputable def disturbanceRejectionControl {n₁ m : Type*} [Fintype n₁] [Fintype m]
    (B₁ : Matrix n₁ m ℝ) (xiHat : EuclideanSpace ℝ n₁) :
    EuclideanSpace ℝ m :=
  -mulVecE B₁.pinv xiHat

theorem disturbanceRejectionControl_def {n₁ m : Type*} [Fintype n₁] [Fintype m]
    (B₁ : Matrix n₁ m ℝ) (xiHat : EuclideanSpace ℝ n₁) :
    disturbanceRejectionControl B₁ xiHat = -mulVecE B₁.pinv xiHat := rfl

/-- Expanded form `u_d = -d - B₁.pinv ζ₁ - B₁.pinv A₁₂ x̃₂` of Eq. (30) (`eqn:ud`) when `B₁`
has full column rank and `ξ̂ = B₁ d + ζ₁ + A₁₂ x̃₂`. -/
theorem disturbanceRejectionControl_eq_of_hatXi {n₁ n₂ m : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype m]
    {B₁ : Matrix n₁ m ℝ} (A₁₂ : Matrix n₁ n₂ ℝ)
    {d : EuclideanSpace ℝ m} {ζ₁ xiHat : EuclideanSpace ℝ n₁}
    {xTilde₂ : EuclideanSpace ℝ n₂}
    (hB₁ : HasFullColumnRank B₁)
    (hxi : xiHat = mulVecE B₁ d + ζ₁ + mulVecE A₁₂ xTilde₂) :
    disturbanceRejectionControl B₁ xiHat =
      -d - mulVecE B₁.pinv ζ₁ - mulVecE (B₁.pinv * A₁₂) xTilde₂ := by
  classical
  rw [disturbanceRejectionControl_def, hxi, mulVecE_add, mulVecE_add,
    mulVecE_mulVecE, pinv_mul_self_of_hasFullColumnRank hB₁, one_mulVecE, mulVecE_mulVecE]
  abel

/-- Nominal equivalent-control component `u_nom = -(S B)⁻¹ S A x̄` in Eq. (32). -/
noncomputable def nominalControl {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) : EuclideanSpace ℝ n₁ :=
  -mulVecE ((slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹ * slidingMatrix S₂ *
    fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ xHat₂)

theorem nominalControl_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) :
    nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ x₁ xHat₂ =
      -mulVecE ((slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹ * slidingMatrix S₂ *
        fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ xHat₂) := rfl

/-- Discontinuous switching control component `u_SM = -ρ (S B)⁻¹ sign(s)` in Eq. (33). -/
noncomputable def switchingControl {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (B₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) (ρ : ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) : EuclideanSpace ℝ n₁ :=
  -ρ • mulVecE (slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹
    (vecSign (slidingVar S₂ x₁ xHat₂))

theorem switchingControl_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (B₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) (ρ : ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) :
    switchingControl B₁ S₂ ρ x₁ xHat₂ =
      -ρ • mulVecE (slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹
        (vecSign (slidingVar S₂ x₁ xHat₂)) := rfl

/-- Complete sliding mode control law `u = u_d + u_nom + u_SM` in Eq. (34)
(`eqn:leidecontrole`). -/
noncomputable def smcControlLaw {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) (ρ : ℝ)
    (xiHat : EuclideanSpace ℝ n₁)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) : EuclideanSpace ℝ n₁ :=
  disturbanceRejectionControl B₁ xiHat +
    nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ x₁ xHat₂ +
    switchingControl B₁ S₂ ρ x₁ xHat₂

theorem smcControlLaw_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₁ n₂ ℝ) (ρ : ℝ)
    (xiHat : EuclideanSpace ℝ n₁)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂) :
    smcControlLaw A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ ρ xiHat x₁ xHat₂ =
      disturbanceRejectionControl B₁ xiHat +
        nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ x₁ xHat₂ +
        switchingControl B₁ S₂ ρ x₁ xHat₂ := rfl

end ControlLaw

/-! ### Section 5: Closed-Loop Algebraic Reduction (Eq. 34, `eqn:malha_fechada`) -/

section ClosedLoopReduction

/-- Exact cancellation of `d`, `ζ₁`, and `A₁₂ (x₂ - x̂₂)` in the `x₁`-dynamics upon substituting
`u_d = -B₁.pinv ξ̂` (Eq. (31), `eqn:x_1+ud`). -/
theorem x1_rhs_add_disturbanceRejection {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) {B₁ : Matrix n₁ n₁ ℝ}
    {d ζ₁ xiHat : EuclideanSpace ℝ n₁} {x₁ : EuclideanSpace ℝ n₁}
    {x₂ xHat₂ : EuclideanSpace ℝ n₂}
    (hB₁ : IsUnit B₁)
    (hxi : xiHat = mulVecE B₁ d + ζ₁ + mulVecE A₁₂ (x₂ - xHat₂)) :
    mulVecE A₁₁ x₁ + mulVecE A₁₂ x₂ +
      mulVecE B₁ (disturbanceRejectionControl B₁ xiHat) + mulVecE B₁ d + ζ₁ =
    mulVecE A₁₁ x₁ + mulVecE A₁₂ xHat₂ := by
  rw [disturbanceRejectionControl_def, mulVecE_neg, mulVecE_mulVecE,
    mul_pinv_of_isUnit hB₁, one_mulVecE, hxi, mulVecE_sub]
  abel

/-- First closed-loop algebraic identity (Eq. (34), `eqn:malha_fechada`):
`ṡ = ẋ₁ + S₂ x̂̇₂ = S₂ ζ₂ - ρ sign(s)`. -/
theorem closedLoop_s_rhs_eq {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    {B₁ : Matrix n₁ n₁ ℝ} (S₂ : Matrix n₁ n₂ ℝ) (ρ : ℝ)
    {d ζ₁ xiHat : EuclideanSpace ℝ n₁} {x₁ : EuclideanSpace ℝ n₁}
    {x₂ xHat₂ ζ₂ : EuclideanSpace ℝ n₂}
    (hB₁ : IsUnit B₁)
    (hxi : xiHat = mulVecE B₁ d + ζ₁ + mulVecE A₁₂ (x₂ - xHat₂)) :
    (mulVecE A₁₁ x₁ + mulVecE A₁₂ x₂ +
        mulVecE B₁ (smcControlLaw A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ ρ xiHat x₁ xHat₂) +
        mulVecE B₁ d + ζ₁) +
      mulVecE S₂ (mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂ + ζ₂) =
    mulVecE S₂ ζ₂ - ρ • vecSign (slidingVar S₂ x₁ xHat₂) := by
  have hdet : IsUnit B₁.det := (Matrix.isUnit_iff_isUnit_det B₁).mp hB₁
  have hSB_inv : B₁ * (slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹ = 1 := by
    rw [slidingMatrix_mul_fullB]
    exact Matrix.mul_nonsing_inv B₁ hdet
  have hud := x1_rhs_add_disturbanceRejection A₁₁ A₁₂ (x₁ := x₁) hB₁ hxi
  have hBnom :
      mulVecE B₁ (nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ x₁ xHat₂) =
        -((mulVecE A₁₁ x₁ + mulVecE A₁₂ xHat₂) +
          mulVecE S₂ (mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂)) := by
    rw [nominalControl_def, mulVecE_neg, ← mulVecE_mulVecE, ← mulVecE_mulVecE,
      mulVecE_mulVecE B₁ ((slidingMatrix S₂ * fullB (n₂ := n₂) B₁)⁻¹), hSB_inv, one_mulVecE]
    have hA : mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ xHat₂) =
        packState (mulVecE A₁₁ x₁ + mulVecE A₁₂ xHat₂)
          (mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂) := by
      rw [← packState_fstState_sndState
            (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ xHat₂)),
        fstState_mulVecE_fullA, sndState_mulVecE_fullA]
    rw [hA, mulVecE_slidingMatrix_packState, slidingVar_def]
  have hBsm :
      mulVecE B₁ (switchingControl B₁ S₂ ρ x₁ xHat₂) =
        -ρ • vecSign (slidingVar S₂ x₁ xHat₂) := by
    rw [switchingControl_def, mulVecE_smul, mulVecE_mulVecE, hSB_inv, one_mulVecE]
  calc
    (mulVecE A₁₁ x₁ + mulVecE A₁₂ x₂ +
          mulVecE B₁ (smcControlLaw A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ ρ xiHat x₁ xHat₂) +
          mulVecE B₁ d + ζ₁) +
        mulVecE S₂ (mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂ + ζ₂)
      = (mulVecE A₁₁ x₁ + mulVecE A₁₂ x₂ +
            mulVecE B₁ (disturbanceRejectionControl B₁ xiHat) + mulVecE B₁ d + ζ₁) +
          mulVecE B₁ (nominalControl A₁₁ A₁₂ A₂₁ A₂₂ B₁ S₂ x₁ xHat₂) +
          mulVecE B₁ (switchingControl B₁ S₂ ρ x₁ xHat₂) +
          (mulVecE S₂ (mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂) + mulVecE S₂ ζ₂) := by
        simp only [smcControlLaw_def, mulVecE_add]
        abel
    _ = (mulVecE A₁₁ x₁ + mulVecE A₁₂ xHat₂) -
          ((mulVecE A₁₁ x₁ + mulVecE A₁₂ xHat₂) +
            mulVecE S₂ (mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂)) +
          (-ρ • vecSign (slidingVar S₂ x₁ xHat₂)) +
          (mulVecE S₂ (mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂) + mulVecE S₂ ζ₂) := by
        rw [hud, hBnom, hBsm, sub_eq_add_neg]
    _ = mulVecE S₂ ζ₂ - ρ • vecSign (slidingVar S₂ x₁ xHat₂) := by
        rw [sub_eq_add_neg]
        abel_nf
        simp [add_comm]

/-- Second closed-loop algebraic identity (Eq. (34), `eqn:malha_fechada`):
`x̂̇₂ = A₂₁ x₁ + A₂₂ x̂₂ + ζ₂ = Ā₂₁ s + Ā₂₂ x̂₂ + ζ₂` where `Ā₂₁ = A₂₁` and `Ā₂₂ = A₂₂ - A₂₁ S₂`. -/
theorem closedLoop_xHat2_rhs_eq {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (S₂ : Matrix n₁ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (xHat₂ ζ₂ : EuclideanSpace ℝ n₂) :
    mulVecE A₂₁ x₁ + mulVecE A₂₂ xHat₂ + ζ₂ =
      mulVecE A₂₁ (slidingVar S₂ x₁ xHat₂) +
        mulVecE (aBar22 A₂₂ A₂₁ S₂) xHat₂ + ζ₂ := by
  simp only [slidingVar_def, aBar22_def, mulVecE_add, sub_mulVecE, mulVecE_mulVecE]
  abel

end ClosedLoopReduction

end Papers.arxiv_2507_21281
