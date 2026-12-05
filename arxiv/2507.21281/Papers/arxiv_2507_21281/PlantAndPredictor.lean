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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Partitioned LTI Plant, Delay Predictor, and Super-Twisting Observer

Formalization of Sections 2 and 3 of Pinto, Oliveira, and Hsu (`arXiv:2507.21281` (v1)):

1. **Euclidean vector/matrix calculus and partitioned LTI plant**: block-partitioned state-space
   system (`fullA`, `fullB`, `fullD`, `fullC`) on `EuclideanSpace ℝ (n₁ ⊕ n₂)` with matched
   actuator fault `d(t)` and parametric uncertainty `δ(x, t)` (`eqn:system_eq`,
   `eqn:system_eq_split_incerto`, `hasDerivAt_packState_system`), together with standing
   assumptions `(A.1)`–`(A.6)` (`IsBoundedFault`, `IsAdmissibleDelay`, `Matrix.IsControllable`,
   `HasFullColumnRank`, `IsMatchedParamUncertainty`).
2. **Open-loop variation-of-constants predictor (`predictorX2`)**: exact predictor for delayed
   unmeasured states (`eqn:xh2_VOC`), variation-of-constants identity for the true state `x₂(t)`
   (`eqn:x2_VOC_incerto`) via `Matrix.eq_linearVariationOfConstants_of_hasDerivAt`, residual
   prediction error `predErrorX2` (`eqn:x2_VOC_incerto_erro`), exact prediction under zero
   uncertainty, and sharp uniform-exponential norm bounds (`norm_predErrorX2_le`,
   `norm_predErrorX2_apply_le`).
3. **Nonlinear Super-Twisting Algorithm (STA) observer and fault reconstruction**: observer
   correction `staCorrection` (`eqn:obsSTA`), estimation error dynamics (`eqn:DinErrSTA`),
   algebraic and trajectory-based sliding-manifold identities (`hatXi_eq_on_sta_sliding`,
   `hatXi_eq_of_sta_sliding_traj`, `eqn:DinErrSTA_deslizamento`, `eqn:definehatxi`), canonical
   Moore–Penrose pseudoinverse `B₁.pinv = (B₁ᵀ * B₁)⁻¹ * B₁ᵀ` (`Matrix.pinv`), and exact fault
   reconstruction when $\delta \equiv 0$.

## Main declarations

- `mulVecE`, `mulVecE_eq_toEuclideanLin`, `inner_eq_dotProduct`, `packState`, `fstState`,
  `sndState`.
- `fullA`, `fullB`, `fullB_eq_fromRows`, `fullD`, `fullD_eq_fromRows`, `fullC`,
  `fullC_eq_fromCols`, `hasDerivAt_packState_system`, `IsBoundedFault`, `IsAdmissibleDelay`,
  `HasFullColumnRank`, `hasFullColumnRank_iff_rank_eq_card`, `IsMatchedParamUncertainty`,
  `hasFullColumnRank_fullB_iff`.
- `predictorX2`, `x2_eq_variationOfConstants`, `predErrorX2`, `predErrorX2_def`,
  `predErrorX2_apply`, `predErrorX2_self`, `predErrorX2_eq_integral`,
  `predErrorX2_eq_zero_of_zero_uncertainty`, `norm_predErrorX2_le`, `norm_predErrorX2_apply_le`.
- `staCorrection`, `staCorrection_def`, `staIntegralRhs`, `staIntegralRhs_def`,
  `hasDerivAt_estErrorX1`, `hatXi_eq_on_sta_sliding`, `hatXi_eq_of_sta_sliding_traj`,
  `pinv_eq_transpose_mul_self_inv`, `pinv_mul_self_of_hasFullColumnRank`,
  `fault_reconstruction_of_zero_uncertainty`, `fault_reconstruction_of_sta_sliding_traj`.

## Source correspondence

In `main.tex` (`arXiv:2507.21281` (v1)):
- `\label{eqn:system_eq}`,
  `\label{hip:A-1}`–`\label{hip:A4}`, `\label{eqn:NormaFalha}`: `fullA`, `fullB`, `fullD`,
  `fullC`, `hasDerivAt_packState_system`, `IsBoundedFault`, `IsAdmissibleDelay`,
  `HasFullColumnRank`, `IsMatchedParamUncertainty`.
- `\label{eqn:xh2_VOC}`, `\label{eqn:x2_VOC_incerto_erro}`:
  `predictorX2`, `x2_eq_variationOfConstants`, `predErrorX2`, `predErrorX2_eq_integral`,
  `norm_predErrorX2_le`, `norm_predErrorX2_apply_le`.
- `\label{meu_pau_bayer_mengo}`,
  `\label{eqn:observer_full_version}`: `staCorrection`, `staIntegralRhs`,
  `hasDerivAt_estErrorX1`, `hatXi_eq_on_sta_sliding`, `hatXi_eq_of_sta_sliding_traj`,
  `pinv_eq_transpose_mul_self_inv`, `fault_reconstruction_of_zero_uncertainty`,
  `fault_reconstruction_of_sta_sliding_traj`.

## Formalization Notes

In Eq. (9) (lines 262–264 of `main.tex`, `arXiv:2507.21281v1`), the upper bound on `‖x̃₂(t)‖`
replaces `sup_{s ∈ [0, τ(t)]} ‖exp(s • A₂₂) * D₂‖` with the endpoint norm
`‖exp(τ(t) • A₂₂) * D₂‖`, which fails when the matrix exponential decays on `(0, τ(t)]` (e.g.,
`A₂₂ = -10`). Theorem `norm_predErrorX2_le` states the sharp bound with the supremum over
`[0, τ(t)]`.
-/

@[expose] public section

open MeasureTheory WithLp
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2507_21281

/-! ### Section 1: Euclidean Space Matrix Action and Block State Partition -/

section EuclideanMulVec

variable {m n l : Type*} [Fintype n]

/-- Action of a real matrix `M : Matrix m n ℝ` on a Euclidean vector
`x : EuclideanSpace ℝ n`. -/
def mulVecE (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  toLp 2 (M *ᵥ x.ofLp)

theorem mulVecE_def (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    mulVecE M x = toLp 2 (M *ᵥ x.ofLp) := rfl

theorem mulVecE_eq_toEuclideanLin [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    mulVecE M x = Matrix.toEuclideanLin M x := rfl

@[simp] lemma ofLp_mulVecE (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (mulVecE M x).ofLp = M *ᵥ x.ofLp := rfl

@[simp] lemma mulVecE_apply (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    mulVecE M x i = (M *ᵥ x.ofLp) i := rfl

@[simp] lemma mulVecE_zero (M : Matrix m n ℝ) : mulVecE M 0 = 0 := by ext i; simp [mulVecE]

@[simp] lemma zero_mulVecE (x : EuclideanSpace ℝ n) : mulVecE (0 : Matrix m n ℝ) x = 0 := by
  ext i; simp [mulVecE]

@[simp] lemma one_mulVecE [DecidableEq n] (x : EuclideanSpace ℝ n) :
    mulVecE (1 : Matrix n n ℝ) x = x := by ext i; simp [mulVecE]

@[simp] lemma mulVecE_add (M : Matrix m n ℝ) (x y : EuclideanSpace ℝ n) :
    mulVecE M (x + y) = mulVecE M x + mulVecE M y := by ext i; simp [mulVecE, Matrix.mulVec_add]

@[simp] lemma mulVecE_sub (M : Matrix m n ℝ) (x y : EuclideanSpace ℝ n) :
    mulVecE M (x - y) = mulVecE M x - mulVecE M y := by ext i; simp [mulVecE, Matrix.mulVec_sub]

@[simp] lemma mulVecE_neg (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    mulVecE M (-x) = -mulVecE M x := by ext i; simp [mulVecE, Matrix.mulVec_neg]

@[simp] lemma mulVecE_smul (M : Matrix m n ℝ) (c : ℝ) (x : EuclideanSpace ℝ n) :
    mulVecE M (c • x) = c • mulVecE M x := by ext i; simp [mulVecE, Matrix.mulVec_smul]

@[simp] lemma add_mulVecE (M N : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    mulVecE (M + N) x = mulVecE M x + mulVecE N x := by ext i; simp [mulVecE, Matrix.add_mulVec]

@[simp] lemma sub_mulVecE (M N : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    mulVecE (M - N) x = mulVecE M x - mulVecE N x := by ext i; simp [mulVecE, Matrix.sub_mulVec]

@[simp] lemma smul_mulVecE (c : ℝ) (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    mulVecE (c • M) x = c • mulVecE M x := by ext i; simp [mulVecE, Matrix.smul_mulVec]

@[simp] lemma mulVecE_mulVecE [Fintype l] (M : Matrix m n ℝ) (N : Matrix n l ℝ)
    (x : EuclideanSpace ℝ l) : mulVecE M (mulVecE N x) = mulVecE (M * N) x := by
  ext i; simp [mulVecE, Matrix.mulVec_mulVec]

/-- Induced `L²` operator norm bound `‖mulVecE M x‖ ≤ ‖M‖ * ‖x‖`. -/
theorem norm_mulVecE_le [Fintype m] [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖mulVecE M x‖ ≤ ‖M‖ * ‖x‖ := by
  simpa [mulVecE] using Matrix.l2_opNorm_mulVec M x

/-- Continuous linear map corresponding to `mulVecE M`. -/
noncomputable def mulVecECLM [Fintype m] [DecidableEq n] (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap M

@[simp] lemma mulVecECLM_apply [Fintype m] [DecidableEq n] (M : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : mulVecECLM M x = mulVecE M x := rfl

lemma hasDerivAt_mulVecE [Fintype m] [DecidableEq n] (M : Matrix m n ℝ)
    {f : ℝ → EuclideanSpace ℝ n} {f' : EuclideanSpace ℝ n} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (mulVecECLM M ∘ f) (mulVecECLM M f') t :=
  (mulVecECLM M).hasFDerivAt.comp_hasDerivAt t hf

/-- Inner product on `EuclideanSpace ℝ n` equals coordinate `dotProduct`. -/
lemma inner_eq_dotProduct (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Transpose adjointness for `mulVecE` under the Euclidean inner product. -/
lemma inner_mulVecE_left [Fintype m] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    ⟪mulVecE M x, y⟫ = ⟪x, mulVecE Mᵀ y⟫ := by
  simp [inner_eq_dotProduct, mulVecE, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end EuclideanMulVec

section BlockState

variable {n₁ n₂ : Type*}

/-- Pack partitioned state components `x₁ ∈ ℝ^{n₁}` and `x₂ ∈ ℝ^{n₂}` into
`EuclideanSpace ℝ (n₁ ⊕ n₂)`. -/
def packState (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    EuclideanSpace ℝ (n₁ ⊕ n₂) :=
  toLp 2 (Sum.elim x₁.ofLp x₂.ofLp)

theorem packState_def (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    packState x₁ x₂ = toLp 2 (Sum.elim x₁.ofLp x₂.ofLp) := rfl

/-- First (measured) state component `x₁` of a partitioned state `x ∈ ℝ^{n₁ ⊕ n₂}`. -/
def fstState (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) : EuclideanSpace ℝ n₁ :=
  toLp 2 (fun i ↦ x.ofLp (Sum.inl i))

/-- Second (unmeasured) state component `x₂` of a partitioned state `x ∈ ℝ^{n₁ ⊕ n₂}`. -/
def sndState (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) : EuclideanSpace ℝ n₂ :=
  toLp 2 (fun j ↦ x.ofLp (Sum.inr j))

@[simp] lemma fstState_packState (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    fstState (packState x₁ x₂) = x₁ := by ext i; simp [fstState, packState]

@[simp] lemma sndState_packState (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    sndState (packState x₁ x₂) = x₂ := by ext j; simp [sndState, packState]

@[simp] lemma packState_fstState_sndState (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    packState (fstState x) (sndState x) = x := by
  ext k; cases k <;> simp [packState, fstState, sndState]

@[simp] lemma packState_zero : packState (0 : EuclideanSpace ℝ n₁) (0 : EuclideanSpace ℝ n₂) =
  0 := by
  ext k; cases k <;> simp [packState]

@[simp] lemma packState_add (x₁ y₁ : EuclideanSpace ℝ n₁) (x₂ y₂ : EuclideanSpace ℝ n₂) :
    packState (x₁ + y₁) (x₂ + y₂) = packState x₁ x₂ + packState y₁ y₂ := by
  ext k; cases k <;> simp [packState]
@[simp] lemma packState_sub (x₁ y₁ : EuclideanSpace ℝ n₁) (x₂ y₂ : EuclideanSpace ℝ n₂) :
    packState (x₁ - y₁) (x₂ - y₂) = packState x₁ x₂ - packState y₁ y₂ := by
  ext k; cases k <;> simp [packState]
@[simp] lemma packState_smul (c : ℝ) (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    packState (c • x₁) (c • x₂) = c • packState x₁ x₂ := by
  ext k; cases k <;> simp [packState]

@[simp] lemma fstState_add (x y : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    fstState (x + y) = fstState x + fstState y := by ext i; simp [fstState]
@[simp] lemma sndState_add (x y : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    sndState (x + y) = sndState x + sndState y := by ext j; simp [sndState]
@[simp] lemma fstState_sub (x y : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    fstState (x - y) = fstState x - fstState y := by ext i; simp [fstState]
@[simp] lemma sndState_sub (x y : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    sndState (x - y) = sndState x - sndState y := by ext j; simp [sndState]
@[simp] lemma fstState_smul (c : ℝ) (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    fstState (c • x) = c • fstState x := by ext i; simp [fstState]
@[simp] lemma sndState_smul (c : ℝ) (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    sndState (c • x) = c • sndState x := by ext j; simp [sndState]

/-- Pythagorean decomposition `‖packState x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2`. -/
lemma norm_sq_packState [Fintype n₁] [Fintype n₂]
    (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    ‖packState x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, packState, Fintype.sum_sum_type]

lemma norm_fstState_le [Fintype n₁] [Fintype n₂] (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ‖fstState x‖ ≤ ‖x‖ := by
  have hsq : ‖fstState x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_sq_packState (fstState x) (sndState x)
    rw [packState_fstState_sndState] at h
    nlinarith [sq_nonneg ‖sndState x‖]
  nlinarith [norm_nonneg (fstState x), norm_nonneg x]

lemma norm_sndState_le [Fintype n₁] [Fintype n₂] (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) :
    ‖sndState x‖ ≤ ‖x‖ := by
  have hsq : ‖sndState x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_sq_packState (fstState x) (sndState x)
    rw [packState_fstState_sndState] at h
    nlinarith [sq_nonneg ‖fstState x‖]
  nlinarith [norm_nonneg (sndState x), norm_nonneg x]

/-- On the sliding manifold `x₁ = -S₂ *ᵥ xHat₂`, the augmented state norm obeys
`‖packState x₁ xHat₂‖ ≤ √(1 + ‖S₂‖ ^ 2) * ‖xHat₂‖`. -/
theorem norm_packState_le_sqrt_one_add [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (S₂ : Matrix n₁ n₂ ℝ) (x₁ : EuclideanSpace ℝ n₁) (xHat₂ : EuclideanSpace ℝ n₂)
    (hslide : x₁ = -mulVecE S₂ xHat₂) :
    ‖packState x₁ xHat₂‖ ≤ Real.sqrt (1 + ‖S₂‖ ^ 2) * ‖xHat₂‖ := by
  have hx₁ : ‖x₁‖ ≤ ‖S₂‖ * ‖xHat₂‖ := by
    rw [hslide, norm_neg]; exact norm_mulVecE_le S₂ xHat₂
  have hsq : ‖packState x₁ xHat₂‖ ^ 2 ≤ (Real.sqrt (1 + ‖S₂‖ ^ 2) * ‖xHat₂‖) ^ 2 := by
    rw [norm_sq_packState, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg x₁, norm_nonneg S₂, norm_nonneg xHat₂]
  have hrhs : 0 ≤ Real.sqrt (1 + ‖S₂‖ ^ 2) * ‖xHat₂‖ := by positivity
  nlinarith [norm_nonneg (packState x₁ xHat₂)]

end BlockState

/-! ### Section 2: Partitioned LTI Plant and Standing Assumptions (A.1)–(A.6) -/

section PlantAndAssumptions

/-- Full state matrix `A = [A₁₁ A₁₂; A₂₁ A₂₂]` in Eq. (`eqn:system_eq_split_incerto`). -/
def fullA {n₁ n₂ : Type*} (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂

theorem fullA_def {n₁ n₂ : Type*} (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) :
    fullA A₁₁ A₁₂ A₂₁ A₂₂ = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := rfl

/-- Partitioned input matrix `B = [B₁; 0]` in Eq. (`eqn:system_eq_split_incerto`). -/
def fullB {n₁ n₂ m : Type*} (B₁ : Matrix n₁ m ℝ) : Matrix (n₁ ⊕ n₂) m ℝ :=
  fun k j ↦ Sum.elim (fun i ↦ B₁ i j) (fun _ ↦ 0) k

theorem fullB_def {n₁ n₂ m : Type*} (B₁ : Matrix n₁ m ℝ) :
    fullB (n₂ := n₂) B₁ = fun k j ↦ Sum.elim (fun i ↦ B₁ i j) (fun _ ↦ 0) k := rfl

@[simp]
lemma fullB_apply {n₁ n₂ m : Type*} (B₁ : Matrix n₁ m ℝ) (k : n₁ ⊕ n₂) (j : m) :
    fullB (n₂ := n₂) B₁ k j = Sum.elim (fun i ↦ B₁ i j) (fun _ ↦ 0) k := rfl

theorem fullB_eq_fromRows {n₁ n₂ m : Type*} (B₁ : Matrix n₁ m ℝ) :
    fullB (n₂ := n₂) B₁ = Matrix.fromRows B₁ 0 := by
  ext (i | i) j <;> simp [fullB]

/-- Partitioned uncertainty distribution matrix `D = [D₁; D₂]` in
Eq. (`eqn:system_eq_split_incerto`). -/
def fullD {n₁ n₂ h : Type*} (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ) :
    Matrix (n₁ ⊕ n₂) h ℝ :=
  fun k j ↦ Sum.elim (fun i ↦ D₁ i j) (fun i ↦ D₂ i j) k

theorem fullD_def {n₁ n₂ h : Type*} (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ) :
    fullD D₁ D₂ = fun k j ↦ Sum.elim (fun i ↦ D₁ i j) (fun i ↦ D₂ i j) k := rfl

@[simp]
lemma fullD_apply {n₁ n₂ h : Type*} (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ)
    (k : n₁ ⊕ n₂) (j : h) :
    fullD D₁ D₂ k j = Sum.elim (fun i ↦ D₁ i j) (fun i ↦ D₂ i j) k := rfl

theorem fullD_eq_fromRows {n₁ n₂ h : Type*} (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ) :
    fullD D₁ D₂ = Matrix.fromRows D₁ D₂ := by
  ext (i | i) j <;> simp [fullD]

/-- Output selector `C = [0 I]` selecting the unmeasured substate `y(t) = x₂(t - τ(t))`
in Eq. (`eqn:system_eq_split_incerto`). -/
def fullC {n₁ n₂ : Type*} [DecidableEq n₂] : Matrix n₂ (n₁ ⊕ n₂) ℝ :=
  fun j k ↦ Sum.elim (fun _ ↦ (0 : ℝ)) ((1 : Matrix n₂ n₂ ℝ) j) k

theorem fullC_def {n₁ n₂ : Type*} [DecidableEq n₂] :
    fullC (n₁ := n₁) =
      fun j k ↦ Sum.elim (fun _ ↦ (0 : ℝ)) ((1 : Matrix n₂ n₂ ℝ) j) k := rfl

@[simp]
lemma fullC_apply {n₁ n₂ : Type*} [DecidableEq n₂] (j : n₂) (k : n₁ ⊕ n₂) :
    fullC (n₁ := n₁) j k = Sum.elim (fun _ ↦ (0 : ℝ)) ((1 : Matrix n₂ n₂ ℝ) j) k := rfl

theorem fullC_eq_fromCols {n₁ n₂ : Type*} [DecidableEq n₂] :
    fullC (n₁ := n₁) = Matrix.fromCols 0 (1 : Matrix n₂ n₂ ℝ) := by
  ext j (i | i) <;> simp [fullC]

@[simp]
lemma fstState_mulVecE_fullA {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    fstState (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ x₂)) =
      mulVecE A₁₁ x₁ + mulVecE A₁₂ x₂ := by
  ext i
  simp [fstState, mulVecE, fullA, packState, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
lemma sndState_mulVecE_fullA {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    sndState (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState x₁ x₂)) =
      mulVecE A₂₁ x₁ + mulVecE A₂₂ x₂ := by
  ext j
  simp [sndState, mulVecE, fullA, packState, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
lemma fstState_mulVecE_fullB {n₁ n₂ m : Type*} [Fintype m]
    (B₁ : Matrix n₁ m ℝ) (u : EuclideanSpace ℝ m) :
    fstState (mulVecE (fullB (n₂ := n₂) B₁) u) = mulVecE B₁ u := by
  ext i; simp [fstState, mulVecE, fullB, Matrix.mulVec, dotProduct]

@[simp]
lemma sndState_mulVecE_fullB {n₁ n₂ m : Type*} [Fintype m]
    (B₁ : Matrix n₁ m ℝ) (u : EuclideanSpace ℝ m) :
    sndState (mulVecE (fullB (n₂ := n₂) B₁) u) = 0 := by
  ext j; simp [sndState, mulVecE, fullB, Matrix.mulVec, dotProduct]

@[simp]
lemma fstState_mulVecE_fullD {n₁ n₂ h : Type*} [Fintype h]
    (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ) (w : EuclideanSpace ℝ h) :
    fstState (mulVecE (fullD D₁ D₂) w) = mulVecE D₁ w := by
  ext i; simp [fstState, mulVecE, fullD, Matrix.mulVec, dotProduct]

@[simp]
lemma sndState_mulVecE_fullD {n₁ n₂ h : Type*} [Fintype h]
    (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ) (w : EuclideanSpace ℝ h) :
    sndState (mulVecE (fullD D₁ D₂) w) = mulVecE D₂ w := by
  ext j; simp [sndState, mulVecE, fullD, Matrix.mulVec, dotProduct]

@[simp]
lemma mulVecE_fullC_packState {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    mulVecE (fullC (n₁ := n₁)) (packState x₁ x₂) = x₂ := by
  ext j
  have h1 : ((1 : Matrix n₂ n₂ ℝ) *ᵥ x₂.ofLp) j = x₂.ofLp j := by simp
  simpa [mulVecE, fullC, packState, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h1

/-- Equivalence between the partitioned state dynamics (Eq. (2), `eqn:system_eq_split_incerto`)
and the packed full-state system (Eq. (1), `eqn:system_eq`): if `x₁` and `x₂` satisfy the split
ODEs at `t`, then `t ↦ packState (x₁ t) (x₂ t)` satisfies the full block-matrix ODE at `t`, and
`fullC` recovers the delayed unmeasured output `x₂(t - τ(t))`. -/
theorem hasDerivAt_packState_system {n₁ n₂ m h : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] [Fintype m] [Fintype h]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ m ℝ) (D₁ : Matrix n₁ h ℝ) (D₂ : Matrix n₂ h ℝ)
    (τ : ℝ → ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {u d : ℝ → EuclideanSpace ℝ m}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) + mulVecE B₁ (u t + d t) +
        mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) t)
    (hx₂ : HasDerivAt x₂
      (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (x₂ t) +
        mulVecE D₂ (δ (packState (x₁ t) (x₂ t)) t)) t) :
    HasDerivAt (fun s ↦ packState (x₁ s) (x₂ s))
      (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState (x₁ t) (x₂ t)) +
        mulVecE (fullB B₁) (u t + d t) +
        mulVecE (fullD D₁ D₂) (δ (packState (x₁ t) (x₂ t)) t)) t ∧
      mulVecE (fullC (n₁ := n₁)) (packState (x₁ (t - τ t)) (x₂ (t - τ t))) = x₂ (t - τ t) := by
  refine ⟨?_, mulVecE_fullC_packState (x₁ (t - τ t)) (x₂ (t - τ t))⟩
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
  have hsum := (inlCLM.hasFDerivAt.comp_hasDerivAt t hx₁).add
    (inrCLM.hasFDerivAt.comp_hasDerivAt t hx₂)
  have hfun : (⇑inlCLM ∘ x₁ + ⇑inrCLM ∘ x₂) =
      fun s ↦ packState (x₁ s) (x₂ s) := by
    ext s k
    cases k <;> simp [inlCLM, inrCLM, packState_def]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hpack :
      inlCLM (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) + mulVecE B₁ (u t + d t) +
          mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) +
        inrCLM (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (x₂ t) +
          mulVecE D₂ (δ (packState (x₁ t) (x₂ t)) t)) =
      packState
        (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) + mulVecE B₁ (u t + d t) +
          mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t))
        (mulVecE A₂₁ (x₁ t) + mulVecE A₂₂ (x₂ t) +
          mulVecE D₂ (δ (packState (x₁ t) (x₂ t)) t)) := by
    ext k
    cases k <;> simp [inlCLM, inrCLM, packState_def]
  rw [hpack, ← packState_fstState_sndState
    (mulVecE (fullA A₁₁ A₁₂ A₂₁ A₂₂) (packState (x₁ t) (x₂ t)) +
      mulVecE (fullB B₁) (u t + d t) +
      mulVecE (fullD D₁ D₂) (δ (packState (x₁ t) (x₂ t)) t))]
  simp only [fstState_add, sndState_add, fstState_mulVecE_fullA, sndState_mulVecE_fullA,
    fstState_mulVecE_fullB, sndState_mulVecE_fullB, fstState_mulVecE_fullD,
    sndState_mulVecE_fullD, add_zero]

/-- Assumption `(A.2)` (`hip:A0`, Eq. (`eqn:NormaFalha`)): the actuator fault `d(t)` is uniformly
norm-bounded by `α`. -/
def IsBoundedFault {m : Type*} [Fintype m] (d : ℝ → EuclideanSpace ℝ m) (α : ℝ) : Prop :=
  ∀ t : ℝ, ‖d t‖ ≤ α

/-- Assumption `(A.3)` (`hip:A5`): the time-varying measurement delay `τ(t) ≥ 0` is differentiable
with rate of variation bounded by `0 < rBar < 1`. -/
def IsAdmissibleDelay (τ : ℝ → ℝ) (rBar : ℝ) : Prop :=
  0 < rBar ∧ rBar < 1 ∧ (∀ t : ℝ, 0 ≤ τ t) ∧ Differentiable ℝ τ ∧
    ∀ t : ℝ, ‖deriv τ t‖ ≤ rBar

/-- Assumption `(A.5)` (`hip:A3`): a matrix has full column rank (`mulVec` injective). -/
def HasFullColumnRank {p q : Type*} [Fintype q] (B : Matrix p q ℝ) : Prop :=
  Function.Injective B.mulVec

/-- Full column rank (`Function.Injective B.mulVec`) is equivalent to
`B.rank = Fintype.card q`. -/
theorem hasFullColumnRank_iff_rank_eq_card {p q : Type*} [Finite p] [Fintype q]
    (B : Matrix p q ℝ) :
    HasFullColumnRank B ↔ B.rank = Fintype.card q := by
  classical
  have := Fintype.ofFinite p
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).symm.trans
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card B)

/-- `fullB B₁ = [B₁; 0]` has full column rank if and only if `B₁` has full column rank. -/
theorem hasFullColumnRank_fullB_iff {n₁ n₂ m : Type*} [Fintype m] (B₁ : Matrix n₁ m ℝ) :
    HasFullColumnRank (fullB (n₂ := n₂) B₁) ↔ HasFullColumnRank B₁ := by
  refine ⟨fun hB u v huv ↦ hB ?_, fun hB₁ u v huv ↦ hB₁ ?_⟩
  · ext (i | j)
    · exact congr_fun huv i
    · simp [fullB, Matrix.mulVec, dotProduct]
  · ext i
    exact congr_fun huv (Sum.inl i)

/-- Assumption `(A.6)` (`hip:A4`): the parametric uncertainty `δ(x, t)` satisfies
`‖δ(x, t)‖ ≤ deltaBar * ‖x‖` with `deltaBar > 0`. -/
def IsMatchedParamUncertainty {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [Fintype h]
    (δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h) (deltaBar : ℝ) : Prop :=
  0 < deltaBar ∧ ∀ (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ), ‖δ x t‖ ≤ deltaBar * ‖x‖

end PlantAndAssumptions

/-! ### Section 3.1: Open-Loop Delay Predictor and Residual Error Bound -/

section DelayPredictor

/-- Open-loop predictor `x̂₂(t)` for the delayed unmeasured state `y(t) = x₂(t - τ(t))`
(Eq. (`eqn:xh2_VOC`)):
`x̂₂(t) = exp(τ(t) • A₂₂) y(t) + ∫_{t - τ(t)}^t exp((t - θ) • A₂₂) A₂₁ x₁(θ) dθ`. -/
noncomputable def predictorX2 {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (τ : ℝ → ℝ) (x₁ : ℝ → EuclideanSpace ℝ n₁) (y : ℝ → EuclideanSpace ℝ n₂)
    (t : ℝ) : EuclideanSpace ℝ n₂ :=
  mulVecE (NormedSpace.exp (τ t • A₂₂)) (y t) +
    ∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ)

theorem predictorX2_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (τ : ℝ → ℝ) (x₁ : ℝ → EuclideanSpace ℝ n₁) (y : ℝ → EuclideanSpace ℝ n₂) (t : ℝ) :
    predictorX2 A₂₁ A₂₂ τ x₁ y t =
      mulVecE (NormedSpace.exp (τ t • A₂₂)) (y t) +
        ∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ) := rfl

/-- Exact variation-of-constants representation of `x₂(t)` on `[t - τ(t), t]`
(Eq. (`eqn:x2_VOC_incerto`)), derived from `Matrix.eq_linearVariationOfConstants_of_hasDerivAt`. -/
theorem x2_eq_variationOfConstants {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype h] (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t d : ℝ}
    (hd : 0 ≤ d) (hx₂_cont : ContinuousOn x₂ (Set.Icc (t - d) t))
    (hf_int : IntervalIntegrable
      (fun θ ↦ mulVecE A₂₁ (x₁ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))
      volume (t - d) t)
    (hx₂_deriv : ∀ θ ∈ Set.Ioo (t - d) t,
      HasDerivAt x₂
        (mulVecE A₂₁ (x₁ θ) + mulVecE A₂₂ (x₂ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))
        θ) :
    x₂ t = mulVecE (NormedSpace.exp (d • A₂₂)) (x₂ (t - d)) +
      ∫ θ in (t - d)..t,
        mulVecE (NormedSpace.exp ((t - θ) • A₂₂))
          (mulVecE A₂₁ (x₁ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ)) := by
  let eL : EuclideanSpace ℝ n₂ ≃L[ℝ] (n₂ → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : n₂ ↦ ℝ)
  let fRaw : ℝ → n₂ → ℝ := fun θ ↦
    eL (mulVecE A₂₁ (x₁ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))
  let xRaw : ℝ → n₂ → ℝ := fun θ ↦ eL (x₂ θ)
  have hab : t - d ≤ t := by linarith
  have hxRaw_cont : ContinuousOn xRaw (Set.Icc (t - d) t) :=
    eL.continuous.comp_continuousOn hx₂_cont
  have hfRaw_int : IntervalIntegrable fRaw volume (t - d) t :=
    ⟨eL.toContinuousLinearMap.integrable_comp hf_int.1,
      eL.toContinuousLinearMap.integrable_comp hf_int.2⟩
  have hderivRaw : ∀ θ ∈ Set.Ioo (t - d) t, HasDerivAt xRaw (A₂₂ *ᵥ xRaw θ + fRaw θ) θ := by
    intro θ hθ
    refine (eL.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hx₂_deriv θ hθ)).congr_deriv ?_
    ext j
    change ((mulVecE A₂₁ (x₁ θ) + mulVecE A₂₂ (x₂ θ) +
      mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ)).ofLp) j =
      (A₂₂ *ᵥ (x₂ θ).ofLp +
        (mulVecE A₂₁ (x₁ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ)).ofLp) j
    simp [mulVecE, add_comm, add_left_comm]
  have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt hab hxRaw_cont hfRaw_int
    hderivRaw t (Set.right_mem_Icc.mpr hab)
  have hcomp_int : IntervalIntegrable
      (fun θ ↦ NormedSpace.exp ((t - θ) • A₂₂) *ᵥ fRaw θ) volume (t - d) t := by
    let φ : Matrix n₂ n₂ ℝ →ₗ[ℝ] ((n₂ → ℝ) →L[ℝ] (n₂ → ℝ)) :=
      { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    have hexp : Continuous fun θ : ℝ ↦ φ (NormedSpace.exp ((t - θ) • A₂₂)) :=
      φ.continuous_of_finiteDimensional.comp
        ((continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_exp_smul_const A₂₂ s).continuousAt).comp
          (continuous_const.sub continuous_id))
    refine ⟨?_, by simp [hab]⟩
    have hmeas : AEStronglyMeasurable
        (fun θ ↦ φ (NormedSpace.exp ((t - θ) • A₂₂)) (fRaw θ))
        (volume.restrict (Set.Ioc (t - d) t)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hexp.aestronglyMeasurable.prodMk hfRaw_int.1.aestronglyMeasurable)
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hexp.continuousOn
    refine (hfRaw_int.1.norm.mul_const (max C 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hθu : θ ∈ Set.uIcc (t - d) t := by
      rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hθ
    exact (((φ (NormedSpace.exp ((t - θ) • A₂₂))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC θ hθu).trans (le_max_left C 0))
        (norm_nonneg _))).trans_eq (mul_comm (max C 0) ‖fRaw θ‖)
  have hlift := congr_arg eL.symm hvoc
  have hsub : t - (t - d) = d := by ring
  rw [Matrix.linearVariationOfConstants_def, hsub, map_add] at hlift
  have hcomm : eL.symm (∫ θ in (t - d)..t, NormedSpace.exp ((t - θ) • A₂₂) *ᵥ fRaw θ) =
      ∫ θ in (t - d)..t, eL.symm (NormedSpace.exp ((t - θ) • A₂₂) *ᵥ fRaw θ) :=
    (eL.symm.toContinuousLinearMap.intervalIntegral_comp_comm hcomp_int).symm
  rw [hcomm] at hlift
  exact hlift

/-- Residual prediction error `x̃₂(t) = x₂(t) - x̂₂(t)`. -/
def predErrorX2 {n₂ : Type*} (x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂) (t : ℝ) :
    EuclideanSpace ℝ n₂ :=
  x₂ t - xHat₂ t

theorem predErrorX2_def {n₂ : Type*} (x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂) (t : ℝ) :
    predErrorX2 x₂ xHat₂ t = x₂ t - xHat₂ t := rfl

@[simp] lemma predErrorX2_apply {n₂ : Type*} (x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂) (t : ℝ) :
    predErrorX2 x₂ xHat₂ t = x₂ t - xHat₂ t := rfl

lemma predErrorX2_self {n₂ : Type*} (x₂ : ℝ → EuclideanSpace ℝ n₂) (t : ℝ) :
    predErrorX2 x₂ x₂ t = 0 := sub_self (x₂ t)

/-- Exact integral formula for the residual prediction error `x̃₂(t)`
(Eq. (`eqn:x2_VOC_incerto_erro`)):
`x̃₂(t) = ∫_{t - τ(t)}^t exp((t - θ) • A₂₂) D₂ δ(x(θ), θ) dθ`. -/
theorem predErrorX2_eq_integral {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype h] (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (τ : ℝ → ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t : ℝ}
    (hτ : 0 ≤ τ t) (hx₂_cont : ContinuousOn x₂ (Set.Icc (t - τ t) t))
    (hx₁_int : IntervalIntegrable
      (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ))
      volume (t - τ t) t)
    (hδ_int : IntervalIntegrable
      (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂) (δ (packState (x₁ θ) (x₂ θ)) θ))
      volume (t - τ t) t)
    (hf_int : IntervalIntegrable
      (fun θ ↦ mulVecE A₂₁ (x₁ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))
      volume (t - τ t) t)
    (hx₂_deriv : ∀ θ ∈ Set.Ioo (t - τ t) t,
      HasDerivAt x₂
        (mulVecE A₂₁ (x₁ θ) + mulVecE A₂₂ (x₂ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))
        θ) :
    predErrorX2 x₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s))) t =
      ∫ θ in (t - τ t)..t,
        mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂) (δ (packState (x₁ θ) (x₂ θ)) θ) := by
  have hx₂_voc := x2_eq_variationOfConstants A₂₁ A₂₂ D₂ hτ hx₂_cont hf_int hx₂_deriv
  rw [predErrorX2_apply, predictorX2_def, hx₂_voc]
  have hcongr :
      (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂))
        (mulVecE A₂₁ (x₁ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))) =
      (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ) +
        mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂) (δ (packState (x₁ θ) (x₂ θ)) θ)) := by
    ext θ; simp [mulVecE_add]
  rw [hcongr, intervalIntegral.integral_add hx₁_int hδ_int]
  abel

/-- In the absence of parametric uncertainties (`δ = 0`), the predictor recovers `x₂(t)`
exactly (`x̃₂(t) = 0`). -/
theorem predErrorX2_eq_zero_of_zero_uncertainty {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (τ : ℝ → ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂} {t : ℝ}
    (hτ : 0 ≤ τ t) (hx₂_cont : ContinuousOn x₂ (Set.Icc (t - τ t) t))
    (hx₁_int : IntervalIntegrable
      (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ))
      volume (t - τ t) t)
    (hf_int : IntervalIntegrable (fun θ ↦ mulVecE A₂₁ (x₁ θ)) volume (t - τ t) t)
    (hx₂_deriv : ∀ θ ∈ Set.Ioo (t - τ t) t,
      HasDerivAt x₂ (mulVecE A₂₁ (x₁ θ) + mulVecE A₂₂ (x₂ θ)) θ) :
    predErrorX2 x₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s))) t = 0 := by
  have h := predErrorX2_eq_integral A₂₁ A₂₂ (0 : Matrix n₂ Unit ℝ) τ (δ := 0) hτ hx₂_cont
    hx₁_int (by simp [intervalIntegrable_const])
    (by simp [hf_int]) (by simpa using hx₂_deriv)
  rw [h]
  simp

/-- Uniform norm bound on the residual prediction error `x̃₂(t)` (repaired Eq. (9)):
for any uniform kernel bound `M ≥ 0` on `‖exp(s • A₂₂) * D₂‖` for `s ∈ [0, τ(t)]` and any
trajectory norm bound `X ≥ 0` on `[t - τ(t), t]`,
`‖x̃₂(t)‖ ≤ τ(t) * deltaBar * M * X`. -/
theorem norm_predErrorX2_le {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype h] [DecidableEq h] (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t d deltaBar M X : ℝ}
    (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hkernel : ∀ s ∈ Set.Icc (0 : ℝ) d, ‖NormedSpace.exp (s • A₂₂) * D₂‖ ≤ M)
    (hx_bound : ∀ θ ∈ Set.Icc (t - d) t, ‖packState (x₁ θ) (x₂ θ)‖ ≤ X)
    (hint_norm : IntervalIntegrable
      (fun θ ↦ ‖mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
        (δ (packState (x₁ θ) (x₂ θ)) θ)‖)
      volume (t - d) t) :
    ‖∫ θ in (t - d)..t,
      mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂) (δ (packState (x₁ θ) (x₂ θ)) θ)‖ ≤
      d * deltaBar * M * X := by
  have hab : t - d ≤ t := by linarith
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂)
      (δ (packState (x₁ θ) (x₂ θ)) θ)) hab
  have h2 : (∫ θ in (t - d)..t,
      ‖mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂) (δ (packState (x₁ θ) (x₂ θ)) θ)‖) ≤
      ∫ _θ in (t - d)..t, deltaBar * M * X ∂volume := by
    refine intervalIntegral.integral_mono_on hab hint_norm
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ deltaBar * M * X)
        volume (t - d) t) fun θ hθ ↦ ?_
    have hs : t - θ ∈ Set.Icc (0 : ℝ) d := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    calc
      ‖mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂) (δ (packState (x₁ θ) (x₂ θ)) θ)‖
        ≤ ‖NormedSpace.exp ((t - θ) • A₂₂) * D₂‖ * ‖δ (packState (x₁ θ) (x₂ θ)) θ‖ :=
          norm_mulVecE_le _ _
      _ ≤ M * (deltaBar * ‖packState (x₁ θ) (x₂ θ)‖) :=
          mul_le_mul (hkernel _ hs) (hδ.2 _ θ) (norm_nonneg _) hM
      _ ≤ M * (deltaBar * X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx_bound θ hθ) hδ.1.le) hM
      _ = deltaBar * M * X := by ring
  simpa [intervalIntegral.integral_const, mul_assoc, mul_left_comm, mul_comm] using h1.trans h2

/-- Pointwise norm bound on the residual prediction error `x̃₂(t) = x₂(t) - x̂₂(t)` (repaired
Eq. (9)): combining `predErrorX2_eq_integral` and `norm_predErrorX2_le` yields
`‖predErrorX2 x₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s))) t‖ ≤
τ t * deltaBar * M * X`. -/
theorem norm_predErrorX2_apply_le {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype h] [DecidableEq h]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (τ : ℝ → ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t deltaBar M X : ℝ}
    (hτ : 0 ≤ τ t) (hM : 0 ≤ M)
    (hδ : IsMatchedParamUncertainty δ deltaBar)
    (hkernel : ∀ s ∈ Set.Icc (0 : ℝ) (τ t), ‖NormedSpace.exp (s • A₂₂) * D₂‖ ≤ M)
    (hx_bound : ∀ θ ∈ Set.Icc (t - τ t) t, ‖packState (x₁ θ) (x₂ θ)‖ ≤ X)
    (hx₂_cont : ContinuousOn x₂ (Set.Icc (t - τ t) t))
    (hx₁_int : IntervalIntegrable
      (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ))
      volume (t - τ t) t)
    (hδ_int : IntervalIntegrable
      (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * D₂) (δ (packState (x₁ θ) (x₂ θ)) θ))
      volume (t - τ t) t)
    (hf_int : IntervalIntegrable
      (fun θ ↦ mulVecE A₂₁ (x₁ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))
      volume (t - τ t) t)
    (hx₂_deriv : ∀ θ ∈ Set.Ioo (t - τ t) t,
      HasDerivAt x₂
        (mulVecE A₂₁ (x₁ θ) + mulVecE A₂₂ (x₂ θ) + mulVecE D₂ (δ (packState (x₁ θ) (x₂ θ)) θ))
        θ) :
    ‖predErrorX2 x₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s))) t‖ ≤
      τ t * deltaBar * M * X := by
  rw [predErrorX2_eq_integral A₂₁ A₂₂ D₂ τ hτ hx₂_cont hx₁_int hδ_int hf_int hx₂_deriv]
  exact norm_predErrorX2_le A₂₂ D₂ hτ hM hδ hkernel hx_bound hδ_int.norm

end DelayPredictor

/-! ### Section 3.2–3.3: Nonlinear Super-Twisting Observer and Fault Reconstruction -/

section SuperTwistingObserver

/-- Super-Twisting Algorithm (STA) injection term `ν` in Eq. (`eqn:obsSTA`):
`ν = -k₁ (x̃₁ / ‖x̃₁‖^{1/2}) + k₂ x̃₁ + ξ̂` (continuously extended by `0` at `x̃₁ = 0`). -/
noncomputable def staCorrection {n₁ : Type*} [Fintype n₁] (k₁ k₂ : ℝ)
    (xTilde₁ xiHat : EuclideanSpace ℝ n₁) : EuclideanSpace ℝ n₁ :=
  (-(k₁ / Real.sqrt ‖xTilde₁‖)) • xTilde₁ + k₂ • xTilde₁ + xiHat

theorem staCorrection_def {n₁ : Type*} [Fintype n₁] (k₁ k₂ : ℝ)
    (xTilde₁ xiHat : EuclideanSpace ℝ n₁) :
    staCorrection k₁ k₂ xTilde₁ xiHat =
      (-(k₁ / Real.sqrt ‖xTilde₁‖)) • xTilde₁ + k₂ • xTilde₁ + xiHat := rfl

/-- Right-hand side of the STA integral state `ξ̂̇ = -k₃ (x̃₁ / ‖x̃₁‖) - k₄ x̃₁` in
Eq. (`eqn:obsSTA`). -/
noncomputable def staIntegralRhs {n₁ : Type*} [Fintype n₁] (k₃ k₄ : ℝ)
    (xTilde₁ : EuclideanSpace ℝ n₁) : EuclideanSpace ℝ n₁ :=
  (-(k₃ / ‖xTilde₁‖)) • xTilde₁ - k₄ • xTilde₁

theorem staIntegralRhs_def {n₁ : Type*} [Fintype n₁] (k₃ k₄ : ℝ)
    (xTilde₁ : EuclideanSpace ℝ n₁) :
    staIntegralRhs k₃ k₄ xTilde₁ = (-(k₃ / ‖xTilde₁‖)) • xTilde₁ - k₄ • xTilde₁ := rfl

@[simp] lemma staCorrection_zero {n₁ : Type*} [Fintype n₁] (k₁ k₂ : ℝ)
    (xiHat : EuclideanSpace ℝ n₁) : staCorrection k₁ k₂ 0 xiHat = xiHat := by
  simp [staCorrection]

@[simp] lemma staIntegralRhs_zero {n₁ : Type*} [Fintype n₁] (k₃ k₄ : ℝ) :
    staIntegralRhs k₃ k₄ (0 : EuclideanSpace ℝ n₁) = 0 := by simp [staIntegralRhs]

/-- Estimation error dynamics `x̃̇₁ = A₁₁ x̃₁ + A₁₂ x̃₂ + B₁ d + D₁ δ(x, t) - ν`
(Eq. (`eqn:DinErrSTA`)), obtained by subtracting the STA observer (`eqn:obsSTA`) from
the `x₁`-dynamics in (`eqn:system_eq_split_incerto`). -/
theorem hasDerivAt_estErrorX1 {n₁ n₂ m h : Type*} [Fintype n₁] [Fintype n₂] [Fintype m] [Fintype h]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) (B₁ : Matrix n₁ m ℝ) (D₁ : Matrix n₁ h ℝ)
    {x₁ xHat₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {u d : ℝ → EuclideanSpace ℝ m}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h}
    {ν : ℝ → EuclideanSpace ℝ n₁} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) + mulVecE B₁ (u t + d t) +
        mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) t)
    (hxHat₁ : HasDerivAt xHat₁
      (mulVecE A₁₁ (xHat₁ t) + mulVecE A₁₂ (xHat₂ t) + mulVecE B₁ (u t) + ν t) t) :
    HasDerivAt (fun s ↦ x₁ s - xHat₁ s)
      (mulVecE A₁₁ (x₁ t - xHat₁ t) + mulVecE A₁₂ (predErrorX2 x₂ xHat₂ t) +
        mulVecE B₁ (d t) + mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t) - ν t) t := by
  refine (hx₁.sub hxHat₁).congr_deriv ?_
  simp only [predErrorX2_apply, mulVecE_sub, mulVecE_add]
  abel

/-- Estimation error dynamics specialized to the Super-Twisting Algorithm injection
`ν(t) = staCorrection k₁ k₂ (x₁(t) - x̂₁(t)) ξ̂(t)` (Eqs. (`eqn:DinErrSTA`),
(`eqn:observer_full_version`)). -/
theorem hasDerivAt_estErrorX1_sta {n₁ n₂ m h : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    [Fintype h]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) (B₁ : Matrix n₁ m ℝ) (D₁ : Matrix n₁ h ℝ)
    (k₁ k₂ : ℝ) {x₁ xHat₁ xiHat : ℝ → EuclideanSpace ℝ n₁} {x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {u d : ℝ → EuclideanSpace ℝ m}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) + mulVecE B₁ (u t + d t) +
        mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) t)
    (hxHat₁ : HasDerivAt xHat₁
      (mulVecE A₁₁ (xHat₁ t) + mulVecE A₁₂ (xHat₂ t) + mulVecE B₁ (u t) +
        staCorrection k₁ k₂ (x₁ t - xHat₁ t) (xiHat t)) t) :
    HasDerivAt (fun s ↦ x₁ s - xHat₁ s)
      (mulVecE A₁₁ (x₁ t - xHat₁ t) + mulVecE A₁₂ (predErrorX2 x₂ xHat₂ t) +
        mulVecE B₁ (d t) + mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t) -
        staCorrection k₁ k₂ (x₁ t - xHat₁ t) (xiHat t)) t :=
  hasDerivAt_estErrorX1 A₁₁ A₁₂ B₁ D₁
    (ν := fun s ↦ staCorrection k₁ k₂ (x₁ s - xHat₁ s) (xiHat s)) hx₁ hxHat₁

/-- On the observer sliding manifold (`x̃₁(t) = 0` and `x̃̇₁(t) = 0`), the STA integral state
satisfies `ξ̂(t) = B₁ d(t) + D₁ δ(x(t), t) + A₁₂ x̃₂(t)` (Eqs. (`eqn:DinErrSTA_deslizamento`),
(`eqn:definehatxi`)). -/
theorem hatXi_eq_on_sta_sliding {n₁ n₂ m h : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    [Fintype h] (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) (B₁ : Matrix n₁ m ℝ)
    (D₁ : Matrix n₁ h ℝ) (k₁ k₂ : ℝ) {x₁ xHat₁ : EuclideanSpace ℝ n₁}
    {xTilde₂ : EuclideanSpace ℝ n₂} {d : EuclideanSpace ℝ m} {w : EuclideanSpace ℝ h}
    {xiHat : EuclideanSpace ℝ n₁}
    (hslide_pos : x₁ - xHat₁ = 0)
    (hslide_vel :
      mulVecE A₁₁ (x₁ - xHat₁) + mulVecE A₁₂ xTilde₂ + mulVecE B₁ d + mulVecE D₁ w -
        staCorrection k₁ k₂ (x₁ - xHat₁) xiHat = 0) :
    xiHat = mulVecE B₁ d + mulVecE D₁ w + mulVecE A₁₂ xTilde₂ := by
  rw [hslide_pos, mulVecE_zero, zero_add, staCorrection_zero] at hslide_vel
  exact (sub_eq_zero.mp hslide_vel).symm.trans (by abel)

/-- Trajectory-level STA sliding-manifold characterization (Eqs. (`eqn:DinErrSTA`),
(`eqn:DinErrSTA_deslizamento`), (`eqn:definehatxi`)): deriving `x̃̇₁(t) = 0` on
`Set.Ici t₀` from `x₁(t) = x̂₁(t)` (`t ≥ t₀`) yields
`ξ̂(t) = B₁ d(t) + D₁ δ(x(t), t) + A₁₂ x̃₂(t)` and `HasDerivAt xiHat 0 t`. -/
theorem hatXi_eq_of_sta_sliding_traj {n₁ n₂ m h : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype m] [Fintype h]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) (B₁ : Matrix n₁ m ℝ) (D₁ : Matrix n₁ h ℝ)
    (k₁ k₂ k₃ k₄ : ℝ)
    {x₁ xHat₁ xiHat : ℝ → EuclideanSpace ℝ n₁} {x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {u d : ℝ → EuclideanSpace ℝ m}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t₀ : ℝ}
    (hx₁ : ∀ t ≥ t₀,
      HasDerivAt x₁
        (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) + mulVecE B₁ (u t + d t) +
          mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t)) t)
    (hxHat₁ : ∀ t ≥ t₀,
      HasDerivAt xHat₁
        (mulVecE A₁₁ (xHat₁ t) + mulVecE A₁₂ (xHat₂ t) + mulVecE B₁ (u t) +
          staCorrection k₁ k₂ (x₁ t - xHat₁ t) (xiHat t)) t)
    (hxiHat : ∀ t ≥ t₀,
      HasDerivAt xiHat (staIntegralRhs k₃ k₄ (x₁ t - xHat₁ t)) t)
    (hslide_pos : ∀ t ≥ t₀, x₁ t = xHat₁ t) :
    ∀ t ≥ t₀,
      xiHat t =
        mulVecE B₁ (d t) + mulVecE D₁ (δ (packState (x₁ t) (x₂ t)) t) +
          mulVecE A₁₂ (predErrorX2 x₂ xHat₂ t) ∧
      HasDerivAt xiHat 0 t := by
  intro t ht
  have hpos_t : x₁ t - xHat₁ t = 0 := sub_eq_zero.mpr (hslide_pos t ht)
  have hzero : HasDerivWithinAt (fun s ↦ x₁ s - xHat₁ s) 0 (Set.Ici t₀) t :=
    (hasDerivWithinAt_const t (Set.Ici t₀) (0 : EuclideanSpace ℝ n₁)).congr
      (fun s hs ↦ sub_eq_zero.mpr (hslide_pos s hs)) hpos_t
  have hvel_t := UniqueDiffWithinAt.eq_deriv (Set.Ici t₀) (uniqueDiffOn_Ici t₀ t ht)
    (hasDerivAt_estErrorX1_sta A₁₁ A₁₂ B₁ D₁ k₁ k₂ (hx₁ t ht) (hxHat₁ t ht)).hasDerivWithinAt
    hzero
  refine ⟨hatXi_eq_on_sta_sliding A₁₁ A₁₂ B₁ D₁ k₁ k₂ hpos_t hvel_t, ?_⟩
  have hd := hxiHat t ht
  rwa [hpos_t, staIntegralRhs_zero] at hd

/-- Under Assumption `(A.5)` (`HasFullColumnRank B₁`), the canonical Moore–Penrose
pseudoinverse satisfies `B₁.pinv = (B₁ᵀ * B₁)⁻¹ * B₁ᵀ` (line 427). -/
theorem pinv_eq_transpose_mul_self_inv {n₁ m : Type*} [Fintype n₁] [Fintype m]
    [DecidableEq m] {B₁ : Matrix n₁ m ℝ} (hB₁ : HasFullColumnRank B₁) :
    B₁.pinv = (B₁ᵀ * B₁)⁻¹ * B₁ᵀ := by
  simpa using Matrix.pinv_eq_of_mulVec_injective hB₁

/-- Under Assumption `(A.5)` (`HasFullColumnRank B₁`), `B₁.pinv * B₁ = 1`. -/
theorem pinv_mul_self_of_hasFullColumnRank {n₁ m : Type*} [Fintype n₁] [Fintype m]
    [DecidableEq m] {B₁ : Matrix n₁ m ℝ} (hB₁ : HasFullColumnRank B₁) :
    B₁.pinv * B₁ = 1 := by
  have hunit : IsUnit (B₁ᵀ * B₁) := by
    simpa using (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B₁).mpr hB₁
  rw [pinv_eq_transpose_mul_self_inv hB₁, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (B₁ᵀ * B₁) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- Exact actuator fault reconstruction `d(t) = B₁.pinv *ᵥ ξ̂(t)` on the STA sliding manifold
when parametric uncertainties vanish (`w = 0`, `x̃₂ = 0`) and `B₁` has full column rank
(lines 320, 337, 653). -/
theorem fault_reconstruction_of_zero_uncertainty {n₁ n₂ m h : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype m] [Fintype h]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) {B₁ : Matrix n₁ m ℝ} (D₁ : Matrix n₁ h ℝ)
    (k₁ k₂ : ℝ) {x₁ xHat₁ : EuclideanSpace ℝ n₁} {d : EuclideanSpace ℝ m}
    {xiHat : EuclideanSpace ℝ n₁} (hB₁ : HasFullColumnRank B₁)
    (hslide_pos : x₁ - xHat₁ = 0)
    (hslide_vel :
      mulVecE A₁₁ (x₁ - xHat₁) + mulVecE A₁₂ 0 + mulVecE B₁ d + mulVecE D₁ 0 -
        staCorrection k₁ k₂ (x₁ - xHat₁) xiHat = 0) :
    mulVecE B₁.pinv xiHat = d := by
  classical
  have hxi := hatXi_eq_on_sta_sliding A₁₁ A₁₂ B₁ D₁ k₁ k₂ hslide_pos hslide_vel
  simp only [mulVecE_zero, add_zero] at hxi
  rw [hxi, mulVecE_mulVecE, pinv_mul_self_of_hasFullColumnRank hB₁, one_mulVecE]

/-- Trajectory-level actuator fault reconstruction `B₁.pinv *ᵥ ξ̂(t) = d(t)` and
`HasDerivAt xiHat 0 t` on the STA sliding manifold (`x₁(t) = x̂₁(t)` for `t ≥ t₀`) in the
uncertainty-free regime (`δ = 0`, `x̃₂(t) = 0`) under Assumption `(A.5)`
(lines 320, 337, 653). -/
theorem fault_reconstruction_of_sta_sliding_traj {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype m]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ) {B₁ : Matrix n₁ m ℝ}
    (k₁ k₂ k₃ k₄ : ℝ)
    {x₁ xHat₁ xiHat : ℝ → EuclideanSpace ℝ n₁} {x₂ xHat₂ : ℝ → EuclideanSpace ℝ n₂}
    {u d : ℝ → EuclideanSpace ℝ m} {t₀ : ℝ}
    (hB₁ : HasFullColumnRank B₁)
    (hx₁ : ∀ t ≥ t₀,
      HasDerivAt x₁ (mulVecE A₁₁ (x₁ t) + mulVecE A₁₂ (x₂ t) + mulVecE B₁ (u t + d t)) t)
    (hxHat₁ : ∀ t ≥ t₀,
      HasDerivAt xHat₁
        (mulVecE A₁₁ (xHat₁ t) + mulVecE A₁₂ (xHat₂ t) + mulVecE B₁ (u t) +
          staCorrection k₁ k₂ (x₁ t - xHat₁ t) (xiHat t)) t)
    (hxiHat : ∀ t ≥ t₀,
      HasDerivAt xiHat (staIntegralRhs k₃ k₄ (x₁ t - xHat₁ t)) t)
    (hslide_pos : ∀ t ≥ t₀, x₁ t = xHat₁ t)
    (herr₂ : ∀ t ≥ t₀, predErrorX2 x₂ xHat₂ t = 0) :
    ∀ t ≥ t₀, mulVecE B₁.pinv (xiHat t) = d t ∧ HasDerivAt xiHat 0 t := by
  classical
  intro t ht
  have hx₁' : ∀ s ≥ t₀,
      HasDerivAt x₁
        (mulVecE A₁₁ (x₁ s) + mulVecE A₁₂ (x₂ s) + mulVecE B₁ (u s + d s) +
          mulVecE (0 : Matrix n₁ Unit ℝ) (0 : EuclideanSpace ℝ Unit)) s := by
    intro s hs; simpa using hx₁ s hs
  obtain ⟨hxi, hxi_deriv⟩ :=
    hatXi_eq_of_sta_sliding_traj A₁₁ A₁₂ B₁ (0 : Matrix n₁ Unit ℝ) k₁ k₂ k₃ k₄
      (δ := 0) hx₁' hxHat₁ hxiHat hslide_pos t ht
  rw [herr₂ t ht, mulVecE_zero, zero_mulVecE, add_zero, add_zero] at hxi
  refine ⟨?_, hxi_deriv⟩
  rw [hxi, mulVecE_mulVecE, pinv_mul_self_of_hasFullColumnRank hB₁, one_mulVecE]

end SuperTwistingObserver

end Papers.arxiv_2507_21281
