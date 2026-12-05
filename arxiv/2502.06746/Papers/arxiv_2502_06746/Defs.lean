module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Białożyt, "Medial Axis in
   Pseudo-Euclidean Spaces", arXiv:2502.06746, https://arxiv.org/abs/2502.06746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.EReal.Lattice
public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pseudo-Euclidean Spaces, Medial Axis, Vacant Axis, and Acausal Sets

Core definitions and Section 1–2 foundational results from Adam Białożyt,
*Medial Axis in Pseudo-Euclidean Spaces* (`arXiv:2502.06746v1`):

1. **Canonical normalized pseudo-Euclidean space** $\mathbb{R}_{(l,p)}$ modeled on
   `EuclideanSpace ℝ (Fin (l + p))`: diagonal signature operator `sigOp`, symmetric matrix
   `signatureMatrix`, pseudo-scalar product `pseudoInner`, continuous bilinear map
   `pseudoInnerCLM`, nondegenerate quadratic form `pseudoQuad`, block Euclidean norms
   `leftNorm` ($\|\cdot\|_l$) and `rightNorm` ($\|\cdot\|_p$), and isometric bridges to
   `PseudoEuclidean.signatureBilin` and `PseudoEuclidean.signatureQuad`.
2. **Spectral reduction (Section 1)**: every nondegenerate quadratic form $Q$ on
   `EuclideanSpace ℝ (Fin n)` admits a unique symmetric matrix $A$, an orthonormal eigenbasis with
   nonincreasing nonzero eigenvalues, and a linear isometry onto $\mathbb{R}_{(l,p)}$ with
   $(l, p) = (\mathrm{sigPos}(Q), \mathrm{sigNeg}(Q))$.
3. **Causal classification and pseudo-balls (Section 1)**: `IsSpacelike`, `IsLightlike`,
   `IsIsotropic`, 2-plane classification (`IsEuclideanSubspace2D`, `IsPseudoEuclideanSubspace2D`,
   `IsIsotropicSubspace2D`), `pseudoBall`, and `closedPseudoBall`.
4. **Medial axis, vacant axis, acausality, and pseudo-Lipschitz sets (Sections 2–3)**:
   `pseudoDistSqEReal`, `pseudoDistSq`, `closestPoints`, `medialAxis`, `vacantAxis`,
   `IsAcausal`, `IsPseudoLipschitz`, and `closestPoints_eq_singleton_of_mem` /
   `disjoint_medialAxis_of_isAcausal`.

## Source correspondence

- `main.tex`:
  - Section 1 (`L52-80`): `signatureMatrix`, `sigOp`, `pseudoInner`, `pseudoQuad`,
    `leftNorm`, `rightNorm`, `exists_unique_symmMatrix_quadraticForm`,
    `exists_orthonormalBasis_diagonal_quadraticForm`, `nonempty_isometryEquiv_pseudoQuad`,
    `IsSpacelike`, `IsLightlike`, `IsIsotropic`, `IsEuclideanSubspace2D`,
    `IsPseudoEuclideanSubspace2D`, `IsIsotropicSubspace2D`, `pseudoBall`, `closedPseudoBall`.
  - Section 2 (`L82-100`): `pseudoDistSqEReal`, `pseudoDistSq`, `closestPoints`,
    `medialAxis`, `vacantAxis`, `IsAcausal`, `IsPseudoLipschitz`, `IsPseudoLipschitz.isAcausal`.
  - Section 3, Theorem (`\label{medial axis of acausal set}`, `L104-109`):
    `closestPoints_eq_singleton_of_mem`, `disjoint_medialAxis_of_isAcausal`.

## Formalization Notes

None in this module (the quadratic triangle inequalities in `main.tex:73-75` are disproved in
`Errata.lean`).
-/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2502_06746

/-! ### Canonical Normalized Pseudo-Euclidean Space `ℝ_{(l,p)}` -/

section CanonicalSpace

/-- Ambient finite-dimensional Euclidean carrier for $\mathbb{R}_{(l,p)}$. -/
abbrev PseudoEuclid (l p : ℕ) : Type := EuclideanSpace ℝ (Fin (l + p))

/-- Diagonal signature sign vector assigning `+1` to indices `< l` and `-1` to indices `≥ l`. -/
def signatureSign (l p : ℕ) : Fin (l + p) → ℝ :=
  PseudoEuclidean.pseudoEuclideanSign (l + p) p

/-- Formula for `signatureSign`. -/
lemma signatureSign_def (l p : ℕ) :
    signatureSign l p = PseudoEuclidean.pseudoEuclideanSign (l + p) p := by rfl

lemma signatureSign_apply (l p : ℕ) (i : Fin (l + p)) :
    signatureSign l p i = if (i : ℕ) < l then 1 else -1 := by
  simp only [signatureSign_def, PseudoEuclidean.pseudoEuclideanSign_apply, Nat.add_sub_cancel]

@[simp] lemma signatureSign_sq (l p : ℕ) (i : Fin (l + p)) :
    signatureSign l p i ^ 2 = 1 :=
  PseudoEuclidean.isCausalSignVec_pseudoEuclideanSign (l + p) p i

@[simp] lemma signatureSign_mul_self (l p : ℕ) (i : Fin (l + p)) :
    signatureSign l p i * signatureSign l p i = 1 := by
  rw [← sq, signatureSign_sq]

/-- The diagonal signature matrix $A = \mathrm{diag}(1,\dots,1,-1,\dots,-1)$ on `Fin (l + p)`. -/
def signatureMatrix (l p : ℕ) : Matrix (Fin (l + p)) (Fin (l + p)) ℝ :=
  Matrix.diagonal (signatureSign l p)

/-- Formula for `signatureMatrix`. -/
lemma signatureMatrix_def (l p : ℕ) :
    signatureMatrix l p = Matrix.diagonal (signatureSign l p) := by rfl

lemma isHermitian_signatureMatrix (l p : ℕ) : (signatureMatrix l p).IsHermitian := by
  rw [signatureMatrix_def]
  exact Matrix.isHermitian_diagonal _

@[simp] lemma signatureMatrix_mul_self (l p : ℕ) :
    signatureMatrix l p * signatureMatrix l p = 1 := by
  rw [signatureMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Linear isometry (sign-reflection) $A : \mathbb{R}_{(l,p)} \to \mathbb{R}_{(l,p)}$ inverting the
last $p$ coordinates. -/
noncomputable def sigOp (l p : ℕ) : PseudoEuclid l p ≃ₗᵢ[ℝ] PseudoEuclid l p where
  toFun x := (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm
    (fun i ↦ signatureSign l p i * x i)
  invFun x := (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm
    (fun i ↦ signatureSign l p i * x i)
  left_inv x := by
    ext i
    change signatureSign l p i * (signatureSign l p i * x i) = x i
    simp [← mul_assoc]
  right_inv x := by
    ext i
    change signatureSign l p i * (signatureSign l p i * x i) = x i
    simp [← mul_assoc]
  map_add' x y := by
    ext i
    change signatureSign l p i * (x + y) i =
      signatureSign l p i * x i + signatureSign l p i * y i
    simp [PiLp.add_apply, mul_add]
  map_smul' c x := by
    ext i
    change signatureSign l p i * (c • x) i = c * (signatureSign l p i * x i)
    simp [PiLp.smul_apply, mul_left_comm]
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖signatureSign l p i * x i‖ ^ 2 = ‖x i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, signatureSign_sq, one_mul]

@[simp] lemma sigOp_apply_coord (l p : ℕ) (x : PseudoEuclid l p) (i : Fin (l + p)) :
    sigOp l p x i = signatureSign l p i * x i := by rfl

@[simp] lemma sigOp_symm (l p : ℕ) : (sigOp l p).symm = sigOp l p := by rfl

@[simp] lemma sigOp_sigOp (l p : ℕ) (x : PseudoEuclid l p) :
    sigOp l p (sigOp l p x) = x :=
  (sigOp l p).left_inv x

lemma norm_sigOp (l p : ℕ) (x : PseudoEuclid l p) :
    ‖sigOp l p x‖ = ‖x‖ :=
  (sigOp l p).norm_map x

/-- Continuous linear map version of `sigOp`. -/
noncomputable def sigOpCLM (l p : ℕ) : PseudoEuclid l p →L[ℝ] PseudoEuclid l p :=
  (sigOp l p).toLinearIsometry.toContinuousLinearMap

@[simp] lemma sigOpCLM_apply (l p : ℕ) (x : PseudoEuclid l p) :
    sigOpCLM l p x = sigOp l p x := by rfl

/-- Pseudo-scalar product $\langle\langle x, y \rangle\rangle = \sum_{i < l} x_i y_i -
\sum_{i \ge l} x_i y_i$ on `PseudoEuclid l p`. -/
noncomputable def pseudoInner (l p : ℕ) (x y : PseudoEuclid l p) : ℝ :=
  ⟪x, sigOp l p y⟫_ℝ

/-- Unfolding formula for `pseudoInner` via the Euclidean inner product with `sigOp`. -/
lemma pseudoInner_def (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoInner l p x y = ⟪x, sigOp l p y⟫_ℝ := by rfl

lemma pseudoInner_eq_sum (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoInner l p x y = ∑ i : Fin (l + p), signatureSign l p i * x i * y i := by
  rw [pseudoInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sigOp_apply_coord, RCLike.inner_apply, conj_trivial]
  ring

lemma pseudoInner_comm (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoInner l p x y = pseudoInner l p y x := by
  simp only [pseudoInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma pseudoInner_eq_signedInner (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoInner l p x y =
      PseudoEuclidean.signedInner (signatureSign l p) x.ofLp y.ofLp := by
  rw [pseudoInner_eq_sum, PseudoEuclidean.signedInner_apply]

@[simp] lemma pseudoInner_zero_left (l p : ℕ) (y : PseudoEuclid l p) :
    pseudoInner l p 0 y = 0 := by simp [pseudoInner_def]

@[simp] lemma pseudoInner_zero_right (l p : ℕ) (x : PseudoEuclid l p) :
    pseudoInner l p x 0 = 0 := by simp [pseudoInner_def]

@[simp] lemma pseudoInner_neg_left (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoInner l p (-x) y = -pseudoInner l p x y := by simp [pseudoInner_def, inner_neg_left]

@[simp] lemma pseudoInner_neg_right (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoInner l p x (-y) = -pseudoInner l p x y := by simp [pseudoInner_def, inner_neg_right]

lemma pseudoInner_add_left (l p : ℕ) (x₁ x₂ y : PseudoEuclid l p) :
    pseudoInner l p (x₁ + x₂) y = pseudoInner l p x₁ y + pseudoInner l p x₂ y := by
  simp [pseudoInner_def, inner_add_left]

lemma pseudoInner_add_right (l p : ℕ) (x y₁ y₂ : PseudoEuclid l p) :
    pseudoInner l p x (y₁ + y₂) = pseudoInner l p x y₁ + pseudoInner l p x y₂ := by
  simp [pseudoInner_def, inner_add_right]

lemma pseudoInner_sub_left (l p : ℕ) (x₁ x₂ y : PseudoEuclid l p) :
    pseudoInner l p (x₁ - x₂) y = pseudoInner l p x₁ y - pseudoInner l p x₂ y := by
  simp [pseudoInner_def, inner_sub_left]

lemma pseudoInner_sub_right (l p : ℕ) (x y₁ y₂ : PseudoEuclid l p) :
    pseudoInner l p x (y₁ - y₂) = pseudoInner l p x y₁ - pseudoInner l p x y₂ := by
  simp [pseudoInner_def, inner_sub_right]

lemma pseudoInner_smul_left (l p : ℕ) (c : ℝ) (x y : PseudoEuclid l p) :
    pseudoInner l p (c • x) y = c * pseudoInner l p x y := by
  simp [pseudoInner_def, real_inner_smul_left]

lemma pseudoInner_smul_right (l p : ℕ) (c : ℝ) (x y : PseudoEuclid l p) :
    pseudoInner l p x (c • y) = c * pseudoInner l p x y := by
  simp [pseudoInner_def, real_inner_smul_right]

lemma abs_pseudoInner_le_norm (l p : ℕ) (x y : PseudoEuclid l p) :
    |pseudoInner l p x y| ≤ ‖x‖ * ‖y‖ := by
  rw [pseudoInner_def]
  simpa only [norm_sigOp] using abs_real_inner_le_norm x (sigOp l p y)

lemma pseudoInner_nondegenerate {l p : ℕ} {x : PseudoEuclid l p}
    (h : ∀ y : PseudoEuclid l p, pseudoInner l p x y = 0) : x = 0 := by
  have h0 := h (sigOp l p x)
  rw [pseudoInner_def, sigOp_sigOp, real_inner_self_eq_norm_sq] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Continuous bilinear form for `pseudoInner l p`. -/
noncomputable def pseudoInnerCLM (l p : ℕ) :
    PseudoEuclid l p →L[ℝ] PseudoEuclid l p →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ pseudoInner l p x y
          map_add' := pseudoInner_add_right l p x
          map_smul' := fun c y ↦ by simp [pseudoInner_smul_right] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [pseudoInner_add_left]
      map_smul' := fun c x ↦ by ext y; simp [pseudoInner_smul_left] }

@[simp] lemma pseudoInnerCLM_apply (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoInnerCLM l p x y = pseudoInner l p x y := by rfl

lemma pseudoInnerCLM_eq_innerSL_sigOp (l p : ℕ) (x : PseudoEuclid l p) :
    pseudoInnerCLM l p x = innerSL ℝ (sigOp l p x) := by
  ext y
  rw [pseudoInnerCLM_apply, innerSL_apply_apply, real_inner_comm, ← pseudoInner_def,
    pseudoInner_comm]

lemma pseudoInnerCLM_inj (l p : ℕ) : Function.Injective (pseudoInnerCLM l p) := by
  intro x y hxy
  apply sub_eq_zero.mp
  refine pseudoInner_nondegenerate fun z ↦ ?_
  rw [pseudoInner_sub_left]
  have h1 := DFunLike.congr_fun hxy z
  simp only [pseudoInnerCLM_apply] at h1
  linarith

/-- Canonical quadratic form $Q(x) = \langle\langle x, x \rangle\rangle$ on `PseudoEuclid l p`. -/
noncomputable def pseudoQuad (l p : ℕ) : QuadraticForm ℝ (PseudoEuclid l p) :=
  LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ ℝ (pseudoInner l p) (pseudoInner_add_left l p)
      (fun c x y ↦ by simpa [smul_eq_mul] using pseudoInner_smul_left l p c x y)
      (pseudoInner_add_right l p)
      (fun c x y ↦ by simpa [smul_eq_mul] using pseudoInner_smul_right l p c x y))

@[simp] lemma pseudoQuad_apply (l p : ℕ) (x : PseudoEuclid l p) :
    pseudoQuad l p x = pseudoInner l p x x := by rfl

lemma pseudoQuad_eq_sum (l p : ℕ) (x : PseudoEuclid l p) :
    pseudoQuad l p x = ∑ i : Fin (l + p), signatureSign l p i * x i ^ 2 := by
  rw [pseudoQuad_apply, pseudoInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Euclidean norm $\|x\|_l = (\sum_{i=1}^l x_i^2)^{1/2}$ of the first $l$ coordinates. -/
noncomputable def leftNorm (l p : ℕ) (x : PseudoEuclid l p) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ x (Fin.castAdd p i))‖

/-- Formula for `leftNorm`. -/
lemma leftNorm_def (l p : ℕ) (x : PseudoEuclid l p) :
    leftNorm l p x =
      ‖(EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ x (Fin.castAdd p i))‖ := by rfl

/-- Euclidean norm $\|x\|_p = (\sum_{i=l+1}^{l+p} x_i^2)^{1/2}$ of the last $p$ coordinates. -/
noncomputable def rightNorm (l p : ℕ) (x : PseudoEuclid l p) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ x (Fin.natAdd l j))‖

/-- Formula for `rightNorm`. -/
lemma rightNorm_def (l p : ℕ) (x : PseudoEuclid l p) :
    rightNorm l p x =
      ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ x (Fin.natAdd l j))‖ := by rfl

@[simp] lemma leftNorm_nonneg (l p : ℕ) (x : PseudoEuclid l p) : 0 ≤ leftNorm l p x :=
  norm_nonneg _

@[simp] lemma rightNorm_nonneg (l p : ℕ) (x : PseudoEuclid l p) : 0 ≤ rightNorm l p x :=
  norm_nonneg _

lemma leftNorm_sq (l p : ℕ) (x : PseudoEuclid l p) :
    leftNorm l p x ^ 2 = ∑ i : Fin l, x (Fin.castAdd p i) ^ 2 := by
  rw [leftNorm_def, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

lemma rightNorm_sq (l p : ℕ) (x : PseudoEuclid l p) :
    rightNorm l p x ^ 2 = ∑ j : Fin p, x (Fin.natAdd l j) ^ 2 := by
  rw [rightNorm_def, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]

lemma norm_sq_eq_leftNorm_sq_add_rightNorm_sq (l p : ℕ) (x : PseudoEuclid l p) :
    ‖x‖ ^ 2 = leftNorm l p x ^ 2 + rightNorm l p x ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, leftNorm_sq, rightNorm_sq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  · refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]

lemma leftNorm_le_norm (l p : ℕ) (x : PseudoEuclid l p) : leftNorm l p x ≤ ‖x‖ := by
  nlinarith [norm_sq_eq_leftNorm_sq_add_rightNorm_sq l p x, sq_nonneg (rightNorm l p x),
    leftNorm_nonneg l p x, norm_nonneg x]

lemma rightNorm_le_norm (l p : ℕ) (x : PseudoEuclid l p) : rightNorm l p x ≤ ‖x‖ := by
  nlinarith [norm_sq_eq_leftNorm_sq_add_rightNorm_sq l p x, sq_nonneg (leftNorm l p x),
    rightNorm_nonneg l p x, norm_nonneg x]

lemma leftNorm_add_le (l p : ℕ) (x y : PseudoEuclid l p) :
    leftNorm l p (x + y) ≤ leftNorm l p x + leftNorm l p y := by
  rw [leftNorm_def, leftNorm_def, leftNorm_def]
  have h : (EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ (x + y) (Fin.castAdd p i)) =
      (EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ x (Fin.castAdd p i)) +
      (EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ y (Fin.castAdd p i)) := by
    ext i; simp
  rw [h]
  exact norm_add_le _ _

lemma rightNorm_add_le (l p : ℕ) (x y : PseudoEuclid l p) :
    rightNorm l p (x + y) ≤ rightNorm l p x + rightNorm l p y := by
  rw [rightNorm_def, rightNorm_def, rightNorm_def]
  have h : (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ (x + y) (Fin.natAdd l j)) =
      (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ x (Fin.natAdd l j)) +
      (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ y (Fin.natAdd l j)) := by
    ext j; simp
  rw [h]
  exact norm_add_le _ _

@[simp] lemma leftNorm_neg (l p : ℕ) (x : PseudoEuclid l p) :
    leftNorm l p (-x) = leftNorm l p x := by
  rw [leftNorm_def, leftNorm_def]
  have h : (EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ (-x) (Fin.castAdd p i)) =
      -((EuclideanSpace.equiv (Fin l) ℝ).symm fun i ↦ x (Fin.castAdd p i)) := by ext i; simp
  rw [h, norm_neg]

@[simp] lemma rightNorm_neg (l p : ℕ) (x : PseudoEuclid l p) :
    rightNorm l p (-x) = rightNorm l p x := by
  rw [rightNorm_def, rightNorm_def]
  have h : (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ (-x) (Fin.natAdd l j)) =
      -((EuclideanSpace.equiv (Fin p) ℝ).symm fun j ↦ x (Fin.natAdd l j)) := by ext j; simp
  rw [h, norm_neg]

@[simp] lemma leftNorm_smul (l p : ℕ) (c : ℝ) (x : PseudoEuclid l p) :
    leftNorm l p (c • x) = |c| * leftNorm l p x := by
  rw [leftNorm_def, leftNorm_def]
  have h : (EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ (c • x) (Fin.castAdd p i)) =
      c • ((EuclideanSpace.equiv (Fin l) ℝ).symm fun i ↦ x (Fin.castAdd p i)) := by ext i; simp
  rw [h, norm_smul, Real.norm_eq_abs]

@[simp] lemma rightNorm_smul (l p : ℕ) (c : ℝ) (x : PseudoEuclid l p) :
    rightNorm l p (c • x) = |c| * rightNorm l p x := by
  rw [rightNorm_def, rightNorm_def]
  have h : (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ (c • x) (Fin.natAdd l j)) =
      c • ((EuclideanSpace.equiv (Fin p) ℝ).symm fun j ↦ x (Fin.natAdd l j)) := by ext j; simp
  rw [h, norm_smul, Real.norm_eq_abs]

lemma leftNorm_sub_rev (l p : ℕ) (x y : PseudoEuclid l p) :
    leftNorm l p (x - y) = leftNorm l p (y - x) := by
  rw [← neg_sub x y, leftNorm_neg]

lemma rightNorm_sub_rev (l p : ℕ) (x y : PseudoEuclid l p) :
    rightNorm l p (x - y) = rightNorm l p (y - x) := by
  rw [← neg_sub x y, rightNorm_neg]

@[fun_prop] lemma continuous_leftNorm (l p : ℕ) : Continuous (leftNorm l p) := by
  unfold leftNorm
  fun_prop

@[fun_prop] lemma continuous_rightNorm (l p : ℕ) : Continuous (rightNorm l p) := by
  unfold rightNorm
  fun_prop

/-- Fundamental identity $Q(x) = \|x\|_l^2 - \|x\|_p^2$ on $\mathbb{R}_{(l,p)}$. -/
lemma pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq (l p : ℕ) (x : PseudoEuclid l p) :
    pseudoQuad l p x = leftNorm l p x ^ 2 - rightNorm l p x ^ 2 := by
  rw [pseudoQuad_eq_sum, Fin.sum_univ_add, leftNorm_sq, rightNorm_sq, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [signatureSign_apply]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [signatureSign_apply, Nat.not_lt.mpr (Nat.le_add_right l (j : ℕ))]

lemma abs_pseudoQuad_le_norm_sq (l p : ℕ) (x : PseudoEuclid l p) :
    |pseudoQuad l p x| ≤ ‖x‖ ^ 2 := by
  rw [pseudoQuad_apply]
  simpa only [sq] using abs_pseudoInner_le_norm l p x x

lemma pseudoQuad_add (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoQuad l p (x + y) =
      pseudoQuad l p x + pseudoQuad l p y + 2 * pseudoInner l p x y := by
  simp only [pseudoQuad_apply, pseudoInner_add_left, pseudoInner_add_right]
  rw [pseudoInner_comm l p y x]
  ring

lemma pseudoQuad_sub (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoQuad l p (x - y) =
      pseudoQuad l p x - 2 * pseudoInner l p x y + pseudoQuad l p y := by
  simp only [pseudoQuad_apply, pseudoInner_sub_left, pseudoInner_sub_right]
  rw [pseudoInner_comm l p y x]
  ring

lemma pseudoQuad_neg (l p : ℕ) (x : PseudoEuclid l p) :
    pseudoQuad l p (-x) = pseudoQuad l p x := by
  simp [pseudoQuad_apply]

lemma pseudoQuad_sub_comm (l p : ℕ) (x y : PseudoEuclid l p) :
    pseudoQuad l p (x - y) = pseudoQuad l p (y - x) := by
  rw [← neg_sub x y, pseudoQuad_neg]

lemma pseudoQuad_smul (l p : ℕ) (c : ℝ) (x : PseudoEuclid l p) :
    pseudoQuad l p (c • x) = c ^ 2 * pseudoQuad l p x := by
  simp only [pseudoQuad_apply, pseudoInner_smul_left, pseudoInner_smul_right]
  ring

lemma hasFDerivAt_pseudoQuad (l p : ℕ) (x : PseudoEuclid l p) :
    HasFDerivAt (fun z ↦ pseudoQuad l p z) ((2 : ℝ) • pseudoInnerCLM l p x) x := by
  have heq : (fun z : PseudoEuclid l p ↦ pseudoQuad l p z) =
      fun z ↦ pseudoInnerCLM l p z z := by
    ext z; rfl
  rw [heq]
  refine ((pseudoInnerCLM l p).hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
    pseudoInnerCLM_apply, id_eq]
  rw [pseudoInner_comm l p v x]
  ring

@[fun_prop] lemma contDiff_pseudoQuad (l p : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun z : PseudoEuclid l p ↦ pseudoQuad l p z) := by
  have heq : (fun z : PseudoEuclid l p ↦ pseudoQuad l p z) =
      fun z ↦ pseudoInnerCLM l p z z := by
    ext z; rfl
  rw [heq]
  exact (pseudoInnerCLM l p).contDiff.clm_apply contDiff_id

@[fun_prop] lemma continuous_pseudoQuad (l p : ℕ) :
    Continuous (fun z : PseudoEuclid l p ↦ pseudoQuad l p z) :=
  (contDiff_pseudoQuad (k := 0) l p).continuous

/-- Linear projection $\pi_l : \mathbb{R}_{(l,p)} \to \mathbb{R}^l$ onto the first $l$
coordinates. -/
noncomputable def projLeft (l p : ℕ) :
    PseudoEuclid l p →L[ℝ] EuclideanSpace ℝ (Fin l) where
  toFun x := (EuclideanSpace.equiv (Fin l) ℝ).symm (fun i ↦ x (Fin.castAdd p i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  cont := by fun_prop

@[simp] lemma projLeft_apply_coord (l p : ℕ) (x : PseudoEuclid l p) (i : Fin l) :
    projLeft l p x i = x (Fin.castAdd p i) := by rfl

@[simp] lemma norm_projLeft (l p : ℕ) (x : PseudoEuclid l p) :
    ‖projLeft l p x‖ = leftNorm l p x := by rfl

/-- Linear projection $\pi_p : \mathbb{R}_{(l,p)} \to \mathbb{R}^p$ onto the last $p$
coordinates. -/
noncomputable def projRight (l p : ℕ) :
    PseudoEuclid l p →L[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun x := (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ x (Fin.natAdd l j))
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp
  cont := by fun_prop

@[simp] lemma projRight_apply_coord (l p : ℕ) (x : PseudoEuclid l p) (j : Fin p) :
    projRight l p x j = x (Fin.natAdd l j) := by rfl

@[simp] lemma norm_projRight (l p : ℕ) (x : PseudoEuclid l p) :
    ‖projRight l p x‖ = rightNorm l p x := by rfl

/-- Isometric equivalence between `pseudoQuad l p` and `PseudoEuclidean.signatureQuad p l ℝ`
(via `PseudoEuclid l p` coordinates). -/
noncomputable def pseudoQuadIsometrySignatureQuad (l p : ℕ) :
    (pseudoQuad l p).IsometryEquiv (PseudoEuclidean.signatureQuad p l ℝ) where
  toFun x := (fun k ↦ x (Fin.natAdd l k), fun j ↦ x (Fin.castAdd p j))
  invFun q := (EuclideanSpace.equiv (Fin (l + p)) ℝ).symm (Fin.addCases q.2 q.1)
  left_inv x := by
    ext i
    exact Fin.addCases_castAdd_natAdd x.ofLp i
  right_inv q := by
    ext i <;> simp
  map_add' x y := by ext i <;> simp
  map_smul' c x := by ext i <;> simp
  map_app' x := by
    rw [PseudoEuclidean.signatureQuad_apply, pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq,
      leftNorm_sq, rightNorm_sq]
    ring

lemma nondegenerate_pseudoQuad (l p : ℕ) : (pseudoQuad l p).Nondegenerate :=
  (pseudoQuadIsometrySignatureQuad l p).nondegenerate_iff.mpr
    (PseudoEuclidean.nondegenerate_signatureQuad p l)

@[simp] lemma sigPos_pseudoQuad (l p : ℕ) : sigPos (pseudoQuad l p) = l := by
  have heq : (pseudoQuad l p).Equivalent (PseudoEuclidean.signatureQuad p l ℝ) :=
    ⟨pseudoQuadIsometrySignatureQuad l p⟩
  rw [heq.sigPos_eq, PseudoEuclidean.sigPos_signatureQuad]

@[simp] lemma sigNeg_pseudoQuad (l p : ℕ) : sigNeg (pseudoQuad l p) = p := by
  have heq : (pseudoQuad l p).Equivalent (PseudoEuclidean.signatureQuad p l ℝ) :=
    ⟨pseudoQuadIsometrySignatureQuad l p⟩
  rw [heq.sigNeg_eq, PseudoEuclidean.sigNeg_signatureQuad]

end CanonicalSpace

/-! ### Spectral Reduction of General Pseudo-Euclidean Spaces (Section 1) -/

section SpectralReduction

private lemma quad_dotProduct_of_toMatrix' {n : ℕ} (Q' : QuadraticForm ℝ (Fin n → ℝ))
    (v : Fin n → ℝ) :
    Q' v = dotProduct v ((QuadraticForm.toMatrix' Q') *ᵥ v) := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hassoc : Q' v = QuadraticMap.associated Q' v v :=
    (QuadraticMap.associated_eq_self_apply ℝ Q' v).symm
  rw [hassoc]
  conv_lhs => rw [hv]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : QuadraticForm.toMatrix' Q' i j = Q'.associated (Pi.single j 1) (Pi.single i 1) := by
    rw [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply]
    simp only [QuadraticMap.associated_apply]
    have hadd : (Pi.single i (1 : ℝ) : Fin n → ℝ) + Pi.single j 1 =
        Pi.single j 1 + Pi.single i 1 := add_comm _ _
    rw [hadd]
    ring
  rw [hij]
  ring

private lemma matrix_eq_of_isSymm_dotProduct_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v : Fin n → ℝ, dotProduct v (A *ᵥ v) = dotProduct v (B *ᵥ v)) : A = B := by
  ext i j
  have hpolar : ∀ u w : Fin n → ℝ, dotProduct u (A *ᵥ w) = dotProduct u (B *ᵥ w) := fun u w ↦ by
    have hu := h u
    have hw := h w
    have huw := h (u + w)
    have hAsym : dotProduct w (A *ᵥ u) = dotProduct u (A *ᵥ w) := by
      simpa [hA.eq] using (Matrix.dotProduct_transpose_mulVec A u w).symm
    have hBsym : dotProduct w (B *ᵥ u) = dotProduct u (B *ᵥ w) := by
      simpa [hB.eq] using (Matrix.dotProduct_transpose_mulVec B u w).symm
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at huw
    linarith
  simpa [Matrix.mulVec_single_one] using hpolar (Pi.single i 1) (Pi.single j 1)

/-- Uniqueness and existence of the symmetric matrix $A$ representing a quadratic form $Q$ on
`EuclideanSpace ℝ (Fin n)` via $Q(x) = x^T A x$. -/
theorem exists_unique_symmMatrix_quadraticForm {n : ℕ}
    (Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃! A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧
      ∀ x : EuclideanSpace ℝ (Fin n), Q x = dotProduct x.ofLp (A *ᵥ x.ofLp) := by
  let Q' : QuadraticForm ℝ (Fin n → ℝ) :=
    Q.comp (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap
  let A : Matrix (Fin n) (Fin n) ℝ := QuadraticForm.toMatrix' Q'
  refine ⟨A, ⟨QuadraticForm.isSymm_toMatrix' Q', fun x ↦ ?_⟩, ?_⟩
  · simpa [Q', A] using quad_dotProduct_of_toMatrix' Q' x.ofLp
  · rintro B ⟨hBsymm, hBx⟩
    refine (matrix_eq_of_isSymm_dotProduct_eq
      (QuadraticForm.isSymm_toMatrix' Q') hBsymm fun v ↦ ?_).symm
    have hx := hBx ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
    have hAx := quad_dotProduct_of_toMatrix' Q' v
    simpa [Q', A] using hAx.symm.trans hx

/-- Orthonormal basis diagonalization of a nondegenerate quadratic form $Q$ on
`EuclideanSpace ℝ (Fin n)` with nonincreasing nonzero eigenvalues $\lambda_0 \ge \dots \ge
\lambda_{n-1}$. -/
theorem exists_orthonormalBasis_diagonal_quadraticForm {n : ℕ}
    (Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n))) (hQ : Q.Nondegenerate) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
      Antitone lam ∧ (∀ i, lam i ≠ 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), Q x = ∑ i : Fin n, lam i * (b.repr x i) ^ 2 := by
  obtain ⟨A, ⟨hAsymm, hAx⟩, -⟩ := exists_unique_symmMatrix_quadraticForm Q
  have hAherm : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hAsymm.apply i j]
  let T := Matrix.toEuclideanLin A
  have hTsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAherm
  let b := hTsym.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hTsym.eigenvalues finrank_euclideanSpace_fin
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, T v⟫_ℝ = dotProduct u.ofLp (A *ᵥ v.ofLp) := by
    intro u v
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [T, Matrix.toLpLin_apply, mul_comm]
  have hQinner : ∀ x : EuclideanSpace ℝ (Fin n), Q x = ⟪x, T x⟫_ℝ := fun x ↦ by
    rw [hAx x, hdot x x]
  have hpolar : ∀ u v : EuclideanSpace ℝ (Fin n), QuadraticMap.polar Q u v = 2 * ⟪u, T v⟫_ℝ := by
    intro u v
    rw [QuadraticMap.polar, hQinner (u + v), hQinner u, hQinner v, map_add, inner_add_left,
      inner_add_right, inner_add_right]
    have hvu : ⟪v, T u⟫_ℝ = ⟪u, T v⟫_ℝ := by
      rw [real_inner_comm]
      exact hTsym u v
    rw [hvu]
    ring
  refine ⟨b, lam, hTsym.eigenvalues_antitone finrank_euclideanSpace_fin, fun i hi ↦ ?_, fun x ↦ ?_⟩
  · have hrad : b i ∈ Q.radical := by
      rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
      ext y
      have hp := hpolar (b i) y
      have hTi : T (b i) = (lam i : ℝ) • b i :=
        hTsym.apply_eigenvectorBasis finrank_euclideanSpace_fin i
      have h0 : ⟪b i, T y⟫_ℝ = 0 := by
        rw [← hTsym (b i) y, hTi, hi, zero_smul, inner_zero_left]
      rw [h0, mul_zero] at hp
      simpa [QuadraticMap.polarBilin_apply_apply] using hp
    have hbi0 : b i = 0 := (Submodule.eq_bot_iff _).mp hQ.radical_eq_bot (b i) hrad
    exact absurd (congrArg (fun v ↦ ‖v‖) hbi0) (by simp [b.orthonormal.1 i])
  · rw [hQinner x]
    conv_lhs =>
      arg 2; rw [← b.sum_repr' x]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, ← hTsym (b i) x,
      hTsym.apply_eigenvectorBasis finrank_euclideanSpace_fin i,
      real_inner_smul_left]
    change ⟪b i, x⟫_ℝ * (lam i * ⟪b i, x⟫_ℝ) = lam i * (b.repr x i) ^ 2
    rw [b.repr_apply_apply x i]
    ring

/-- Signature classification (Section 1): any nondegenerate quadratic form $Q$ on
`EuclideanSpace ℝ (Fin n)` is linearly isometric to `pseudoQuad l p` with
$l = \mathrm{sigPos}(Q)$, $p = \mathrm{sigNeg}(Q)$, and $l + p = n$. -/
theorem nonempty_isometryEquiv_pseudoQuad {n : ℕ}
    (Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n))) (hQ : Q.Nondegenerate) :
    ∃ (l p : ℕ), l + p = n ∧
      l = sigPos Q ∧ p = sigNeg Q ∧
      Nonempty (Q.IsometryEquiv (pseudoQuad l p)) := by
  let l := sigPos Q
  let p := sigNeg Q
  have hlp : l + p = n := by
    have := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ
    simpa [l, p, finrank_euclideanSpace_fin] using this
  have heq : Q.Equivalent (pseudoQuad l p) := by
    refine (QuadraticForm.equivalent_realSignatureForm Q hQ).trans ?_
    exact ⟨(PseudoEuclidean.signatureQuadIsometryRealSignatureForm p l).symm.trans
      (pseudoQuadIsometrySignatureQuad l p).symm⟩
  exact ⟨l, p, hlp, rfl, rfl, heq⟩

end SpectralReduction

/-! ### Causal Classification, Pseudo-Balls, and Medial Axis Definitions (Sections 1–2) -/

section MedialAxisDefinitions

/-- A vector $x \in \mathbb{R}_{(l,p)}$ is space-like if $Q(x) > 0$. -/
def IsSpacelike {l p : ℕ} (x : PseudoEuclid l p) : Prop := 0 < pseudoQuad l p x

lemma isSpacelike_def {l p : ℕ} (x : PseudoEuclid l p) :
    IsSpacelike x = (0 < pseudoQuad l p x) := by rfl

@[simp] lemma isSpacelike_iff {l p : ℕ} {x : PseudoEuclid l p} :
    IsSpacelike x ↔ 0 < pseudoQuad l p x := by exact Iff.rfl

/-- A vector $x \in \mathbb{R}_{(l,p)}$ is light-like (in the paper's convention) if $Q(x) < 0$. -/
def IsLightlike {l p : ℕ} (x : PseudoEuclid l p) : Prop := pseudoQuad l p x < 0

lemma isLightlike_def {l p : ℕ} (x : PseudoEuclid l p) :
    IsLightlike x = (pseudoQuad l p x < 0) := by rfl

@[simp] lemma isLightlike_iff {l p : ℕ} {x : PseudoEuclid l p} :
    IsLightlike x ↔ pseudoQuad l p x < 0 := by exact Iff.rfl

/-- A vector $x \in \mathbb{R}_{(l,p)}$ is isotropic (in the paper's convention) if $Q(x) = 0$. -/
def IsIsotropic {l p : ℕ} (x : PseudoEuclid l p) : Prop := pseudoQuad l p x = 0

lemma isIsotropic_def {l p : ℕ} (x : PseudoEuclid l p) :
    IsIsotropic x = (pseudoQuad l p x = 0) := by rfl

@[simp] lemma isIsotropic_iff {l p : ℕ} {x : PseudoEuclid l p} :
    IsIsotropic x ↔ pseudoQuad l p x = 0 := by exact Iff.rfl

/-- A 2-dimensional subspace $V \subset \mathbb{R}_{(l,p)}$ is Euclidean if $Q|_V$ is definite
(positive definite or negative definite). -/
def IsEuclideanSubspace2D {l p : ℕ} (V : Submodule ℝ (PseudoEuclid l p)) : Prop :=
  Module.finrank ℝ V = 2 ∧ ((pseudoQuad l p).comp V.subtype).Anisotropic

lemma isEuclideanSubspace2D_def {l p : ℕ} (V : Submodule ℝ (PseudoEuclid l p)) :
    IsEuclideanSubspace2D V =
      (Module.finrank ℝ V = 2 ∧ ((pseudoQuad l p).comp V.subtype).Anisotropic) := by rfl

@[simp] lemma isEuclideanSubspace2D_iff {l p : ℕ} {V : Submodule ℝ (PseudoEuclid l p)} :
    IsEuclideanSubspace2D V ↔
      Module.finrank ℝ V = 2 ∧ ((pseudoQuad l p).comp V.subtype).Anisotropic := by exact Iff.rfl

/-- A 2-dimensional subspace $V \subset \mathbb{R}_{(l,p)}$ is pseudo-Euclidean if $Q|_V$ is
nondegenerate and indefinite. -/
def IsPseudoEuclideanSubspace2D {l p : ℕ} (V : Submodule ℝ (PseudoEuclid l p)) : Prop :=
  Module.finrank ℝ V = 2 ∧ ((pseudoQuad l p).comp V.subtype).Nondegenerate ∧
    ¬ ((pseudoQuad l p).comp V.subtype).Anisotropic

lemma isPseudoEuclideanSubspace2D_def {l p : ℕ} (V : Submodule ℝ (PseudoEuclid l p)) :
    IsPseudoEuclideanSubspace2D V =
      (Module.finrank ℝ V = 2 ∧ ((pseudoQuad l p).comp V.subtype).Nondegenerate ∧
        ¬ ((pseudoQuad l p).comp V.subtype).Anisotropic) := by rfl

@[simp] lemma isPseudoEuclideanSubspace2D_iff {l p : ℕ} {V : Submodule ℝ (PseudoEuclid l p)} :
    IsPseudoEuclideanSubspace2D V ↔
      Module.finrank ℝ V = 2 ∧ ((pseudoQuad l p).comp V.subtype).Nondegenerate ∧
        ¬ ((pseudoQuad l p).comp V.subtype).Anisotropic := by exact Iff.rfl

/-- A 2-dimensional subspace $V \subset \mathbb{R}_{(l,p)}$ is isotropic if $Q|_V$ is degenerate. -/
def IsIsotropicSubspace2D {l p : ℕ} (V : Submodule ℝ (PseudoEuclid l p)) : Prop :=
  Module.finrank ℝ V = 2 ∧ ¬ ((pseudoQuad l p).comp V.subtype).Nondegenerate

lemma isIsotropicSubspace2D_def {l p : ℕ} (V : Submodule ℝ (PseudoEuclid l p)) :
    IsIsotropicSubspace2D V =
      (Module.finrank ℝ V = 2 ∧ ¬ ((pseudoQuad l p).comp V.subtype).Nondegenerate) := by rfl

@[simp] lemma isIsotropicSubspace2D_iff {l p : ℕ} {V : Submodule ℝ (PseudoEuclid l p)} :
    IsIsotropicSubspace2D V ↔
      Module.finrank ℝ V = 2 ∧ ¬ ((pseudoQuad l p).comp V.subtype).Nondegenerate := by
  exact Iff.rfl

/-- Open pseudo-ball $B(x, r) = \{y \in \mathbb{R}_{(l,p)} \mid Q(x - y) < r\}$. -/
def pseudoBall {l p : ℕ} (x : PseudoEuclid l p) (r : ℝ) : Set (PseudoEuclid l p) :=
  {y | pseudoQuad l p (x - y) < r}

lemma pseudoBall_def {l p : ℕ} (x : PseudoEuclid l p) (r : ℝ) :
    pseudoBall x r = {y | pseudoQuad l p (x - y) < r} := by rfl

@[simp] lemma mem_pseudoBall_iff {l p : ℕ} {x y : PseudoEuclid l p} {r : ℝ} :
    y ∈ pseudoBall x r ↔ pseudoQuad l p (x - y) < r := by exact Iff.rfl

lemma isOpen_pseudoBall {l p : ℕ} (x : PseudoEuclid l p) (r : ℝ) :
    IsOpen (pseudoBall x r) := by
  rw [pseudoBall_def]
  exact isOpen_lt ((continuous_pseudoQuad l p).comp (continuous_const.sub continuous_id))
    continuous_const

/-- Closed pseudo-ball $\overline{B}(x, r) = \{y \in \mathbb{R}_{(l,p)} \mid Q(x - y) \le r\}$. -/
def closedPseudoBall {l p : ℕ} (x : PseudoEuclid l p) (r : ℝ) : Set (PseudoEuclid l p) :=
  {y | pseudoQuad l p (x - y) ≤ r}

lemma closedPseudoBall_def {l p : ℕ} (x : PseudoEuclid l p) (r : ℝ) :
    closedPseudoBall x r = {y | pseudoQuad l p (x - y) ≤ r} := by rfl

@[simp] lemma mem_closedPseudoBall_iff {l p : ℕ} {x y : PseudoEuclid l p} {r : ℝ} :
    y ∈ closedPseudoBall x r ↔ pseudoQuad l p (x - y) ≤ r := by exact Iff.rfl

lemma isClosed_closedPseudoBall {l p : ℕ} (x : PseudoEuclid l p) (r : ℝ) :
    IsClosed (closedPseudoBall x r) := by
  rw [closedPseudoBall_def]
  exact isClosed_le ((continuous_pseudoQuad l p).comp (continuous_const.sub continuous_id))
    continuous_const

/-- Extended pseudo-squared-distance $\rho(a, X) = \inf_{x \in X} Q(x - a) \in [-\infty, +\infty]$
(safe under all degenerate / unbounded cases). -/
noncomputable def pseudoDistSqEReal {l p : ℕ} (X : Set (PseudoEuclid l p))
    (a : PseudoEuclid l p) : EReal :=
  ⨅ x ∈ X, (pseudoQuad l p (x - a) : EReal)

lemma pseudoDistSqEReal_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    pseudoDistSqEReal X a = ⨅ x ∈ X, (pseudoQuad l p (x - a) : EReal) := by rfl

/-- Real-valued pseudo-squared-distance $\rho(a, X) = \inf \{Q(x - a) \mid x \in X\}$, defined as
`(pseudoDistSqEReal X a).toReal` (matches `sInf` whenever bounded below and nonempty). -/
noncomputable def pseudoDistSq {l p : ℕ} (X : Set (PseudoEuclid l p))
    (a : PseudoEuclid l p) : ℝ :=
  (pseudoDistSqEReal X a).toReal

lemma pseudoDistSq_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    pseudoDistSq X a = (pseudoDistSqEReal X a).toReal := by rfl

lemma pseudoDistSqEReal_le_of_mem {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} (hx : x ∈ X) :
    pseudoDistSqEReal X a ≤ (pseudoQuad l p (x - a) : EReal) := by
  rw [pseudoDistSqEReal_def]
  exact iInf₂_le x hx

lemma le_pseudoDistSqEReal_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} {c : EReal} :
    c ≤ pseudoDistSqEReal X a ↔ ∀ x ∈ X, c ≤ (pseudoQuad l p (x - a) : EReal) := by
  simp [pseudoDistSqEReal_def]

lemma pseudoDistSq_eq_sInf {l p : ℕ} {X : Set (PseudoEuclid l p)} (hXne : X.Nonempty)
    {a : PseudoEuclid l p} (hbdd : BddBelow ((fun x ↦ pseudoQuad l p (x - a)) '' X)) :
    pseudoDistSq X a = sInf ((fun x ↦ pseudoQuad l p (x - a)) '' X) := by
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨m, hm⟩ := hbdd
  have hle : (m : EReal) ≤ pseudoDistSqEReal X a := by
    rw [le_pseudoDistSqEReal_iff]
    intro x hx
    exact EReal.coe_le_coe_iff.mpr (hm ⟨x, hx, rfl⟩)
  have htop : pseudoDistSqEReal X a ≤ (pseudoQuad l p (x₀ - a) : EReal) :=
    pseudoDistSqEReal_le_of_mem hx₀
  have hne_bot : pseudoDistSqEReal X a ≠ ⊥ := fun h ↦ by
    rw [h] at hle; exact absurd hle (not_le_of_gt (EReal.bot_lt_coe m))
  have hne_top : pseudoDistSqEReal X a ≠ ⊤ := fun h ↦ by
    rw [h] at htop; exact absurd htop (not_le_of_gt (EReal.coe_lt_top _))
  have hcoe : (pseudoDistSq X a : EReal) = pseudoDistSqEReal X a := by
    rw [pseudoDistSq_def]
    exact EReal.coe_toReal hne_top hne_bot
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ pseudoDistSqEReal_le_of_mem hx)
  · refine EReal.coe_le_coe_iff.mp ?_
    rw [hcoe, le_pseudoDistSqEReal_iff]
    intro x hx
    exact EReal.coe_le_coe_iff.mpr (csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩)

lemma pseudoDistSq_le_of_mem {l p : ℕ} {X : Set (PseudoEuclid l p)} {a x : PseudoEuclid l p}
    (hx : x ∈ X) (hbdd : BddBelow ((fun y ↦ pseudoQuad l p (y - a)) '' X)) :
    pseudoDistSq X a ≤ pseudoQuad l p (x - a) := by
  rw [pseudoDistSq_eq_sInf ⟨x, hx⟩ hbdd]
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- Closest-points multifunction $m(a) = \{x \in X \mid \forall p \in X,\; Q(a - x) \le Q(a - p)\}$.
-/
def closestPoints {l p : ℕ} (X : Set (PseudoEuclid l p))
    (a : PseudoEuclid l p) : Set (PseudoEuclid l p) :=
  {x ∈ X | ∀ q ∈ X, pseudoQuad l p (x - a) ≤ pseudoQuad l p (q - a)}

lemma closestPoints_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    closestPoints X a =
      {x ∈ X | ∀ q ∈ X, pseudoQuad l p (x - a) ≤ pseudoQuad l p (q - a)} := by rfl

@[simp] lemma mem_closestPoints_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} :
    x ∈ closestPoints X a ↔ x ∈ X ∧ ∀ q ∈ X, pseudoQuad l p (x - a) ≤ pseudoQuad l p (q - a) := by
  exact Iff.rfl

lemma closestPoints_subset {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p) :
    closestPoints X a ⊆ X := fun _ hx ↦ (mem_closestPoints_iff.mp hx).1

lemma mem_closestPoints_iff_pseudoDistSqEReal {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} :
    x ∈ closestPoints X a ↔ x ∈ X ∧ (pseudoQuad l p (x - a) : EReal) = pseudoDistSqEReal X a := by
  rw [mem_closestPoints_iff]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, le_antisymm ?_ (pseudoDistSqEReal_le_of_mem hx)⟩
    rw [le_pseudoDistSqEReal_iff]
    intro q hq
    exact EReal.coe_le_coe_iff.mpr (hle q hq)
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun q hq ↦ EReal.coe_le_coe_iff.mp ?_⟩
    rw [heq]
    exact pseudoDistSqEReal_le_of_mem hq

lemma mem_closestPoints_iff_pseudoDistSq {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x : PseudoEuclid l p} (hxX : x ∈ X)
    (hbdd : BddBelow ((fun y ↦ pseudoQuad l p (y - a)) '' X)) :
    x ∈ closestPoints X a ↔ pseudoQuad l p (x - a) = pseudoDistSq X a := by
  rw [mem_closestPoints_iff_pseudoDistSqEReal, and_iff_right hxX,
    pseudoDistSq_eq_sInf ⟨x, hxX⟩ hbdd]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply le_antisymm
    · exact le_csInf ⟨_, ⟨x, hxX, rfl⟩⟩ fun _ ⟨q, hq, hqe⟩ ↦
        hqe ▸ EReal.coe_le_coe_iff.mp (h.symm ▸ pseudoDistSqEReal_le_of_mem hq)
    · exact csInf_le hbdd ⟨x, hxX, rfl⟩
  · apply le_antisymm _ (pseudoDistSqEReal_le_of_mem hxX)
    rw [le_pseudoDistSqEReal_iff]
    intro q hq
    exact EReal.coe_le_coe_iff.mpr (h.symm ▸ csInf_le hbdd ⟨q, hq, rfl⟩)

lemma pseudoQuad_eq_of_mem_closestPoints {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a x y : PseudoEuclid l p} (hx : x ∈ closestPoints X a) (hy : y ∈ closestPoints X a) :
    pseudoQuad l p (x - a) = pseudoQuad l p (y - a) :=
  le_antisymm ((mem_closestPoints_iff.mp hx).2 y (mem_closestPoints_iff.mp hy).1)
    ((mem_closestPoints_iff.mp hy).2 x (mem_closestPoints_iff.mp hx).1)

/-- Medial axis $M_X = \{a \in \mathbb{R}_{(l,p)} \mid \#m(a) > 1\}$. -/
def medialAxis {l p : ℕ} (X : Set (PseudoEuclid l p)) : Set (PseudoEuclid l p) :=
  {a | ∃ x ∈ closestPoints X a, ∃ y ∈ closestPoints X a, x ≠ y}

lemma medialAxis_def {l p : ℕ} (X : Set (PseudoEuclid l p)) :
    medialAxis X = {a | ∃ x ∈ closestPoints X a, ∃ y ∈ closestPoints X a, x ≠ y} := by rfl

@[simp] lemma mem_medialAxis_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} :
    a ∈ medialAxis X ↔ ∃ x ∈ closestPoints X a, ∃ y ∈ closestPoints X a, x ≠ y := by exact Iff.rfl

/-- Vacant axis $W_X = \{a \in \mathbb{R}_{(l,p)} \mid m(a) = \emptyset\}$. -/
def vacantAxis {l p : ℕ} (X : Set (PseudoEuclid l p)) : Set (PseudoEuclid l p) :=
  {a | closestPoints X a = ∅}

lemma vacantAxis_def {l p : ℕ} (X : Set (PseudoEuclid l p)) :
    vacantAxis X = {a | closestPoints X a = ∅} := by rfl

@[simp] lemma mem_vacantAxis_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} :
    a ∈ vacantAxis X ↔ closestPoints X a = ∅ := by exact Iff.rfl

/-- Acausal subset $X \subset \mathbb{R}_{(l,p)}$: distinct points $x, y \in X$ satisfy
$Q(x - y) > 0$. -/
def IsAcausal {l p : ℕ} (X : Set (PseudoEuclid l p)) : Prop :=
  ∀ ⦃x y : PseudoEuclid l p⦄, x ∈ X → y ∈ X → x ≠ y → 0 < pseudoQuad l p (x - y)

lemma isAcausal_def {l p : ℕ} (X : Set (PseudoEuclid l p)) :
    IsAcausal X =
      (∀ ⦃x y : PseudoEuclid l p⦄, x ∈ X → y ∈ X → x ≠ y → 0 < pseudoQuad l p (x - y)) := by rfl

@[simp] lemma isAcausal_iff {l p : ℕ} {X : Set (PseudoEuclid l p)} :
    IsAcausal X ↔
      ∀ ⦃x y : PseudoEuclid l p⦄, x ∈ X → y ∈ X → x ≠ y → 0 < pseudoQuad l p (x - y) := by
  exact Iff.rfl

/-- $X \subset \mathbb{R}_{(l,p)}$ is $L$-pseudo-Lipschitz if $0 \le L$ and $\|x - y\|_p \le
L \|x - y\|_l$ for all $x, y \in X$. -/
def IsPseudoLipschitz {l p : ℕ} (L : ℝ) (X : Set (PseudoEuclid l p)) : Prop :=
  0 ≤ L ∧ ∀ ⦃x y : PseudoEuclid l p⦄,
    x ∈ X → y ∈ X → rightNorm l p (x - y) ≤ L * leftNorm l p (x - y)

lemma isPseudoLipschitz_def {l p : ℕ} (L : ℝ) (X : Set (PseudoEuclid l p)) :
    IsPseudoLipschitz L X =
      (0 ≤ L ∧ ∀ ⦃x y : PseudoEuclid l p⦄,
        x ∈ X → y ∈ X → rightNorm l p (x - y) ≤ L * leftNorm l p (x - y)) := by rfl

@[simp] lemma isPseudoLipschitz_iff {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)} :
    IsPseudoLipschitz L X ↔
      0 ≤ L ∧ ∀ ⦃x y : PseudoEuclid l p⦄,
        x ∈ X → y ∈ X → rightNorm l p (x - y) ≤ L * leftNorm l p (x - y) := by exact Iff.rfl

lemma IsPseudoLipschitz.leftNorm_pos_of_ne {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hX : IsPseudoLipschitz L X) {x y : PseudoEuclid l p} (hx : x ∈ X) (hy : y ∈ X)
    (hne : x ≠ y) : 0 < leftNorm l p (x - y) := by
  by_contra hle
  have h0 : leftNorm l p (x - y) = 0 := le_antisymm (not_lt.mp hle) (leftNorm_nonneg l p _)
  have hright : rightNorm l p (x - y) = 0 := by
    have := hX.2 hx hy
    rw [h0, mul_zero] at this
    exact le_antisymm this (rightNorm_nonneg l p _)
  have hnorm : ‖x - y‖ = 0 := by
    nlinarith [norm_sq_eq_leftNorm_sq_add_rightNorm_sq l p (x - y), h0, hright, norm_nonneg (x - y)]
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm))

lemma IsPseudoLipschitz.quad_lower_bound {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hX : IsPseudoLipschitz L X) {x y : PseudoEuclid l p} (hx : x ∈ X) (hy : y ∈ X) :
    (1 - L ^ 2) * leftNorm l p (x - y) ^ 2 ≤ pseudoQuad l p (x - y) := by
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq]
  have h1 : rightNorm l p (x - y) ^ 2 ≤ (L * leftNorm l p (x - y)) ^ 2 := by
    have := hX.2 hx hy
    nlinarith [rightNorm_nonneg l p (x - y), leftNorm_nonneg l p (x - y), hX.1]
  nlinarith

/-- Any $L$-pseudo-Lipschitz set with $0 \le L < 1$ is acausal. -/
theorem IsPseudoLipschitz.isAcausal {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hX : IsPseudoLipschitz L X) (hL : L < 1) : IsAcausal X := by
  intro x y hx hy hne
  have hpos := hX.leftNorm_pos_of_ne hx hy hne
  have hcoef : 0 < 1 - L ^ 2 := by nlinarith [hX.1]
  have hq := hX.quad_lower_bound hx hy
  nlinarith [mul_pos hcoef (sq_pos_of_pos hpos)]

/-- For an acausal set $X \subset \mathbb{R}_{(l,p)}$, $\pi_l|_X$ is injective and
$\pi_p \circ (\pi_l|_X)^{-1}$ is $1$-Lipschitz (`IsPseudoLipschitz 1 X`). -/
theorem IsAcausal.isPseudoLipschitz_one {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) :
    InjOn (projLeft l p) X ∧ IsPseudoLipschitz 1 X := by
  have hlip : IsPseudoLipschitz 1 X := by
    refine ⟨zero_le_one, fun x y hx hy ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, one_mul, leftNorm_def, rightNorm_def]
      have h0l : (EuclideanSpace.equiv (Fin l) ℝ).symm
          (fun i ↦ (0 : PseudoEuclid l p) (Fin.castAdd p i)) = 0 := by ext i; simp
      have h0p : (EuclideanSpace.equiv (Fin p) ℝ).symm
          (fun j ↦ (0 : PseudoEuclid l p) (Fin.natAdd l j)) = 0 := by ext j; simp
      rw [h0l, h0p, norm_zero, norm_zero]
    · have hq := hX hx hy hxy
      rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq] at hq
      nlinarith [rightNorm_nonneg l p (x - y), leftNorm_nonneg l p (x - y)]
  refine ⟨fun x hx y hy heq ↦ ?_, hlip⟩
  have h0 : leftNorm l p (x - y) = 0 := by
    rw [← norm_projLeft, map_sub, heq, sub_self, norm_zero]
  by_contra hne
  exact absurd (hlip.leftNorm_pos_of_ne hx hy hne) (by rw [h0]; exact lt_irrefl 0)

/-! ### Theorem 3.1: Closest Points on Acausal Sets -/

/-- For any point $x$ of an acausal set $X$, $m(x) = \{x\}$. -/
theorem closestPoints_eq_singleton_of_mem {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) {x : PseudoEuclid l p} (hx : x ∈ X) :
    closestPoints X x = {x} := by
  ext y
  simp only [mem_closestPoints_iff, mem_singleton_iff]
  refine ⟨fun ⟨hy, hmin⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hpos := hX hy hx hne
    have hle := hmin x hx
    rw [sub_self, map_zero] at hle
    linarith
  · intro hy
    rw [hy]
    refine ⟨hx, fun q hq ↦ ?_⟩
    rw [sub_self, map_zero]
    by_cases hqx : q = x
    · subst hqx; rw [sub_self, map_zero]
    · exact (hX hq hx hqx).le

/-- The medial axis of an acausal set is disjoint from the set itself: $M_X \cap X = \emptyset$. -/
theorem disjoint_medialAxis_of_isAcausal {l p : ℕ} {X : Set (PseudoEuclid l p)}
    (hX : IsAcausal X) : Disjoint (medialAxis X) X := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, z, hz, hyz⟩ hx
  rw [closestPoints_eq_singleton_of_mem hX hx, mem_singleton_iff] at hy hz
  exact hyz (hy.trans hz.symm)

end MedialAxisDefinitions

end Papers.arxiv_2502_06746
