module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15925.AlgebraManifolds
public import Papers.arxiv_2510_15925.PartialDerivatives
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Lie Groups and Shift Derivatives (Chapter 6, Section 6.1)

Formalization of Chapter 6, Section 6.1 ("Lie Group") of Aleks Kleyn,
*Continuous Group of Transformations* (`arXiv:2510.15925v1`):

* Intrinsic Banach-algebra Lie groups `LieGroup 𝓘(ℝ, Fin n → B) 2 G` (`lieGroupTwo_of_le`
  for `k ≥ 2`): shift differentials `rightShiftDiff` (`A_R`), `leftShiftDiff` (`A_L`), basic
  maps `basicMapR` (`ψ_R`), `basicMapL` (`ψ_L`), inverse basic maps `invBasicMapR` (`λ_R`),
  `invBasicMapL` (`λ_L`), inversion differential `invDiff`, the 10 left/right theorem pairs of
  `Lie.Group.25.Eq.tex`, and continuous linear equivalences.
* Coordinate chart Lie group carrier `CoordLieGroup B n` on an open subset `domain ⊆ Fin n → B`
  with `C^2` multiplication and inversion: coordinate shift operators `coordAR`, `coordAL`,
  `coordPsiR`, `coordPsiL`, `coordLambdaR`, `coordLambdaL`, `ContDiffOn ℝ 1` regularity, all 10
  left/right theorem pairs, Jacobian matrix forms via `piCLMEquivMatrix` and `rcCompCLM`
  (`Lie Diff Eq` R/L), global bridges `CoordLieGroup.toLieGroup` / `CoordLieGroup.ofLieGroup`,
  and the non-vacuous additive model `CoordLieGroup.additive`.

-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Filter Function Set ContinuousLinearMap
open scoped Topology Manifold ContDiff

/-! ### Part A: Intrinsic Banach-Algebra Lie Group Shift Differentials -/

section IntrinsicLieGroup

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
  {G : Type*} [TopologicalSpace G] [ChartedSpace (Fin n → B) G] [Group G]

/-- Lowering smoothness from `LieGroup 𝓘(ℝ, Fin n → B) k G` (`2 ≤ k`) to `k = 2`. -/
theorem lieGroupTwo_of_le {k : ℕ∞ω} (hk : (2 : ℕ∞ω) ≤ k) [LieGroup 𝓘(ℝ, Fin n → B) k G] :
    LieGroup 𝓘(ℝ, Fin n → B) 2 G := LieGroup.of_le hk

/-- Differential of right shift `x ↦ x * b` at `a` (`A_R(a, b)`). -/
noncomputable def rightShiftDiff (a b : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) (a * b) :=
  mfderiv 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) (fun x ↦ x * b) a
theorem rightShiftDiff_def (a b : G) : rightShiftDiff (B := B) (n := n) a b =
    mfderiv 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) (fun x ↦ x * b) a := rfl

/-- Differential of left shift `x ↦ b * x` at `a` (`A_L(b, a)`). -/
noncomputable def leftShiftDiff (b a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) (b * a) :=
  mfderiv 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) (fun x ↦ b * x) a
theorem leftShiftDiff_def (b a : G) : leftShiftDiff (B := B) (n := n) b a =
    mfderiv 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) (fun x ↦ b * x) a := rfl

/-- Right basic map `ψ_R(a) = A_R(e, a) : T_e G → T_a G`. -/
noncomputable def basicMapR (a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) a :=
  rightShiftDiff 1 a
theorem basicMapR_def (a : G) : basicMapR (B := B) (n := n) a = rightShiftDiff 1 a := rfl

/-- Left basic map `ψ_L(a) = A_L(a, e) : T_e G → T_a G`. -/
noncomputable def basicMapL (a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) a :=
  leftShiftDiff a 1
theorem basicMapL_def (a : G) : basicMapL (B := B) (n := n) a = leftShiftDiff a 1 := rfl

/-- Right inverse basic map `λ_R(a) = A_R(a, a⁻¹) : T_a G → T_e G`. -/
noncomputable def invBasicMapR (a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) :=
  rightShiftDiff a a⁻¹
theorem invBasicMapR_def (a : G) : invBasicMapR (B := B) (n := n) a = rightShiftDiff a a⁻¹ := rfl

/-- Left inverse basic map `λ_L(a) = A_L(a⁻¹, a) : T_a G → T_e G`. -/
noncomputable def invBasicMapL (a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) :=
  leftShiftDiff a⁻¹ a
theorem invBasicMapL_def (a : G) : invBasicMapL (B := B) (n := n) a = leftShiftDiff a⁻¹ a := rfl

/-- Differential of group inversion `x ↦ x⁻¹` at `a`. -/
noncomputable def invDiff (a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) a⁻¹ :=
  mfderiv 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) Inv.inv a
theorem invDiff_def (a : G) : invDiff (B := B) (n := n) a =
    mfderiv 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) Inv.inv a := rfl

/-- Pair 2 (R, `Lie Diff Operator Unit R`): `A_R(a, e) = id`. -/
@[simp] theorem rightShiftDiff_one (a : G) : rightShiftDiff (B := B) (n := n) a 1 =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) a) := by
  rw [rightShiftDiff_def, show (fun x : G ↦ x * (1 : G)) = id from funext mul_one, mfderiv_id]
/-- Pair 2 (L, `Lie Diff Operator Unit L`): `A_L(e, a) = id`. -/
@[simp] theorem leftShiftDiff_one (a : G) : leftShiftDiff (B := B) (n := n) 1 a =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) a) := by
  rw [leftShiftDiff_def, show (fun x : G ↦ (1 : G) * x) = id from funext one_mul, mfderiv_id]
/-- Pair 4 (R, `Lie Basic Map Unit R`): `ψ_R(e) = id`. -/
@[simp] theorem basicMapR_one : basicMapR (B := B) (n := n) (1 : G) =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) := rightShiftDiff_one 1
/-- Pair 4 (L, `Lie Basic Map Unit L`): `ψ_L(e) = id`. -/
@[simp] theorem basicMapL_one : basicMapL (B := B) (n := n) (1 : G) =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) := leftShiftDiff_one 1

private theorem rightShiftDiff_congr {a a' b : G} (h : a = a') (v : Fin n → B) :
    @Eq (Fin n → B) (rightShiftDiff (B := B) (n := n) a b v) (rightShiftDiff a' b v) := by
  subst h; rfl
private theorem rightShiftDiff_congr_right {a b b' : G} (h : b = b') (v : Fin n → B) :
    @Eq (Fin n → B) (rightShiftDiff (B := B) (n := n) a b v) (rightShiftDiff a b' v) := by
  subst h; rfl
private theorem leftShiftDiff_congr {b a a' : G} (h : a = a') (v : Fin n → B) :
    @Eq (Fin n → B) (leftShiftDiff (B := B) (n := n) b a v) (leftShiftDiff b a' v) := by
  subst h; rfl
private theorem leftShiftDiff_congr_left {b b' a : G} (h : b = b') (v : Fin n → B) :
    @Eq (Fin n → B) (leftShiftDiff (B := B) (n := n) b a v) (leftShiftDiff b' a v) := by
  subst h; rfl

section LieGroupLaws

variable [LieGroup 𝓘(ℝ, Fin n → B) 2 G]

private theorem mdifferentiableAt_mul_right' (b a : G) :
    MDifferentiableAt 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) (fun x : G ↦ x * b) a :=
  (contMDiffAt_mul_right (I := 𝓘(ℝ, Fin n → B)) (n := 2) (a := b) (b := a)).mdifferentiableAt
    (by norm_num)
private theorem mdifferentiableAt_mul_left' (b a : G) :
    MDifferentiableAt 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) (fun x : G ↦ b * x) a :=
  (contMDiffAt_mul_left (I := 𝓘(ℝ, Fin n → B)) (n := 2) (a := b) (b := a)).mdifferentiableAt
    (by norm_num)
private theorem mdifferentiableAt_inv' (a : G) :
    MDifferentiableAt 𝓘(ℝ, Fin n → B) 𝓘(ℝ, Fin n → B) (Inv.inv : G → G) a :=
  (contMDiff_inv (I := 𝓘(ℝ, Fin n → B)) (n := 2) (G := G) a).mdifferentiableAt (by norm_num)

/-- Pair 1 (R, `Derivative Composition AR`): `A_R(ab, c) ∘ A_R(a, b) = A_R(a, bc)`. -/
theorem rightShiftDiff_comp (a b c : G) :
    (rightShiftDiff (B := B) (n := n) (a * b) c).comp (rightShiftDiff a b) =
      rightShiftDiff a (b * c) := by
  rw [rightShiftDiff_def, rightShiftDiff_def, rightShiftDiff_def,
    ← mfderiv_comp (I' := 𝓘(ℝ, Fin n → B)) a
      (mdifferentiableAt_mul_right' c (a * b)) (mdifferentiableAt_mul_right' b a)]
  congr 1; ext x; exact mul_assoc x b c

/-- Pair 1 (L, `Derivative Composition AL`): `A_L(b, ca) ∘ A_L(c, a) = A_L(bc, a)`. -/
theorem leftShiftDiff_comp (b c a : G) :
    (leftShiftDiff (B := B) (n := n) b (c * a)).comp (leftShiftDiff c a) =
      leftShiftDiff (b * c) a := by
  rw [leftShiftDiff_def, leftShiftDiff_def, leftShiftDiff_def,
    ← mfderiv_comp (I' := 𝓘(ℝ, Fin n → B)) a
      (mdifferentiableAt_mul_left' b (c * a)) (mdifferentiableAt_mul_left' c a)]
  congr 1; ext x; exact (mul_assoc b c x).symm

/-- Pair 3a (R, `Lie inverse operator R`): `A_R(ab, b⁻¹) ∘ A_R(a, b) = id`. -/
@[simp] theorem rightShiftDiff_inv_comp (a b : G) :
    (rightShiftDiff (B := B) (n := n) (a * b) b⁻¹).comp (rightShiftDiff a b) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) a) := by
  rw [rightShiftDiff_comp, mul_inv_cancel, rightShiftDiff_one]

/-- Pair 3b (R): `A_R(a, b) ∘ A_R(ab, b⁻¹) = id`. -/
@[simp] theorem comp_rightShiftDiff_inv (a b : G) :
    (rightShiftDiff (B := B) (n := n) a b).comp (rightShiftDiff (a * b) b⁻¹) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) (a * b)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := rightShiftDiff_congr (B := B) (n := n) (b := b) (mul_inv_cancel_right a b)
    (rightShiftDiff (a * b) b⁻¹ v)
  have h2 := DFunLike.congr_fun (rightShiftDiff_comp (B := B) (n := n) (a * b) b⁻¹ b) v
  have h3 := rightShiftDiff_congr_right (B := B) (n := n) (a := a * b) (inv_mul_cancel b) v
  have h4 := DFunLike.congr_fun (rightShiftDiff_one (B := B) (n := n) (a * b)) v
  exact h1.symm.trans ((h2 : @Eq (Fin n → B) _ _).trans (h3.trans h4))

@[simp] theorem rightShiftDiff_inv_comp_apply (a b : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    rightShiftDiff (B := B) (n := n) (a * b) b⁻¹ (rightShiftDiff a b v) = v :=
  DFunLike.congr_fun (rightShiftDiff_inv_comp (B := B) (n := n) a b) v
@[simp] theorem comp_rightShiftDiff_inv_apply (a b : G)
    (v : TangentSpace 𝓘(ℝ, Fin n → B) (a * b)) :
    rightShiftDiff (B := B) (n := n) a b (rightShiftDiff (a * b) b⁻¹ v) = v :=
  DFunLike.congr_fun (comp_rightShiftDiff_inv (B := B) (n := n) a b) v

/-- Right shift differential `A_R(a, b)` bundled as a `ContinuousLinearEquiv`. -/
noncomputable def rightShiftDiffEquiv (a b : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) a ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) (a * b) :=
  { toFun := rightShiftDiff a b, invFun := rightShiftDiff (a * b) b⁻¹,
    map_add' := (rightShiftDiff a b).map_add, map_smul' := (rightShiftDiff a b).map_smul,
    left_inv := rightShiftDiff_inv_comp_apply a b, right_inv := comp_rightShiftDiff_inv_apply a b,
    continuous_toFun := (rightShiftDiff a b).continuous,
    continuous_invFun := (rightShiftDiff (a * b) b⁻¹).continuous }

@[simp] theorem rightShiftDiffEquiv_apply (a b : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    rightShiftDiffEquiv (B := B) (n := n) a b v = rightShiftDiff a b v := rfl
@[simp] theorem rightShiftDiffEquiv_symm_apply (a b : G)
    (v : TangentSpace 𝓘(ℝ, Fin n → B) (a * b)) :
    (rightShiftDiffEquiv (B := B) (n := n) a b).symm v = rightShiftDiff (a * b) b⁻¹ v := rfl
@[simp] theorem rightShiftDiffEquiv_toCLM (a b : G) :
    (rightShiftDiffEquiv (B := B) (n := n) a b : TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) (a * b)) = rightShiftDiff a b := rfl
@[simp] theorem rightShiftDiffEquiv_symm_toCLM (a b : G) :
    ((rightShiftDiffEquiv (B := B) (n := n) a b).symm : TangentSpace 𝓘(ℝ, Fin n → B) (a * b) →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) a) = rightShiftDiff (a * b) b⁻¹ := rfl

/-- Pair 3a (L, `Lie inverse operator L`): `A_L(b⁻¹, ba) ∘ A_L(b, a) = id`. -/
@[simp] theorem leftShiftDiff_inv_comp (b a : G) :
    (leftShiftDiff (B := B) (n := n) b⁻¹ (b * a)).comp (leftShiftDiff b a) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) a) := by
  rw [leftShiftDiff_comp, inv_mul_cancel, leftShiftDiff_one]

/-- Pair 3b (L): `A_L(b, a) ∘ A_L(b⁻¹, ba) = id`. -/
@[simp] theorem comp_leftShiftDiff_inv (b a : G) :
    (leftShiftDiff (B := B) (n := n) b a).comp (leftShiftDiff b⁻¹ (b * a)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) (b * a)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := leftShiftDiff_congr (B := B) (n := n) (b := b) (inv_mul_cancel_left b a)
    (leftShiftDiff b⁻¹ (b * a) v)
  have h2 := DFunLike.congr_fun (leftShiftDiff_comp (B := B) (n := n) b b⁻¹ (b * a)) v
  have h3 := leftShiftDiff_congr_left (B := B) (n := n) (a := b * a) (mul_inv_cancel b) v
  have h4 := DFunLike.congr_fun (leftShiftDiff_one (B := B) (n := n) (b * a)) v
  exact h1.symm.trans ((h2 : @Eq (Fin n → B) _ _).trans (h3.trans h4))

@[simp] theorem leftShiftDiff_inv_comp_apply (b a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    leftShiftDiff (B := B) (n := n) b⁻¹ (b * a) (leftShiftDiff b a v) = v :=
  DFunLike.congr_fun (leftShiftDiff_inv_comp (B := B) (n := n) b a) v
@[simp] theorem comp_leftShiftDiff_inv_apply (b a : G)
    (v : TangentSpace 𝓘(ℝ, Fin n → B) (b * a)) :
    leftShiftDiff (B := B) (n := n) b a (leftShiftDiff b⁻¹ (b * a) v) = v :=
  DFunLike.congr_fun (comp_leftShiftDiff_inv (B := B) (n := n) b a) v

/-- Left shift differential `A_L(b, a)` bundled as a `ContinuousLinearEquiv`. -/
noncomputable def leftShiftDiffEquiv (b a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) a ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) (b * a) :=
  { toFun := leftShiftDiff b a, invFun := leftShiftDiff b⁻¹ (b * a),
    map_add' := (leftShiftDiff b a).map_add, map_smul' := (leftShiftDiff b a).map_smul,
    left_inv := leftShiftDiff_inv_comp_apply b a, right_inv := comp_leftShiftDiff_inv_apply b a,
    continuous_toFun := (leftShiftDiff b a).continuous,
    continuous_invFun := (leftShiftDiff b⁻¹ (b * a)).continuous }

@[simp] theorem leftShiftDiffEquiv_apply (b a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    leftShiftDiffEquiv (B := B) (n := n) b a v = leftShiftDiff b a v := rfl
@[simp] theorem leftShiftDiffEquiv_symm_apply (b a : G)
    (v : TangentSpace 𝓘(ℝ, Fin n → B) (b * a)) :
    (leftShiftDiffEquiv (B := B) (n := n) b a).symm v = leftShiftDiff b⁻¹ (b * a) v := rfl
@[simp] theorem leftShiftDiffEquiv_toCLM (b a : G) :
    (leftShiftDiffEquiv (B := B) (n := n) b a : TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) (b * a)) = leftShiftDiff b a := rfl
@[simp] theorem leftShiftDiffEquiv_symm_toCLM (b a : G) :
    ((leftShiftDiffEquiv (B := B) (n := n) b a).symm : TangentSpace 𝓘(ℝ, Fin n → B) (b * a) →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) a) = leftShiftDiff b⁻¹ (b * a) := rfl

/-- Pair 5a (R, `psi invertible R`, `Lie Inverse Basic Operator R`): `λ_R(a) ∘ ψ_R(a) = id`. -/
@[simp] theorem invBasicMapR_comp_basicMapR (a : G) :
    (invBasicMapR (B := B) (n := n) a).comp (basicMapR a) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := rightShiftDiff_congr (B := B) (n := n) (b := a⁻¹) (one_mul a) (basicMapR a v)
  exact h1.symm.trans (rightShiftDiff_inv_comp_apply (B := B) (n := n) (1 : G) a v)

/-- Pair 5b (R): `ψ_R(a) ∘ λ_R(a) = id`. -/
@[simp] theorem basicMapR_comp_invBasicMapR (a : G) :
    (basicMapR (B := B) (n := n) a).comp (invBasicMapR a) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) a) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := rightShiftDiff_congr (B := B) (n := n) (b := a⁻¹) (one_mul a) v
  exact (congrArg (fun x : Fin n → B ↦ basicMapR (B := B) (n := n) a x) h1.symm).trans
    (comp_rightShiftDiff_inv_apply (B := B) (n := n) (1 : G) a v)

@[simp] theorem invBasicMapR_basicMapR (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) :
    invBasicMapR (B := B) (n := n) a (basicMapR a v) = v :=
  DFunLike.congr_fun (invBasicMapR_comp_basicMapR (B := B) (n := n) a) v
@[simp] theorem basicMapR_invBasicMapR (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    basicMapR (B := B) (n := n) a (invBasicMapR a v) = v :=
  DFunLike.congr_fun (basicMapR_comp_invBasicMapR (B := B) (n := n) a) v

/-- Right basic map `ψ_R(a)` bundled as a `ContinuousLinearEquiv` with inverse `λ_R(a)`. -/
noncomputable def basicMapREquiv (a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) a :=
  { toFun := basicMapR a, invFun := invBasicMapR a,
    map_add' := (basicMapR a).map_add, map_smul' := (basicMapR a).map_smul,
    left_inv := invBasicMapR_basicMapR a, right_inv := basicMapR_invBasicMapR a,
    continuous_toFun := (basicMapR a).continuous,
    continuous_invFun := (invBasicMapR a).continuous }

@[simp] theorem basicMapREquiv_apply (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) :
    basicMapREquiv (B := B) (n := n) a v = basicMapR a v := rfl
@[simp] theorem basicMapREquiv_symm_apply (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    (basicMapREquiv (B := B) (n := n) a).symm v = invBasicMapR a v := rfl
@[simp] theorem basicMapREquiv_toCLM (a : G) :
    (basicMapREquiv (B := B) (n := n) a : TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) a) = basicMapR a := rfl
@[simp] theorem invBasicMapR_eq_basicMapREquiv_symm (a : G) :
    ((basicMapREquiv (B := B) (n := n) a).symm : TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) = invBasicMapR a := rfl

/-- Pair 5a (L, `psi invertible L`, `Lie Inverse Basic Operator L`): `λ_L(a) ∘ ψ_L(a) = id`. -/
@[simp] theorem invBasicMapL_comp_basicMapL (a : G) :
    (invBasicMapL (B := B) (n := n) a).comp (basicMapL a) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := leftShiftDiff_congr (B := B) (n := n) (b := a⁻¹) (mul_one a) (basicMapL a v)
  exact h1.symm.trans (leftShiftDiff_inv_comp_apply (B := B) (n := n) a (1 : G) v)

/-- Pair 5b (L): `ψ_L(a) ∘ λ_L(a) = id`. -/
@[simp] theorem basicMapL_comp_invBasicMapL (a : G) :
    (basicMapL (B := B) (n := n) a).comp (invBasicMapL a) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin n → B) a) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := leftShiftDiff_congr (B := B) (n := n) (b := a⁻¹) (mul_one a) v
  exact (congrArg (fun x : Fin n → B ↦ basicMapL (B := B) (n := n) a x) h1.symm).trans
    (comp_leftShiftDiff_inv_apply (B := B) (n := n) a (1 : G) v)

@[simp] theorem invBasicMapL_basicMapL (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) :
    invBasicMapL (B := B) (n := n) a (basicMapL a v) = v :=
  DFunLike.congr_fun (invBasicMapL_comp_basicMapL (B := B) (n := n) a) v
@[simp] theorem basicMapL_invBasicMapL (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    basicMapL (B := B) (n := n) a (invBasicMapL a v) = v :=
  DFunLike.congr_fun (basicMapL_comp_invBasicMapL (B := B) (n := n) a) v

/-- Left basic map `ψ_L(a)` bundled as a `ContinuousLinearEquiv` with inverse `λ_L(a)`. -/
noncomputable def basicMapLEquiv (a : G) :
    TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) ≃L[ℝ] TangentSpace 𝓘(ℝ, Fin n → B) a :=
  { toFun := basicMapL a, invFun := invBasicMapL a,
    map_add' := (basicMapL a).map_add, map_smul' := (basicMapL a).map_smul,
    left_inv := invBasicMapL_basicMapL a, right_inv := basicMapL_invBasicMapL a,
    continuous_toFun := (basicMapL a).continuous,
    continuous_invFun := (invBasicMapL a).continuous }

@[simp] theorem basicMapLEquiv_apply (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) :
    basicMapLEquiv (B := B) (n := n) a v = basicMapL a v := rfl
@[simp] theorem basicMapLEquiv_symm_apply (a : G) (v : TangentSpace 𝓘(ℝ, Fin n → B) a) :
    (basicMapLEquiv (B := B) (n := n) a).symm v = invBasicMapL a v := rfl
@[simp] theorem basicMapLEquiv_toCLM (a : G) :
    (basicMapLEquiv (B := B) (n := n) a : TangentSpace 𝓘(ℝ, Fin n → B) (1 : G) →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) a) = basicMapL a := rfl
@[simp] theorem invBasicMapL_eq_basicMapLEquiv_symm (a : G) :
    ((basicMapLEquiv (B := B) (n := n) a).symm : TangentSpace 𝓘(ℝ, Fin n → B) a →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin n → B) (1 : G)) = invBasicMapL a := rfl

/-- Pair 6 (R, `Basic And Diff Operator R, 1`): `A_R(a, b) ∘ ψ_R(a) = ψ_R(ab)`. -/
theorem rightShiftDiff_comp_basicMapR (a b : G) :
    (rightShiftDiff (B := B) (n := n) a b).comp (basicMapR a) = basicMapR (a * b) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := DFunLike.congr_fun (rightShiftDiff_comp (B := B) (n := n) (1 : G) a b) v
  exact (rightShiftDiff_congr (B := B) (n := n) (one_mul a) (basicMapR a v)).symm.trans h

/-- Pair 6 (L, `Basic And Diff Operator L, 1`): `A_L(b, a) ∘ ψ_L(a) = ψ_L(ba)`. -/
theorem leftShiftDiff_comp_basicMapL (b a : G) :
    (leftShiftDiff (B := B) (n := n) b a).comp (basicMapL a) = basicMapL (b * a) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := DFunLike.congr_fun (leftShiftDiff_comp (B := B) (n := n) b a (1 : G)) v
  exact (leftShiftDiff_congr (B := B) (n := n) (mul_one a) (basicMapL a v)).symm.trans h

/-- Pair 7 (R, `Lie Diff Eq R`, `Basic And Diff Operator R, 2`):
`A_R(a, b) = ψ_R(ab) ∘ λ_R(a)`. -/
theorem rightShiftDiff_eq_basicMapR_comp_inv (a b : G) :
    rightShiftDiff (B := B) (n := n) a b = (basicMapR (a * b)).comp (invBasicMapR a) := by
  rw [← ContinuousLinearMap.comp_id (rightShiftDiff (B := B) (n := n) a b),
    ← basicMapR_comp_invBasicMapR (B := B) (n := n) a, ← ContinuousLinearMap.comp_assoc,
    rightShiftDiff_comp_basicMapR]

/-- Pair 7 (L, `Lie Diff Eq L`, `Basic And Diff Operator L, 2`):
`A_L(b, a) = ψ_L(ba) ∘ λ_L(a)`. -/
theorem leftShiftDiff_eq_basicMapL_comp_inv (b a : G) :
    leftShiftDiff (B := B) (n := n) b a = (basicMapL (b * a)).comp (invBasicMapL a) := by
  rw [← ContinuousLinearMap.comp_id (leftShiftDiff (B := B) (n := n) b a),
    ← basicMapL_comp_invBasicMapL (B := B) (n := n) a, ← ContinuousLinearMap.comp_assoc,
    leftShiftDiff_comp_basicMapL]

/-- Pair 8 (R, `Derivative Of Inverce Element R`): `invDiff a = -(ψ_L(a⁻¹) ∘ λ_R(a))`. -/
theorem invDiff_eq_neg_basicMapL_comp_invBasicMapR (a : G) :
    invDiff (B := B) (n := n) a = -((basicMapL a⁻¹).comp (invBasicMapR a)) := by
  let I := 𝓘(ℝ, Fin n → B)
  have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (a, a⁻¹) :=
    (contMDiff_mul I 2 (a, a⁻¹)).mdifferentiableAt (by norm_num)
  have h1 : mfderiv I I ((fun p : G × G ↦ p.1 * p.2) ∘ fun x : G ↦ (id x, x⁻¹)) a = 0 := by
    rw [show ((fun p : G × G ↦ p.1 * p.2) ∘ fun x : G ↦ (id x, x⁻¹)) = fun _ : G ↦ (1 : G) from
      funext mul_inv_cancel, mfderiv_const]
  have h2 := (hmul.hasMFDerivAt.comp (f := fun x : G ↦ (id x, x⁻¹)) (g := fun p : G × G ↦ p.1 * p.2)
    a ((hasMFDerivAt_id (I := I) a).prodMk (mdifferentiableAt_inv' a).hasMFDerivAt)).mfderiv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let w : TangentSpace (I.prod I) (a, a⁻¹) :=
    ((ContinuousLinearMap.id ℝ (TangentSpace I a)).prod (invDiff a)) v
  have hsum : rightShiftDiff (B := B) (n := n) a a⁻¹ v +
      leftShiftDiff a a⁻¹ (invDiff a v) = 0 :=
    (mfderiv_prod_eq_add_apply (I := I) (I' := I) (I'' := I)
      (f := fun p : G × G ↦ p.1 * p.2) (p := (a, a⁻¹)) (v := w) hmul).symm.trans
      (DFunLike.congr_fun (h2.symm.trans h1) v)
  have hap : @Eq (Fin n → B) (leftShiftDiff (B := B) (n := n) a⁻¹ (a * a⁻¹)
      (rightShiftDiff a a⁻¹ v) +
      leftShiftDiff a⁻¹ (a * a⁻¹) (leftShiftDiff a a⁻¹ (invDiff a v))) 0 := by
    have h := congrArg (leftShiftDiff (B := B) (n := n) a⁻¹ (a * a⁻¹)) hsum
    rw [map_add, map_zero] at h; exact h
  have hc1 := leftShiftDiff_congr (B := B) (n := n) (b := a⁻¹) (mul_inv_cancel a)
    (rightShiftDiff a a⁻¹ v)
  have hc2 : @Eq (Fin n → B) (leftShiftDiff (B := B) (n := n) a⁻¹ (a * a⁻¹)
      (leftShiftDiff a a⁻¹ (invDiff a v))) (invDiff a v) :=
    leftShiftDiff_inv_comp_apply (B := B) (n := n) a a⁻¹ (invDiff a v)
  exact add_eq_zero_iff_eq_neg'.mp
    ((congrArg₂ (HAdd.hAdd (α := Fin n → B)) hc1 hc2).symm.trans hap)

/-- Pair 8 (L, `Derivative Of Inverce Element L`): `invDiff a = -(ψ_R(a⁻¹) ∘ λ_L(a))`. -/
theorem invDiff_eq_neg_basicMapR_comp_invBasicMapL (a : G) :
    invDiff (B := B) (n := n) a = -((basicMapR a⁻¹).comp (invBasicMapL a)) := by
  let I := 𝓘(ℝ, Fin n → B)
  have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (a⁻¹, a) :=
    (contMDiff_mul I 2 (a⁻¹, a)).mdifferentiableAt (by norm_num)
  have h1 : mfderiv I I ((fun p : G × G ↦ p.1 * p.2) ∘ fun x : G ↦ (x⁻¹, id x)) a = 0 := by
    rw [show ((fun p : G × G ↦ p.1 * p.2) ∘ fun x : G ↦ (x⁻¹, id x)) = fun _ : G ↦ (1 : G) from
      funext inv_mul_cancel, mfderiv_const]
  have h2 := (hmul.hasMFDerivAt.comp (f := fun x : G ↦ (x⁻¹, id x)) (g := fun p : G × G ↦ p.1 * p.2)
    a ((mdifferentiableAt_inv' a).hasMFDerivAt.prodMk (hasMFDerivAt_id (I := I) a))).mfderiv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let w : TangentSpace (I.prod I) (a⁻¹, a) :=
    ((invDiff a).prod (ContinuousLinearMap.id ℝ (TangentSpace I a))) v
  have hsum : rightShiftDiff (B := B) (n := n) a⁻¹ a (invDiff a v) +
      leftShiftDiff a⁻¹ a v = 0 :=
    (mfderiv_prod_eq_add_apply (I := I) (I' := I) (I'' := I)
      (f := fun p : G × G ↦ p.1 * p.2) (p := (a⁻¹, a)) (v := w) hmul).symm.trans
      (DFunLike.congr_fun (h2.symm.trans h1) v)
  have hap : @Eq (Fin n → B) (rightShiftDiff (B := B) (n := n) (a⁻¹ * a) a⁻¹
      (rightShiftDiff a⁻¹ a (invDiff a v)) +
      rightShiftDiff (a⁻¹ * a) a⁻¹ (leftShiftDiff a⁻¹ a v)) 0 := by
    have h := congrArg (rightShiftDiff (B := B) (n := n) (a⁻¹ * a) a⁻¹) hsum
    rw [map_add, map_zero] at h; exact h
  have hc1 : @Eq (Fin n → B) (rightShiftDiff (B := B) (n := n) (a⁻¹ * a) a⁻¹
      (rightShiftDiff a⁻¹ a (invDiff a v))) (invDiff a v) :=
    rightShiftDiff_inv_comp_apply (B := B) (n := n) a⁻¹ a (invDiff a v)
  have hc2 := rightShiftDiff_congr (B := B) (n := n) (b := a⁻¹) (inv_mul_cancel a)
    (leftShiftDiff a⁻¹ a v)
  exact add_eq_zero_iff_eq_neg.mp
    ((congrArg₂ (HAdd.hAdd (α := Fin n → B)) hc1 hc2).symm.trans hap)

end LieGroupLaws

end IntrinsicLieGroup

/-! ### Part B: Coordinate Chart Lie Group Carrier (`CoordLieGroup B n`) -/

/-- Local coordinate Lie group structure on an open subset `domain ⊆ Fin n → B` with `C^2`
multiplication and inversion (`Kleyn §6.1, Definition Lie group`). -/
structure CoordLieGroup (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (n : ℕ) where
  /-- Open coordinate domain in `Fin n → B`. -/
  domain : Set (Fin n → B)
  open_domain : IsOpen domain
  /-- Coordinate identity element. -/
  e : Fin n → B
  e_mem : e ∈ domain
  /-- Local coordinate group multiplication. -/
  mul : (Fin n → B) → (Fin n → B) → (Fin n → B)
  /-- Local coordinate group inversion. -/
  inv : (Fin n → B) → (Fin n → B)
  mul_mem : ∀ a ∈ domain, ∀ b ∈ domain, mul a b ∈ domain
  inv_mem : ∀ a ∈ domain, inv a ∈ domain
  mul_assoc : ∀ a ∈ domain, ∀ b ∈ domain, ∀ c ∈ domain, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a ∈ domain, mul e a = a
  mul_one : ∀ a ∈ domain, mul a e = a
  inv_mul_cancel : ∀ a ∈ domain, mul (inv a) a = e
  mul_inv_cancel : ∀ a ∈ domain, mul a (inv a) = e
  contDiffOn_mul : ContDiffOn ℝ 2 (Function.uncurry mul) (domain ×ˢ domain)
  contDiffOn_inv : ContDiffOn ℝ 2 inv domain

namespace CoordLieGroup

section CoordShift

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} (G : CoordLieGroup B n)

/-- Coordinate right-shift derivative `A_R(a, b) = D_1 mul(a, b)`. -/
noncomputable def coordAR (a b : Fin n → B) : (Fin n → B) →L[ℝ] (Fin n → B) :=
  fderiv ℝ (fun x ↦ G.mul x b) a
theorem coordAR_def (a b : Fin n → B) : G.coordAR a b = fderiv ℝ (fun x ↦ G.mul x b) a := rfl
/-- Coordinate left-shift derivative `A_L(b, a) = D_2 mul(b, a)`. -/
noncomputable def coordAL (b a : Fin n → B) : (Fin n → B) →L[ℝ] (Fin n → B) :=
  fderiv ℝ (fun x ↦ G.mul b x) a
theorem coordAL_def (b a : Fin n → B) : G.coordAL b a = fderiv ℝ (fun x ↦ G.mul b x) a := rfl
/-- Coordinate right basic map `ψ_R(a) = A_R(e, a)`. -/
noncomputable def coordPsiR (a : Fin n → B) : (Fin n → B) →L[ℝ] (Fin n → B) := G.coordAR G.e a
theorem coordPsiR_def (a : Fin n → B) : G.coordPsiR a = G.coordAR G.e a := rfl
/-- Coordinate left basic map `ψ_L(a) = A_L(a, e)`. -/
noncomputable def coordPsiL (a : Fin n → B) : (Fin n → B) →L[ℝ] (Fin n → B) := G.coordAL a G.e
theorem coordPsiL_def (a : Fin n → B) : G.coordPsiL a = G.coordAL a G.e := rfl
/-- Coordinate right inverse basic map `λ_R(a) = A_R(a, a⁻¹)`. -/
noncomputable def coordLambdaR (a : Fin n → B) : (Fin n → B) →L[ℝ] (Fin n → B) :=
  G.coordAR a (G.inv a)
theorem coordLambdaR_def (a : Fin n → B) : G.coordLambdaR a = G.coordAR a (G.inv a) := rfl
/-- Coordinate left inverse basic map `λ_L(a) = A_L(a⁻¹, a)`. -/
noncomputable def coordLambdaL (a : Fin n → B) : (Fin n → B) →L[ℝ] (Fin n → B) :=
  G.coordAL (G.inv a) a
theorem coordLambdaL_def (a : Fin n → B) : G.coordLambdaL a = G.coordAL (G.inv a) a := rfl

/-! #### Differentiability and `C^1` Smoothness of Shift Operators -/

theorem differentiableAt_mul {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    DifferentiableAt ℝ (Function.uncurry G.mul) (a, b) :=
  (G.contDiffOn_mul.differentiableOn (by norm_num)).differentiableAt
    ((G.open_domain.prod G.open_domain).mem_nhds ⟨ha, hb⟩)
theorem differentiableAt_mul_right {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    DifferentiableAt ℝ (fun x ↦ G.mul x b) a :=
  (G.differentiableAt_mul ha hb).comp (f := fun x ↦ (x, b)) (g := Function.uncurry G.mul) a
    (differentiableAt_id.prodMk (differentiableAt_const b))
theorem differentiableAt_mul_left {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    DifferentiableAt ℝ (fun x ↦ G.mul b x) a :=
  (G.differentiableAt_mul hb ha).comp (f := fun x ↦ (b, x)) (g := Function.uncurry G.mul) a
    ((differentiableAt_const b).prodMk differentiableAt_id)
theorem differentiableAt_inv {a : Fin n → B} (ha : a ∈ G.domain) : DifferentiableAt ℝ G.inv a :=
  (G.contDiffOn_inv.differentiableOn (by norm_num)).differentiableAt (G.open_domain.mem_nhds ha)

theorem contDiffOn_coordAR_prod :
    ContDiffOn ℝ 1 (fun p : (Fin n → B) × (Fin n → B) ↦ G.coordAR p.1 p.2)
      (G.domain ×ˢ G.domain) := by
  simp_rw [coordAR_def]
  exact (G.contDiffOn_mul : ContDiffOn ℝ (1 + 1) (Function.uncurry G.mul)
    (G.domain ×ˢ G.domain)).fderiv_left (f := G.mul) (n := 1) G.open_domain
theorem contDiffOn_coordAL_prod :
    ContDiffOn ℝ 1 (fun p : (Fin n → B) × (Fin n → B) ↦ G.coordAL p.1 p.2)
      (G.domain ×ˢ G.domain) := by
  simp_rw [coordAL_def]
  exact (G.contDiffOn_mul : ContDiffOn ℝ (1 + 1) (Function.uncurry G.mul)
    (G.domain ×ˢ G.domain)).fderiv_right (f := G.mul) (n := 1) G.open_domain
theorem contDiffOn_coordAR {b : Fin n → B} (hb : b ∈ G.domain) :
    ContDiffOn ℝ 1 (fun a ↦ G.coordAR a b) G.domain :=
  G.contDiffOn_coordAR_prod.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ha ↦ ⟨ha, hb⟩
theorem contDiffOn_coordAR_right {a : Fin n → B} (ha : a ∈ G.domain) :
    ContDiffOn ℝ 1 (fun b ↦ G.coordAR a b) G.domain :=
  G.contDiffOn_coordAR_prod.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hb ↦ ⟨ha, hb⟩
theorem contDiffOn_coordAL {b : Fin n → B} (hb : b ∈ G.domain) :
    ContDiffOn ℝ 1 (fun a ↦ G.coordAL b a) G.domain :=
  G.contDiffOn_coordAL_prod.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ ha ↦ ⟨hb, ha⟩
theorem contDiffOn_coordAL_left {a : Fin n → B} (ha : a ∈ G.domain) :
    ContDiffOn ℝ 1 (fun b ↦ G.coordAL b a) G.domain :=
  G.contDiffOn_coordAL_prod.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hb ↦ ⟨hb, ha⟩
theorem contDiffOn_coordPsiR : ContDiffOn ℝ 1 G.coordPsiR G.domain :=
  G.contDiffOn_coordAR_right G.e_mem
theorem contDiffOn_coordPsiL : ContDiffOn ℝ 1 G.coordPsiL G.domain :=
  G.contDiffOn_coordAL_left G.e_mem
theorem contDiffOn_coordLambdaR : ContDiffOn ℝ 1 G.coordLambdaR G.domain :=
  G.contDiffOn_coordAR_prod.comp (contDiffOn_id.prodMk (G.contDiffOn_inv.of_le (by norm_num)))
    fun a ha ↦ ⟨ha, G.inv_mem a ha⟩
theorem contDiffOn_coordLambdaL : ContDiffOn ℝ 1 G.coordLambdaL G.domain :=
  G.contDiffOn_coordAL_prod.comp ((G.contDiffOn_inv.of_le (by norm_num)).prodMk contDiffOn_id)
    fun a ha ↦ ⟨G.inv_mem a ha, ha⟩

/-! #### The 10 Left/Right Theorem Pairs on `CoordLieGroup` -/

/-- Pair 1 (R): `coordAR (G.mul a b) c ∘ coordAR a b = coordAR a (G.mul b c)`. -/
theorem coordAR_comp {a b c : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (hc : c ∈ G.domain) :
    (G.coordAR (G.mul a b) c).comp (G.coordAR a b) = G.coordAR a (G.mul b c) := by
  have hev : (fun x ↦ G.mul (G.mul x b) c) =ᶠ[𝓝 a] fun x ↦ G.mul x (G.mul b c) :=
    Filter.eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun x hx ↦ G.mul_assoc x hx b hb c hc
  rw [coordAR_def, coordAR_def, coordAR_def, ← fderiv_comp (𝕜 := ℝ) a
    (G.differentiableAt_mul_right (G.mul_mem a ha b hb) hc) (G.differentiableAt_mul_right ha hb)]
  exact hev.fderiv_eq

/-- Pair 1 (L): `coordAL b (G.mul c a) ∘ coordAL c a = coordAL (G.mul b c) a`. -/
theorem coordAL_comp {b c a : Fin n → B} (hb : b ∈ G.domain) (hc : c ∈ G.domain)
    (ha : a ∈ G.domain) :
    (G.coordAL b (G.mul c a)).comp (G.coordAL c a) = G.coordAL (G.mul b c) a := by
  have hev : (fun x ↦ G.mul b (G.mul c x)) =ᶠ[𝓝 a] fun x ↦ G.mul (G.mul b c) x :=
    Filter.eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun x hx ↦
      (G.mul_assoc b hb c hc x hx).symm
  rw [coordAL_def, coordAL_def, coordAL_def, ← fderiv_comp (𝕜 := ℝ) a
    (G.differentiableAt_mul_left hb (G.mul_mem c hc a ha)) (G.differentiableAt_mul_left hc ha)]
  exact hev.fderiv_eq

/-- Pair 2 (R): `coordAR a G.e = id`. -/
@[simp] theorem coordAR_one {a : Fin n → B} (ha : a ∈ G.domain) :
    G.coordAR a G.e = ContinuousLinearMap.id ℝ (Fin n → B) := by
  have hev : (fun x ↦ G.mul x G.e) =ᶠ[𝓝 a] id :=
    Filter.eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun x hx ↦ G.mul_one x hx
  rw [coordAR_def, hev.fderiv_eq, fderiv_id]
/-- Pair 2 (L): `coordAL G.e a = id`. -/
@[simp] theorem coordAL_one {a : Fin n → B} (ha : a ∈ G.domain) :
    G.coordAL G.e a = ContinuousLinearMap.id ℝ (Fin n → B) := by
  have hev : (fun x ↦ G.mul G.e x) =ᶠ[𝓝 a] id :=
    Filter.eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun x hx ↦ G.one_mul x hx
  rw [coordAL_def, hev.fderiv_eq, fderiv_id]

/-- Pair 3a (R): `coordAR (G.mul a b) (G.inv b) ∘ coordAR a b = id`. -/
@[simp] theorem coordAR_inv_comp {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    (G.coordAR (G.mul a b) (G.inv b)).comp (G.coordAR a b) =
      ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [G.coordAR_comp ha hb (G.inv_mem b hb), G.mul_inv_cancel b hb, G.coordAR_one ha]
/-- Pair 3b (R): `coordAR a b ∘ coordAR (G.mul a b) (G.inv b) = id`. -/
@[simp] theorem comp_coordAR_inv {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    (G.coordAR a b).comp (G.coordAR (G.mul a b) (G.inv b)) =
      ContinuousLinearMap.id ℝ (Fin n → B) := by
  have hback : G.mul (G.mul a b) (G.inv b) = a := by
    rw [G.mul_assoc a ha b hb (G.inv b) (G.inv_mem b hb), G.mul_inv_cancel b hb, G.mul_one a ha]
  have h := G.coordAR_comp (G.mul_mem a ha b hb) (G.inv_mem b hb) hb
  rw [hback, G.inv_mul_cancel b hb, G.coordAR_one (G.mul_mem a ha b hb)] at h; exact h
@[simp] theorem coordAR_inv_comp_apply {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (v : Fin n → B) : G.coordAR (G.mul a b) (G.inv b) (G.coordAR a b v) = v :=
  DFunLike.congr_fun (G.coordAR_inv_comp ha hb) v
@[simp] theorem comp_coordAR_inv_apply {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (v : Fin n → B) : G.coordAR a b (G.coordAR (G.mul a b) (G.inv b) v) = v :=
  DFunLike.congr_fun (G.comp_coordAR_inv ha hb) v

/-- Coordinate right shift `G.coordAR a b` as a `ContinuousLinearEquiv`. -/
noncomputable def coordAREquiv {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    (Fin n → B) ≃L[ℝ] (Fin n → B) :=
  { toFun := G.coordAR a b, invFun := G.coordAR (G.mul a b) (G.inv b),
    map_add' := (G.coordAR a b).map_add, map_smul' := (G.coordAR a b).map_smul,
    left_inv := G.coordAR_inv_comp_apply ha hb, right_inv := G.comp_coordAR_inv_apply ha hb,
    continuous_toFun := (G.coordAR a b).continuous,
    continuous_invFun := (G.coordAR (G.mul a b) (G.inv b)).continuous }

@[simp] theorem coordAREquiv_apply {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (v : Fin n → B) : G.coordAREquiv ha hb v = G.coordAR a b v := rfl
@[simp] theorem coordAREquiv_symm_apply {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (v : Fin n → B) : (G.coordAREquiv ha hb).symm v = G.coordAR (G.mul a b) (G.inv b) v := rfl
@[simp] theorem coordAREquiv_toCLM {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    (G.coordAREquiv ha hb : (Fin n → B) →L[ℝ] (Fin n → B)) = G.coordAR a b := rfl
@[simp] theorem coordAREquiv_symm_toCLM {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    ((G.coordAREquiv ha hb).symm : (Fin n → B) →L[ℝ] (Fin n → B)) =
      G.coordAR (G.mul a b) (G.inv b) := rfl

/-- Pair 3a (L): `coordAL (G.inv b) (G.mul b a) ∘ coordAL b a = id`. -/
@[simp] theorem coordAL_inv_comp {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    (G.coordAL (G.inv b) (G.mul b a)).comp (G.coordAL b a) =
      ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [G.coordAL_comp (G.inv_mem b hb) hb ha, G.inv_mul_cancel b hb, G.coordAL_one ha]
/-- Pair 3b (L): `coordAL b a ∘ coordAL (G.inv b) (G.mul b a) = id`. -/
@[simp] theorem comp_coordAL_inv {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    (G.coordAL b a).comp (G.coordAL (G.inv b) (G.mul b a)) =
      ContinuousLinearMap.id ℝ (Fin n → B) := by
  have hback : G.mul (G.inv b) (G.mul b a) = a := by
    rw [← G.mul_assoc (G.inv b) (G.inv_mem b hb) b hb a ha, G.inv_mul_cancel b hb, G.one_mul a ha]
  have h := G.coordAL_comp hb (G.inv_mem b hb) (G.mul_mem b hb a ha)
  rw [hback, G.mul_inv_cancel b hb, G.coordAL_one (G.mul_mem b hb a ha)] at h; exact h
@[simp] theorem coordAL_inv_comp_apply {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (v : Fin n → B) : G.coordAL (G.inv b) (G.mul b a) (G.coordAL b a v) = v :=
  DFunLike.congr_fun (G.coordAL_inv_comp hb ha) v
@[simp] theorem comp_coordAL_inv_apply {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (v : Fin n → B) : G.coordAL b a (G.coordAL (G.inv b) (G.mul b a) v) = v :=
  DFunLike.congr_fun (G.comp_coordAL_inv hb ha) v

/-- Coordinate left shift `G.coordAL b a` as a `ContinuousLinearEquiv`. -/
noncomputable def coordALEquiv {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    (Fin n → B) ≃L[ℝ] (Fin n → B) :=
  { toFun := G.coordAL b a, invFun := G.coordAL (G.inv b) (G.mul b a),
    map_add' := (G.coordAL b a).map_add, map_smul' := (G.coordAL b a).map_smul,
    left_inv := G.coordAL_inv_comp_apply hb ha, right_inv := G.comp_coordAL_inv_apply hb ha,
    continuous_toFun := (G.coordAL b a).continuous,
    continuous_invFun := (G.coordAL (G.inv b) (G.mul b a)).continuous }

@[simp] theorem coordALEquiv_apply {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (v : Fin n → B) : G.coordALEquiv hb ha v = G.coordAL b a v := rfl
@[simp] theorem coordALEquiv_symm_apply {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (v : Fin n → B) : (G.coordALEquiv hb ha).symm v = G.coordAL (G.inv b) (G.mul b a) v := rfl
@[simp] theorem coordALEquiv_toCLM {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    (G.coordALEquiv hb ha : (Fin n → B) →L[ℝ] (Fin n → B)) = G.coordAL b a := rfl
@[simp] theorem coordALEquiv_symm_toCLM {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    ((G.coordALEquiv hb ha).symm : (Fin n → B) →L[ℝ] (Fin n → B)) =
      G.coordAL (G.inv b) (G.mul b a) := rfl

/-- Pair 4 (R): `coordPsiR G.e = id`. -/
@[simp] theorem coordPsiR_e : G.coordPsiR G.e = ContinuousLinearMap.id ℝ (Fin n → B) :=
  G.coordAR_one G.e_mem
/-- Pair 4 (L): `coordPsiL G.e = id`. -/
@[simp] theorem coordPsiL_e : G.coordPsiL G.e = ContinuousLinearMap.id ℝ (Fin n → B) :=
  G.coordAL_one G.e_mem

/-- Pair 5a (R): `coordLambdaR a ∘ coordPsiR a = id`. -/
@[simp] theorem coordLambdaR_comp_coordPsiR {a : Fin n → B} (ha : a ∈ G.domain) :
    (G.coordLambdaR a).comp (G.coordPsiR a) = ContinuousLinearMap.id ℝ (Fin n → B) := by
  simpa [coordLambdaR_def, coordPsiR_def, G.one_mul a ha] using G.coordAR_inv_comp G.e_mem ha
/-- Pair 5b (R): `coordPsiR a ∘ coordLambdaR a = id`. -/
@[simp] theorem coordPsiR_comp_coordLambdaR {a : Fin n → B} (ha : a ∈ G.domain) :
    (G.coordPsiR a).comp (G.coordLambdaR a) = ContinuousLinearMap.id ℝ (Fin n → B) := by
  simpa [coordLambdaR_def, coordPsiR_def, G.one_mul a ha] using G.comp_coordAR_inv G.e_mem ha
@[simp] theorem coordLambdaR_coordPsiR {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    G.coordLambdaR a (G.coordPsiR a v) = v :=
  DFunLike.congr_fun (G.coordLambdaR_comp_coordPsiR ha) v
@[simp] theorem coordPsiR_coordLambdaR {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    G.coordPsiR a (G.coordLambdaR a v) = v :=
  DFunLike.congr_fun (G.coordPsiR_comp_coordLambdaR ha) v

/-- Coordinate right basic map `G.coordPsiR a` as a `ContinuousLinearEquiv` with inverse
`G.coordLambdaR a`. -/
noncomputable def coordPsiREquiv {a : Fin n → B} (ha : a ∈ G.domain) :
    (Fin n → B) ≃L[ℝ] (Fin n → B) :=
  { toFun := G.coordPsiR a, invFun := G.coordLambdaR a,
    map_add' := (G.coordPsiR a).map_add, map_smul' := (G.coordPsiR a).map_smul,
    left_inv := G.coordLambdaR_coordPsiR ha, right_inv := G.coordPsiR_coordLambdaR ha,
    continuous_toFun := (G.coordPsiR a).continuous,
    continuous_invFun := (G.coordLambdaR a).continuous }

@[simp] theorem coordPsiREquiv_apply {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    G.coordPsiREquiv ha v = G.coordPsiR a v := rfl
@[simp] theorem coordPsiREquiv_symm_apply {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    (G.coordPsiREquiv ha).symm v = G.coordLambdaR a v := rfl
@[simp] theorem coordPsiREquiv_toCLM {a : Fin n → B} (ha : a ∈ G.domain) :
    (G.coordPsiREquiv ha : (Fin n → B) →L[ℝ] (Fin n → B)) = G.coordPsiR a := rfl
@[simp] theorem coordPsiREquiv_symm_toCLM {a : Fin n → B} (ha : a ∈ G.domain) :
    ((G.coordPsiREquiv ha).symm : (Fin n → B) →L[ℝ] (Fin n → B)) = G.coordLambdaR a := rfl

/-- Pair 5a (L): `coordLambdaL a ∘ coordPsiL a = id`. -/
@[simp] theorem coordLambdaL_comp_coordPsiL {a : Fin n → B} (ha : a ∈ G.domain) :
    (G.coordLambdaL a).comp (G.coordPsiL a) = ContinuousLinearMap.id ℝ (Fin n → B) := by
  simpa [coordLambdaL_def, coordPsiL_def, G.mul_one a ha] using G.coordAL_inv_comp ha G.e_mem
/-- Pair 5b (L): `coordPsiL a ∘ coordLambdaL a = id`. -/
@[simp] theorem coordPsiL_comp_coordLambdaL {a : Fin n → B} (ha : a ∈ G.domain) :
    (G.coordPsiL a).comp (G.coordLambdaL a) = ContinuousLinearMap.id ℝ (Fin n → B) := by
  simpa [coordLambdaL_def, coordPsiL_def, G.mul_one a ha] using G.comp_coordAL_inv ha G.e_mem
@[simp] theorem coordLambdaL_coordPsiL {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    G.coordLambdaL a (G.coordPsiL a v) = v :=
  DFunLike.congr_fun (G.coordLambdaL_comp_coordPsiL ha) v
@[simp] theorem coordPsiL_coordLambdaL {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    G.coordPsiL a (G.coordLambdaL a v) = v :=
  DFunLike.congr_fun (G.coordPsiL_comp_coordLambdaL ha) v

/-- Coordinate left basic map `G.coordPsiL a` as a `ContinuousLinearEquiv` with inverse
`G.coordLambdaL a`. -/
noncomputable def coordPsiLEquiv {a : Fin n → B} (ha : a ∈ G.domain) :
    (Fin n → B) ≃L[ℝ] (Fin n → B) :=
  { toFun := G.coordPsiL a, invFun := G.coordLambdaL a,
    map_add' := (G.coordPsiL a).map_add, map_smul' := (G.coordPsiL a).map_smul,
    left_inv := G.coordLambdaL_coordPsiL ha, right_inv := G.coordPsiL_coordLambdaL ha,
    continuous_toFun := (G.coordPsiL a).continuous,
    continuous_invFun := (G.coordLambdaL a).continuous }

@[simp] theorem coordPsiLEquiv_apply {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    G.coordPsiLEquiv ha v = G.coordPsiL a v := rfl
@[simp] theorem coordPsiLEquiv_symm_apply {a : Fin n → B} (ha : a ∈ G.domain) (v : Fin n → B) :
    (G.coordPsiLEquiv ha).symm v = G.coordLambdaL a v := rfl
@[simp] theorem coordPsiLEquiv_toCLM {a : Fin n → B} (ha : a ∈ G.domain) :
    (G.coordPsiLEquiv ha : (Fin n → B) →L[ℝ] (Fin n → B)) = G.coordPsiL a := rfl
@[simp] theorem coordPsiLEquiv_symm_toCLM {a : Fin n → B} (ha : a ∈ G.domain) :
    ((G.coordPsiLEquiv ha).symm : (Fin n → B) →L[ℝ] (Fin n → B)) = G.coordLambdaL a := rfl

/-- Pair 6 (R): `coordAR a b ∘ coordPsiR a = coordPsiR (G.mul a b)`. -/
theorem coordAR_comp_coordPsiR {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    (G.coordAR a b).comp (G.coordPsiR a) = G.coordPsiR (G.mul a b) := by
  simpa [coordPsiR_def, G.one_mul a ha] using G.coordAR_comp G.e_mem ha hb
/-- Pair 6 (L): `coordAL b a ∘ coordPsiL a = coordPsiL (G.mul b a)`. -/
theorem coordAL_comp_coordPsiL {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    (G.coordAL b a).comp (G.coordPsiL a) = G.coordPsiL (G.mul b a) := by
  simpa [coordPsiL_def, G.mul_one a ha] using G.coordAL_comp hb ha G.e_mem

/-- Pair 7 (R): `coordAR a b = coordPsiR (G.mul a b) ∘ coordLambdaR a`. -/
theorem coordAR_eq_coordPsiR_comp_coordLambdaR {a b : Fin n → B} (ha : a ∈ G.domain)
    (hb : b ∈ G.domain) : G.coordAR a b = (G.coordPsiR (G.mul a b)).comp (G.coordLambdaR a) := by
  rw [← ContinuousLinearMap.comp_id (G.coordAR a b), ← G.coordPsiR_comp_coordLambdaR ha,
    ← ContinuousLinearMap.comp_assoc, G.coordAR_comp_coordPsiR ha hb]
/-- Pair 7 (L): `coordAL b a = coordPsiL (G.mul b a) ∘ coordLambdaL a`. -/
theorem coordAL_eq_coordPsiL_comp_coordLambdaL {b a : Fin n → B} (hb : b ∈ G.domain)
    (ha : a ∈ G.domain) : G.coordAL b a = (G.coordPsiL (G.mul b a)).comp (G.coordLambdaL a) := by
  rw [← ContinuousLinearMap.comp_id (G.coordAL b a), ← G.coordPsiL_comp_coordLambdaL ha,
    ← ContinuousLinearMap.comp_assoc, G.coordAL_comp_coordPsiL hb ha]

private theorem fderiv_uncurry_mul_apply {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (v w : Fin n → B) :
    fderiv ℝ (Function.uncurry G.mul) (a, b) (v, w) = G.coordAR a b v + G.coordAL a b w := by
  have hm := (G.differentiableAt_mul ha hb).hasFDerivAt
  have hR : G.coordAR a b = (fderiv ℝ (Function.uncurry G.mul) (a, b)).comp
      (ContinuousLinearMap.inl ℝ (Fin n → B) (Fin n → B)) :=
    (hm.comp (f := fun x ↦ (x, b)) (g := Function.uncurry G.mul) a
      ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))).fderiv
  have hL : G.coordAL a b = (fderiv ℝ (Function.uncurry G.mul) (a, b)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → B) (Fin n → B)) :=
    (hm.comp (f := fun y ↦ (a, y)) (g := Function.uncurry G.mul) b
      ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))).fderiv
  rw [hR, hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
  congr 1; ext <;> simp

/-- Pair 8 (R): `fderiv ℝ G.inv a = -(coordPsiL (G.inv a) ∘ coordLambdaR a)`. -/
theorem fderiv_coordInv_R {a : Fin n → B} (ha : a ∈ G.domain) :
    fderiv ℝ G.inv a = -((G.coordPsiL (G.inv a)).comp (G.coordLambdaR a)) := by
  have hev : (fun x ↦ G.mul x (G.inv x)) =ᶠ[𝓝 a] fun _ ↦ G.e :=
    Filter.eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun x hx ↦ G.mul_inv_cancel x hx
  have hdf : fderiv ℝ (fun x ↦ G.mul x (G.inv x)) a =
      (fderiv ℝ (Function.uncurry G.mul) (a, G.inv a)).comp
        ((ContinuousLinearMap.id ℝ (Fin n → B)).prod (fderiv ℝ G.inv a)) :=
    ((G.differentiableAt_mul ha (G.inv_mem a ha)).hasFDerivAt.comp
      (f := fun x ↦ (x, G.inv x)) (g := Function.uncurry G.mul) a
      ((hasFDerivAt_id a).prodMk (G.differentiableAt_inv ha).hasFDerivAt)).fderiv
  rw [hev.fderiv_eq, fderiv_const_apply] at hdf
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h0 : G.coordLambdaR a v + G.coordAL a (G.inv a) (fderiv ℝ G.inv a v) = 0 := by
    have hv := DFunLike.congr_fun hdf v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, G.fderiv_uncurry_mul_apply ha (G.inv_mem a ha)] at hv
    exact hv.symm
  have hap := congrArg (G.coordAL (G.inv a) (G.mul a (G.inv a))) h0
  rwa [map_add, map_zero, G.coordAL_inv_comp_apply ha (G.inv_mem a ha), G.mul_inv_cancel a ha,
    ← G.coordPsiL_def, add_eq_zero_iff_eq_neg'] at hap

/-- Pair 8 (L): `fderiv ℝ G.inv a = -(coordPsiR (G.inv a) ∘ coordLambdaL a)`. -/
theorem fderiv_coordInv_L {a : Fin n → B} (ha : a ∈ G.domain) :
    fderiv ℝ G.inv a = -((G.coordPsiR (G.inv a)).comp (G.coordLambdaL a)) := by
  have hev : (fun x ↦ G.mul (G.inv x) x) =ᶠ[𝓝 a] fun _ ↦ G.e :=
    Filter.eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun x hx ↦ G.inv_mul_cancel x hx
  have hdf : fderiv ℝ (fun x ↦ G.mul (G.inv x) x) a =
      (fderiv ℝ (Function.uncurry G.mul) (G.inv a, a)).comp
        ((fderiv ℝ G.inv a).prod (ContinuousLinearMap.id ℝ (Fin n → B))) :=
    ((G.differentiableAt_mul (G.inv_mem a ha) ha).hasFDerivAt.comp
      (f := fun x ↦ (G.inv x, x)) (g := Function.uncurry G.mul) a
      ((G.differentiableAt_inv ha).hasFDerivAt.prodMk (hasFDerivAt_id a))).fderiv
  rw [hev.fderiv_eq, fderiv_const_apply] at hdf
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h0 : G.coordAR (G.inv a) a (fderiv ℝ G.inv a v) + G.coordLambdaL a v = 0 := by
    have hv := DFunLike.congr_fun hdf v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, G.fderiv_uncurry_mul_apply (G.inv_mem a ha) ha] at hv
    exact hv.symm
  have hap := congrArg (G.coordAR (G.mul (G.inv a) a) (G.inv a)) h0
  rwa [map_add, map_zero, G.coordAR_inv_comp_apply (G.inv_mem a ha) ha, G.inv_mul_cancel a ha,
    ← G.coordPsiR_def, add_eq_zero_iff_eq_neg] at hap

/-! #### Jacobian Matrix Forms (`Lie Diff Eq` R/L via `piCLMEquivMatrix` and `rcCompCLM`) -/

theorem partialFDerivComp_coordAR {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (k l : Fin n) : partialFDerivComp ℝ (fun x ↦ G.mul x b) a k l =
      piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordAR a b) k l :=
  ((fderiv_eq_rcCompVecCLM (G.differentiableAt_mul_right ha hb) 0).1 k l).symm
theorem partialFDerivComp_coordAL {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (k l : Fin n) : partialFDerivComp ℝ (fun x ↦ G.mul b x) a k l =
      piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordAL b a) k l :=
  ((fderiv_eq_rcCompVecCLM (G.differentiableAt_mul_left hb ha) 0).1 k l).symm
theorem coordAR_matrix {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordAR a b) =
      rcCompCLM (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiR (G.mul a b)))
        (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaR a)) := by
  rw [G.coordAR_eq_coordPsiR_comp_coordLambdaR ha hb, piCLMEquivMatrix_comp]
theorem coordAL_matrix {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordAL b a) =
      rcCompCLM (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiL (G.mul b a)))
        (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaL a)) := by
  rw [G.coordAL_eq_coordPsiL_comp_coordLambdaL hb ha, piCLMEquivMatrix_comp]

/-- Componentwise `Lie Diff Eq R`: `∂(ab)^k / ∂a^l = ∑ t, ψ_R^k_t(ab) ∘ λ_R^t_l(a)`. -/
theorem partialFDerivComp_coordAR_eq_sum {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (k l : Fin n) : partialFDerivComp ℝ (fun x ↦ G.mul x b) a k l = ∑ t : Fin n,
      (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiR (G.mul a b)) k t).comp
        (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaR a) t l) := by
  rw [G.partialFDerivComp_coordAR ha hb k l, G.coordAR_matrix ha hb, rcCompCLM_apply]

/-- Componentwise `Lie Diff Eq L`: `∂(ba)^k / ∂a^l = ∑ t, ψ_L^k_t(ba) ∘ λ_L^t_l(a)`. -/
theorem partialFDerivComp_coordAL_eq_sum {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (k l : Fin n) : partialFDerivComp ℝ (fun x ↦ G.mul b x) a k l = ∑ t : Fin n,
      (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiL (G.mul b a)) k t).comp
        (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaL a) t l) := by
  rw [G.partialFDerivComp_coordAL hb ha k l, G.coordAL_matrix hb ha, rcCompCLM_apply]

end CoordShift

/-! #### Global Lie Group Bridge and Additive Non-Vacuity Model -/

section GlobalBridge

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}

/-- Global group structure on `Fin n → B` induced by a `CoordLieGroup` with `domain = Set.univ`.
(Kept as an explicit definition rather than a global instance on `Fin n → B`.) -/
@[instance_reducible]
def toGroup (G : CoordLieGroup B n) (huniv : G.domain = Set.univ) : Group (Fin n → B) where
  mul := G.mul; one := G.e; inv := G.inv
  mul_assoc a b c := G.mul_assoc a (huniv ▸ mem_univ a) b (huniv ▸ mem_univ b) c
    (huniv ▸ mem_univ c)
  one_mul a := G.one_mul a (huniv ▸ mem_univ a); mul_one a := G.mul_one a (huniv ▸ mem_univ a)
  inv_mul_cancel a := G.inv_mul_cancel a (huniv ▸ mem_univ a)

/-- `LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)` induced by a global `CoordLieGroup`. -/
theorem toLieGroup (G : CoordLieGroup B n) (huniv : G.domain = Set.univ) :
    let _ := G.toGroup huniv; LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B) := by
  let _ := G.toGroup huniv
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    have hm : (fun p : (Fin n → B) × (Fin n → B) ↦ p.1 * p.2) = Function.uncurry G.mul := rfl
    rw [hm, ← contDiffOn_univ, ← univ_prod_univ, ← huniv]; exact G.contDiffOn_mul
  · rw [contMDiff_iff_contDiff]; exact contDiffOn_univ.1 (huniv ▸ G.contDiffOn_inv)

/-- Intrinsic `rightShiftDiff` on `G.toLieGroup huniv` coincides with `G.coordAR` under
`NormedSpace.fromTangentSpace`. -/
theorem rightShiftDiff_toLieGroup (G : CoordLieGroup B n) (huniv : G.domain = Set.univ)
    (a b : Fin n → B) :
    let _ := G.toGroup huniv
    rightShiftDiff (B := B) (n := n) a b = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a * b)).symm ∘L
      (G.coordAR a b) ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) a) := by
  intro _; rw [rightShiftDiff_def, coordAR_def]
  exact mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun x ↦ x * b) (x := a)

/-- Intrinsic `leftShiftDiff` on `G.toLieGroup huniv` coincides with `G.coordAL` under
`NormedSpace.fromTangentSpace`. -/
theorem leftShiftDiff_toLieGroup (G : CoordLieGroup B n) (huniv : G.domain = Set.univ)
    (b a : Fin n → B) :
    let _ := G.toGroup huniv
    leftShiftDiff (B := B) (n := n) b a = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (b * a)).symm ∘L
      (G.coordAL b a) ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) a) := by
  intro _; rw [leftShiftDiff_def, coordAL_def]
  exact mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun x ↦ b * x) (x := a)

/-- Construct a global `CoordLieGroup B n` from a `LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)`. -/
def ofLieGroup [Group (Fin n → B)] [LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)] :
    CoordLieGroup B n where
  domain := Set.univ; open_domain := isOpen_univ; e := 1; e_mem := mem_univ 1
  mul := (· * ·); inv := Inv.inv
  mul_mem _ _ _ _ := mem_univ _; inv_mem _ _ := mem_univ _
  mul_assoc a _ b _ c _ := _root_.mul_assoc a b c
  one_mul a _ := _root_.one_mul a; mul_one a _ := _root_.mul_one a
  inv_mul_cancel a _ := _root_.inv_mul_cancel a; mul_inv_cancel a _ := _root_.mul_inv_cancel a
  contDiffOn_mul := by
    have h := contMDiff_mul (I := 𝓘(ℝ, Fin n → B)) (n := 2) (G := Fin n → B)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
    exact h.contDiffOn
  contDiffOn_inv := by
    have h := contMDiff_inv (I := 𝓘(ℝ, Fin n → B)) (n := 2) (G := Fin n → B)
    rw [contMDiff_iff_contDiff] at h; exact h.contDiffOn

end GlobalBridge

section AdditiveModel

/-- Non-vacuous additive `CoordLieGroup B n` on `Fin n → B` (`mul := (+)`, `inv := -`, `e := 0`). -/
def additive (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (n : ℕ) :
    CoordLieGroup B n where
  domain := Set.univ; open_domain := isOpen_univ; e := 0; e_mem := mem_univ 0
  mul := (· + ·); inv := Neg.neg
  mul_mem _ _ _ _ := mem_univ _; inv_mem _ _ := mem_univ _
  mul_assoc a _ b _ c _ := _root_.add_assoc a b c
  one_mul a _ := _root_.zero_add a; mul_one a _ := _root_.add_zero a
  inv_mul_cancel a _ := _root_.neg_add_cancel a; mul_inv_cancel a _ := _root_.add_neg_cancel a
  contDiffOn_mul := (contDiff_fst.add contDiff_snd).contDiffOn
  contDiffOn_inv := contDiff_neg.contDiffOn

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}

@[simp] theorem additive_domain : (additive B n).domain = Set.univ := rfl
@[simp] theorem additive_e : (additive B n).e = 0 := rfl
@[simp] theorem additive_mul (a b : Fin n → B) : (additive B n).mul a b = a + b := rfl
@[simp] theorem additive_inv (a : Fin n → B) : (additive B n).inv a = -a := rfl

@[simp] theorem additive_coordAR (a b : Fin n → B) :
    (additive B n).coordAR a b = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordAR_def]; exact (fderiv_add_const (𝕜 := ℝ) b).trans fderiv_fun_id
@[simp] theorem additive_coordAL (b a : Fin n → B) :
    (additive B n).coordAL b a = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordAL_def]; exact (fderiv_const_add (𝕜 := ℝ) b).trans fderiv_fun_id
@[simp] theorem additive_coordPsiR (a : Fin n → B) :
    (additive B n).coordPsiR a = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordPsiR_def, additive_coordAR]
@[simp] theorem additive_coordPsiL (a : Fin n → B) :
    (additive B n).coordPsiL a = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordPsiL_def, additive_coordAL]
@[simp] theorem additive_coordLambdaR (a : Fin n → B) :
    (additive B n).coordLambdaR a = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordLambdaR_def, additive_coordAR]
@[simp] theorem additive_coordLambdaL (a : Fin n → B) :
    (additive B n).coordLambdaL a = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordLambdaL_def, additive_coordAL]

end AdditiveModel

end CoordLieGroup

end Papers.arxiv_2510_15925
