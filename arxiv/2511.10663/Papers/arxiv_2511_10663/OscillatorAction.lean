module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Puzio, Sam McCrosson, "Convolutions
   and Gaussians in Renormalization", arXiv:2511.10663 (v1), https://arxiv.org/abs/2511.10663.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2511_10663.OscillatorGroup
public import Papers.arxiv_2511_10663.OscillatorSubgroups

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Action of the Oscillator Group on Functions and Convolutions

This module formalizes the group actions on functions and convolution identities from
Section 2.2.1 (`lem:ConvAct1`, `lem:ConvAct2`) and Definition `def:ActFun` of Puzio and
McCrosson, *Convolutions and Gaussians in Renormalization* (`arXiv:2511.10663v1`).

## Main declarations

* `oscAct`, `oscActPermHom`, `ContDiff.oscAct`: right action `\sigma` of `Osc V` on `V → ℝ`,
  subgroup specializations, opposite-permutation homomorphism, and `ContDiff ℝ n` preservation.
* `glToCLM`, `glToCLE`, `dualToCLM`: continuous linear lifts on finite-dimensional spaces.
* `actFun`, `actFunPaper`, `actFunPush`: repaired `GL(V)` action `|det M| • (f ∘ M)`, signed
  paper formula `det M • (f ∘ M)`, and left pushforward `actFunPush M f = actFun M⁻¹ f`.
* `conv`, `conv_comm`, `conv_assoc`, `conv_const_right`, `integral_conv`, `integrable_conv`:
  convolution `f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g` over an additive Haar measure `μ`.
* `integral_comp_gl`: unconditional Haar change-of-variables formula for `GL(V)`.
* `oscAct_conv_gl_dual`, `oscAct_conv_gl_dual_of_pos_det`, `actFun_conv`, `actFunPush_conv`,
  `oscAct_conv_vec_scalar_left`, `oscAct_conv_vec_scalar_right`: `lem:ConvAct1` and
  `lem:ConvAct2`.

## Source correspondence

* `def:ActFun` (`main.tex` lines 501–503): `actFun`, `actFunPaper`, `actFunPush`.
* Action `\sigma` (`main.tex` lines 576–606): `oscAct`, `oscActPermHom`, `ContDiff.oscAct`.
* Convolution (`main.tex` lines 609–615): `conv`, `conv_comm`, `conv_assoc`.
* `lem:ConvAct1` (`main.tex` lines 619–643): `oscAct_conv_gl_dual`, `actFun_conv`,
  `actFunPush_conv`.
* `lem:ConvAct2` (`main.tex` lines 645–665): `oscAct_conv_vec_scalar_left`,
  `oscAct_conv_vec_scalar_right`.

## Formalization notes

Definition `def:ActFun` and Lemma `lem:ConvAct1` in `arXiv:2511.10663v1` omit absolute values
around `det(M)` (valid for `0 < det(M)`, false for `det(M) < 0`). Both the repaired `|det M|`
formulas (`actFun`, `oscAct_conv_gl_dual`) and signed `det M` versions under `0 < det M`
(`actFunPaper`, `oscAct_conv_gl_dual_of_pos_det`) are formalized.
-/

public section

namespace Papers.arxiv_2511_10663

open scoped Convolution

section OscillatorAction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Right action `σ(f, g)` of `g = (M, k, v, c) ∈ Osc V` on `f : V → ℝ`, defined by
`σ(f, (M, k, v, c))(x) = exp(k(x) + c) * f(M(x) + v)`. -/
noncomputable def oscAct (f : V → ℝ) (g : Osc V) (x : V) : ℝ :=
  Real.exp (g.dual x + g.scalar) * f (g.mat.val x + g.vec)

theorem oscAct_def : (oscAct (V := V)) =
    fun f g x ↦ Real.exp (g.dual x + g.scalar) * f (g.mat.val x + g.vec) := (rfl)
@[simp] theorem oscAct_apply (f : V → ℝ) (g : Osc V) (x : V) :
    oscAct f g x = Real.exp (g.dual x + g.scalar) * f (g.mat.val x + g.vec) := (rfl)
@[simp] theorem oscAct_one (f : V → ℝ) : oscAct f 1 = f := by ext x; simp

/-- `oscAct` is a right action of `Osc V` on `V → ℝ`. -/
theorem oscAct_mul (f : V → ℝ) (g₁ g₂ : Osc V) :
    oscAct (oscAct f g₁) g₂ = oscAct f (g₁ * g₂) := by
  ext x
  simp only [oscAct_apply, Osc.mul_dual, LinearMap.add_apply, dualRightAction_apply,
    Osc.mul_scalar, Osc.mul_mat, Units.val_mul, mul_apply_eq_comp, Osc.mul_vec]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  · rw [map_add]; ring
  · rw [map_add]; abel

/-- Specialization of `oscAct` to `ofGL M`. -/
theorem oscAct_ofGL (f : V → ℝ) (M : LinearMap.GeneralLinearGroup ℝ V) :
    oscAct f (ofGL M) = fun x ↦ f (M.val x) := by ext x; simp

/-- Specialization of `oscAct` to `ofDual k`. -/
theorem oscAct_ofDual (f : V → ℝ) (k : Multiplicative (Module.Dual ℝ V)) :
    oscAct f (ofDual k) = fun x ↦ Real.exp (k.toAdd x) * f x := by ext x; simp

/-- Specialization of `oscAct` to `ofVec v`. -/
theorem oscAct_ofVec (f : V → ℝ) (v : Multiplicative V) :
    oscAct f (ofVec v) = fun x ↦ f (x + v.toAdd) := by ext x; simp

/-- Specialization of `oscAct` to `ofScalar c`. -/
theorem oscAct_ofScalar (f : V → ℝ) (c : Multiplicative ℝ) :
    oscAct f (ofScalar c) = fun x ↦ Real.exp c.toAdd * f x := by ext x; simp

/-- Specialization of `oscAct` to `ofHeis h`. -/
theorem oscAct_ofHeis (f : V → ℝ) (h : Heis V) :
    oscAct f (ofHeis h) = fun x ↦ Real.exp (h.dual x + h.scalar) * f (x + h.vec) := by
  ext x; simp

/-- The constant function `1` is fixed by the `GL(V)` subgroup under `oscAct`. -/
theorem oscAct_const_one_ofGL (M : LinearMap.GeneralLinearGroup ℝ V) :
    oscAct (fun _ ↦ 1) (ofGL M) = fun _ ↦ 1 := by ext x; simp

/-- `oscAct` commutes with scalar multiplication of functions. -/
theorem oscAct_smul (c : ℝ) (f : V → ℝ) (g : Osc V) :
    oscAct (c • f) g = c • oscAct f g := by
  ext x; simp only [oscAct_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `oscAct` distributes over pointwise addition of functions. -/
theorem oscAct_add (f₁ f₂ : V → ℝ) (g : Osc V) :
    oscAct (f₁ + f₂) g = oscAct f₁ g + oscAct f₂ g := by
  ext x; simp only [oscAct_apply, Pi.add_apply]; ring

/-- Group homomorphism from `Osc V` to `(Equiv.Perm (V → ℝ))ᵐᵒᵖ` induced by the right action
`oscAct`. -/
noncomputable def oscActPermHom : Osc V →* (Equiv.Perm (V → ℝ))ᵐᵒᵖ where
  toFun g := MulOpposite.op
    { toFun := fun f ↦ oscAct f g
      invFun := fun f ↦ oscAct f g⁻¹
      left_inv := fun f ↦ by dsimp only; rw [oscAct_mul, mul_inv_cancel, oscAct_one]
      right_inv := fun f ↦ by dsimp only; rw [oscAct_mul, inv_mul_cancel, oscAct_one] }
  map_one' := by apply MulOpposite.unop_injective; ext f x; simp
  map_mul' g₁ g₂ := by
    apply MulOpposite.unop_injective; ext f x; exact congrFun (oscAct_mul f g₁ g₂).symm x

theorem oscActPermHom_def :
    (oscActPermHom (V := V) : Osc V → (Equiv.Perm (V → ℝ))ᵐᵒᵖ) = fun g ↦
      MulOpposite.op
        { toFun := fun f ↦ oscAct f g
          invFun := fun f ↦ oscAct f g⁻¹
          left_inv := fun f ↦ by dsimp only; rw [oscAct_mul, mul_inv_cancel, oscAct_one]
          right_inv := fun f ↦ by dsimp only; rw [oscAct_mul, inv_mul_cancel, oscAct_one] } :=
  (rfl)
@[simp] theorem oscActPermHom_unop_apply (g : Osc V) (f : V → ℝ) :
    (oscActPermHom g).unop f = oscAct f g := (rfl)
@[simp] theorem oscActPermHom_unop_symm_apply (g : Osc V) (f : V → ℝ) :
    (oscActPermHom g).unop.symm f = oscAct f g⁻¹ := (rfl)

/-- The action `oscActPermHom` of `Osc V` on `V → ℝ` is faithful. -/
theorem oscActPermHom_injective : Function.Injective (oscActPermHom (V := V)) := by
  classical
  intro g h hgh
  have hact : ∀ f : V → ℝ, oscAct f g = oscAct f h := fun f ↦
    congrArg (fun p : (Equiv.Perm (V → ℝ))ᵐᵒᵖ ↦ p.unop f) hgh
  have h1 : ∀ x : V, g.dual x + g.scalar = h.dual x + h.scalar := fun x ↦ by
    have hx := congrFun (hact (fun _ ↦ 1)) x
    simp only [oscAct_apply, mul_one] at hx
    exact Real.exp_injective hx
  have hs : g.scalar = h.scalar := by simpa using h1 0
  have hd : g.dual = h.dual := by ext x; have hx := h1 x; rw [hs] at hx; exact add_right_cancel hx
  have hv : g.vec = h.vec := by
    let f : V → ℝ := fun z ↦ if z = g.vec then 1 else 0
    have h0 := congrFun (hact f) 0
    simp only [oscAct_apply, map_zero, zero_add, hs] at h0
    have hf : f g.vec = f h.vec := mul_left_cancel₀ (Real.exp_ne_zero h.scalar) h0
    have hf' : (1 : ℝ) = if h.vec = g.vec then 1 else 0 := by simpa [f] using hf
    split_ifs at hf' with hveq
    · exact hveq.symm
    · exact absurd hf' one_ne_zero
  have hm : g.mat = h.mat := by
    apply Units.ext; apply LinearMap.ext; intro x
    let f : V → ℝ := fun z ↦ if z = g.mat.val x + g.vec then 1 else 0
    have hx := congrFun (hact f) x
    simp only [oscAct_apply, hd, hs] at hx
    have hf : f (g.mat.val x + g.vec) = f (h.mat.val x + h.vec) :=
      mul_left_cancel₀ (Real.exp_ne_zero (h.dual x + h.scalar)) hx
    have hf' : (1 : ℝ) = if h.mat.val x + h.vec = g.mat.val x + g.vec then 1 else 0 := by
      simpa [f] using hf
    have heq : h.mat.val x + h.vec = g.mat.val x + g.vec := by
      split_ifs at hf' with hmeq
      · exact hmeq
      · exact absurd hf' one_ne_zero
    rw [← hv] at heq; exact (add_right_cancel heq).symm
  exact Osc.ext hm hd hv hs

end OscillatorAction

section Smoothness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Lift `M ∈ GL(V)` on a finite-dimensional real normed space to a continuous linear map
`V →L[ℝ] V`. -/
noncomputable def glToCLM (M : LinearMap.GeneralLinearGroup ℝ V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap M.val

theorem glToCLM_def :
    (glToCLM (V := V)) = fun M ↦ LinearMap.toContinuousLinearMap M.val := (rfl)
@[simp] theorem glToCLM_apply (M : LinearMap.GeneralLinearGroup ℝ V) (x : V) :
    glToCLM M x = M.val x := (rfl)

/-- Lift `M ∈ GL(V)` on a finite-dimensional real normed space to a continuous linear
equivalence `V ≃L[ℝ] V`. -/
noncomputable def glToCLE (M : LinearMap.GeneralLinearGroup ℝ V) : V ≃L[ℝ] V :=
  M.toLinearEquiv.toContinuousLinearEquiv

theorem glToCLE_def :
    (glToCLE (V := V)) = fun M ↦ M.toLinearEquiv.toContinuousLinearEquiv := (rfl)
@[simp] theorem glToCLE_apply (M : LinearMap.GeneralLinearGroup ℝ V) (x : V) :
    glToCLE M x = M.val x := (rfl)
@[simp] theorem glToCLE_symm_apply (M : LinearMap.GeneralLinearGroup ℝ V) (x : V) :
    (glToCLE M).symm x = M⁻¹.val x := (rfl)

/-- Lift a linear functional `k : Module.Dual ℝ V` on a finite-dimensional real normed space to
a continuous linear functional `V →L[ℝ] ℝ`. -/
noncomputable def dualToCLM (k : Module.Dual ℝ V) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap k

theorem dualToCLM_def : (dualToCLM (V := V)) = LinearMap.toContinuousLinearMap := (rfl)
@[simp] theorem dualToCLM_apply (k : Module.Dual ℝ V) (x : V) : dualToCLM k x = k x := (rfl)

/-- The oscillator group action `oscAct` preserves `ContDiff ℝ n` regularity (in particular,
`ContDiff ℝ ∞` smoothness) on finite-dimensional real normed spaces. -/
theorem ContDiff.oscAct {n : WithTop ℕ∞} {f : V → ℝ} (hf : ContDiff ℝ n f) (g : Osc V) :
    ContDiff ℝ n (Papers.arxiv_2511_10663.oscAct f g) := by
  have hEq : Papers.arxiv_2511_10663.oscAct f g = fun x ↦
      Real.exp (dualToCLM g.dual x + g.scalar) * f (glToCLM g.mat x + g.vec) := by ext x; simp
  rw [hEq]
  exact ((dualToCLM g.dual).contDiff.add contDiff_const).exp.mul
    (hf.comp ((glToCLM g.mat).contDiff.add contDiff_const))

end Smoothness

section GLFunctionAction

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Repaired `GL(V)` right action on `V → ℝ`: `actFun M f x = |det M| * f (M x)`. -/
noncomputable def actFun (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) (x : V) : ℝ :=
  |LinearMap.det (M : V →ₗ[ℝ] V)| * f (M.val x)

theorem actFun_def : (actFun (V := V)) =
    fun (M : LinearMap.GeneralLinearGroup ℝ V) f x ↦
      |LinearMap.det (M : V →ₗ[ℝ] V)| * f (M.val x) := (rfl)
@[simp] theorem actFun_apply (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) (x : V) :
    actFun M f x = |LinearMap.det (M : V →ₗ[ℝ] V)| * f (M.val x) := (rfl)

/-- Signed `GL(V)` formula from the paper (`def:ActFun`):
`actFunPaper M f x = det M * f (M x)`. Agrees with `actFun` when `0 < det M`. -/
noncomputable def actFunPaper (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) (x : V) : ℝ :=
  LinearMap.det (M : V →ₗ[ℝ] V) * f (M.val x)

theorem actFunPaper_def : (actFunPaper (V := V)) =
    fun (M : LinearMap.GeneralLinearGroup ℝ V) f x ↦
      LinearMap.det (M : V →ₗ[ℝ] V) * f (M.val x) := (rfl)
@[simp] theorem actFunPaper_apply (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) (x : V) :
    actFunPaper M f x = LinearMap.det (M : V →ₗ[ℝ] V) * f (M.val x) := (rfl)

/-- Left pushforward `GL(V)` action on `V → ℝ`: `actFunPush M f = actFun M⁻¹ f`. -/
noncomputable def actFunPush (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) (x : V) : ℝ :=
  actFun M⁻¹ f x

theorem actFunPush_def : (actFunPush (V := V)) = fun M f x ↦ actFun M⁻¹ f x := (rfl)
@[simp] theorem actFunPush_apply (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) (x : V) :
    actFunPush M f x = |LinearMap.det (M⁻¹.val : V →ₗ[ℝ] V)| * f (M⁻¹.val x) := (rfl)

@[simp] theorem actFun_one (f : V → ℝ) :
    actFun (1 : LinearMap.GeneralLinearGroup ℝ V) f = f := by ext x; simp

/-- `actFun` is a right action of `GL(V)` on `V → ℝ`. -/
theorem actFun_mul (L M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) :
    actFun (L * M) f = actFun M (actFun L f) := by
  ext x; simp only [actFun_apply, Units.val_mul, map_mul, abs_mul, mul_apply_eq_comp]; ring

/-- Relation between `actFun M f` and the `ofGL M` action of `Osc V`. -/
theorem actFun_eq_ofGL (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) :
    actFun M f = |LinearMap.det (M : V →ₗ[ℝ] V)| • oscAct f (ofGL M) := by ext x; simp

/-- `actFun` agrees with the paper's `actFunPaper` when `0 < det M`. -/
theorem actFun_eq_actFunPaper_of_pos {M : LinearMap.GeneralLinearGroup ℝ V}
    (hM : 0 < LinearMap.det (M : V →ₗ[ℝ] V)) (f : V → ℝ) :
    actFun M f = actFunPaper M f := by
  ext x; simp [actFun_apply, actFunPaper_apply, abs_of_pos hM]

@[simp] theorem actFunPush_one (f : V → ℝ) :
    actFunPush (1 : LinearMap.GeneralLinearGroup ℝ V) f = f := by ext x; simp

/-- `actFunPush` is a left action of `GL(V)` on `V → ℝ`. -/
theorem actFunPush_mul (L M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) :
    actFunPush (L * M) f = actFunPush L (actFunPush M f) := by
  simp only [actFunPush_def, mul_inv_rev]; exact actFun_mul M⁻¹ L⁻¹ f

/-- `actFunPush M` is left-inverse to `actFun M`. -/
theorem actFunPush_inv_actFun (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) :
    actFunPush M (actFun M f) = f := by
  change actFun M⁻¹ (actFun M f) = f; rw [← actFun_mul, mul_inv_cancel, actFun_one]

/-- `actFun M` is left-inverse to `actFunPush M`. -/
theorem actFun_inv_actFunPush (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) :
    actFun M (actFunPush M f) = f := by
  change actFun M (actFun M⁻¹ f) = f; rw [← actFun_mul, inv_mul_cancel, actFun_one]

end Algebraic

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `actFun M` preserves `ContDiff ℝ n` smoothness on finite-dimensional real normed spaces. -/
theorem ContDiff.actFun {n : WithTop ℕ∞} {f : V → ℝ} (hf : ContDiff ℝ n f)
    (M : LinearMap.GeneralLinearGroup ℝ V) :
    ContDiff ℝ n (Papers.arxiv_2511_10663.actFun M f) := by
  have hEq : Papers.arxiv_2511_10663.actFun M f =
      fun x ↦ |LinearMap.det (M : V →ₗ[ℝ] V)| * f (glToCLM M x) := by ext x; simp
  rw [hEq]; exact contDiff_const.mul (hf.comp (glToCLM M).contDiff)

/-- `actFunPush M` preserves `ContDiff ℝ n` smoothness on finite-dimensional real normed
spaces. -/
theorem ContDiff.actFunPush {n : WithTop ℕ∞} {f : V → ℝ} (hf : ContDiff ℝ n f)
    (M : LinearMap.GeneralLinearGroup ℝ V) :
    ContDiff ℝ n (Papers.arxiv_2511_10663.actFunPush M f) := by
  have hEq :
      Papers.arxiv_2511_10663.actFunPush M f = Papers.arxiv_2511_10663.actFun M⁻¹ f := rfl
  rw [hEq]; exact ContDiff.actFun hf M⁻¹

end Smooth

end GLFunctionAction

section ConvolutionAndHaar

section ConvDefs

variable {V : Type*} [AddCommGroup V] [MeasurableSpace V]

/-- Convolution on `V` with respect to a measure `μ` via `ContinuousLinearMap.lsmul ℝ ℝ`. -/
noncomputable def conv (μ : MeasureTheory.Measure V) (f g : V → ℝ) : V → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g

theorem conv_def (μ : MeasureTheory.Measure V) (f g : V → ℝ) :
    conv μ f g = f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g := (rfl)

@[simp] theorem conv_apply (μ : MeasureTheory.Measure V) (f g : V → ℝ) (x : V) :
    conv μ f g x = ∫ t, f t * g (x - t) ∂μ := by simp [conv_def, MeasureTheory.convolution_def]

/-- Convolving a function `f` on the right with the constant function `1` yields the constant
function equal to the integral of `f`. -/
theorem conv_const_right (μ : MeasureTheory.Measure V) (f : V → ℝ) :
    conv μ f (fun _ ↦ 1) = fun _ ↦ ∫ y, f y ∂μ := by ext x; simp

theorem conv_const_right_eq_one_iff (μ : MeasureTheory.Measure V) (f : V → ℝ) :
    conv μ f (fun _ ↦ 1) = (fun _ ↦ 1) ↔ ∫ y, f y ∂μ = 1 := by
  rw [conv_const_right]; exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩

/-- Scalar multiplication in the left factor pulls out of convolution. -/
theorem smul_conv (μ : MeasureTheory.Measure V) (c : ℝ) (f g : V → ℝ) :
    conv μ (c • f) g = c • conv μ f g := MeasureTheory.smul_convolution

/-- Scalar multiplication in the right factor pulls out of convolution. -/
theorem conv_smul (μ : MeasureTheory.Measure V) (c : ℝ) (f g : V → ℝ) :
    conv μ f (c • g) = c • conv μ f g := MeasureTheory.convolution_smul

/-- Convolution of nonnegative functions is nonnegative. -/
theorem conv_nonneg (μ : MeasureTheory.Measure V) {f g : V → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : V) : 0 ≤ conv μ f g x := by
  rw [conv_apply]; exact MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (hf t) (hg (x - t))

end ConvDefs

section ConvVecScalar

/-- Left compatibility of `oscAct` with convolution for `(1, 0, v, c) ∈ ILin V`
(`lem:ConvAct2`). -/
theorem oscAct_conv_vec_scalar_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace V] [MeasurableAdd V] (μ : MeasureTheory.Measure V)
    [μ.IsAddRightInvariant] (f g : V → ℝ) (v : V) (c : ℝ) :
    oscAct (conv μ f g) ⟨1, 0, v, c⟩ = conv μ (oscAct f ⟨1, 0, v, c⟩) g := by
  ext x
  simp only [oscAct_apply, LinearMap.zero_apply, zero_add, Units.val_one, one_apply_eq_self,
    conv_apply]
  have hshift : ∫ t, f t * g (x + v - t) ∂μ = ∫ s, f (s + v) * g (x - s) ∂μ := by
    rw [← MeasureTheory.integral_add_right_eq_self (fun t ↦ f t * g (x + v - t)) v]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [add_sub_add_right_eq_sub]
  rw [hshift, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; ring

/-- Right compatibility of `oscAct` with convolution for `(1, 0, v, c) ∈ ILin V`
(`lem:ConvAct2`). -/
theorem oscAct_conv_vec_scalar_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace V] (μ : MeasureTheory.Measure V) (f g : V → ℝ) (v : V) (c : ℝ) :
    oscAct (conv μ f g) ⟨1, 0, v, c⟩ = conv μ f (oscAct g ⟨1, 0, v, c⟩) := by
  ext x
  simp only [oscAct_apply, LinearMap.zero_apply, zero_add, Units.val_one, one_apply_eq_self,
    conv_apply, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [add_sub_right_comm]; ring

end ConvVecScalar

section HaarConvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma isNegInvariant_of_addHaar (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] :
    μ.IsNegInvariant := by
  refine ⟨?_⟩
  have hneg : (-LinearMap.id : V →ₗ[ℝ] V) = (-1 : ℝ) • (1 : V →ₗ[ℝ] V) := by ext x; simp
  have hdet_eq :
      LinearMap.det (-LinearMap.id : V →ₗ[ℝ] V) = (-1 : ℝ) ^ Module.finrank ℝ V := by
    rw [hneg, LinearMap.det_smul, map_one, mul_one]
  have hdet : LinearMap.det (-LinearMap.id : V →ₗ[ℝ] V) ≠ 0 := by
    rw [hdet_eq]; exact pow_ne_zero _ (by norm_num)
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hcoe : ⇑(-LinearMap.id : V →ₗ[ℝ] V) = Neg.neg := rfl
  have habs : |(LinearMap.det (-LinearMap.id : V →ₗ[ℝ] V))⁻¹| = 1 := by
    rw [abs_inv, hdet_eq, abs_pow, abs_neg, abs_one, one_pow, inv_one]
  rw [MeasureTheory.Measure.neg, ← hcoe, hmap, habs, ENNReal.ofReal_one, one_smul]

/-- Convolution on `V` with respect to an additive Haar measure is commutative. -/
theorem conv_comm (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] (f g : V → ℝ) :
    conv μ f g = conv μ g f := by
  have _ : μ.IsNegInvariant := isNegInvariant_of_addHaar μ
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
  simpa only [conv_def] using
    MeasureTheory.convolution_symm (ContinuousLinearMap.lsmul ℝ ℝ) hflip (μ := μ)
      (f := f) (f' := g)

/-- Symmetric integral expression for convolution over an additive Haar measure. -/
theorem conv_eq_swap (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] (f g : V → ℝ) (x : V) :
    conv μ f g x = ∫ t, f (x - t) * g t ∂μ := by
  rw [conv_comm μ f g, conv_apply]; simp_rw [mul_comm]

/-- Associativity of convolution `conv μ` at a point `x₀`, wrapping
`MeasureTheory.convolution_assoc` for `ContinuousLinearMap.lsmul ℝ ℝ`. -/
theorem conv_assoc (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] {f g k : V → ℝ} {x₀ : V}
    (hf : MeasureTheory.AEStronglyMeasurable f μ)
    (hg : MeasureTheory.AEStronglyMeasurable g μ)
    (hk : MeasureTheory.AEStronglyMeasurable k μ)
    (hfg : ∀ᵐ y ∂μ,
      MeasureTheory.ConvolutionExistsAt f g y (ContinuousLinearMap.lsmul ℝ ℝ) μ)
    (hgk : ∀ᵐ x ∂μ,
      MeasureTheory.ConvolutionExistsAt (fun t ↦ ‖g t‖) (fun t ↦ ‖k t‖) x
        (ContinuousLinearMap.lsmul ℝ ℝ) μ)
    (hfgk : MeasureTheory.ConvolutionExistsAt (fun t ↦ ‖f t‖)
      (conv μ (fun t ↦ ‖g t‖) (fun t ↦ ‖k t‖)) x₀ (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    conv μ (conv μ f g) k x₀ = conv μ f (conv μ g k) x₀ := by
  have hmul : ContinuousLinearMap.mul ℝ ℝ = ContinuousLinearMap.lsmul ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ rfl
  have hL : ∀ x y z : ℝ,
      (ContinuousLinearMap.lsmul ℝ ℝ) ((ContinuousLinearMap.lsmul ℝ ℝ) x y) z =
        (ContinuousLinearMap.lsmul ℝ ℝ) x ((ContinuousLinearMap.lsmul ℝ ℝ) y z) :=
    fun x y z ↦ mul_assoc x y z
  rw [conv_def, conv_def, conv_def, conv_def]; rw [hmul] at *
  exact MeasureTheory.convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) hL hf hg hk hfg hgk hfgk

/-- Integral of a convolution of integrable functions equals the product of integrals. -/
theorem integral_conv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] {f g : V → ℝ}
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    ∫ x, conv μ f g x ∂μ = (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  rw [conv_def]; exact MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

/-- Convolution of two `μ`-integrable functions is `μ`-integrable. -/
theorem integrable_conv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] {f g : V → ℝ}
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (conv μ f g) μ :=
  hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg

/-- Haar measure change-of-variables formula for `M ∈ GL(V)`:
`|det M| * ∫ y, f (M y) ∂μ = ∫ y, f y ∂μ` for all `f : V → ℝ`, without requiring extra
integrability assumptions. -/
theorem integral_comp_gl (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M : LinearMap.GeneralLinearGroup ℝ V) (f : V → ℝ) :
    |LinearMap.det (M : V →ₗ[ℝ] V)| * ∫ y, f (M.val y) ∂μ = ∫ y, f y ∂μ := by
  have hdet : LinearMap.det (M : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
  let me : V ≃ᵐ V := (glToCLE M).toHomeomorph.toMeasurableEquiv
  have hmap : MeasureTheory.Measure.map me μ =
      ENNReal.ofReal |(LinearMap.det (M : V →ₗ[ℝ] V))⁻¹| • μ := by
    simpa [me, glToCLE] using MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hint : ∫ y, f (M.val y) ∂μ = ∫ y, f y ∂MeasureTheory.Measure.map me μ := by
    simpa [me, glToCLE] using (MeasureTheory.integral_map_equiv me f).symm
  rw [hint, hmap, MeasureTheory.integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hdet), one_mul]

/-- Compatibility of `oscAct` with convolution for `(M, k, 0, 0) ∈ IGL V` (`lem:ConvAct1`),
repaired with `|det M|` for arbitrary `M ∈ GL(V)`. -/
theorem oscAct_conv_gl_dual (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (f g : V → ℝ) (M : LinearMap.GeneralLinearGroup ℝ V) (k : Module.Dual ℝ V) :
    oscAct (conv μ f g) ⟨M, k, 0, 0⟩ = fun x ↦ |LinearMap.det (M : V →ₗ[ℝ] V)| *
      conv μ (oscAct f ⟨M, k, 0, 0⟩) (oscAct g ⟨M, k, 0, 0⟩) x := by
  ext x; simp only [oscAct_apply, add_zero, conv_apply]
  have hcov :
      |LinearMap.det (M : V →ₗ[ℝ] V)| * ∫ y, f (M.val y) * g (M.val x - M.val y) ∂μ =
        ∫ y, f y * g (M.val x - y) ∂μ :=
    integral_comp_gl μ M (fun y ↦ f y * g (M.val x - y))
  rw [← hcov, ← mul_assoc, mul_comm (Real.exp (k x)) |LinearMap.det (M : V →ₗ[ℝ] V)|,
    mul_assoc, ← MeasureTheory.integral_const_mul]
  congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hsub : M.val x - M.val y = M.val (x - y) := (map_sub M.val x y).symm
  have hk : k x = k y + k (x - y) := by rw [map_sub]; ring
  rw [hsub, hk, Real.exp_add]; ring

/-- Exact signed-determinant form of `lem:ConvAct1` when `0 < det M`. -/
theorem oscAct_conv_gl_dual_of_pos_det (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (f g : V → ℝ) {M : LinearMap.GeneralLinearGroup ℝ V}
    (hM : 0 < LinearMap.det (M : V →ₗ[ℝ] V)) (k : Module.Dual ℝ V) :
    oscAct (conv μ f g) ⟨M, k, 0, 0⟩ = fun x ↦ LinearMap.det (M : V →ₗ[ℝ] V) *
      conv μ (oscAct f ⟨M, k, 0, 0⟩) (oscAct g ⟨M, k, 0, 0⟩) x := by
  rw [oscAct_conv_gl_dual]; ext x; rw [abs_of_pos hM]

/-- `actFun M` is an automorphism of convolution `(V → ℝ, conv μ)`. -/
theorem actFun_conv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M : LinearMap.GeneralLinearGroup ℝ V) (f g : V → ℝ) :
    actFun M (conv μ f g) = conv μ (actFun M f) (actFun M g) := by
  ext x; simp only [actFun_apply, conv_apply]
  have hcov :
      |LinearMap.det (M : V →ₗ[ℝ] V)| * ∫ y, f (M.val y) * g (M.val x - M.val y) ∂μ =
        ∫ y, f y * g (M.val x - y) ∂μ :=
    integral_comp_gl μ M (fun y ↦ f y * g (M.val x - y))
  rw [← hcov]
  have hcongr :
      ∫ t, (|LinearMap.det (M : V →ₗ[ℝ] V)| * f (M.val t)) *
          (|LinearMap.det (M : V →ₗ[ℝ] V)| * g (M.val (x - t))) ∂μ =
        ∫ t, (|LinearMap.det (M : V →ₗ[ℝ] V)| * |LinearMap.det (M : V →ₗ[ℝ] V)|) *
          (f (M.val t) * g (M.val x - M.val t)) ∂μ := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [map_sub]; ring
  rw [hcongr, MeasureTheory.integral_const_mul, mul_assoc]

/-- `actFunPush M` is an automorphism of convolution `(V → ℝ, conv μ)`. -/
theorem actFunPush_conv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (M : LinearMap.GeneralLinearGroup ℝ V) (f g : V → ℝ) :
    actFunPush M (conv μ f g) = conv μ (actFunPush M f) (actFunPush M g) :=
  actFun_conv μ M⁻¹ f g

end HaarConvolution

end ConvolutionAndHaar

end Papers.arxiv_2511_10663
