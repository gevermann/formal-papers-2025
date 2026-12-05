module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.GlobalConvergence
public import Papers.arxiv_2506_13033.SpectralLyapunov
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Quadratic Objectives, Spectral Mode Dynamics, and Piecewise-LTI Bounds

Formalization of the quadratic setup (`\label{la:sub:setup}`,
`appendices/app_local_acceleration.tex` from line 37) and iterate dynamics between `m_t` updates
(lines 748–1067) of *Adaptive Acceleration Without Strong Convexity Priors Or Restarts*
(`arXiv:2506.13033v3`):

- `IsQuadraticObjective` and `quadraticModel`: quadratic objectives on Hilbert spaces and
  second-order Taylor quadratic models in `\mathcal{S}(L, m)`.
- `nagFreeDrivenState`, `modeState`, and `modeState_succ_eq_companionMat`: open-loop and
  closed-loop spectral mode dynamics driven by any curvature-estimate sequence `mEst`.
- `modeDiagMat`, `modeState_norm_sq_le` (`\eqref{la:ineq:Xit-quad-norm-sq-bound}`, line 799), and
  `modeCoord_diff_sq_ge` (`\eqref{la:ineq:x1t-diff-quad-lower-bound}`, line 1043): uniform `2 × 2`
  diagonalization, upper mode-norm bounds across geometric updates, and lowest-mode difference
  lower bounds.
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

/-! ### Quadratic Objectives -/

/-- Objective function `f : E → ℝ` of the quadratic form
`f x = (1 / 2) * ⟪x, H x⟫_ℝ + ⟪g, x⟫_ℝ + c` for a symmetric bounded linear operator `H`. -/
def IsQuadraticObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ∃ (H : E →L[ℝ] E) (g : E) (c : ℝ),
    H.toLinearMap.IsSymmetric ∧ ∀ x : E, f x = 1 / 2 * ⟪x, H x⟫_ℝ + ⟪g, x⟫_ℝ + c

theorem isQuadraticObjective_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) :
    IsQuadraticObjective f =
      ∃ (H : E →L[ℝ] E) (g : E) (c : ℝ),
        H.toLinearMap.IsSymmetric ∧ ∀ x : E, f x = 1 / 2 * ⟪x, H x⟫_ℝ + ⟪g, x⟫_ℝ + c := by rfl

@[simp, grind =]
theorem isQuadraticObjective_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} :
    IsQuadraticObjective f ↔
      ∃ (H : E →L[ℝ] E) (g : E) (c : ℝ),
        H.toLinearMap.IsSymmetric ∧ ∀ x : E, f x = 1 / 2 * ⟪x, H x⟫_ℝ + ⟪g, x⟫_ℝ + c := by rfl

private theorem hasGradientAt_quadratic_expr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E →L[ℝ] E}
    (hSym : H.toLinearMap.IsSymmetric) (g : E) (c : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ 1 / 2 * ⟪z, H z⟫_ℝ + ⟪g, z⟫_ℝ + c) (H x + g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun z : E ↦ z) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  have htot := (((hid.inner ℝ H.hasFDerivAt).const_mul (1 / 2 : ℝ)).add
    (innerSL ℝ g).hasFDerivAt).add (hasFDerivAt_const c x)
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, add_zero]
  have hsym_eq : ⟪x, H v⟫_ℝ = ⟪H x, v⟫_ℝ := (hSym x v).symm
  have hcomm : ⟪v, H x⟫_ℝ = ⟪H x, v⟫_ℝ := real_inner_comm (H x) v
  rw [inner_add_left, hsym_eq, hcomm]; ring

namespace IsQuadraticObjective

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem exists_hessian_grad_rep {f : E → ℝ} (hq : IsQuadraticObjective f) :
    ∃ (H : E →L[ℝ] E) (g : E),
      H.toLinearMap.IsSymmetric ∧ (∀ x : E, ∇ f x = H x + g) ∧
        (∀ x : E, HasFDerivAt (∇ f) H x) ∧ (∀ x : E, hessianOp f x = H) := by
  obtain ⟨H, g, c, hSym, hf_eq⟩ := hq
  have hfn : f = fun z : E ↦ 1 / 2 * ⟪z, H z⟫_ℝ + ⟪g, z⟫_ℝ + c := funext hf_eq
  have hgrad : ∀ x : E, ∇ f x = H x + g := fun x ↦ by
    rw [hfn]; exact (hasGradientAt_quadratic_expr hSym g c x).gradient
  have hfderiv : ∀ x : E, HasFDerivAt (∇ f) H x := fun x ↦ by
    rw [funext hgrad]; exact (H.hasFDerivAt.add (hasFDerivAt_const g x)).congr_fderiv (add_zero H)
  exact ⟨H, g, hSym, hgrad, hfderiv, fun x ↦ by rw [hessianOp_def]; exact (hfderiv x).fderiv⟩

theorem differentiable {f : E → ℝ} (hq : IsQuadraticObjective f) : Differentiable ℝ f := by
  obtain ⟨H, g, c, hSym, hf_eq⟩ := hq; rw [funext hf_eq]
  exact fun x ↦ (hasGradientAt_quadratic_expr hSym g c x).differentiableAt

theorem differentiable_grad {f : E → ℝ} (hq : IsQuadraticObjective f) :
    Differentiable ℝ (∇ f) := by
  obtain ⟨_, _, _, _, hfderiv, _⟩ := exists_hessian_grad_rep hq
  exact fun x ↦ (hfderiv x).differentiableAt

theorem hessianOp_const {f : E → ℝ} (hq : IsQuadraticObjective f) (x y : E) :
    hessianOp f x = hessianOp f y := by
  obtain ⟨_, _, _, _, _, hH⟩ := exists_hessian_grad_rep hq; rw [hH x, hH y]

theorem isSymmetric_hessianOp_at {f : E → ℝ} (hq : IsQuadraticObjective f) (x : E) :
    (hessianOp f x).toLinearMap.IsSymmetric :=
  isSymmetric_hessianOp (differentiable hq) (differentiable_grad hq x)

/-- Every quadratic objective trivially satisfies local Hessian smoothness
(`\label{ass:locally-smooth-hessian}`, `HasLocallyLipschitzHessianAt`) at every point `xStar`. -/
theorem to_hasLocallyLipschitzHessianAt {f : E → ℝ} (hq : IsQuadraticObjective f) (xStar : E) :
    HasLocallyLipschitzHessianAt f xStar := by
  rw [hasLocallyLipschitzHessianAt_iff]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ ⟨differentiable_grad hq x, ?_⟩⟩
  rw [hessianOp_const hq x xStar, sub_self, norm_zero, one_mul]; exact norm_nonneg _

theorem grad_sub_eq_hessianOp {f : E → ℝ} (hq : IsQuadraticObjective f) (x y z : E) :
    ∇ f x - ∇ f y = hessianOp f z (x - y) := by
  obtain ⟨_, _, _, hgrad, _, hH⟩ := exists_hessian_grad_rep hq
  rw [hgrad x, hgrad y, hH z, map_sub]; abel

theorem grad_eq_hessianOp_sub {f : E → ℝ} {L m : ℝ} (hq : IsQuadraticObjective f)
    (hf : IsSmoothStronglyConvex L m f) (x : E) :
    ∇ f x = hessianOp f (minimizer f) (x - minimizer f) := by
  simpa [hf.gradient_minimizer] using grad_sub_eq_hessianOp hq x (minimizer f) (minimizer f)

theorem apply_eq_minimizer_add {f : E → ℝ} {L m : ℝ} (hq : IsQuadraticObjective f)
    (hf : IsSmoothStronglyConvex L m f) (x : E) :
    f x = f (minimizer f) +
      1 / 2 * ⟪x - minimizer f, hessianOp f (minimizer f) (x - minimizer f)⟫_ℝ := by
  obtain ⟨H, g, c, hSym, hf_eq⟩ := hq
  have hfn : f = fun z : E ↦ 1 / 2 * ⟪z, H z⟫_ℝ + ⟪g, z⟫_ℝ + c := funext hf_eq
  have hgd : ∀ z : E, ∇ f z = H z + g := fun z ↦ by
    rw [hfn]; exact (hasGradientAt_quadratic_expr hSym g c z).gradient
  have hgrad0 : H (minimizer f) + g = 0 := by rw [← hgd (minimizer f), hf.gradient_minimizer]
  have hHH' : hessianOp f (minimizer f) = H := by
    rw [hessianOp_def, funext hgd]
    exact ((H.hasFDerivAt.add (hasFDerivAt_const g (minimizer f))).congr_fderiv (add_zero H)).fderiv
  rw [hHH', hf_eq x, hf_eq (minimizer f), eq_neg_of_add_eq_zero_right hgrad0]
  set xStar := minimizer f
  have hsym_x : ⟪xStar, H x⟫_ℝ = ⟪x, H xStar⟫_ℝ :=
    (show ⟪xStar, H x⟫_ℝ = ⟪H xStar, x⟫_ℝ from (hSym xStar x).symm).trans
      (real_inner_comm x (H xStar))
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_left, inner_neg_left,
    hsym_x, real_inner_comm (H xStar) x, real_inner_comm (H xStar) xStar]; ring

/-- Characterization: if `f` is differentiable with affine gradient
`∇ f x = ∇ f xStar + hessianOp f xStar (x - xStar)` and `∇ f` is differentiable at `xStar`,
then `f` is a quadratic objective. -/
theorem of_grad_eq {f : E → ℝ} {xStar : E} (hf : Differentiable ℝ f)
    (hgrad : DifferentiableAt ℝ (∇ f) xStar)
    (haff : ∀ x : E, ∇ f x = ∇ f xStar + hessianOp f xStar (x - xStar)) :
    IsQuadraticObjective f := by
  set H := hessianOp f xStar
  have hSym : H.toLinearMap.IsSymmetric := isSymmetric_hessianOp hf hgrad
  set g := ∇ f xStar - H xStar
  set c := f xStar - 1 / 2 * ⟪xStar, H xStar⟫_ℝ - ⟪g, xStar⟫_ℝ
  refine ⟨H, g, c, hSym, fun x ↦ ?_⟩
  set q : E → ℝ := fun z ↦ 1 / 2 * ⟪z, H z⟫_ℝ + ⟪g, z⟫_ℝ + c
  have hseg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (xStar + s • (x - xStar)) -
      q (xStar + s • (x - xStar))) 0 t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ xStar + s • (x - xStar)) (x - xStar) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - xStar)).const_add xStar
    set z := xStar + t • (x - xStar)
    have hfz := (hf z).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hp
    have hqz := (hasGradientAt_quadratic_expr hSym g c z).hasFDerivAt.comp_hasDerivAt t hp
    have heq_g : ∇ f z = H z + g := by dsimp [g, H]; rw [haff z, map_sub]; abel
    rw [heq_g] at hfz
    exact (hfz.sub hqz).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hseg t).differentiableAt)
    (fun t ↦ (hseg t).deriv) 1 0
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hconst
  have hqxStar : q xStar = f xStar := by dsimp [q, c]; ring
  dsimp [q] at hconst hqxStar; linarith

end Hilbert

end IsQuadraticObjective

/-- Canonical centered quadratic model `f_Q(x) = (1 / 2) * ⟪x - xStar, H (x - xStar)⟫_ℝ`
around `xStar` with symmetric operator `H`. -/
def quadraticModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →L[ℝ] E) (xStar x : E) : ℝ :=
  1 / 2 * ⟪x - xStar, H (x - xStar)⟫_ℝ

theorem quadraticModel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →L[ℝ] E) (xStar x : E) :
    quadraticModel H xStar x = 1 / 2 * ⟪x - xStar, H (x - xStar)⟫_ℝ := by rfl

@[simp, grind =]
theorem quadraticModel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →L[ℝ] E) (xStar x : E) :
    quadraticModel H xStar x = 1 / 2 * ⟪x - xStar, H (x - xStar)⟫_ℝ := by rfl

/-- Second-order Taylor quadratic model `quadraticModel (hessianOp f (minimizer f)) (minimizer f)`
of any `f ∈ \mathcal{S}(L, m)` on `ℝ^d` with differentiable gradient at `minimizer f`. -/
theorem IsSmoothStronglyConvex.quadraticModel_hessian {d : ℕ} {L m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hgrad : DifferentiableAt ℝ (∇ f) (minimizer f)) :
    let xStar := minimizer f
    let H := hessianOp f xStar
    let fQ := quadraticModel H xStar
    IsQuadraticObjective fQ ∧ IsSmoothStronglyConvex L m fQ ∧ minimizer fQ = xStar ∧
      hessianOp fQ xStar = H ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∇ fQ x = H (x - xStar) := by
  set xStar := minimizer f; set H := hessianOp f xStar; set fQ := quadraticModel H xStar
  have hSym : H.toLinearMap.IsSymmetric := isSymmetric_hessianOp hf.differentiable hgrad
  have hfQ_rep : ∀ x : EuclideanSpace ℝ (Fin d),
      fQ x = 1 / 2 * ⟪x, H x⟫_ℝ + ⟪-H xStar, x⟫_ℝ + 1 / 2 * ⟪xStar, H xStar⟫_ℝ := fun x ↦ by
    dsimp [fQ]; rw [quadraticModel_apply, map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_neg_left, ← show ⟪H xStar, x⟫_ℝ = ⟪xStar, H x⟫_ℝ from hSym xStar x,
      real_inner_comm (H xStar) x]; ring
  have hq : IsQuadraticObjective fQ := ⟨H, -H xStar, 1 / 2 * ⟪xStar, H xStar⟫_ℝ, hSym, hfQ_rep⟩
  have hgradQ : ∀ x : EuclideanSpace ℝ (Fin d), ∇ fQ x = H (x - xStar) := fun x ↦ by
    have hfn : fQ = fun z ↦
        1 / 2 * ⟪z, H z⟫_ℝ + ⟪-H xStar, z⟫_ℝ + 1 / 2 * ⟪xStar, H xStar⟫_ℝ := funext hfQ_rep
    have hg :=
      (hasGradientAt_quadratic_expr hSym (-H xStar) (1 / 2 * ⟪xStar, H xStar⟫_ℝ) x).gradient
    rw [← hfn] at hg; rw [hg, map_sub]; abel
  have hhessQ : hessianOp fQ xStar = H := by
    rw [hessianOp_def, show ∇ fQ = fun x ↦ H x + (-H xStar) from funext fun x ↦ by
      rw [hgradQ x, map_sub]; abel]
    exact ((H.hasFDerivAt.add (hasFDerivAt_const (-H xStar) xStar)).congr_fderiv
      (add_zero H)).fderiv
  have hquad_bounds : ∀ v : EuclideanSpace ℝ (Fin d),
      m * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ ∧ ⟪v, H v⟫_ℝ ≤ L * ‖v‖ ^ 2 := fun v ↦ by
    have hv_sum : ⟪v, H v⟫_ℝ = ∑ i : Fin d, hessianEigenvalues f xStar i *
        eigenCoord f xStar v i ^ 2 := by
      rw [← (hessianEigenbasis f xStar).sum_inner_mul_inner v (H v)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := eigenCoord_hessianOp hSym v i; rw [eigenCoord_eq_inner] at hc
      rw [hc, real_inner_comm (hessianEigenbasis f xStar i) v, ← eigenCoord_eq_inner]; ring
    rw [hv_sum, ← sum_eigenCoord_sq_eq_norm_sq f xStar v, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hf.hessianEigenvalues_mem_Icc hgrad i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hf.hessianEigenvalues_mem_Icc hgrad i).2 (sq_nonneg _)⟩
  have hfQ_ident : ∀ x y : EuclideanSpace ℝ (Fin d),
      fQ y = fQ x + ⟪∇ fQ x, y - x⟫_ℝ + 1 / 2 * ⟪y - x, H (y - x)⟫_ℝ := fun x y ↦ by
    dsimp [fQ]; rw [quadraticModel_apply, quadraticModel_apply, hgradQ x]
    set ux := x - xStar
    have hsym_u : ⟪ux, H (y - x)⟫_ℝ = ⟪H ux, y - x⟫_ℝ := (hSym ux (y - x)).symm
    rw [show y - xStar = ux + (y - x) by dsimp [ux]; abel, map_add, inner_add_left,
      inner_add_right, inner_add_right, hsym_u, real_inner_comm (H ux) (y - x)]; ring
  have hcvxQ : ConvexOn ℝ univ fQ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; set z := a • x + b • y
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      dsimp [z]; rw [show x - (a • x + b • y) = (1 - a) • x - b • y by module,
        show y - (a • x + b • y) = (1 - b) • y - a • x by module,
        show 1 - a = b by linarith, show 1 - b = a by linarith]; module
    have hin : a * ⟪∇ fQ z, x - z⟫_ℝ + b * ⟪∇ fQ z, y - z⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
    have hqx := (mul_nonneg hf.strong_pos.le (sq_nonneg _)).trans (hquad_bounds (x - z)).1
    have hqy := (mul_nonneg hf.strong_pos.le (sq_nonneg _)).trans (hquad_bounds (y - z)).1
    nlinarith [hfQ_ident z x, hfQ_ident z y, show (a + b) * fQ z = fQ z by rw [hab, one_mul]]
  have hlsscQ : IsSmoothStronglyConvex L m fQ := by
    rw [isSmoothStronglyConvex_iff]
    refine ⟨hf.smooth_pos, hf.strong_pos, hq.differentiable, hcvxQ,
      fun x y ↦ by rw [hfQ_ident x y]; linarith [(hquad_bounds (y - x)).2],
      fun x y ↦ by rw [hfQ_ident x y]; linarith [(hquad_bounds (y - x)).1]⟩
  exact ⟨hq, hlsscQ,
    (hlsscQ.eq_minimizer_iff_gradient_eq_zero.mpr (by rw [hgradQ xStar, sub_self, map_zero])).symm,
    hhessQ, hgradQ⟩

/-! ### Open-Loop NAG-Free Trajectory, Spectral Mode State, and Piecewise-LTI Bounds -/

/-- Open-loop `(x_t, y_t)` recurrence of NAG-free driven by an external curvature-estimate
sequence `mEst : ℕ → ℝ` starting from `x_0 = y_0 = x₀`. -/
def nagFreeDrivenState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (x₀ : E) (mEst : ℕ → ℝ) : ℕ → E × E
  | 0 => (x₀, x₀)
  | t + 1 =>
    let st := nagFreeDrivenState f LBar x₀ mEst t
    let yNext := nagFreeDescentStep f LBar st.1
    (nagFreeExtrapStep LBar (mEst t) yNext st.2, yNext)

/-- Open-loop iterate `x_t` driven by `mEst`. -/
def nagFreeDrivenX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (x₀ : E) (mEst : ℕ → ℝ) (t : ℕ) : E :=
  (nagFreeDrivenState f LBar x₀ mEst t).1

/-- Open-loop descent iterate `y_t` driven by `mEst`. -/
def nagFreeDrivenY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (x₀ : E) (mEst : ℕ → ℝ) (t : ℕ) : E :=
  (nagFreeDrivenState f LBar x₀ mEst t).2

@[simp]
theorem nagFreeDrivenX_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (x₀ : E) (mEst : ℕ → ℝ) :
    nagFreeDrivenX f LBar x₀ mEst 0 = x₀ := by rfl

@[simp]
theorem nagFreeDrivenY_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (x₀ : E) (mEst : ℕ → ℝ) :
    nagFreeDrivenY f LBar x₀ mEst 0 = x₀ := by rfl

@[simp]
theorem nagFreeDrivenY_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (x₀ : E) (mEst : ℕ → ℝ) (t : ℕ) :
    nagFreeDrivenY f LBar x₀ mEst (t + 1) =
      nagFreeDescentStep f LBar (nagFreeDrivenX f LBar x₀ mEst t) := by rfl

@[simp]
theorem nagFreeDrivenX_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (LBar : ℝ) (x₀ : E) (mEst : ℕ → ℝ) (t : ℕ) :
    nagFreeDrivenX f LBar x₀ mEst (t + 1) =
      nagFreeExtrapStep LBar (mEst t)
        (nagFreeDrivenY f LBar x₀ mEst (t + 1)) (nagFreeDrivenY f LBar x₀ mEst t) := by rfl

/-- Squared Euclidean norm `v_0^2 + v_1^2` on `Fin 2 → ℝ` with transparent unfolding. -/
def modeNormSq (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

theorem modeNormSq_def (v : Fin 2 → ℝ) : modeNormSq v = v 0 ^ 2 + v 1 ^ 2 := by rfl

@[simp, grind =]
theorem modeNormSq_apply (v : Fin 2 → ℝ) : modeNormSq v = v 0 ^ 2 + v 1 ^ 2 := by rfl

theorem modeNormSq_nonneg (v : Fin 2 → ℝ) : 0 ≤ modeNormSq v := by
  rw [modeNormSq_apply]; positivity

/-- Stacked spectral mode state `X_{i, t}` (`\eqref{la:eq:Xit}`) in the orthonormal eigenbasis of
`hessianOp fBasis xStar`. -/
def modeState {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℕ) : Fin 2 → ℝ :=
  if t = 0 then
    ![eigenCoord fBasis xStar (x 0 - xStar) i, eigenCoord fBasis xStar (x 0 - xStar) i]
  else
    ![eigenCoord fBasis xStar (x (t - 1) - xStar) i, eigenCoord fBasis xStar (x t - xStar) i]

theorem modeState_def {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (t : ℕ) :
    modeState fBasis xStar x i t =
      if t = 0 then
        ![eigenCoord fBasis xStar (x 0 - xStar) i, eigenCoord fBasis xStar (x 0 - xStar) i]
      else
        ![eigenCoord fBasis xStar (x (t - 1) - xStar) i,
          eigenCoord fBasis xStar (x t - xStar) i] := by rfl

@[simp]
theorem modeState_zero {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    modeState fBasis xStar x i 0 =
      ![eigenCoord fBasis xStar (x 0 - xStar) i, eigenCoord fBasis xStar (x 0 - xStar) i] := by
  rfl

@[simp]
theorem modeState_succ {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℕ) :
    modeState fBasis xStar x i (t + 1) =
      ![eigenCoord fBasis xStar (x t - xStar) i,
        eigenCoord fBasis xStar (x (t + 1) - xStar) i] := by rfl

theorem sum_modeNormSq_modeState_succ {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∑ i : Fin d, modeNormSq (modeState fBasis xStar x i (t + 1)) =
      ‖x t - xStar‖ ^ 2 + ‖x (t + 1) - xStar‖ ^ 2 := by
  simp only [modeState_succ, modeNormSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Finset.sum_add_distrib, sum_eigenCoord_sq_eq_norm_sq]

theorem eigenCoord_sub_eq {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigenCoord fBasis xStar (u - v) i =
      eigenCoord fBasis xStar u i - eigenCoord fBasis xStar v i := by
  rw [eigenCoord_eq_inner, eigenCoord_eq_inner, eigenCoord_eq_inner, inner_sub_right]

theorem eigenCoord_smul_eq {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar v : EuclideanSpace ℝ (Fin d)) (c : ℝ) (i : Fin d) :
    eigenCoord fBasis xStar (c • v) i = c * eigenCoord fBasis xStar v i := by
  rw [eigenCoord_eq_inner, eigenCoord_eq_inner, inner_smul_right]

theorem eigenCoord_add_eq {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigenCoord fBasis xStar (u + v) i =
      eigenCoord fBasis xStar u i + eigenCoord fBasis xStar v i := by
  rw [eigenCoord_eq_inner, eigenCoord_eq_inner, eigenCoord_eq_inner, inner_add_right]

/-- Equation `\eqref{la:id:GD-step}`: spectral coordinate of a gradient-descent half-step. -/
theorem eigenCoord_nagFreeDescentStep {d : ℕ} {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_eq : ∀ z, ∇ f z = hessianOp fBasis xStar (z - xStar)) (LBar : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eigenCoord fBasis xStar (nagFreeDescentStep f LBar z - xStar) i =
      (1 - hessianEigenvalues fBasis xStar i / LBar) *
        eigenCoord fBasis xStar (z - xStar) i := by
  rw [nagFreeDescentStep_apply, show z - LBar⁻¹ • ∇ f z - xStar = (z - xStar) - LBar⁻¹ • ∇ f z
      by abel, hgrad_eq z, eigenCoord_sub_eq, eigenCoord_smul_eq,
    eigenCoord_hessianOp hSym (z - xStar) i]
  ring

/-- Spectral coordinate of a momentum extrapolation half-step (`\eqref{la:eq:momentum-step}`). -/
theorem eigenCoord_nagFreeExtrapStep {d : ℕ} (fBasis : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar yNext y : EuclideanSpace ℝ (Fin d)) (LBar s : ℝ) (i : Fin d) :
    eigenCoord fBasis xStar (nagFreeExtrapStep LBar s yNext y - xStar) i =
      (1 + nagFreeMomentum LBar s) * eigenCoord fBasis xStar (yNext - xStar) i -
        nagFreeMomentum LBar s * eigenCoord fBasis xStar (y - xStar) i := by
  rw [nagFreeExtrapStep_apply, show yNext + nagFreeMomentum LBar s • (yNext - y) - xStar =
      (1 + nagFreeMomentum LBar s) • (yNext - xStar) -
        nagFreeMomentum LBar s • (y - xStar) by module,
    eigenCoord_sub_eq, eigenCoord_smul_eq, eigenCoord_smul_eq]

/-- First-step spectral coordinate formula at `t = 0` (`y_0 = x_0`). -/
theorem eigenCoord_x_one {d : ℕ} {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_eq : ∀ z, ∇ f z = hessianOp fBasis xStar (z - xStar)) (LBar : ℝ)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} (hy0 : y 0 = x 0)
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t)) (i : Fin d) :
    eigenCoord fBasis xStar (x 1 - xStar) i =
      (1 - (1 + nagFreeMomentum LBar (mEst 0)) * (hessianEigenvalues fBasis xStar i / LBar)) *
        eigenCoord fBasis xStar (x 0 - xStar) i := by
  rw [hx_step 0, eigenCoord_nagFreeExtrapStep, hy_step 0,
    eigenCoord_nagFreeDescentStep hSym hgrad_eq LBar (x 0) i, hy0]; ring

theorem modeNormSq_modeState_one_le {d : ℕ} {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_eq : ∀ z, ∇ f z = hessianOp fBasis xStar (z - xStar)) {LBar : ℝ} (hL : 0 < LBar)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ} (hy0 : y 0 = x 0)
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hm0 : mEst 0 ∈ Ioc 0 LBar) {i : Fin d}
    (hLam : hessianEigenvalues fBasis xStar i ∈ Icc 0 LBar) :
    modeNormSq (modeState fBasis xStar x i 1) ≤
      2 * eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 := by
  rw [modeState_succ, modeNormSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, eigenCoord_x_one hSym hgrad_eq LBar hy0 hy_step hx_step i]
  set c := 1 - (1 + nagFreeMomentum LBar (mEst 0)) * (hessianEigenvalues fBasis xStar i / LBar)
  have hβ0 := nagFreeMomentum_nonneg hm0.2; have hβ1 := (nagFreeMomentum_lt_one LBar hm0.1).le
  have hq0 : 0 ≤ hessianEigenvalues fBasis xStar i / LBar := div_nonneg hLam.1 hL.le
  have hq1 : hessianEigenvalues fBasis xStar i / LBar ≤ 1 := (div_le_one hL).mpr hLam.2
  have hc_sq : c ^ 2 ≤ 1 := by
    have : -1 ≤ c := by dsimp [c]; nlinarith
    have : c ≤ 1 := by dsimp [c]; nlinarith
    nlinarith
  nlinarith [sq_nonneg (eigenCoord fBasis xStar (x 0 - xStar) i)]

/-- Equation `\eqref{la:eq:Xit-dynamics}`: for every `t ≥ 1`, `modeState` evolves by exact
left-multiplication by `companionMat LBar (mEst t) λ_i`, even across updates of `mEst`. -/
theorem modeState_succ_eq_companionMat {d : ℕ} {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_eq : ∀ z, ∇ f z = hessianOp fBasis xStar (z - xStar)) (LBar : ℝ)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (i : Fin d) {t : ℕ} (ht : 1 ≤ t) :
    modeState fBasis xStar x i (t + 1) =
      companionMat LBar (mEst t) (hessianEigenvalues fBasis xStar i) *ᵥ
        modeState fBasis xStar x i t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  ext j; fin_cases j
  · simp
  · simp only [Fin.mk_one, modeState_succ, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      companionMat_mulVec_one, Matrix.cons_val_zero]
    rw [hx_step (k + 1), eigenCoord_nagFreeExtrapStep, hy_step (k + 1), hy_step k,
      eigenCoord_nagFreeDescentStep hSym hgrad_eq LBar (x (k + 1)) i,
      eigenCoord_nagFreeDescentStep hSym hgrad_eq LBar (x k) i]; ring

/-- Diagonalizing eigenvector matrix `T_i(s)` (`\eqref{la:def:diagonalizing-matrix-comp}`). -/
def modeDiagMat (LBar s ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1], ![nagEigPlus LBar s ℓ, nagEigMinus LBar s ℓ]]

/-- Diagonal eigenvalue matrix `D_i(s)` (`\eqref{la:def:Dit}`). -/
def modeEigDiagMat (LBar s ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![nagEigPlus LBar s ℓ, 0], ![0, nagEigMinus LBar s ℓ]]

/-- Explicit inverse `T_i(s)⁻¹` when `\zeta_i(s) \neq \xi_i(s)`. -/
def modeDiagMatInv (LBar s ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (nagEigPlus LBar s ℓ - nagEigMinus LBar s ℓ)⁻¹ •
    Matrix.of ![![-nagEigMinus LBar s ℓ, 1], ![nagEigPlus LBar s ℓ, -1]]

theorem companionMat_mul_modeDiagMat (LBar s ℓ : ℝ) :
    (companionMat LBar s ℓ).map Complex.ofReal * modeDiagMat LBar s ℓ =
      modeDiagMat LBar s ℓ * modeEigDiagMat LBar s ℓ := by
  have hsum := nagEigPlus_add_nagEigMinus LBar s ℓ
  have hprod := nagEigPlus_mul_nagEigMinus LBar s ℓ
  rw [trace_companionMat] at hsum; rw [det_companionMat] at hprod
  ext p q; fin_cases p <;> fin_cases q <;>
    simp only [modeDiagMat, modeEigDiagMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, companionMat_zero_zero, companionMat_zero_one,
      companionMat_one_zero, companionMat_one_one, Complex.ofReal_zero, Complex.ofReal_one]
  · ring
  · ring
  · rw [show ((-nagFreeMomentum LBar s * (1 - ℓ / LBar) : ℝ) : ℂ) =
      -(((nagFreeMomentum LBar s * (1 - ℓ / LBar) : ℝ) : ℂ)) by push_cast; ring,
      ← hprod, ← hsum]; ring
  · rw [show ((-nagFreeMomentum LBar s * (1 - ℓ / LBar) : ℝ) : ℂ) =
      -(((nagFreeMomentum LBar s * (1 - ℓ / LBar) : ℝ) : ℂ)) by push_cast; ring,
      ← hprod, ← hsum]; ring

theorem modeDiagMat_mul_inv {LBar s ℓ : ℝ} (hne : nagEigPlus LBar s ℓ ≠ nagEigMinus LBar s ℓ) :
    modeDiagMat LBar s ℓ * modeDiagMatInv LBar s ℓ = 1 ∧
      modeDiagMatInv LBar s ℓ * modeDiagMat LBar s ℓ = 1 := by
  have hsub : nagEigPlus LBar s ℓ - nagEigMinus LBar s ℓ ≠ 0 := sub_ne_zero.mpr hne
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor <;>
  · ext p q; fin_cases p <;> fin_cases q <;>
      simp only [modeDiagMat, modeDiagMatInv, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, ite_true, h01, h10, ite_false]
    · field_simp [hsub]; ring
    · ring
    · ring
    · field_simp [hsub]; ring

theorem companionMat_pow_eq_diag {LBar s ℓ : ℝ}
    (hne : nagEigPlus LBar s ℓ ≠ nagEigMinus LBar s ℓ) (n : ℕ) :
    ((companionMat LBar s ℓ ^ n).map Complex.ofReal) =
      modeDiagMat LBar s ℓ * (modeEigDiagMat LBar s ℓ ^ n) * modeDiagMatInv LBar s ℓ := by
  have hinv := modeDiagMat_mul_inv hne
  have hGC1 : (companionMat LBar s ℓ).map Complex.ofReal =
      modeDiagMat LBar s ℓ * modeEigDiagMat LBar s ℓ * modeDiagMatInv LBar s ℓ := by
    calc
      (companionMat LBar s ℓ).map Complex.ofReal =
          (companionMat LBar s ℓ).map Complex.ofReal *
            (modeDiagMat LBar s ℓ * modeDiagMatInv LBar s ℓ) := by rw [hinv.1, mul_one]
      _ = ((companionMat LBar s ℓ).map Complex.ofReal * modeDiagMat LBar s ℓ) *
            modeDiagMatInv LBar s ℓ := by rw [Matrix.mul_assoc]
      _ = modeDiagMat LBar s ℓ * modeEigDiagMat LBar s ℓ * modeDiagMatInv LBar s ℓ := by
          rw [companionMat_mul_modeDiagMat]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, hinv.1]
    ext p q; fin_cases p <;> fin_cases q <;> simp
  | succ n ih =>
    have hmap_mul : ((companionMat LBar s ℓ ^ n * companionMat LBar s ℓ).map Complex.ofReal) =
        ((companionMat LBar s ℓ ^ n).map Complex.ofReal) *
          ((companionMat LBar s ℓ).map Complex.ofReal) := by
      ext p q; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_succ, hmap_mul, ih, pow_succ, hGC1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (modeDiagMatInv LBar s ℓ), hinv.2, one_mul]

theorem nagSpectralRadius_le_one_of_mem {LBar s ℓ : ℝ} (hs : s ∈ Ioc 0 LBar)
    (hℓ : ℓ ∈ Icc 0 LBar) : nagSpectralRadius LBar s ℓ ≤ 1 := by
  have hL : 0 < LBar := hs.1.trans_le hs.2
  have h0 : nagSpectralRadius LBar s 0 = 1 := by
    rw [nagSpectralRadius_of_le hL le_rfl hs.1.le hs.2, sub_zero, sub_zero,
      div_self (Real.sqrt_pos.mpr hL).ne', one_mul,
      div_self (add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hs.1)).ne']
  exact (nagSpectralRadius_le_of_le hs le_rfl hℓ.1 hℓ.2).trans_eq h0

/-- Spectral power norm bound for a `2 × 2` companion matrix under eigenvalue separation
`\delta_{\mathrm{sep}} L \le |s - \ell|`. -/
theorem modeNormSq_companionMat_pow_le_of_sep {LBar L s ℓ δSep : ℝ} (hL : 0 < L)
    (hLLBar : L < LBar) (hs : s ∈ Ioc 0 LBar) (hℓ : ℓ ∈ Icc 0 L) (hδ : 0 < δSep)
    (hsep : δSep * L ≤ |s - ℓ|) (n : ℕ) (v : Fin 2 → ℝ) :
    modeNormSq ((companionMat LBar s ℓ ^ n) *ᵥ v) ≤
      16 / ((LBar - L) / LBar * δSep * (L / LBar)) *
        nagSpectralRadius LBar s ℓ ^ (2 * n) * modeNormSq v := by
  have hLBar : 0 < LBar := hL.trans hLLBar
  let dSq := (LBar - L) / LBar * δSep * (L / LBar)
  have hdSq_pos : 0 < dSq :=
    mul_pos (mul_pos (div_pos (sub_pos.mpr hLLBar) hLBar) hδ) (div_pos hL hLBar)
  let ζ := nagEigPlus LBar s ℓ; let ξ := nagEigMinus LBar s ℓ
  let ρ := nagSpectralRadius LBar s ℓ
  have hsep_eig : Real.sqrt dSq ≤ ‖ζ - ξ‖ := norm_nagEig_sub_ge hL hLLBar.le hs hℓ.2 hδ.le hsep
  have hd_pos : 0 < Real.sqrt dSq := Real.sqrt_pos.mpr hdSq_pos
  have hne : ζ ≠ ξ := fun hEq ↦ by
    have h0 : ‖ζ - ξ‖ = 0 := by rw [hEq, sub_self, norm_zero]
    linarith
  have hdiff_sq : dSq ≤ ‖ζ - ξ‖ ^ 2 := by
    have h := pow_le_pow_left₀ hd_pos.le hsep_eig 2
    rwa [Real.sq_sqrt hdSq_pos.le] at h
  have hρ_le1 : ρ ≤ 1 := nagSpectralRadius_le_one_of_mem hs ⟨hℓ.1, hℓ.2.trans hLLBar.le⟩
  have hζ_ρ : ‖ζ‖ ≤ ρ := norm_nagEigPlus_le_nagSpectralRadius LBar s ℓ
  have hξ_ρ : ‖ξ‖ ≤ ρ := norm_nagEigMinus_le_nagSpectralRadius LBar s ℓ
  obtain ⟨hζ1, hξ1⟩ : ‖ζ‖ ≤ 1 ∧ ‖ξ‖ ≤ 1 := ⟨hζ_ρ.trans hρ_le1, hξ_ρ.trans hρ_le1⟩
  have hDpow : ∀ m : ℕ, (modeEigDiagMat LBar s ℓ ^ m) =
      Matrix.of ![![ζ ^ m, 0], ![0, ξ ^ m]] := fun m ↦ by
    induction m with
    | zero => ext p q; fin_cases p <;> fin_cases q <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [modeEigDiagMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, ζ, ξ]
  let vC : Fin 2 → ℂ := fun j ↦ (v j : ℂ)
  have hvecC : modeNormSq ((companionMat LBar s ℓ ^ n) *ᵥ v) =
      ‖(((companionMat LBar s ℓ ^ n).map Complex.ofReal) *ᵥ vC) 0‖ ^ 2 +
        ‖(((companionMat LBar s ℓ ^ n).map Complex.ofReal) *ᵥ vC) 1‖ ^ 2 := by
    have hmul : ∀ j : Fin 2, ((((companionMat LBar s ℓ ^ n) *ᵥ v) j : ℝ) : ℂ) =
        (((companionMat LBar s ℓ ^ n).map Complex.ofReal) *ᵥ vC) j := fun j ↦ by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vC]
    simp only [← hmul, Complex.norm_real, Real.norm_eq_abs, sq_abs, modeNormSq_apply]
  rw [hvecC, companionMat_pow_eq_diag hne n, hDpow n, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  let w := modeDiagMatInv LBar s ℓ *ᵥ vC
  let a := ζ ^ n * w 0; let b := ξ ^ n * w 1
  have hmid : (Matrix.of ![![ζ ^ n, 0], ![0, ξ ^ n]] *ᵥ w) = ![a, b] := by
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
  rw [hmid]
  have hout0 : (modeDiagMat LBar s ℓ *ᵥ ![a, b]) 0 = a + b := by
    simp [modeDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hout1 : (modeDiagMat LBar s ℓ *ᵥ ![a, b]) 1 = ζ * a + ξ * b := by
    simp [modeDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ζ, ξ]
  rw [hout0, hout1]
  have hnorm_out : ‖a + b‖ ^ 2 + ‖ζ * a + ξ * b‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have ht := norm_add_le a b; nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
    have h2 : ‖ζ * a + ξ * b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have ht1 := norm_add_le (ζ * a) (ξ * b)
      rw [norm_mul ζ a, norm_mul ξ b] at ht1
      have ht : ‖ζ * a + ξ * b‖ ≤ ‖a‖ + ‖b‖ := by
        linarith [mul_le_mul_of_nonneg_right hζ1 (norm_nonneg a),
          mul_le_mul_of_nonneg_right hξ1 (norm_nonneg b)]
      nlinarith [norm_nonneg (ζ * a + ξ * b), sq_nonneg (‖a‖ - ‖b‖)]
    linarith
  have hab_le : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ρ ^ (2 * n) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
    have ha_eq : ‖a‖ ^ 2 = ‖ζ‖ ^ (2 * n) * ‖w 0‖ ^ 2 := by
      change ‖ζ ^ n * w 0‖ ^ 2 = _; rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm n 2]
    have hb_eq : ‖b‖ ^ 2 = ‖ξ‖ ^ (2 * n) * ‖w 1‖ ^ 2 := by
      change ‖ξ ^ n * w 1‖ ^ 2 = _; rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm n 2]
    rw [ha_eq, hb_eq, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg ζ) hζ_ρ (2 * n)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg ξ) hξ_ρ (2 * n)) (sq_nonneg _))
  have hw_le : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 ≤ 4 / dSq * modeNormSq v := by
    have hw0 : w 0 = (ζ - ξ)⁻¹ * (-ξ * vC 0 + vC 1) := by
      simp only [w, modeDiagMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, ζ, ξ]; ring
    have hw1 : w 1 = (ζ - ξ)⁻¹ * (ζ * vC 0 - vC 1) := by
      simp only [w, modeDiagMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, ζ, ξ]; ring
    have hvC0 : ‖vC 0‖ = |v 0| := by simp [vC]
    have hvC1 : ‖vC 1‖ = |v 1| := by simp [vC]
    have hinv_le : ‖(ζ - ξ)⁻¹‖ ^ 2 ≤ 1 / dSq := by
      rw [norm_inv, inv_pow, ← one_div]; exact one_div_le_one_div_of_le hdSq_pos hdiff_sq
    have hn0 : ‖-ξ * vC 0 + vC 1‖ ^ 2 ≤ 2 * modeNormSq v := by
      have ht1 := norm_add_le (-ξ * vC 0) (vC 1)
      rw [norm_mul, norm_neg, hvC0, hvC1] at ht1
      have ht : ‖-ξ * vC 0 + vC 1‖ ≤ |v 0| + |v 1| := by
        linarith [mul_le_mul_of_nonneg_right hξ1 (abs_nonneg (v 0))]
      rw [modeNormSq_apply]
      nlinarith [norm_nonneg (-ξ * vC 0 + vC 1), sq_abs (v 0), sq_abs (v 1),
        sq_nonneg (|v 0| - |v 1|)]
    have hn1 : ‖ζ * vC 0 - vC 1‖ ^ 2 ≤ 2 * modeNormSq v := by
      have ht1 := norm_sub_le (ζ * vC 0) (vC 1)
      rw [norm_mul, hvC0, hvC1] at ht1
      have ht : ‖ζ * vC 0 - vC 1‖ ≤ |v 0| + |v 1| := by
        linarith [mul_le_mul_of_nonneg_right hζ1 (abs_nonneg (v 0))]
      rw [modeNormSq_apply]
      nlinarith [norm_nonneg (ζ * vC 0 - vC 1), sq_abs (v 0), sq_abs (v 1),
        sq_nonneg (|v 0| - |v 1|)]
    have hn_sum : ‖-ξ * vC 0 + vC 1‖ ^ 2 + ‖ζ * vC 0 - vC 1‖ ^ 2 ≤ 4 * modeNormSq v := by
      linarith
    rw [hw0, hw1, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add]
    exact (mul_le_mul hinv_le hn_sum (by positivity) (by positivity)).trans_eq (by ring)
  calc
    ‖a + b‖ ^ 2 + ‖ζ * a + ξ * b‖ ^ 2 ≤ 4 * (ρ ^ (2 * n) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)) :=
      hnorm_out.trans (mul_le_mul_of_nonneg_left hab_le (by norm_num))
    _ ≤ 4 * (ρ ^ (2 * n) * (4 / dSq * modeNormSq v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_le
        (pow_nonneg (nagSpectralRadius_nonneg _ _ _) _)) (by norm_num)
    _ = 16 / dSq * ρ ^ (2 * n) * modeNormSq v := by ring

/-- Uniform upper-bound constant `\overline{C}` in `\eqref{la:ineq:Xit-quad-norm-sq-bound}`. -/
def quadModeUpperConst (LBar L m γ δSep : ℝ) : ℝ :=
  2 * max 1 (16 / ((LBar - L) / LBar * δSep * (L / LBar))) ^
    (Nat.floor (Real.logb γ (L / m)) + 2)

theorem quadModeUpperConst_ge_two (LBar L m γ δSep : ℝ) :
    2 ≤ quadModeUpperConst LBar L m γ δSep := by
  rw [quadModeUpperConst]
  linarith [one_le_pow₀ (le_max_left 1 (16 / ((LBar - L) / LBar * δSep * (L / LBar))) : (1 : ℝ) ≤ _)
    (n := Nat.floor (Real.logb γ (L / m)) + 2)]

/-- Geometric-decay curvature estimates switch strictly at most `⌊log_γ (L / m)⌋ + 1` times on
`[2, t)`. -/
theorem switch_card_le_floor_logb {L m γ : ℝ} (hm : 0 < m) {mEst : ℕ → ℝ}
    (hant : Antitone mEst) (hm0 : mEst 0 ≤ L) (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    (t : ℕ) :
    ((Finset.Ico 2 t).filter (fun k ↦ mEst k < mEst (k - 1))).card ≤
      Nat.floor (Real.logb γ (L / m)) + 1 := by
  obtain ⟨hγ, hm_lb, hm_dec⟩ := satisfiesGeometricUpdateWeak_iff.mp hgeom
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.Ico 1 n).filter (fun k ↦ mEst (k + 1) < mEst k)
  have hdecay : ∀ n : ℕ, 1 ≤ n → mEst n * γ ^ (S n).card ≤ L := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hS1 : S 1 = ∅ := by simp [S]
      rw [hS1, Finset.card_empty, pow_zero, mul_one]; exact (hant (Nat.zero_le 1)).trans hm0
    | succ n hn ih =>
      have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hn_not : n ∉ S n := by simp [S]
      by_cases hlt : mEst (n + 1) < mEst n
      · have hSn : S (n + 1) = insert n (S n) := by
          simp only [S, hIco, Finset.filter_insert, hlt, ↓reduceIte]
        rw [hSn, Finset.card_insert_of_notMem hn_not, pow_succ]
        have hmul : mEst (n + 1) * γ ≤ mEst n := (le_div_iff₀ hγ0).mp (hm_dec n hlt).2
        calc
          mEst (n + 1) * (γ ^ (S n).card * γ) ≤ mEst n * γ ^ (S n).card := by
            nlinarith [pow_nonneg hγ0.le (S n).card]
          _ ≤ L := ih
      · have hSn : S (n + 1) = S n := by
          simp only [S, hIco, Finset.filter_insert, hlt, ↓reduceIte]
        rw [hSn]
        exact (mul_le_mul_of_nonneg_right (hant (Nat.le_succ n)) (pow_nonneg hγ0.le _)).trans ih
  set S' := (Finset.Ico 2 t).filter (fun k ↦ mEst k < mEst (k - 1))
  by_cases ht2 : t ≤ 2
  · have hS' : S' = ∅ := by
      ext k; simp only [S', Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    rw [hS', Finset.card_empty]; omega
  · push Not at ht2
    have hcard_le : S'.card ≤ (S (t - 1)).card := by
      refine Finset.card_le_card_of_injOn (fun k ↦ k - 1) ?_ ?_
      · intro k hk
        have hk' := Finset.mem_filter.mp hk
        have hk_ico := Finset.mem_Ico.mp hk'.1
        dsimp only
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          by simpa [show k - 1 + 1 = k by omega] using hk'.2⟩
      · intro a ha b hb hab
        have ha_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
        have hb_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
        dsimp only at hab; omega
    rcases Nat.eq_zero_or_pos (S (t - 1)).card with h0 | hpos
    · omega
    · have hd := hdecay (t - 1) (by omega)
      have hpow_le : γ ^ ((S (t - 1)).card - 1) ≤ L / m := by
        have h1 : m / γ * γ ^ (S (t - 1)).card ≤ L :=
          (mul_le_mul_of_nonneg_right (hm_lb (t - 1)) (pow_nonneg hγ0.le _)).trans hd
        have h2 : m / γ * γ ^ (S (t - 1)).card = m * γ ^ ((S (t - 1)).card - 1) := by
          conv_lhs => rw [show (S (t - 1)).card = ((S (t - 1)).card - 1) + 1 by omega, pow_succ]
          field_simp [hγ0.ne']
        rw [h2] at h1; exact (le_div_iff₀ hm).mpr (by linarith)
      have hlog := Real.logb_le_logb_of_le hγ (pow_pos hγ0 _) hpow_le
      rw [Real.logb_pow, Real.logb_self_eq_one hγ, mul_one] at hlog
      have hfl := Nat.le_floor hlog
      omega

/-- Piecewise-LTI mode upper bound `\eqref{la:ineq:Xit-quad-norm-sq-bound}` valid for any
curvature-estimate sequence `mEst` satisfying `SatisfiesGeometricUpdateWeak m γ mEst`. -/
theorem modeState_norm_sq_le {d : ℕ} {L m LBar γ δSep : ℝ}
    {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hmL : m ≤ L) (hLLBar : L < LBar)
    (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_eq : ∀ z, ∇ f z = hessianOp fBasis xStar (z - xStar))
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy0 : y 0 = x 0) (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hant : Antitone mEst) (hm0 : mEst 0 ≤ L) (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    {i : Fin d} (hLam : hessianEigenvalues fBasis xStar i ∈ Icc 0 L) (hδSep : 0 < δSep)
    {t : ℕ} (ht : 1 ≤ t)
    (hsep : ∀ k ∈ Finset.Ico 1 t, δSep * L ≤ |mEst k - hessianEigenvalues fBasis xStar i|) :
    modeNormSq (modeState fBasis xStar x i t) ≤
      quadModeUpperConst LBar L m γ δSep *
        (∏ k ∈ Finset.Ico 1 t,
          nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2) *
        eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 := by
  obtain ⟨hγ, hm_lb, _⟩ := satisfiesGeometricUpdateWeak_iff.mp hgeom
  have hL : 0 < L := hm.trans_le hmL
  have hLBar : 0 < LBar := hL.trans hLLBar
  have hm_mem : ∀ k : ℕ, mEst k ∈ Ioc 0 LBar := fun k ↦
    ⟨(div_pos hm (zero_lt_one.trans hγ)).trans_le (hm_lb k),
      (hant (Nat.zero_le k)).trans (hm0.trans hLLBar.le)⟩
  let ℓ := hessianEigenvalues fBasis xStar i
  let B := max 1 (16 / ((LBar - L) / LBar * δSep * (L / LBar)))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let S' : ℕ → Finset ℕ := fun n ↦ (Finset.Ico 2 n).filter (fun k ↦ mEst k < mEst (k - 1))
  have hconst_seg : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (∀ k ∈ Finset.Ico (a + 1) b, ¬ (mEst k < mEst (k - 1))) →
      (∀ k ∈ Finset.Ico a b, δSep * L ≤ |mEst k - ℓ|) →
      modeNormSq (modeState fBasis xStar x i b) ≤
        B * (∏ k ∈ Finset.Ico a b, nagSpectralRadius LBar (mEst k) ℓ ^ 2) *
          modeNormSq (modeState fBasis xStar x i a) := by
    intro a b ha hab hno hsep_ab
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
      exact le_mul_of_one_le_left (modeNormSq_nonneg _) hB1
    · have hm_eq_aux : ∀ k, a ≤ k → k < b → mEst k = mEst a := by
        intro k hak
        induction k, hak using Nat.le_induction with
        | base => intro _; rfl
        | succ k hak ih =>
          intro hk1
          have hnot : ¬ (mEst (k + 1) < mEst k) := by
            simpa using hno (k + 1) (Finset.mem_Ico.mpr ⟨by omega, hk1⟩)
          exact (le_antisymm (hant (Nat.le_succ k)) (not_lt.mp hnot)).trans (ih (by omega))
      have hm_eq : ∀ k ∈ Finset.Ico a b, mEst k = mEst a := fun k hk ↦
        hm_eq_aux k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
      have hiter : ∀ m : ℕ, a + m ≤ b →
          modeState fBasis xStar x i (a + m) =
            (companionMat LBar (mEst a) ℓ ^ m) *ᵥ modeState fBasis xStar x i a := by
        intro m hm_le
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.add_succ, modeState_succ_eq_companionMat hSym hgrad_eq LBar hy_step hx_step i
              (by omega), hm_eq (a + m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
            ih (by omega), Matrix.mulVec_mulVec, ← pow_succ']
      have hb_eq : modeState fBasis xStar x i b =
          (companionMat LBar (mEst a) ℓ ^ (b - a)) *ᵥ modeState fBasis xStar x i a := by
        simpa [Nat.add_sub_of_le hab] using hiter (b - a) (by omega)
      have hblk := modeNormSq_companionMat_pow_le_of_sep hL hLLBar (hm_mem a) hLam hδSep
        (hsep_ab a (Finset.mem_Ico.mpr ⟨le_rfl, hlt_ab⟩)) (b - a) (modeState fBasis xStar x i a)
      rw [hb_eq]
      have hprod_eq : ∏ k ∈ Finset.Ico a b, nagSpectralRadius LBar (mEst k) ℓ ^ 2 =
          nagSpectralRadius LBar (mEst a) ℓ ^ (2 * (b - a)) := by
        calc
          ∏ k ∈ Finset.Ico a b, nagSpectralRadius LBar (mEst k) ℓ ^ 2 =
              ∏ _k ∈ Finset.Ico a b, nagSpectralRadius LBar (mEst a) ℓ ^ 2 :=
            Finset.prod_congr rfl fun k hk ↦ by rw [hm_eq k hk]
          _ = nagSpectralRadius LBar (mEst a) ℓ ^ (2 * (b - a)) := by
            simp [Nat.card_Ico, ← pow_mul]
      rw [hprod_eq]
      exact hblk.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg (nagSpectralRadius_nonneg _ _ _) _)) (modeNormSq_nonneg _))
  have hmain : ∀ c n : ℕ, (S' n).card = c → 1 ≤ n →
      (∀ k ∈ Finset.Ico 1 n, δSep * L ≤ |mEst k - ℓ|) →
      modeNormSq (modeState fBasis xStar x i n) ≤
        2 * B ^ (c + 1) * (∏ k ∈ Finset.Ico 1 n, nagSpectralRadius LBar (mEst k) ℓ ^ 2) *
          eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 := by
    intro c; induction c with
    | zero =>
      intro n hcard hn hsep_n
      have hS_empty : S' n = ∅ := Finset.card_eq_zero.mp hcard
      have hno : ∀ k ∈ Finset.Ico 2 n, ¬ (mEst k < mEst (k - 1)) := fun k hk hlt ↦ by
        have : k ∈ S' n := Finset.mem_filter.mpr ⟨hk, hlt⟩
        rw [hS_empty] at this; exact Finset.notMem_empty k this
      have hseg := hconst_seg 1 n le_rfl hn hno hsep_n
      have h1_le := modeNormSq_modeState_one_le hSym hgrad_eq hLBar hy0 hy_step hx_step (hm_mem 0)
        ⟨hLam.1, hLam.2.trans hLLBar.le⟩
      rw [zero_add, pow_one]
      exact (hseg.trans (mul_le_mul_of_nonneg_left h1_le
        (mul_nonneg hB_pos.le (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)))).trans_eq (by ring)
    | succ c ih =>
      intro n hcard hn hsep_n
      have hne_S : (S' n).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s, hs_eq⟩ : ∃ s, (S' n).max' hne_S = s := ⟨_, rfl⟩
      have hs_mem : s ∈ S' n := hs_eq ▸ Finset.max'_mem (S' n) hne_S
      obtain ⟨hs2, hsn⟩ : 2 ≤ s ∧ s < n := Finset.mem_Ico.mp (Finset.mem_filter.mp hs_mem).1
      have hle_s : ∀ k ∈ S' n, k ≤ s := fun k hk ↦ hs_eq ▸ Finset.le_max' (S' n) k hk
      have hno_tail : ∀ k ∈ Finset.Ico (s + 1) n, ¬ (mEst k < mEst (k - 1)) := fun k hk hlt ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
        have hk_in : k ∈ S' n := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hk_hi⟩, hlt⟩
        have := hle_s k hk_in; omega
      have hS_erase : S' s = (S' n).erase s := by
        ext k; simp only [S', Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase]
        refine ⟨fun ⟨⟨hk2, hks⟩, hlt⟩ ↦ ⟨by omega, ⟨hk2, by omega⟩, hlt⟩,
          fun ⟨hk_ne, ⟨hk2, hkn⟩, hlt⟩ ↦ ⟨⟨hk2, lt_of_le_of_ne
            (hle_s k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk2, hkn⟩, hlt⟩))
            hk_ne⟩, hlt⟩⟩
      have hcard_s : (S' s).card = c := by rw [hS_erase, Finset.card_erase_of_mem hs_mem]; omega
      have hih_s := ih s hcard_s (by omega) (fun k hk ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
        exact hsep_n k (Finset.mem_Ico.mpr ⟨hk_lo, by omega⟩))
      have htail := hconst_seg s n (by omega) hsn.le hno_tail (fun k hk ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
        exact hsep_n k (Finset.mem_Ico.mpr ⟨by omega, hk_hi⟩))
      have hprod_split := Finset.prod_Ico_consecutive
        (fun k ↦ nagSpectralRadius LBar (mEst k) ℓ ^ 2) (by omega : 1 ≤ s) hsn.le
      refine (htail.trans (mul_le_mul_of_nonneg_left hih_s
        (mul_nonneg hB_pos.le (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)))).trans_eq ?_
      rw [show B * (∏ k ∈ Finset.Ico s n, nagSpectralRadius LBar (mEst k) ℓ ^ 2) *
          (2 * B ^ (c + 1) * (∏ k ∈ Finset.Ico 1 s, nagSpectralRadius LBar (mEst k) ℓ ^ 2) *
            eigenCoord fBasis xStar (x 0 - xStar) i ^ 2) =
        2 * (B * B ^ (c + 1)) *
          ((∏ k ∈ Finset.Ico 1 s, nagSpectralRadius LBar (mEst k) ℓ ^ 2) *
            (∏ k ∈ Finset.Ico s n, nagSpectralRadius LBar (mEst k) ℓ ^ 2)) *
          eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 by ring,
        hprod_split, pow_succ' B (c + 1)]
  have hpow_ub : B ^ ((S' t).card + 1) ≤ B ^ (Nat.floor (Real.logb γ (L / m)) + 2) :=
    pow_le_pow_right₀ hB1 (by linarith [switch_card_le_floor_logb hm hant hm0 hgeom t])
  refine (hmain (S' t).card t rfl ht hsep).trans ?_
  rw [quadModeUpperConst]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ub zero_le_two)
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

/-- Lowest-mode iterate-difference lower bound `\eqref{la:ineq:x1t-diff-quad-lower-bound}` valid
for any `Antitone` sequence `mEst` with `m ≤ mEst k ≤ LBar` on `0 ≤ k ≤ t`. -/
theorem modeCoord_diff_sq_ge {d : ℕ} [NeZero d] {m LBar : ℝ}
    {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hmL : m < LBar)
    (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_eq : ∀ z, ∇ f z = hessianOp fBasis xStar (z - xStar))
    (hLam0 : hessianEigenvalues fBasis xStar 0 = m)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy0 : y 0 = x 0) (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hant : Antitone mEst) (hm0_le : mEst 0 ≤ LBar) (t : ℕ) (hm_ge : ∀ k ≤ t, m ≤ mEst k) :
    (m / LBar) ^ 2 * (∏ k ∈ Finset.Ico 1 (t + 1), nagSpectralRadius LBar (mEst k) m ^ 2) *
        eigenCoord fBasis xStar (x 0 - xStar) 0 ^ 2 ≤
      eigenCoord fBasis xStar (x (t + 1) - x t) 0 ^ 2 := by
  have hLBar : 0 < LBar := hm.trans hmL
  set u : ℕ → ℝ := fun k ↦ eigenCoord fBasis xStar (x k - xStar) 0
  rw [show eigenCoord fBasis xStar (x (t + 1) - x t) 0 = u (t + 1) - u t by
    rw [show x (t + 1) - x t = (x (t + 1) - xStar) - (x t - xStar) by abel, eigenCoord_sub_eq]]
  set q := 1 - m / LBar
  have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one hLBar).mpr hmL)
  have hroot_props : ∀ s : ℝ, m ≤ s → s ≤ LBar →
      ∃ ξ : ℝ, let ζ := nagSpectralRadius LBar s m
        0 ≤ ξ ∧ ξ ≤ ζ ∧ ζ < 1 ∧ nagFreeMomentum LBar s ≤ ξ ∧
        ζ + ξ = (1 + nagFreeMomentum LBar s) * q ∧ ζ * ξ = nagFreeMomentum LBar s * q := by
    intro s hms hsL
    set β := nagFreeMomentum LBar s; set ζ := nagSpectralRadius LBar s m
    set ξ := (1 + β) / 2 * q - Real.sqrt (nagDiscriminant LBar s m)
    have hs0 : 0 < s := hm.trans_le hms
    have hΔ_nn : 0 ≤ nagDiscriminant LBar s m :=
      (nagDiscriminant_nonneg_iff hLBar hs0.le hmL.le).mpr (fun h ↦ by linarith [h.1])
    have hζ_eq := nagSpectralRadius_eq_real_of_le hLBar hm.le hms hsL
    have hsum : ζ + ξ = (1 + β) * q := by dsimp [ζ, ξ, β, q]; rw [hζ_eq]; ring
    have hprod : ζ * ξ = β * q := by
      have hden_s := add_pos (Real.sqrt_pos.mpr hLBar) (Real.sqrt_pos.mpr hs0)
      dsimp [ζ, ξ]; rw [hζ_eq]
      calc
        ((1 + nagFreeMomentum LBar s) / 2 * (1 - m / LBar) + Real.sqrt (nagDiscriminant LBar s m)) *
            ((1 + β) / 2 * q - Real.sqrt (nagDiscriminant LBar s m)) =
          ((1 + β) / 2 * q) ^ 2 - Real.sqrt (nagDiscriminant LBar s m) ^ 2 := by dsimp [β, q]; ring
        _ = β * q := by
          rw [Real.sq_sqrt hΔ_nn, nagDiscriminant_eq hLBar hs0.le]
          dsimp [β, q]
          rw [one_add_nagFreeMomentum hLBar s, nagFreeMomentum_def]
          field_simp [hden_s.ne', hLBar.ne']
          nlinarith [Real.sq_sqrt hLBar.le, Real.sq_sqrt hs0.le]
    have hβ0 : 0 ≤ β := nagFreeMomentum_nonneg hsL
    have hξ_le_ζ : ξ ≤ ζ := by
      dsimp [ζ, ξ, β, q]; rw [hζ_eq]; linarith [Real.sqrt_nonneg (nagDiscriminant LBar s m)]
    have hξ_nn : 0 ≤ ξ := by
      by_contra hneg; push Not at hneg
      have : 0 < ζ := by linarith [mul_nonneg (by linarith : 0 ≤ 1 + β) hq_pos.le]
      nlinarith [mul_nonneg hβ0 hq_pos.le]
    have hζ_lt1 : ζ < 1 := by
      have hp1 : (1 - ζ) * (1 - ξ) = m / LBar := by
        calc (1 - ζ) * (1 - ξ) = 1 - (ζ + ξ) + ζ * ξ := by ring
          _ = m / LBar := by rw [hsum, hprod]; dsimp [q]; ring
      have hs1 : 0 < (1 - ζ) + (1 - ξ) := by
        nlinarith [nagFreeMomentum_lt_one LBar hs0, div_pos hm hLBar]
      by_contra hge; push Not at hge
      have : 1 - ξ < 0 := by nlinarith [div_pos hm hLBar]
      linarith
    have hβ_le_ξ : β ≤ ξ := by
      have hqb : (ζ - β) * (ξ - β) = β ^ 2 * (m / LBar) := by
        calc (ζ - β) * (ξ - β) = ζ * ξ - β * (ζ + ξ) + β ^ 2 := by ring
          _ = β ^ 2 * (m / LBar) := by rw [hprod, hsum]; dsimp [q]; ring
      have hsb : 0 < (ζ - β) + (ξ - β) := by
        have hden := add_pos (Real.sqrt_pos.mpr hLBar) (Real.sqrt_pos.mpr hs0)
        have h1mb : 1 - β = 2 * Real.sqrt s / (Real.sqrt LBar + Real.sqrt s) := by
          dsimp [β]; rw [nagFreeMomentum_def]; field_simp [hden.ne']; ring
        have h1pb := one_add_nagFreeMomentum hLBar s
        have heq_s : (ζ - β) + (ξ - β) = (1 - β) - (1 + nagFreeMomentum LBar s) * (m / LBar) := by
          calc (ζ - β) + (ξ - β) = (ζ + ξ) - 2 * β := by ring
            _ = (1 - β) - (1 + nagFreeMomentum LBar s) * (m / LBar) := by
              rw [hsum]; dsimp [β, q]; ring
        rw [heq_s, h1mb, h1pb]
        have hnum_gt : m / Real.sqrt LBar < Real.sqrt s :=
          (by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr hLBar)]
            nlinarith [Real.mul_self_sqrt hm.le, Real.sqrt_lt_sqrt hm.le hmL,
              Real.sqrt_pos.mpr hm] : m / Real.sqrt LBar < Real.sqrt m).trans_le
            (Real.sqrt_le_sqrt hms)
        rw [show 2 * Real.sqrt s / (Real.sqrt LBar + Real.sqrt s) -
            2 * Real.sqrt LBar / (Real.sqrt LBar + Real.sqrt s) * (m / LBar) =
            2 * (Real.sqrt s - m / Real.sqrt LBar) / (Real.sqrt LBar + Real.sqrt s) by
          field_simp [hden.ne', hLBar.ne', (Real.sqrt_pos.mpr hLBar).ne']
          nlinarith [Real.mul_self_sqrt hLBar.le]]
        exact div_pos (by linarith) hden
      have hqb_nn : 0 ≤ (ζ - β) * (ξ - β) := by rw [hqb]; positivity
      by_contra hlt_b; push Not at hlt_b; nlinarith
    exact ⟨ξ, hξ_nn, hξ_le_ζ, hζ_lt1, hβ_le_ξ, hsum, hprod⟩
  have hu1 : u 1 = (1 - (1 + nagFreeMomentum LBar (mEst 0)) * (m / LBar)) * u 0 := by
    dsimp [u]; simpa [hLam0] using eigenCoord_x_one hSym hgrad_eq LBar hy0 hy_step hx_step 0
  have hu_step : ∀ k : ℕ, 1 ≤ k →
      u (k + 1) = (1 + nagFreeMomentum LBar (mEst k)) * q * u k -
        nagFreeMomentum LBar (mEst k) * q * u (k - 1) := fun k hk ↦ by
    have h1 := congr_fun (modeState_succ_eq_companionMat hSym hgrad_eq LBar hy_step hx_step 0 hk) 1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [modeState_succ, companionMat_mulVec_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hLam0] at h1
    rw [Nat.add_sub_cancel]
    dsimp [u, q]; linarith
  have hlin : ∀ sgn : ℝ, 0 ≤ sgn * u 0 → ∀ k ≤ t, 0 ≤ sgn * u k ∧
      nagSpectralRadius LBar (mEst k) m * (sgn * u k) ≤ sgn * u (k + 1) ∧
      (m / LBar) * (∏ j ∈ Finset.Ico 1 (k + 1), nagSpectralRadius LBar (mEst j) m) *
        (sgn * u 0) ≤ sgn * u k - sgn * u (k + 1) := by
    intro sgn huv0 k hk
    induction k with
    | zero =>
      obtain ⟨ξ₀, _, _, _, hβ₀_le, hsum₀, _⟩ :=
        hroot_props (mEst 0) (hm_ge 0 (Nat.zero_le t)) hm0_le
      have hc0 : 1 - (1 + nagFreeMomentum LBar (mEst 0)) * (m / LBar) =
          nagSpectralRadius LBar (mEst 0) m + ξ₀ - nagFreeMomentum LBar (mEst 0) := by
        calc
          1 - (1 + nagFreeMomentum LBar (mEst 0)) * (m / LBar) =
              (1 + nagFreeMomentum LBar (mEst 0)) * q - nagFreeMomentum LBar (mEst 0) := by
            dsimp [q]; ring
          _ = nagSpectralRadius LBar (mEst 0) m + ξ₀ - nagFreeMomentum LBar (mEst 0) := by
            rw [hsum₀]
      refine ⟨huv0, ?_, ?_⟩
      · rw [hu1, hc0, show sgn * ((nagSpectralRadius LBar (mEst 0) m + ξ₀ -
            nagFreeMomentum LBar (mEst 0)) * u 0) =
          (nagSpectralRadius LBar (mEst 0) m + ξ₀ - nagFreeMomentum LBar (mEst 0)) *
            (sgn * u 0) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) huv0
      · simp only [Finset.Ico_self, Finset.prod_empty, mul_one]; rw [hu1]
        rw [show sgn * u 0 - sgn * ((1 - (1 + nagFreeMomentum LBar (mEst 0)) * (m / LBar)) * u 0) =
          (1 + nagFreeMomentum LBar (mEst 0)) * (m / LBar) * (sgn * u 0) by ring]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (div_nonneg hm.le hLBar.le)
          (by linarith [nagFreeMomentum_nonneg hm0_le])) huv0
    | succ k ih =>
      obtain ⟨huk_nn, hζk_le, hdiff_k⟩ := ih (Nat.le_of_succ_le hk)
      have hmk1_lo := hm_ge (k + 1) hk; have hmk_lo := hm_ge k (Nat.le_of_succ_le hk)
      have hmk1_hi := (hant (Nat.zero_le (k + 1))).trans hm0_le
      have hmk_hi := (hant (Nat.zero_le k)).trans hm0_le
      have hζ_mono := monotoneOn_nagSpectralRadius_snd hLBar hm.le hmL.le ⟨hmk1_lo, hmk1_hi⟩
        ⟨hmk_lo, hmk_hi⟩ (hant (Nat.le_succ k))
      obtain ⟨ξ₁, hξ₁_nn, hξ₁_le, hζ₁_lt1, _, hsum₁, hprod₁⟩ :=
        hroot_props (mEst (k + 1)) hmk1_lo hmk1_hi
      set ζ₁ := nagSpectralRadius LBar (mEst (k + 1)) m
      have hζ₁_nn := nagSpectralRadius_nonneg LBar (mEst (k + 1)) m
      have huk1_nn := (mul_nonneg (nagSpectralRadius_nonneg _ _ _) huk_nn).trans hζk_le
      have hgap_nn : 0 ≤ sgn * u (k + 1) - ζ₁ * (sgn * u k) := by
        linarith [mul_le_mul_of_nonneg_right hζ_mono huk_nn]
      have hstep_u := hu_step (k + 1) (by omega); simp only [Nat.add_sub_cancel] at hstep_u
      have hrec : sgn * u (k + 2) = (ζ₁ + ξ₁) * (sgn * u (k + 1)) - ζ₁ * ξ₁ * (sgn * u k) := by
        rw [hstep_u, ← hsum₁, ← hprod₁]; ring
      refine ⟨huk1_nn, ?_, ?_⟩
      · have hid : sgn * u (k + 2) - ζ₁ * (sgn * u (k + 1)) =
            ξ₁ * (sgn * u (k + 1) - ζ₁ * (sgn * u k)) := by rw [hrec]; ring
        linarith [hid, mul_nonneg hξ₁_nn hgap_nn]
      · have hid2 : (sgn * u (k + 1) - sgn * u (k + 2)) - ζ₁ * (sgn * u k - sgn * u (k + 1)) =
            (1 - ξ₁) * (sgn * u (k + 1) - ζ₁ * (sgn * u k)) := by rw [hrec]; ring
        have hξ₁_lt1 : ξ₁ < 1 := hξ₁_le.trans_lt hζ₁_lt1
        have hstep_ge : ζ₁ * (sgn * u k - sgn * u (k + 1)) ≤ sgn * u (k + 1) - sgn * u (k + 2) := by
          linarith [hid2, mul_nonneg (sub_nonneg.mpr hξ₁_lt1.le) hgap_nn]
        have hmul_ih := (mul_le_mul_of_nonneg_left hdiff_k hζ₁_nn).trans hstep_ge
        rw [show Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
        linarith [show ζ₁ * (m / LBar *
            (∏ j ∈ Finset.Ico 1 (k + 1), nagSpectralRadius LBar (mEst j) m) * (sgn * u 0)) =
          m / LBar * (ζ₁ * ∏ j ∈ Finset.Ico 1 (k + 1), nagSpectralRadius LBar (mEst j) m) *
            (sgn * u 0) by ring]
  rcases le_or_gt 0 (u 0) with hu0_nn | hu0_neg
  · have h := (hlin 1 (by linarith) t le_rfl).2.2; simp only [one_mul] at h
    have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (div_nonneg hm.le hLBar.le)
      (Finset.prod_nonneg fun _ _ ↦ nagSpectralRadius_nonneg _ _ _)) hu0_nn) h 2
    rw [mul_pow, mul_pow, ← Finset.prod_pow,
      show (u t - u (t + 1)) ^ 2 = (u (t + 1) - u t) ^ 2 by ring] at hsq
    exact hsq
  · have h := (hlin (-1) (by linarith) t le_rfl).2.2
    have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (div_nonneg hm.le hLBar.le)
      (Finset.prod_nonneg fun _ _ ↦ nagSpectralRadius_nonneg _ _ _)) (by linarith)) h 2
    rw [mul_pow, mul_pow, ← Finset.prod_pow, show (-1 * u 0) ^ 2 = u 0 ^ 2 by ring,
      show (-1 * u t - -1 * u (t + 1)) ^ 2 = (u (t + 1) - u t) ^ 2 by ring] at hsq
    exact hsq

end

end Papers.arxiv_2506_13033
