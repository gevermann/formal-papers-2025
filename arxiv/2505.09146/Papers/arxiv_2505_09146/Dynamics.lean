module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Antesh Upadhyay, Sang Bin Moon, and Abolfazl Hashemi, "Optimization via First-Order Switching
   Methods: Skew-Symmetric Dynamics and Optimistic Discretization", arXiv:2505.09146 (2025-05-14),
   https://arxiv.org/abs/2505.09146. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2505_09146.Defs

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous-Time Sigmoid Switching Dynamics and Jacobian Skew-Symmetry

Continuity, local Cauchy–Peano existence, global Lipschitzness, global Picard–Lindelöf existence
and uniqueness, and Jacobian skew-symmetry for the sigmoid-smoothed continuous-time switching ODE
`w' = -switchingField (scaledSigmoid β) eps f g w`.

## Main declarations

* `Papers.arxiv_2505_09146.continuous_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.continuous_neg_switchingField_scaledSigmoid`: global continuity of the
  sigmoid-blended switching vector field and its negation.
* `Papers.arxiv_2505_09146.sigmoidODE_exists_local_sol`: local Cauchy–Peano integral-curve
  existence on any proper real inner product space under continuity of `g`, `∇ f`, and `∇ g`.
* `Papers.arxiv_2505_09146.lipschitzWith_switchingField_scaledSigmoid`: global
  `(L + (β / 2) * G ^ 2)`-Lipschitzness of `switchingField (scaledSigmoid β) eps f g` for
  `G`-Lipschitz, `L`-smooth potentials `f, g` with `0 ≤ β`.
* `Papers.arxiv_2505_09146.sigmoidODE_existsUnique_global_sol`: global Picard–Lindelöf existence
  and uniqueness on `ℝ` for every initial condition `w₀` under `G`-Lipschitzness and
  `L`-smoothness.
* `Papers.arxiv_2505_09146.hasFDerivAt_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.fderiv_switchingField_scaledSigmoid`: exact coordinate-free Jacobian
  formula `Hf + σ_β(g w - eps) • (Hg - Hf) + σ'_β(g w - eps) • rankOne ℝ (∇ g w - ∇ f w) (∇ g w)`.
* `Papers.arxiv_2505_09146.isSymmetric_rankOne_iff_not_linearIndependent`,
  `Papers.arxiv_2505_09146.isSymmetric_rankOne_sub_self_iff`: symmetry characterization of
  rank-one outer products in real inner product spaces via linear dependence.
* `Papers.arxiv_2505_09146.not_isSymmetric_fderiv_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.not_isSymmetric_fderiv_switchingField_scaledSigmoid_of_contDiffAt`:
  operator-level skew-symmetry (non-symmetry) of the Jacobian whenever `0 < β` and `∇ g w`, `∇ f w`
  are linearly independent.
* `Papers.arxiv_2505_09146.jacobianMatrix`, `Papers.arxiv_2505_09146.jacobianMatrix_def`,
  `Papers.arxiv_2505_09146.toEuclideanCLM_jacobianMatrix`,
  `Papers.arxiv_2505_09146.isSymm_jacobianMatrix_iff`,
  `Papers.arxiv_2505_09146.jacobianMatrix_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.not_isSymm_jacobianMatrix_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.not_isSymm_jacobianMatrix_switchingField_scaledSigmoid_of_contDiffAt`:
  finite-dimensional `Matrix (Fin d) (Fin d) ℝ` Jacobian bridge on `EuclideanSpace ℝ (Fin d)`
  with explicit `Matrix.vecMulVec` outer-product formula and matrix non-symmetry.
* `Papers.arxiv_2505_09146.dynamics_fin2_witness`: concrete `C^2` convex `1`-Lipschitz
  `1`-smooth witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating local Peano existence,
  global Lipschitzness, global Picard–Lindelöf existence/uniqueness, linear independence of
  gradients, and matrix Jacobian non-symmetry.

## Source correspondence

From `main.tex`, Section `\label{sec:sgm-dynamics}`:

* `\label{eq:approxODE}` (continuity and Carathéodory/Cauchy–Peano local existence):
  `Papers.arxiv_2505_09146.continuous_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.continuous_neg_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.sigmoidODE_exists_local_sol`.
* `\label{eq:approxODE}` (global Lipschitzness and Picard–Lindelöf uniqueness):
  `Papers.arxiv_2505_09146.lipschitzWith_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.sigmoidODE_existsUnique_global_sol`.
* `\label{propositionh:jacobian}`:
  `Papers.arxiv_2505_09146.hasFDerivAt_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.fderiv_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.isSymmetric_rankOne_iff_not_linearIndependent`,
  `Papers.arxiv_2505_09146.isSymmetric_rankOne_sub_self_iff`,
  `Papers.arxiv_2505_09146.not_isSymmetric_fderiv_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.not_isSymmetric_fderiv_switchingField_scaledSigmoid_of_contDiffAt`,
  `Papers.arxiv_2505_09146.jacobianMatrix`,
  `Papers.arxiv_2505_09146.jacobianMatrix_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.not_isSymm_jacobianMatrix_switchingField_scaledSigmoid`,
  `Papers.arxiv_2505_09146.not_isSymm_jacobianMatrix_switchingField_scaledSigmoid_of_contDiffAt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2505_09146

/-! ### Continuity, Cauchy–Peano local existence, and Picard–Lindelöf global existence -/

section ContinuousAndODE

/-- Continuity of the sigmoid-blended switching vector field on a real Hilbert space when `g`,
`∇ f`, and `∇ g` are continuous. -/
theorem continuous_switchingField_scaledSigmoid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β eps : ℝ} {f g : H → ℝ}
    (hg : Continuous g) (hgrad_f : Continuous (∇ f)) (hgrad_g : Continuous (∇ g)) :
    Continuous (switchingField (scaledSigmoid β) eps f g) := by
  have hsig : Continuous (scaledSigmoid β) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_scaledSigmoid β x).continuousAt
  have hσ : Continuous (fun w ↦ scaledSigmoid β (g w - eps)) :=
    hsig.comp (hg.sub continuous_const)
  rw [switchingField_def]
  exact (hσ.smul hgrad_g).add ((continuous_const.sub hσ).smul hgrad_f)

/-- Continuity of the negated sigmoid-blended switching vector field `-switchingField ...` on a
real Hilbert space when `g`, `∇ f`, and `∇ g` are continuous. -/
theorem continuous_neg_switchingField_scaledSigmoid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β eps : ℝ} {f g : H → ℝ}
    (hg : Continuous g) (hgrad_f : Continuous (∇ f)) (hgrad_g : Continuous (∇ g)) :
    Continuous (fun w ↦ -switchingField (scaledSigmoid β) eps f g w) :=
  (continuous_switchingField_scaledSigmoid hg hgrad_f hgrad_g).neg

/-- Local Cauchy–Peano existence for the sigmoid-smoothed switching ODE
`w' = -switchingField (scaledSigmoid β) eps f g w` on any proper real inner product space
(in particular every finite-dimensional Euclidean space) whenever `g`, `∇ f`, and `∇ g` are
continuous. -/
theorem sigmoidODE_exists_local_sol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [ProperSpace H] {β eps : ℝ} {f g : H → ℝ}
    (hg : Continuous g) (hgrad_f : Continuous (∇ f)) (hgrad_g : Continuous (∇ g))
    (w₀ : H) (t₀ : ℝ) :
    ∃ α : ℝ → H, Continuous α ∧ α t₀ = w₀ ∧
      IsIntegralCurveAt α (fun _ w ↦ -switchingField (scaledSigmoid β) eps f g w) t₀ :=
  ODE.exists_isIntegralCurveAt_of_continuousAt Filter.univ_mem
    (continuous_neg_switchingField_scaledSigmoid hg hgrad_f hgrad_g).continuousOn t₀

/-- Global Lipschitz continuity of `switchingField (scaledSigmoid β) eps f g` with explicit
constant `L + (β / 2) * G ^ 2` when `0 ≤ β`, `0 ≤ G`, and `f, g` are globally `G`-Lipschitz and
`L`-smooth on a real Hilbert space. -/
theorem lipschitzWith_switchingField_scaledSigmoid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β eps G L : ℝ} {f g : H → ℝ}
    (hβ : 0 ≤ β) (hG : 0 ≤ G)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g)) :
    LipschitzWith (Real.toNNReal (L + (β / 2) * G ^ 2))
      (switchingField (scaledSigmoid β) eps f g) := by
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_smooth.hasFDerivAt z).differentiableAt
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_smooth.hasFDerivAt z).differentiableAt
  have hf_grad_le : ∀ z : H, ‖∇ f z‖ ≤ G :=
    (lipschitzWith_iff_norm_gradient_le hf_diff hG).mp hf_lip
  have hg_grad_le : ∀ z : H, ‖∇ g z‖ ≤ G :=
    (lipschitzWith_iff_norm_gradient_le hg_diff hG).mp hg_lip
  have hK_nonneg : 0 ≤ L + (β / 2) * G ^ 2 := by
    have hL : 0 ≤ L := hf_smooth.nonneg
    positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK_nonneg,
    switchingField_apply, switchingField_apply]
  set sx : ℝ := scaledSigmoid β (g x - eps)
  set sy : ℝ := scaledSigmoid β (g y - eps)
  have hsx0 : 0 ≤ sx := scaledSigmoid_nonneg β _
  have hsx1 : 0 ≤ 1 - sx := (one_sub_scaledSigmoid_pos β _).le
  have hsplit :
      (sx • ∇ g x + (1 - sx) • ∇ f x) - (sy • ∇ g y + (1 - sy) • ∇ f y) =
        sx • (∇ g x - ∇ g y) + (1 - sx) • (∇ f x - ∇ f y) + (sx - sy) • (∇ g y - ∇ f y) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [hsplit]
  have hterm1 : ‖sx • (∇ g x - ∇ g y)‖ ≤ sx * (L * ‖x - y‖) := by
    rw [norm_smul, Real.norm_of_nonneg hsx0]
    exact mul_le_mul_of_nonneg_left (hg_smooth.lipschitz x y) hsx0
  have hterm2 : ‖(1 - sx) • (∇ f x - ∇ f y)‖ ≤ (1 - sx) * (L * ‖x - y‖) := by
    rw [norm_smul, Real.norm_of_nonneg hsx1]
    exact mul_le_mul_of_nonneg_left (hf_smooth.lipschitz x y) hsx1
  have hsig_diff : |sx - sy| ≤ (β / 4) * G * ‖x - y‖ := by
    have h1 := (lipschitzWith_scaledSigmoid hβ).dist_le_mul (g x - eps) (g y - eps)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (β / 4) (by positivity),
      sub_sub_sub_cancel_right] at h1
    have h2 := hg_lip.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hG] at h2
    calc
      |sx - sy| ≤ β / 4 * |g x - g y| := h1
      _ ≤ β / 4 * (G * ‖x - y‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (β / 4) * G * ‖x - y‖ := by ring
  have hgrad_diff : ‖∇ g y - ∇ f y‖ ≤ 2 * G := by
    calc
      ‖∇ g y - ∇ f y‖ ≤ ‖∇ g y‖ + ‖∇ f y‖ := norm_sub_le _ _
      _ ≤ G + G := add_le_add (hg_grad_le y) (hf_grad_le y)
      _ = 2 * G := by ring
  have hterm3 : ‖(sx - sy) • (∇ g y - ∇ f y)‖ ≤ (β / 2) * G ^ 2 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |sx - sy| * ‖∇ g y - ∇ f y‖
          ≤ ((β / 4) * G * ‖x - y‖) * (2 * G) :=
            mul_le_mul hsig_diff hgrad_diff (norm_nonneg _) (by positivity)
      _ = (β / 2) * G ^ 2 * ‖x - y‖ := by ring
  calc
    ‖sx • (∇ g x - ∇ g y) + (1 - sx) • (∇ f x - ∇ f y) + (sx - sy) • (∇ g y - ∇ f y)‖
        ≤ ‖sx • (∇ g x - ∇ g y) + (1 - sx) • (∇ f x - ∇ f y)‖ +
            ‖(sx - sy) • (∇ g y - ∇ f y)‖ := norm_add_le _ _
    _ ≤ ‖sx • (∇ g x - ∇ g y)‖ + ‖(1 - sx) • (∇ f x - ∇ f y)‖ +
          ‖(sx - sy) • (∇ g y - ∇ f y)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ sx * (L * ‖x - y‖) + (1 - sx) * (L * ‖x - y‖) + (β / 2) * G ^ 2 * ‖x - y‖ := by
          gcongr
    _ = (L + (β / 2) * G ^ 2) * ‖x - y‖ := by ring

/-- Global Picard–Lindelöf existence and uniqueness on `ℝ` for the sigmoid-smoothed switching ODE
`w' = -switchingField (scaledSigmoid β) eps f g w` starting from any `w₀` in a real Hilbert space,
when `0 ≤ β`, `0 ≤ G`, and `f, g` are globally `G`-Lipschitz and `L`-smooth. -/
theorem sigmoidODE_existsUnique_global_sol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β eps G L : ℝ} {f g : H → ℝ}
    (hβ : 0 ≤ β) (hG : 0 ≤ G)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hg_smooth : TauCeti.HasLipschitzGrad L g (∇ g)) (w₀ : H) :
    ∃! γ : ℝ → H, γ 0 = w₀ ∧
      ∀ t : ℝ, HasDerivAt γ (-switchingField (scaledSigmoid β) eps f g (γ t)) t := by
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_smooth.hasFDerivAt z).differentiableAt
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_smooth.hasFDerivAt z).differentiableAt
  have hf_grad_le : ∀ z : H, ‖∇ f z‖ ≤ G :=
    (lipschitzWith_iff_norm_gradient_le hf_diff hG).mp hf_lip
  have hg_grad_le : ∀ z : H, ‖∇ g z‖ ≤ G :=
    (lipschitzWith_iff_norm_gradient_le hg_diff hG).mp hg_lip
  have hlip : LipschitzWith (Real.toNNReal (L + (β / 2) * G ^ 2))
      (fun w ↦ -switchingField (scaledSigmoid β) eps f g w) :=
    (lipschitzWith_switchingField_scaledSigmoid hβ hG hf_lip hg_lip hf_smooth hg_smooth).neg
  refine ODE.existsUnique_globalSolution_of_locallyLipschitz_bounded
    (fun x ↦ ⟨1, zero_lt_one, _, hlip.lipschitzOnWith⟩)
    ⟨G, hG, fun x ↦ ?_⟩ w₀
  rw [norm_neg]
  exact norm_switchingField_le (scaledSigmoid_nonneg β _) (scaledSigmoid_le_one β _)
    (hf_grad_le x) (hg_grad_le x)

end ContinuousAndODE

/-! ### Jacobian formula and operator skew-symmetry -/

section JacobianOperator

/-- Exact Fréchet derivative (Jacobian) of `switchingField (scaledSigmoid β) eps f g` at `w`:
`Hf + scaledSigmoid β (g w - eps) • (Hg - Hf) +`
`deriv (scaledSigmoid β) (g w - eps) • rankOne ℝ (∇ g w - ∇ f w) (∇ g w)`. -/
theorem hasFDerivAt_switchingField_scaledSigmoid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β eps : ℝ} {f g : H → ℝ} {w : H}
    {Hf Hg : H →L[ℝ] H}
    (hg : DifferentiableAt ℝ g w)
    (hf2 : HasFDerivAt (∇ f) Hf w) (hg2 : HasFDerivAt (∇ g) Hg w) :
    HasFDerivAt (switchingField (scaledSigmoid β) eps f g)
      (Hf + scaledSigmoid β (g w - eps) • (Hg - Hf) +
        deriv (scaledSigmoid β) (g w - eps) •
          InnerProductSpace.rankOne ℝ (∇ g w - ∇ f w) (∇ g w)) w := by
  have hg_fderiv : HasFDerivAt g (innerSL ℝ (∇ g w)) w :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hg.hasGradientAt
  have hsub_g : HasFDerivAt (fun x : H ↦ g x - eps) (innerSL ℝ (∇ g w)) w :=
    hg_fderiv.sub_const eps
  have hsig_deriv : HasDerivAt (scaledSigmoid β) (deriv (scaledSigmoid β) (g w - eps))
      (g w - eps) := by
    rw [deriv_scaledSigmoid]
    exact hasDerivAt_scaledSigmoid β (g w - eps)
  have hσ : HasFDerivAt (fun x : H ↦ scaledSigmoid β (g x - eps))
      (deriv (scaledSigmoid β) (g w - eps) • innerSL ℝ (∇ g w)) w := by
    change HasFDerivAt (scaledSigmoid β ∘ fun x : H ↦ g x - eps) _ w
    exact hsig_deriv.comp_hasFDerivAt w hsub_g
  have hdiff_grad : HasFDerivAt (fun x : H ↦ ∇ g x - ∇ f x) (Hg - Hf) w := hg2.sub hf2
  have hprod : HasFDerivAt (fun x : H ↦ scaledSigmoid β (g x - eps) • (∇ g x - ∇ f x))
      (scaledSigmoid β (g w - eps) • (Hg - Hf) +
        (deriv (scaledSigmoid β) (g w - eps) • innerSL ℝ (∇ g w)).smulRight (∇ g w - ∇ f w)) w :=
    hσ.smul hdiff_grad
  have hsum : HasFDerivAt
      (fun x : H ↦ ∇ f x + scaledSigmoid β (g x - eps) • (∇ g x - ∇ f x))
      (Hf + (scaledSigmoid β (g w - eps) • (Hg - Hf) +
        (deriv (scaledSigmoid β) (g w - eps) • innerSL ℝ (∇ g w)).smulRight (∇ g w - ∇ f w))) w :=
    hf2.add hprod
  have hfun : switchingField (scaledSigmoid β) eps f g =
      fun x : H ↦ ∇ f x + scaledSigmoid β (g x - eps) • (∇ g x - ∇ f x) := by
    funext x
    rw [switchingField_apply, smul_sub, sub_smul, one_smul]
    abel
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    InnerProductSpace.rankOne_apply, smul_eq_mul, mul_smul]
  abel

/-- Explicit Fréchet derivative formula `fderiv ℝ (switchingField (scaledSigmoid β) eps f g) w`. -/
theorem fderiv_switchingField_scaledSigmoid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β eps : ℝ} {f g : H → ℝ} {w : H}
    {Hf Hg : H →L[ℝ] H}
    (hg : DifferentiableAt ℝ g w)
    (hf2 : HasFDerivAt (∇ f) Hf w) (hg2 : HasFDerivAt (∇ g) Hg w) :
    fderiv ℝ (switchingField (scaledSigmoid β) eps f g) w =
      Hf + scaledSigmoid β (g w - eps) • (Hg - Hf) +
        deriv (scaledSigmoid β) (g w - eps) •
          InnerProductSpace.rankOne ℝ (∇ g w - ∇ f w) (∇ g w) :=
  (hasFDerivAt_switchingField_scaledSigmoid hg hf2 hg2).fderiv

/-- In any real inner product space, the rank-one outer product `InnerProductSpace.rankOne ℝ a b`
is a symmetric operator if and only if `a` and `b` are linearly dependent. -/
theorem isSymmetric_rankOne_iff_not_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    ((InnerProductSpace.rankOne ℝ a b : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric ↔
      ¬ LinearIndependent ℝ ![a, b] := by
  have hsym_iff_eq :
      ((InnerProductSpace.rankOne ℝ a b : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric ↔
        InnerProductSpace.rankOne ℝ a b = InnerProductSpace.rankOne ℝ b a := by
    constructor
    · intro hsym
      ext x
      refine ext_inner_right ℝ fun y ↦ ?_
      have h := hsym x y
      simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        real_inner_smul_left, real_inner_smul_right] at h ⊢
      rw [h, real_inner_comm x a, mul_comm]
    · intro heq x y
      have h := congrArg (fun T : H →L[ℝ] H ↦ ⟪T x, y⟫_ℝ) heq
      simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        real_inner_smul_left, real_inner_smul_right] at h ⊢
      rw [h, real_inner_comm a x, real_inner_comm y b, mul_comm]
  rw [hsym_iff_eq, linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, not_and_or, not_ne_iff, not_forall]
  constructor
  · intro heq
    by_cases hb : b = 0
    · exact Or.inl hb
    · by_cases ha : a = 0
      · exact Or.inr ⟨0, by simp [ha]⟩
      · obtain ⟨α, _, _, _, ha_eq, _⟩ := InnerProductSpace.exists_of_rankOne_eq_rankOne ha hb heq
        exact Or.inr ⟨α, ha_eq.symm⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · simp
    · ext x
      simp only [InnerProductSpace.rankOne_apply, real_inner_smul_left, smul_smul, mul_comm]

/-- In any real inner product space, the shifted rank-one operator
`InnerProductSpace.rankOne ℝ (a - b) a` is symmetric if and only if `a` and `b` are linearly
dependent. -/
theorem isSymmetric_rankOne_sub_self_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    ((InnerProductSpace.rankOne ℝ (a - b) a : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric ↔
      ¬ LinearIndependent ℝ ![a, b] := by
  have hswap : ∀ u v : H, LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![v, u] := by
    intro u v h
    have hcomp := h.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective
    convert hcomp using 1
    ext i
    fin_cases i <;> rfl
  have hlin_swap : LinearIndependent ℝ ![a, b] ↔ LinearIndependent ℝ ![b, a] :=
    ⟨hswap a b, hswap b a⟩
  have hdecomp :
      ((InnerProductSpace.rankOne ℝ (a - b) a : H →L[ℝ] H) : H →ₗ[ℝ] H) =
        ((InnerProductSpace.rankOne ℝ a a : H →L[ℝ] H) : H →ₗ[ℝ] H) -
          ((InnerProductSpace.rankOne ℝ b a : H →L[ℝ] H) : H →ₗ[ℝ] H) := by
    ext x
    simp
  rw [hdecomp, hlin_swap, ← isSymmetric_rankOne_iff_not_linearIndependent b a]
  have haa : ((InnerProductSpace.rankOne ℝ a a : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
    InnerProductSpace.isSymmetric_rankOne_self a
  constructor
  · intro hsub
    have heq :
        ((InnerProductSpace.rankOne ℝ b a : H →L[ℝ] H) : H →ₗ[ℝ] H) =
          ((InnerProductSpace.rankOne ℝ a a : H →L[ℝ] H) : H →ₗ[ℝ] H) -
            (((InnerProductSpace.rankOne ℝ a a : H →L[ℝ] H) : H →ₗ[ℝ] H) -
              ((InnerProductSpace.rankOne ℝ b a : H →L[ℝ] H) : H →ₗ[ℝ] H)) := by abel
    rw [heq]
    exact haa.sub hsub
  · intro hba
    exact haa.sub hba

/-- Operator-level Jacobian non-symmetry (existence of a nonzero skew-symmetric component) for the
sigmoid-smoothed switching vector field when `0 < β`, `f` and `g` are differentiable near `w` with
second derivatives `Hf` and `Hg` at `w`, and `∇ g w`, `∇ f w` are linearly independent. -/
theorem not_isSymmetric_fderiv_switchingField_scaledSigmoid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β eps : ℝ} {f g : H → ℝ} {w : H}
    {Hf Hg : H →L[ℝ] H}
    (hβ : 0 < β)
    (hf_diff : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ f y)
    (hg_diff : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ g y)
    (hf2 : HasFDerivAt (∇ f) Hf w) (hg2 : HasFDerivAt (∇ g) Hg w)
    (hli : LinearIndependent ℝ ![∇ g w, ∇ f w]) :
    ¬ (fderiv ℝ (switchingField (scaledSigmoid β) eps f g) w : H →ₗ[ℝ] H).IsSymmetric := by
  rw [fderiv_switchingField_scaledSigmoid hg_diff.self_of_nhds hf2 hg2]
  intro hsym
  have hHf : (Hf : H →ₗ[ℝ] H).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hf_diff hf2
  have hHg : (Hg : H →ₗ[ℝ] H).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hg_diff hg2
  set S : H →L[ℝ] H := Hf + scaledSigmoid β (g w - eps) • (Hg - Hf)
  set c : ℝ := deriv (scaledSigmoid β) (g w - eps)
  set R : H →L[ℝ] H := InnerProductSpace.rankOne ℝ (∇ g w - ∇ f w) (∇ g w)
  have hS : (S : H →ₗ[ℝ] H).IsSymmetric :=
    hHf.add ((hHg.sub hHf).smul (conj_trivial _))
  have hc_pos : 0 < c := deriv_scaledSigmoid_pos hβ (g w - eps)
  have hcR : ((c • R : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := by
    have heq : ((c • R : H →L[ℝ] H) : H →ₗ[ℝ] H) =
        ((S + c • R : H →L[ℝ] H) : H →ₗ[ℝ] H) - (S : H →ₗ[ℝ] H) := by
      ext x
      simp
    rw [heq]
    exact hsym.sub hS
  have hR : (R : H →ₗ[ℝ] H).IsSymmetric := by
    have hinv : (R : H →ₗ[ℝ] H) = c⁻¹ • ((c • R : H →L[ℝ] H) : H →ₗ[ℝ] H) := by
      ext x
      simp [inv_smul_smul₀ hc_pos.ne']
    rw [hinv]
    exact hcR.smul (conj_trivial _)
  exact (isSymmetric_rankOne_sub_self_iff (∇ g w) (∇ f w)).mp hR hli

/-- `C^2` corollary of `not_isSymmetric_fderiv_switchingField_scaledSigmoid`: if `0 < β`,
`f` and `g` are `C^2` at `w`, and `∇ g w`, `∇ f w` are linearly independent, then the Fréchet
derivative of `switchingField (scaledSigmoid β) eps f g` at `w` is not symmetric. -/
theorem not_isSymmetric_fderiv_switchingField_scaledSigmoid_of_contDiffAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {β eps : ℝ}
    {f g : H → ℝ} {w : H} (hβ : 0 < β)
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w)
    (hli : LinearIndependent ℝ ![∇ g w, ∇ f w]) :
    ¬ (fderiv ℝ (switchingField (scaledSigmoid β) eps f g) w : H →ₗ[ℝ] H).IsSymmetric := by
  have hf_diff : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hg_diff : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hf2 : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) w) w :=
    ((hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hg2 : HasFDerivAt (∇ g) (fderiv ℝ (∇ g) w) w :=
    ((hg.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  exact not_isSymmetric_fderiv_switchingField_scaledSigmoid hβ hf_diff hg_diff hf2 hg2 hli

end JacobianOperator

/-! ### Finite-dimensional matrix Jacobian bridge on `EuclideanSpace ℝ (Fin d)` -/

section JacobianMatrix

/-- Matrix representation of the Fréchet derivative `fderiv ℝ F w` in the standard orthonormal
basis of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def jacobianMatrix {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ F w)

/-- Definitional equation for `Papers.arxiv_2505_09146.jacobianMatrix`. -/
theorem jacobianMatrix_def {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix F w = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ F w) :=
  rfl

/-- Applying `Matrix.toEuclideanCLM` to `jacobianMatrix F w` recovers `fderiv ℝ F w`. -/
@[simp, grind =]
theorem toEuclideanCLM_jacobianMatrix {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F w) = fderiv ℝ F w :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ F w)

/-- Symmetry of the Jacobian matrix `jacobianMatrix F w` is equivalent to operator symmetry of
`fderiv ℝ F w` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isSymm_jacobianMatrix_iff {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix F w).IsSymm ↔
      (fderiv ℝ F w : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := by
  have hlin : (jacobianMatrix F w).toEuclideanLin =
      (fderiv ℝ F w : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), toEuclideanCLM_jacobianMatrix]
  rw [← hlin, Matrix.isSymmetric_toEuclideanLin_iff, Matrix.isHermitian_iff_isSymm]

private lemma symm_toEuclideanCLM_rankOne {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (InnerProductSpace.rankOne ℝ x y) =
      Matrix.vecMulVec x.ofLp y.ofLp := by
  apply Matrix.toEuclideanLin.injective
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ),
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]
  have h := InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := ℝ) x y
  have h2 := congrArg Matrix.toEuclideanLin h
  rw [LinearEquiv.apply_symm_apply] at h2
  simpa only [star_trivial] using h2

/-- Explicit matrix Jacobian formula for `switchingField (scaledSigmoid β) eps f g` on
`EuclideanSpace ℝ (Fin d)`, expressing the rank-one outer product as
`Matrix.vecMulVec (∇ g w - ∇ f w).ofLp (∇ g w).ofLp`. -/
theorem jacobianMatrix_switchingField_scaledSigmoid {d : ℕ} {β eps : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g w) (hf2 : DifferentiableAt ℝ (∇ f) w)
    (hg2 : DifferentiableAt ℝ (∇ g) w) :
    jacobianMatrix (switchingField (scaledSigmoid β) eps f g) w =
      jacobianMatrix (∇ f) w +
        scaledSigmoid β (g w - eps) • (jacobianMatrix (∇ g) w - jacobianMatrix (∇ f) w) +
        deriv (scaledSigmoid β) (g w - eps) •
          Matrix.vecMulVec (∇ g w - ∇ f w).ofLp (∇ g w).ofLp := by
  rw [jacobianMatrix_def,
    fderiv_switchingField_scaledSigmoid hg hf2.hasFDerivAt hg2.hasFDerivAt,
    map_add, map_add, map_smul, map_sub, map_smul, symm_toEuclideanCLM_rankOne,
    ← jacobianMatrix_def, ← jacobianMatrix_def]

/-- Matrix-level Jacobian non-symmetry (nonzero skew-symmetric component) on
`EuclideanSpace ℝ (Fin d)` when `0 < β`, `f` and `g` are differentiable near `w` with
differentiable gradients at `w`, and `∇ g w`, `∇ f w` are linearly independent. -/
theorem not_isSymm_jacobianMatrix_switchingField_scaledSigmoid {d : ℕ} {β eps : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β)
    (hf_diff : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ f y)
    (hg_diff : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ g y)
    (hf2 : DifferentiableAt ℝ (∇ f) w) (hg2 : DifferentiableAt ℝ (∇ g) w)
    (hli : LinearIndependent ℝ ![∇ g w, ∇ f w]) :
    ¬ (jacobianMatrix (switchingField (scaledSigmoid β) eps f g) w).IsSymm := by
  rw [isSymm_jacobianMatrix_iff]
  exact not_isSymmetric_fderiv_switchingField_scaledSigmoid hβ hf_diff hg_diff
    hf2.hasFDerivAt hg2.hasFDerivAt hli

/-- `C^2` matrix-level Jacobian non-symmetry on `EuclideanSpace ℝ (Fin d)` when `0 < β`, `f` and
`g` are `C^2` at `w`, and `∇ g w`, `∇ f w` are linearly independent. -/
theorem not_isSymm_jacobianMatrix_switchingField_scaledSigmoid_of_contDiffAt {d : ℕ} {β eps : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w)
    (hli : LinearIndependent ℝ ![∇ g w, ∇ f w]) :
    ¬ (jacobianMatrix (switchingField (scaledSigmoid β) eps f g) w).IsSymm := by
  rw [isSymm_jacobianMatrix_iff]
  exact not_isSymmetric_fderiv_switchingField_scaledSigmoid_of_contDiffAt hβ hf hg hli

end JacobianMatrix

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` witness -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with pseudo-Huber objective
`f w = Real.sqrt (1 + ‖w‖ ^ 2)` and linear constraint `g w = ⟪e₁, w⟫_ℝ` evaluated at `w = e₀`:
both functions are convex, `C^2`, `1`-Lipschitz, and `1`-smooth, have linearly independent
gradients at `e₀`, produce a non-symmetric Jacobian matrix (nonzero skew-symmetric part), and
satisfy both local Cauchy–Peano existence and global Picard–Lindelöf existence/uniqueness. -/
theorem dynamics_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then (1 : ℝ) else 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt (1 + ‖w‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ⟪e₁, w⟫_ℝ
    ConvexOn ℝ Set.univ f ∧
      ConvexOn ℝ Set.univ g ∧
      ContDiff ℝ 2 f ∧
      ContDiff ℝ 2 g ∧
      LipschitzWith (Real.toNNReal 1) f ∧
      LipschitzWith (Real.toNNReal 1) g ∧
      TauCeti.HasLipschitzGrad 1 f (∇ f) ∧
      TauCeti.HasLipschitzGrad 1 g (∇ g) ∧
      LinearIndependent ℝ ![∇ g e₀, ∇ f e₀] ∧
      ¬ (jacobianMatrix (switchingField (scaledSigmoid 1) 0 f g) e₀).IsSymm ∧
      (∃ α : ℝ → EuclideanSpace ℝ (Fin 2), Continuous α ∧ α 0 = e₀ ∧
        IsIntegralCurveAt α (fun _ w ↦ -switchingField (scaledSigmoid 1) 0 f g w) 0) ∧
      LipschitzWith (Real.toNNReal (1 + (1 / 2 : ℝ) * 1 ^ 2))
        (switchingField (scaledSigmoid 1) 0 f g) ∧
      (∃! γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = e₀ ∧
        ∀ t : ℝ, HasDerivAt γ (-switchingField (scaledSigmoid 1) 0 f g (γ t)) t) := by
  intro e₀ e₁ f g
  have he₁_sq : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₁]
  have he₁_norm : ‖e₁‖ = 1 := by nlinarith [norm_nonneg e₁]
  have hinner_pos : ∀ w : EuclideanSpace ℝ (Fin 2), 0 < 1 + ‖w‖ ^ 2 := fun w ↦ by positivity
  have hsqrt_ge_one : ∀ w : EuclideanSpace ℝ (Fin 2), 1 ≤ f w := fun w ↦ by
    dsimp only [f]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖w‖])
  have hsqrt_pos : ∀ w : EuclideanSpace ℝ (Fin 2), 0 < f w := fun w ↦
    lt_of_lt_of_le zero_lt_one (hsqrt_ge_one w)
  have hsqrt_sq : ∀ w : EuclideanSpace ℝ (Fin 2), f w ^ 2 = 1 + ‖w‖ ^ 2 := fun w ↦
    Real.sq_sqrt (hinner_pos w).le
  have hf_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (innerSL ℝ ((f w)⁻¹ • w)) w := by
    intro w
    have hq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖x‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ w) w := by
      have hsq := hasFDerivAt_half_norm_sq w
      have h2 := hsq.const_mul (2 : ℝ)
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖x‖ ^ 2) =
          fun x ↦ (1 : ℝ) + (2 : ℝ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
        funext x
        ring
      rw [hfun]
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) w).add h2 |>.congr_fderiv (by
        ext v
        simp)
    have hcomp := (Real.hasDerivAt_sqrt (hinner_pos w).ne').comp_hasFDerivAt w hq
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul, f]
    have hne : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := (hsqrt_pos w).ne'
    field_simp
  have hf_grad : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ f w = (f w)⁻¹ • w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf_fderiv w)).gradient
  have hg_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2), HasFDerivAt g (innerSL ℝ e₁) w := fun w ↦
    (innerSL ℝ e₁).hasFDerivAt
  have hg_grad : ∀ w : EuclideanSpace ℝ (Fin 2), ∇ g w = e₁ := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hg_fderiv w)).gradient
  have hcs_prod : ∀ x y : EuclideanSpace ℝ (Fin 2), 1 + ⟪x, y⟫_ℝ ≤ f x * f y := by
    intro x y
    have h1 : 1 + ⟪x, y⟫_ℝ ≤ 1 + ‖x‖ * ‖y‖ := by linarith [real_inner_le_norm x y]
    have hsq : (1 + ‖x‖ * ‖y‖) ^ 2 ≤ (f x * f y) ^ 2 := by
      rw [mul_pow, hsqrt_sq x, hsqrt_sq y]
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have h2 : 1 + ‖x‖ * ‖y‖ ≤ f x * f y := by
      nlinarith [mul_nonneg (hsqrt_pos x).le (hsqrt_pos y).le,
        mul_nonneg (norm_nonneg x) (norm_nonneg y)]
    exact h1.trans h2
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun w _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf_fderiv w))]
    intro x _ y _
    have hpos : 0 < f x := hsqrt_pos x
    have hprod := hcs_prod x y
    have hrew : f x + ⟪(f x)⁻¹ • x, y - x⟫_ℝ = (1 + ⟪x, y⟫_ℝ) / f x := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      have hsqx : ‖x‖ ^ 2 = f x ^ 2 - 1 := by linarith [hsqrt_sq x]
      rw [hsqx]
      field_simp [hpos.ne']
      ring
    rw [hrew, div_le_iff₀ hpos]
    exact hprod.trans_eq (mul_comm (f x) (f y))
  have hg_conv : ConvexOn ℝ Set.univ g := (innerSL ℝ e₁).toLinearMap.convexOn convex_univ
  have hf_c2 : ContDiff ℝ 2 f :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w ↦ (hinner_pos w).ne'
  have hg_c2 : ContDiff ℝ 2 g := (innerSL ℝ e₁).contDiff
  have hf_lip : LipschitzWith (Real.toNNReal 1) f := by
    rw [lipschitzWith_iff_norm_gradient_le (fun w ↦ (hf_fderiv w).differentiableAt) zero_le_one]
    intro w
    rw [hf_grad w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hsqrt_pos w).le),
      inv_mul_le_iff₀ (hsqrt_pos w), mul_one]
    have hsq : ‖w‖ ^ 2 ≤ f w ^ 2 := by linarith [hsqrt_sq w]
    nlinarith [norm_nonneg w, (hsqrt_pos w).le]
  have hg_lip : LipschitzWith (Real.toNNReal 1) g := by
    rw [lipschitzWith_iff_norm_gradient_le (fun w ↦ (hg_fderiv w).differentiableAt) zero_le_one]
    intro w
    rw [hg_grad w, he₁_norm]
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f (∇ f) := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf_grad w]
      exact hf_fderiv w
    · rw [hf_grad x, hf_grad y, one_mul]
      set a : ℝ := f x
      set b : ℝ := f y
      have ha : 1 ≤ a := hsqrt_ge_one x
      have hb : 1 ≤ b := hsqrt_ge_one y
      have ha0 : a ≠ 0 := (lt_of_lt_of_le zero_lt_one ha).ne'
      have hb0 : b ≠ 0 := (lt_of_lt_of_le zero_lt_one hb).ne'
      have hab1 : 1 ≤ a * b := by nlinarith
      have hgap : 0 ≤ a * b - (1 + ⟪x, y⟫_ℝ) := sub_nonneg.mpr (hcs_prod x y)
      have hident : ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 + (a⁻¹ - b⁻¹) ^ 2 =
          2 * (a * b - (1 + ⟪x, y⟫_ℝ)) / (a * b) := by
        rw [norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow]
        have hx2 : ‖x‖ ^ 2 = a ^ 2 - 1 := by linarith [hsqrt_sq x]
        have hy2 : ‖y‖ ^ 2 = b ^ 2 - 1 := by linarith [hsqrt_sq y]
        rw [hx2, hy2]
        field_simp [ha0, hb0]
        ring
      have hdiv : 2 * (a * b - (1 + ⟪x, y⟫_ℝ)) / (a * b) ≤ 2 * (a * b - (1 + ⟪x, y⟫_ℝ)) :=
        div_le_self (by linarith) hab1
      have hxy : ‖x - y‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * (1 + ⟪x, y⟫_ℝ) := by
        rw [norm_sub_sq_real]
        linarith [hsqrt_sq x, hsqrt_sq y]
      have hsq_le : ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        nlinarith [sq_nonneg (a⁻¹ - b⁻¹), sq_nonneg (a - b)]
      nlinarith [norm_nonneg (a⁻¹ • x - b⁻¹ • y), norm_nonneg (x - y)]
  have hg_smooth : TauCeti.HasLipschitzGrad 1 g (∇ g) := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [hg_grad w]
      exact hg_fderiv w
    · rw [hg_grad x, hg_grad y, sub_self, norm_zero, one_mul]
      exact norm_nonneg _
  have hli : LinearIndependent ℝ ![∇ g e₀, ∇ f e₀] := by
    rw [linearIndependent_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hg_grad, hf_grad]
    refine ⟨?_, ?_⟩
    · intro hzero
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hzero
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
        Pi.zero_apply, e₀, ↓reduceIte, mul_one, inv_eq_zero] at h0
      exact (hsqrt_pos e₀).ne' h0
    · intro c hc
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e₀, e₁,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, mul_zero] at h1
      norm_num at h1
  have hnsym : ¬ (jacobianMatrix (switchingField (scaledSigmoid 1) 0 f g) e₀).IsSymm :=
    not_isSymm_jacobianMatrix_switchingField_scaledSigmoid_of_contDiffAt
      zero_lt_one hf_c2.contDiffAt hg_c2.contDiffAt hli
  have hpeano := sigmoidODE_exists_local_sol (β := 1) (eps := 0)
    hg_smooth.continuous hf_smooth.continuous_grad hg_smooth.continuous_grad e₀ 0
  have hfield_lip := lipschitzWith_switchingField_scaledSigmoid (β := 1) (eps := 0)
    zero_le_one zero_le_one hf_lip hg_lip hf_smooth hg_smooth
  have hglobal := sigmoidODE_existsUnique_global_sol (β := 1) (eps := 0)
    zero_le_one zero_le_one hf_lip hg_lip hf_smooth hg_smooth e₀
  exact ⟨hf_conv, hg_conv, hf_c2, hg_c2, hf_lip, hg_lip, hf_smooth, hg_smooth, hli, hnsym,
    hpeano, hfield_lip, hglobal⟩

end Witness

end Papers.arxiv_2505_09146

end
