module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import PaperLib.Optimization.TrustRegion.SemidefiniteSubproblem
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Preliminaries for Accelerating Trust-Region Methods

Formalization of Section 2 (Preliminaries) of Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
*Accelerating Trust-Region Methods: An Attempt to Balance Global and Local Efficiency*
(`main_arxiv.tex`, `arXiv:2511.00680`), on `EuclideanSpace ℝ (Fin n)`
for arbitrary `n : ℕ`.

## Main declarations

- **Approximate solutions**: `Papers.arxiv_2511_00680.IsEpsFunSol`,
  `Papers.arxiv_2511_00680.IsEpsStatSol`, `Papers.arxiv_2511_00680.IsApproxSol`.
- **Assumptions**: `Papers.arxiv_2511_00680.HasLipschitzHessian`,
  `Papers.arxiv_2511_00680.IsSolvable`, `Papers.arxiv_2511_00680.HasBoundedHessian`,
  `Papers.arxiv_2511_00680.IsSolvable.grad_eq_zero`.
- **Lipschitz Taylor remainders**: `Papers.arxiv_2511_00680.lipschitz_first_order_exp`,
  `Papers.arxiv_2511_00680.lipschitz_second_order_exp`.
- **Second-order update bounds**:
  `Papers.arxiv_2511_00680.norm_grad_add_le_of_second_order_update`,
  `Papers.arxiv_2511_00680.inner_grad_neg_step_ge`,
  `Papers.arxiv_2511_00680.inner_grad_neg_step_ge_rpow`.
- **Regularized trust-region subproblem `(TR_+)` & KKT theory**:
  `Papers.arxiv_2511_00680.trPlusObj`, `Papers.arxiv_2511_00680.IsTRPlusKKT`,
  `Papers.arxiv_2511_00680.optimal_condition_trPlus`,
  `Papers.arxiv_2511_00680.exists_isTRPlusKKT`,
  `Papers.arxiv_2511_00680.IsTRPlusKKT.unique_step`,
  `Papers.arxiv_2511_00680.IsTRPlusKKT.unique_lam`, `Papers.arxiv_2511_00680.trPlusPair`,
  `Papers.arxiv_2511_00680.trPlusPair_isTRPlusKKT`,
  `Papers.arxiv_2511_00680.trPlusPair_isMinOn`,
  `Papers.arxiv_2511_00680.trPlusPair_eq_of_isTRPlusKKT`.

## Source correspondence

- `main_arxiv.tex` (`\label{sec.priliminary}`, `arXiv:2511.00680`):
  - `\label{def.approximate solution}`,
    `\label{eq.first-order-stat}`: `IsEpsFunSol`, `IsEpsStatSol`, `IsApproxSol`.
  - `\label{assm.lipschitz}`: `HasLipschitzHessian`.
  - `\label{assm.solvable}`: `IsSolvable`, `IsSolvable.grad_eq_zero`.
  - `\label{assm.bounded hessian}`: `HasBoundedHessian`.
  - `\label{lem.lipschitz}`, `\label{eq.second-order exp}`:
    `lipschitz_first_order_exp`, `lipschitz_second_order_exp`.
  - `\label{eq.second-order update}`,
    `\label{eq.bound next gradient}`: `norm_grad_add_le_of_second_order_update`.
  - `\label{lem.inner product g and d}`,
    `\label{eq.inner product g d advanced}`: `inner_grad_neg_step_ge`,
    `inner_grad_neg_step_ge_rpow`.
  - `\label{eq.newTR}`: `trPlusObj`, `trPlusPair`, `trPlusPair_isTRPlusKKT`, `trPlusPair_isMinOn`,
    `trPlusPair_eq_of_isTRPlusKKT`.
  - `\label{lem.optimal condition}`, `\label{eq.sa}`
    (`\label{eq.optcond primal}`–`\label{eq.optcond secondorder}`):
    `IsTRPlusKKT`, `optimal_condition_trPlus`, `exists_isTRPlusKKT`,
    `IsTRPlusKKT.unique_step`, `IsTRPlusKKT.unique_lam`.

## Formalization Notes

None.
-/

@[expose] public section

open Optimization
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2511_00680

variable {n : ℕ}

/-! ### Section 1: Approximate Solutions -/

section ApproximateSolutions

/-- `x` is an `epsF`-function-value solution of minimizing `f` relative to `fStar` when
`f x - fStar ≤ epsF`. -/
def IsEpsFunSol (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar epsF : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  f x - fStar ≤ epsF

lemma isEpsFunSol_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar epsF : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsFunSol f fStar epsF x = (f x - fStar ≤ epsF) := rfl

@[simp, grind =]
lemma isEpsFunSol_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar epsF : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsFunSol f fStar epsF x ↔ f x - fStar ≤ epsF := Iff.rfl

lemma IsEpsFunSol.le {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStar epsF : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEpsFunSol f fStar epsF x) :
    f x - fStar ≤ epsF := h

lemma IsEpsFunSol.mono {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStar epsF epsF' : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hle : epsF ≤ epsF') (h : IsEpsFunSol f fStar epsF x) :
    IsEpsFunSol f fStar epsF' x :=
  h.trans hle

/-- `x` is an `epsG`-stationary solution of `f` when `‖∇ f x‖ ≤ epsG`. -/
def IsEpsStatSol (f : EuclideanSpace ℝ (Fin n) → ℝ) (epsG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖∇ f x‖ ≤ epsG

lemma isEpsStatSol_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (epsG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsStatSol f epsG x = (‖∇ f x‖ ≤ epsG) := rfl

@[simp, grind =]
lemma isEpsStatSol_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (epsG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsStatSol f epsG x ↔ ‖∇ f x‖ ≤ epsG := Iff.rfl

lemma IsEpsStatSol.norm_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {epsG : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEpsStatSol f epsG x) :
    ‖∇ f x‖ ≤ epsG := h

lemma IsEpsStatSol.mono {f : EuclideanSpace ℝ (Fin n) → ℝ} {epsG epsG' : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hle : epsG ≤ epsG') (h : IsEpsStatSol f epsG x) :
    IsEpsStatSol f epsG' x :=
  h.trans hle

/-- `x` is an `(epsF, epsG)`-approximate solution relative to `fStar` when it is either an
`epsF`-function-value solution or an `epsG`-stationary solution. -/
def IsApproxSol (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar epsF epsG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsEpsFunSol f fStar epsF x ∨ IsEpsStatSol f epsG x

lemma isApproxSol_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar epsF epsG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsApproxSol f fStar epsF epsG x =
      (IsEpsFunSol f fStar epsF x ∨ IsEpsStatSol f epsG x) := rfl

@[simp, grind =]
lemma isApproxSol_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStar epsF epsG : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsApproxSol f fStar epsF epsG x ↔
      IsEpsFunSol f fStar epsF x ∨ IsEpsStatSol f epsG x := Iff.rfl

lemma IsApproxSol.of_fun {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStar epsF epsG : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEpsFunSol f fStar epsF x) :
    IsApproxSol f fStar epsF epsG x :=
  Or.inl h

lemma IsApproxSol.of_stat {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStar epsF epsG : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEpsStatSol f epsG x) :
    IsApproxSol f fStar epsF epsG x :=
  Or.inr h

end ApproximateSolutions

/-! ### Section 2: Standing Assumptions -/

section Assumptions

/-- `f : EuclideanSpace ℝ (Fin n) → ℝ` is `C^2` and has `M`-Lipschitz continuous Hessian with
constant `M > 0`: `‖gradHessian f x - gradHessian f y‖ ≤ M * ‖x - y‖` for all `x, y`. -/
def HasLipschitzHessian (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ContDiff ℝ 2 f ∧ ∀ x y, ‖gradHessian f x - gradHessian f y‖ ≤ M * ‖x - y‖

lemma hasLipschitzHessian_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) :
    HasLipschitzHessian f M =
      (0 < M ∧ ContDiff ℝ 2 f ∧ ∀ x y, ‖gradHessian f x - gradHessian f y‖ ≤ M * ‖x - y‖) :=
  rfl

@[simp, grind =]
lemma hasLipschitzHessian_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) :
    HasLipschitzHessian f M ↔
      0 < M ∧ ContDiff ℝ 2 f ∧ ∀ x y, ‖gradHessian f x - gradHessian f y‖ ≤ M * ‖x - y‖ :=
  Iff.rfl

lemma HasLipschitzHessian.M_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (h : HasLipschitzHessian f M) : 0 < M := h.1

lemma HasLipschitzHessian.contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (h : HasLipschitzHessian f M) : ContDiff ℝ 2 f := h.2.1

lemma HasLipschitzHessian.lipschitz {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (h : HasLipschitzHessian f M) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradHessian f x - gradHessian f y‖ ≤ M * ‖x - y‖ := h.2.2 x y

/-- Unconstrained minimization of `f` is solvable at `xStar` when `xStar` is a global minimizer
of `f` on `Set.univ`. -/
def IsSolvable (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn f Set.univ xStar

lemma isSolvable_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsSolvable f xStar = IsMinOn f Set.univ xStar := rfl

@[simp, grind =]
lemma isSolvable_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsSolvable f xStar ↔ IsMinOn f Set.univ xStar := Iff.rfl

lemma IsSolvable.le {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsSolvable f xStar) (x : EuclideanSpace ℝ (Fin n)) : f xStar ≤ f x :=
  h (Set.mem_univ x)

/-- First-order optimality at a global minimizer `xStar` of a `C^2` function: `∇ f xStar = 0`. -/
theorem IsSolvable.grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : IsSolvable f xStar) (hf : ContDiff ℝ 2 f) :
    ∇ f xStar = 0 := by
  have hmin : IsLocalMin f xStar := h.isLocalMin Filter.univ_mem
  have hfd : HasFDerivAt f (innerSL ℝ (∇ f xStar)) xStar :=
    hasGradientAt_iff_hasFDerivAt.mp (hf.differentiable (by decide) xStar).hasGradientAt
  have hzero : innerSL ℝ (∇ f xStar) = 0 := hmin.hasFDerivAt_eq_zero hfd
  have hinner : ⟪∇ f xStar, ∇ f xStar⟫_ℝ = 0 := by
    simpa using congrArg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ φ (∇ f xStar)) hzero
  exact inner_self_eq_zero.mp hinner

/-- `f` has `κH`-bounded Hessian with `κH > 0` when `‖gradHessian f x‖ ≤ κH` for every `x`. -/
def HasBoundedHessian (f : EuclideanSpace ℝ (Fin n) → ℝ) (κH : ℝ) : Prop :=
  0 < κH ∧ ∀ x, ‖gradHessian f x‖ ≤ κH

lemma hasBoundedHessian_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (κH : ℝ) :
    HasBoundedHessian f κH = (0 < κH ∧ ∀ x, ‖gradHessian f x‖ ≤ κH) := rfl

@[simp, grind =]
lemma hasBoundedHessian_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (κH : ℝ) :
    HasBoundedHessian f κH ↔ 0 < κH ∧ ∀ x, ‖gradHessian f x‖ ≤ κH := Iff.rfl

lemma HasBoundedHessian.κH_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {κH : ℝ}
    (h : HasBoundedHessian f κH) : 0 < κH := h.1

lemma HasBoundedHessian.opNorm_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {κH : ℝ}
    (h : HasBoundedHessian f κH) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradHessian f x‖ ≤ κH := h.2 x

end Assumptions

/-! ### Section 3: Lipschitz Taylor Remainder Bounds -/

section TaylorBounds

/-- First-order gradient Taylor remainder bound under `HasLipschitzHessian f M`:
`‖∇ f y - ∇ f x - gradHessian f x (y - x)‖ ≤ (M / 2) * ‖y - x‖ ^ 2`. -/
theorem lipschitz_first_order_exp {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f y - ∇ f x - gradHessian f x (y - x)‖ ≤ (M / 2 : ℝ) * ‖y - x‖ ^ 2 :=
  Optimization.norm_grad_sub_grad_sub_gradHessian_le hf.contDiff hf.M_pos.le hf.lipschitz x y

/-- Second-order function-value Taylor remainder bound under `HasLipschitzHessian f M`:
`|f y - f x - ⟪∇ f x, y - x⟫_ℝ - (1 / 2) * ⟪y - x, gradHessian f x (y - x)⟫_ℝ| ≤
(M / 6) * ‖y - x‖ ^ 3`. -/
theorem lipschitz_second_order_exp {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) (x y : EuclideanSpace ℝ (Fin n)) :
    |f y - f x - ⟪∇ f x, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪y - x, gradHessian f x (y - x)⟫_ℝ| ≤
      (M / 6 : ℝ) * ‖y - x‖ ^ 3 :=
  Optimization.abs_sub_sub_inner_grad_sub_half_gradHessian_le
    hf.contDiff hf.M_pos.le hf.lipschitz x y

end TaylorBounds

/-! ### Section 4: Second-Order Update Bounds -/

section SecondOrderUpdate

private lemma norm_grad_add_add_smul_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) {x d : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hupd : (gradHessian f x + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d =
      -∇ f x) :
    ‖∇ f (x + d) + μ • d‖ ≤ (M / 2 : ℝ) * ‖d‖ ^ 2 := by
  have hlin : gradHessian f x d + μ • d = -∇ f x := by
    simpa [add_apply, smul_apply] using hupd
  have hrew : ∇ f (x + d) - ∇ f x - gradHessian f x d = ∇ f (x + d) + μ • d := by
    have heq : ∇ f x + gradHessian f x d = -(μ • d) := eq_neg_of_add_eq_zero_left (by
      calc ∇ f x + gradHessian f x d + μ • d
          = (gradHessian f x d + μ • d) + ∇ f x := by abel
        _ = -∇ f x + ∇ f x := by rw [hlin]
        _ = 0 := neg_add_cancel _)
    calc ∇ f (x + d) - ∇ f x - gradHessian f x d
        = ∇ f (x + d) - (∇ f x + gradHessian f x d) := sub_sub _ _ _
      _ = ∇ f (x + d) - -(μ • d) := by rw [heq]
      _ = ∇ f (x + d) + μ • d := sub_neg_eq_add _ _
  have h1 := lipschitz_first_order_exp hf x (x + d)
  rwa [add_sub_cancel_left, hrew] at h1

private lemma two_mul_inner_grad_neg_step_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) {x d : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hupd : (gradHessian f x + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d =
      -∇ f x)
    (hμ : M * ‖d‖ ≤ μ) :
    ‖∇ f (x + d)‖ ^ 2 + (3 / 4 : ℝ) * μ ^ 2 * ‖d‖ ^ 2 ≤ 2 * μ * ⟪∇ f (x + d), -d⟫_ℝ := by
  have hsq : ‖∇ f (x + d) + μ • d‖ ^ 2 ≤ ((M / 2 : ℝ) * ‖d‖ ^ 2) ^ 2 := by
    have hnorm := norm_grad_add_add_smul_le hf hupd
    exact sq_le_sq' (by linarith [norm_nonneg (∇ f (x + d) + μ • d)]) hnorm
  have hexp : ‖∇ f (x + d) + μ • d‖ ^ 2 =
      ‖∇ f (x + d)‖ ^ 2 - 2 * μ * ⟪∇ f (x + d), -d⟫_ℝ + μ ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show ⟪∇ f (x + d), d⟫_ℝ = -⟪∇ f (x + d), -d⟫_ℝ by rw [inner_neg_right, neg_neg]]
    ring
  have hMμ : M ^ 2 * ‖d‖ ^ 2 ≤ μ ^ 2 := by
    have h0 : 0 ≤ M * ‖d‖ := mul_nonneg hf.M_pos.le (norm_nonneg d)
    have hsq' : (M * ‖d‖) ^ 2 ≤ μ ^ 2 := sq_le_sq' (by linarith) hμ
    simpa [mul_pow] using hsq'
  have hquart : M ^ 2 * ‖d‖ ^ 4 ≤ μ ^ 2 * ‖d‖ ^ 2 := by
    calc M ^ 2 * ‖d‖ ^ 4 = (M ^ 2 * ‖d‖ ^ 2) * ‖d‖ ^ 2 := by ring
      _ ≤ μ ^ 2 * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hMμ (sq_nonneg _)
  rw [hexp] at hsq
  linarith

/-- Next-iterate gradient norm bound for any second-order update
`(gradHessian f x + μ • id) d = -∇ f x` with `0 ≤ μ` under `HasLipschitzHessian f M`:
`‖∇ f (x + d)‖ ≤ (M / 2) * ‖d‖ ^ 2 + μ * ‖d‖`. -/
theorem norm_grad_add_le_of_second_order_update {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) {x d : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hupd : (gradHessian f x + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d =
      -∇ f x)
    (hμ : 0 ≤ μ) :
    ‖∇ f (x + d)‖ ≤ (M / 2 : ℝ) * ‖d‖ ^ 2 + μ * ‖d‖ := by
  have hbound := norm_grad_add_add_smul_le hf hupd
  have htri : ‖∇ f (x + d)‖ ≤ ‖∇ f (x + d) + μ • d‖ + ‖μ • d‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (∇ f (x + d) + μ • d) (μ • d)
  have hsmul : ‖μ • d‖ = μ * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hμ]
  linarith

/-- Inner-product descent lower bound for a second-order update
`(gradHessian f x + μ • id) d = -∇ f x` with `M * ‖d‖ ≤ μ` under `HasLipschitzHessian f M`:
`‖∇ f (x + d)‖ ^ 2 / (2 * μ) + (3 / 8) * μ * ‖d‖ ^ 2 ≤ ⟪∇ f (x + d), -d⟫_ℝ`.
Handles `d = 0, μ = 0` cleanly. -/
theorem inner_grad_neg_step_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) {x d : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hupd : (gradHessian f x + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d =
      -∇ f x)
    (hμ : M * ‖d‖ ≤ μ) :
    ‖∇ f (x + d)‖ ^ 2 / (2 * μ) + (3 / 8 : ℝ) * μ * ‖d‖ ^ 2 ≤ ⟪∇ f (x + d), -d⟫_ℝ := by
  have hμ_nonneg : 0 ≤ μ := (mul_nonneg hf.M_pos.le (norm_nonneg d)).trans hμ
  rcases eq_or_lt_of_le hμ_nonneg with rfl | hμ_pos
  · have hd_norm : ‖d‖ = 0 := by nlinarith [hf.M_pos, norm_nonneg d]
    have hd0 : d = 0 := norm_eq_zero.mp hd_norm
    subst hd0
    simp
  · have htwo := two_mul_inner_grad_neg_step_ge hf hupd hμ
    have hdiv := div_le_div_of_nonneg_right htwo (by positivity : (0 : ℝ) ≤ 2 * μ)
    have hrhs : (2 * μ * ⟪∇ f (x + d), -d⟫_ℝ) / (2 * μ) = ⟪∇ f (x + d), -d⟫_ℝ := by
      field_simp [hμ_pos.ne']
    have hlhs : (‖∇ f (x + d)‖ ^ 2 + (3 / 4 : ℝ) * μ ^ 2 * ‖d‖ ^ 2) / (2 * μ) =
        ‖∇ f (x + d)‖ ^ 2 / (2 * μ) + (3 / 8 : ℝ) * μ * ‖d‖ ^ 2 := by
      field_simp [hμ_pos.ne']
      ring
    linarith

/-- Power `3 / 2` inner-product descent lower bound for a second-order update
`(gradHessian f x + μ • id) d = -∇ f x` with `M * ‖d‖ ≤ μ ≤ 2 * M * ‖d‖` under
`HasLipschitzHessian f M`:
`(Real.sqrt 6 / 6) * (‖∇ f (x + d)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) ≤ ⟪∇ f (x + d), -d⟫_ℝ`. -/
theorem inner_grad_neg_step_ge_rpow {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hf : HasLipschitzHessian f M) {x d : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hupd : (gradHessian f x + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d =
      -∇ f x)
    (hμ_lo : M * ‖d‖ ≤ μ) (hμ_hi : μ ≤ 2 * M * ‖d‖) :
    (Real.sqrt 6 / 6) * (‖∇ f (x + d)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) ≤
      ⟪∇ f (x + d), -d⟫_ℝ := by
  by_cases hd0 : d = 0
  · have hμ0 : μ = 0 := by
      have h0 : M * ‖d‖ = 0 := by simp [hd0]
      linarith
    subst hd0
    have hgrad0 : ∇ f x = 0 := by
      have hle := norm_grad_add_add_smul_le hf hupd
      rw [hμ0] at hle
      simpa using hle
    simp [hgrad0, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hM_pos : 0 < M := hf.M_pos
    have hμ_pos : 0 < μ := lt_of_lt_of_le (mul_pos hM_pos hd_pos) hμ_lo
    set g : ℝ := ‖∇ f (x + d)‖
    set t : ℝ := ‖d‖
    set I : ℝ := ⟪∇ f (x + d), -d⟫_ℝ
    have hg_nn : 0 ≤ g := norm_nonneg _
    have htwo := two_mul_inner_grad_neg_step_ge hf hupd hμ_lo
    have hI_nn : 0 ≤ I := by nlinarith [hμ_pos, sq_nonneg g, sq_nonneg (μ * t)]
    have hMμ : M ^ 2 * t ^ 2 ≤ μ ^ 2 := by
      have hsq : (M * t) ^ 2 ≤ μ ^ 2 := sq_le_sq' (by linarith [mul_pos hM_pos hd_pos]) hμ_lo
      simpa [mul_pow] using hsq
    have hquart : (3 / 4 : ℝ) * M ^ 2 * t ^ 4 ≤ (3 / 4 : ℝ) * μ ^ 2 * t ^ 2 := by
      calc (3 / 4 : ℝ) * M ^ 2 * t ^ 4 = (3 / 4 : ℝ) * (M ^ 2 * t ^ 2) * t ^ 2 := by ring
        _ ≤ (3 / 4 : ℝ) * μ ^ 2 * t ^ 2 := by
            gcongr
    have hlin : g ^ 2 + (3 / 4 : ℝ) * M ^ 2 * t ^ 4 ≤ 4 * M * t * I := by
      have h1 : 2 * μ * I ≤ 4 * M * t * I := by nlinarith
      linarith
    have hmul4 : 4 * g ^ 2 + 3 * (M * t ^ 2) ^ 2 ≤ 16 * M * t * I := by linarith
    have hmul4_sq : (4 * g ^ 2 + 3 * (M * t ^ 2) ^ 2) ^ 2 ≤ (16 * M * t * I) ^ 2 :=
      sq_le_sq' (by nlinarith [mul_nonneg hM_pos.le (sq_nonneg t), hI_nn]) hmul4
    have hpoly_id :
        3 * (4 * g ^ 2 + 3 * (M * t ^ 2) ^ 2) ^ 2 - 128 * g ^ 3 * (M * t ^ 2) =
          (2 * g - 3 * (M * t ^ 2)) ^ 2 *
            (12 * g ^ 2 + 4 * g * (M * t ^ 2) + 3 * (M * t ^ 2) ^ 2) := by
      ring
    have hpoly_nn : 0 ≤ 3 * (4 * g ^ 2 + 3 * (M * t ^ 2) ^ 2) ^ 2 - 128 * g ^ 3 * (M * t ^ 2) := by
      rw [hpoly_id]
      positivity
    have hcomb : 128 * g ^ 3 * (M * t ^ 2) ≤ 3 * (16 * M * t * I) ^ 2 := by linarith
    have hsq_bound : g ^ 3 / (6 * M) ≤ I ^ 2 := by
      have hden : 0 < 768 * M ^ 2 * t ^ 2 := by positivity
      rw [div_le_iff₀ (by positivity : 0 < 6 * M)]
      have hfact : 128 * M * t ^ 2 * (g ^ 3) ≤ 128 * M * t ^ 2 * (I ^ 2 * (6 * M)) := by
        linarith
      exact le_of_mul_le_mul_left hfact (by positivity : 0 < 128 * M * t ^ 2)
    have hL_nn : 0 ≤ (Real.sqrt 6 / 6) * (g ^ ((3 : ℝ) / 2) / Real.sqrt M) := by positivity
    have hL_sq : ((Real.sqrt 6 / 6) * (g ^ ((3 : ℝ) / 2) / Real.sqrt M)) ^ 2 = g ^ 3 / (6 * M) := by
      have hrpow_sq : (g ^ ((3 : ℝ) / 2)) ^ 2 = g ^ 3 := by
        calc (g ^ ((3 : ℝ) / 2)) ^ 2 = (g ^ ((3 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) :=
              (Real.rpow_natCast _ 2).symm
          _ = g ^ (((3 : ℝ) / 2) * 2) := (Real.rpow_mul hg_nn ((3 : ℝ) / 2) 2).symm
          _ = g ^ ((3 : ℕ) : ℝ) := by norm_num
          _ = g ^ 3 := Real.rpow_natCast g 3
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hM_pos.le,
        hrpow_sq]
      ring
    nlinarith [hL_nn, hI_nn, hL_sq, hsq_bound]

end SecondOrderUpdate

/-! ### Section 5: Regularized Trust-Region Subproblem (`TR_+`) -/

section TRPlus

/-- Objective function of the regularized trust-region subproblem `(TR_+)` around `x` with
primal regularizer `σ`:
`trPlusObj f x σ d = ⟪∇ f x, d⟫_ℝ + (1 / 2) * ⟪d, (gradHessian f x + σ • id) d⟫_ℝ`. -/
noncomputable def trPlusObj (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.trQuadOpModel
    (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (∇ f x) d

lemma trPlusObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    trPlusObj f x σ d =
      Optimization.trQuadOpModel
        (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (∇ f x) d := rfl

@[simp, grind =]
lemma trPlusObj_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) :
    trPlusObj f x σ 0 = 0 := by
  simp [trPlusObj_def]

lemma trPlusObj_eq_inner (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    trPlusObj f x σ d =
      ⟪∇ f x, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, gradHessian f x d⟫_ℝ + (σ / 2 : ℝ) * ‖d‖ ^ 2 := by
  rw [trPlusObj_def, Optimization.trQuadOpModel_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Global optimality KKT conditions for the regularized trust-region subproblem `(TR_+)` at
base point `x`, primal regularizer `σ`, radius `r`, step `d`, and dual multiplier `lam`. -/
def IsTRPlusKKT (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ r : ℝ) (d : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  Optimization.IsTrBallOpKKT
    (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (∇ f x) r d lam

lemma isTRPlusKKT_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ r : ℝ) (d : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    IsTRPlusKKT f x σ r d lam =
      Optimization.IsTrBallOpKKT
        (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (∇ f x) r d lam := rfl

@[simp, grind =]
lemma isTRPlusKKT_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ r : ℝ) (d : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    IsTRPlusKKT f x σ r d lam ↔
      Optimization.IsTrBallOpKKT
        (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (∇ f x) r d lam := Iff.rfl

lemma IsTRPlusKKT.lam_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {σ r : ℝ} {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (h : IsTRPlusKKT f x σ r d lam) :
    0 ≤ lam :=
  Optimization.IsTrBallOpKKT.lam_nonneg h

lemma IsTRPlusKKT.norm_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {σ r : ℝ} {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (h : IsTRPlusKKT f x σ r d lam) :
    ‖d‖ ≤ r :=
  Optimization.IsTrBallOpKKT.norm_le h

lemma IsTRPlusKKT.compl {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {σ r : ℝ} {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (h : IsTRPlusKKT f x σ r d lam) :
    lam * (‖d‖ - r) = 0 :=
  Optimization.IsTrBallOpKKT.compl h

lemma IsTRPlusKKT.stationarity {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {σ r : ℝ} {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (h : IsTRPlusKKT f x σ r d lam) :
    (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d = -∇ f x :=
  Optimization.IsTrBallOpKKT.stationarity h

lemma IsTRPlusKKT.shifted_inner_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : IsTRPlusKKT f x σ r d lam) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫_ℝ :=
  Optimization.IsTrBallOpKKT.shifted_inner_nonneg h v

lemma IsTRPlusKKT.norm_eq_of_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : IsTRPlusKKT f x σ r d lam) (hlam : 0 < lam) : ‖d‖ = r :=
  Optimization.IsTrBallOpKKT.norm_eq_of_pos h hlam

lemma IsTRPlusKKT.stationarity_add {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : IsTRPlusKKT f x σ r d lam) :
    (gradHessian f x + (σ + lam) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d =
      -∇ f x := by
  simpa [add_assoc, add_smul] using h.stationarity

private lemma isPositive_gradHessian_add_smul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 ≤ σ) :
    ((gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive := by
  have hH := Optimization.isPositive_gradHessian_of_convexOn hf_conv hf_cd x
  refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · change ⟪(gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u, v⟫_ℝ =
      ⟪u, (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫_ℝ
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [show ⟪gradHessian f x u, v⟫_ℝ = ⟪u, gradHessian f x v⟫_ℝ from hH.isSymmetric u v]
  · change 0 ≤ ⟪(gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v,
      v⟫_ℝ
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    exact add_nonneg (hH.inner_nonneg_left v) (mul_nonneg hσ (sq_nonneg _))

private lemma strict_pos_gradHessian_add_smul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < ⟪v, (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫_ℝ :=
  fun v hv ↦ by
    have hH := Optimization.isPositive_gradHessian_of_convexOn hf_conv hf_cd x
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ ⟪v, gradHessian f x v⟫_ℝ := hH.inner_nonneg_right v
    have h2 : 0 < σ * ‖v‖ ^ 2 := mul_pos hσ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    linarith

/-- Global optimality characterization for `(TR_+)`: when `f` is convex on `Set.univ` and `C^2`,
`0 ≤ σ`, `0 < r`, and `‖d‖ ≤ r`, `d` minimizes `trPlusObj f x σ` on `Metric.closedBall 0 r` if and
only if there exists `lam` satisfying `IsTRPlusKKT f x σ r d lam`. -/
theorem optimal_condition_trPlus {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r)
    {d : EuclideanSpace ℝ (Fin n)} (hd : ‖d‖ ≤ r) :
    IsMinOn (trPlusObj f x σ) (Metric.closedBall 0 r) d ↔ ∃ lam, IsTRPlusKKT f x σ r d lam := by
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r = {w | ‖w‖ ≤ r} := by
    ext w
    simp [dist_zero_right]
  have hfun : trPlusObj f x σ = Optimization.trQuadOpModel
      (gradHessian f x + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (∇ f x) :=
    funext fun w ↦ trPlusObj_def f x σ w
  rw [hball, hfun]
  simpa only [isTRPlusKKT_iff] using
    Optimization.isMinOn_trQuadOpModel_iff_exists_isTrBallOpKKT
      (isPositive_gradHessian_add_smul hf_conv hf_cd x hσ) (∇ f x) hr hd

/-- Existence of a KKT primal-dual pair `(d, lam)` for `(TR_+)` when `f` is convex on `Set.univ`
and `C^2`, `0 ≤ σ`, and `0 < r`. -/
theorem exists_isTRPlusKKT {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) :
    ∃ d lam, IsTRPlusKKT f x σ r d lam := by
  simpa only [isTRPlusKKT_iff] using
    Optimization.exists_isTrBallOpKKT
      (isPositive_gradHessian_add_smul hf_conv hf_cd x hσ) (∇ f x) hr

/-- Uniqueness of the `(TR_+)` step `d` when `f` is convex on `Set.univ` and `C^2`, and
`0 < σ`. -/
theorem IsTRPlusKKT.unique_step {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} (hσ : 0 < σ)
    {d₁ d₂ : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : ℝ}
    (h₁ : IsTRPlusKKT f x σ r d₁ lam₁) (h₂ : IsTRPlusKKT f x σ r d₂ lam₂) : d₁ = d₂ :=
  Optimization.IsTrBallOpKKT.unique_step
    (isPositive_gradHessian_add_smul hf_conv hf_cd x hσ.le).isSymmetric
    (strict_pos_gradHessian_add_smul hf_conv hf_cd x hσ)
    ((isTRPlusKKT_iff _ _ _ _ _ _).mp h₁) ((isTRPlusKKT_iff _ _ _ _ _ _).mp h₂)

/-- Uniqueness of the `(TR_+)` Lagrange multiplier `lam` when `f` is convex on `Set.univ` and
`C^2`, `0 < σ`, and `0 < r`. -/
theorem IsTRPlusKKT.unique_lam {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {d₁ d₂ : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : ℝ}
    (h₁ : IsTRPlusKKT f x σ r d₁ lam₁) (h₂ : IsTRPlusKKT f x σ r d₂ lam₂) : lam₁ = lam₂ :=
  Optimization.IsTrBallOpKKT.unique_lam
    (isPositive_gradHessian_add_smul hf_conv hf_cd x hσ.le).isSymmetric
    (strict_pos_gradHessian_add_smul hf_conv hf_cd x hσ) hr
    ((isTRPlusKKT_iff _ _ _ _ _ _).mp h₁) ((isTRPlusKKT_iff _ _ _ _ _ _).mp h₂)

/-- Canonical primal-dual solver `(d, lam)` for the regularized trust-region subproblem `(TR_+)`,
returning a `Classical.choose` KKT pair when `0 < r` (and `(0, 0)` when `r ≤ 0`). -/
noncomputable def trPlusPair (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ r : ℝ) : EuclideanSpace ℝ (Fin n) × ℝ := by
  classical
  exact if h : 0 < r ∧ ∃ d lam, IsTRPlusKKT f x σ r d lam then
    (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2))
  else (0, 0)

lemma trPlusPair_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ r : ℝ) :
    trPlusPair f x σ r = by
      classical
      exact if h : 0 < r ∧ ∃ d lam, IsTRPlusKKT f x σ r d lam then
        (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2))
      else (0, 0) := rfl

@[simp, grind =]
lemma trPlusPair_of_nonpos (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) {r : ℝ} (hr : r ≤ 0) :
    trPlusPair f x σ r = (0, 0) := by
  classical
  rw [trPlusPair_def]
  split_ifs with h
  · exact absurd h.1 (not_lt_of_ge hr)
  · rfl

lemma trPlusPair_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) :
    trPlusPair f x σ 0 = (0, 0) :=
  trPlusPair_of_nonpos f x σ le_rfl

/-- The canonical `trPlusPair f x σ r` satisfies `IsTRPlusKKT` when `f` is convex on `Set.univ`
and `C^2`, `0 ≤ σ`, and either `0 < r` or `r = 0 ∧ ∇ f x = 0`. -/
theorem trPlusPair_isTRPlusKKT {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {σ r : ℝ} (hσ : 0 ≤ σ)
    (hr : 0 < r ∨ (r = 0 ∧ ∇ f x = 0)) :
    IsTRPlusKKT f x σ r (trPlusPair f x σ r).1 (trPlusPair f x σ r).2 := by
  classical
  rcases hr with hr_pos | ⟨rfl, hgrad⟩
  · have hcond : 0 < r ∧ ∃ d lam, IsTRPlusKKT f x σ r d lam :=
      ⟨hr_pos, exists_isTRPlusKKT hf_conv hf_cd x hσ hr_pos⟩
    rw [trPlusPair_def]
    split_ifs
    exact Classical.choose_spec (Classical.choose_spec hcond.2)
  · rw [trPlusPair_zero, isTRPlusKKT_iff, Optimization.isTrBallOpKKT_iff]
    refine ⟨le_rfl, by simp, by simp, ?_, fun v ↦ ?_⟩
    · simp [hgrad]
    · have hpos := (isPositive_gradHessian_add_smul hf_conv hf_cd x hσ).inner_nonneg_right v
      simpa using hpos

/-- The canonical step `(trPlusPair f x σ r).1` minimizes `trPlusObj f x σ` on
`Metric.closedBall 0 r` whenever `f` is convex on `Set.univ` and `C^2`, `0 ≤ σ`, and `0 ≤ r`. -/
theorem trPlusPair_isMinOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 0 ≤ r) :
    IsMinOn (trPlusObj f x σ) (Metric.closedBall 0 r) (trPlusPair f x σ r).1 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [trPlusPair_zero]
    intro w hw
    have hw0 : w = 0 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact norm_eq_zero.mp (le_antisymm hw (norm_nonneg w))
    simp [hw0]
  · have hKKT := trPlusPair_isTRPlusKKT hf_conv hf_cd x hσ (Or.inl hr_pos)
    exact (optimal_condition_trPlus hf_conv hf_cd x hσ hr_pos hKKT.norm_le).mpr ⟨_, hKKT⟩

/-- Uniqueness of `trPlusPair` against any KKT pair `(d, lam)` when `f` is convex on `Set.univ`
and `C^2`, `0 < σ`, and `0 < r`. -/
theorem trPlusPair_eq_of_isTRPlusKKT {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd : ContDiff ℝ 2 f)
    {x : EuclideanSpace ℝ (Fin n)} {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {d : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (hKKT : IsTRPlusKKT f x σ r d lam) :
    trPlusPair f x σ r = (d, lam) := by
  have hpair := trPlusPair_isTRPlusKKT hf_conv hf_cd x hσ.le (Or.inl hr)
  exact Prod.ext (hpair.unique_step hf_conv hf_cd hσ hKKT)
    (hpair.unique_lam hf_conv hf_cd hσ hr hKKT)

end TRPlus

end Papers.arxiv_2511_00680
