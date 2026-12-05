module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_19036.NetworkBackprop.Architecture

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recurrent Loss, Exact Backpropagation, and Quasi-Newton BFGS Optimization

This module formalizes Section 7 ("Recurrent Loss and Backpropagation") of Jonah A. Reeger's
paper *Observations on Recurrent Loss in the Neural Network Model of a Partial Differential
Equation: the Advection-Diffusion Equation* (`arXiv:2503.19036`) under standard Lean axioms.

## Main declarations

* **Recurrent loss function**: `stepLoss`, `stepLoss_eq_norm_sq`, `stepLoss_nonneg`,
  `stepLoss_eq_zero_iff`, `contDiff_stepLoss`, `recurrentLoss`, `recurrentLoss_nonneg`,
  `recurrentLoss_eq_zero_iff`, and `contDiff_recurrentLoss`.
* **Backpropagation adjoint quantities (Tables 1 & 2)**: `deltaAdd`, `deltaConvStep`,
  `deltaReshape`, `deltaAssign`, `deltaInput`, `deltaAdd_self`, `deltaAdd_lt`, `deltaAdd_of_gt`,
  `deltaConvStep_eq_sum_Icc`, `deltaInput_eq_add_diffMatrix_transpose`, `deltaConvKickstart`,
  `deltaConvAt`, and `deltaConvAt_eq_sum_range`.
* **Exact chain-rule gradient**: `weightScaleMatrix`, `weightScaleMatrix_transpose_mulVec`,
  `dotProduct_weightScaleMatrix_mulVec`, `backpropStepGrad`, `backpropGrad`, `dotProductCLM`,
  `hasFDerivAt_stepLoss`, `hasFDerivAt_recurrentLoss`, and `hasDerivAt_recurrentLoss_coord`.
* **Transpose omission analysis**: `zetaReshapeAt_transpose_of_eq`,
  `paperLiteralSquareBackpropStepGrad`, `paperLiteralSquareBackpropStepGrad_eq_backpropStepGrad`,
  `reshapeConvStepLoss`, `paperLiteralConvLayerGrad`, and
  `paperLiteralConvLayerGrad_ne_true_grad`.
* **Quasi-Newton BFGS & `(3/4)`-backtracking**: `initialApproxHessian`,
  `isSymm_initialApproxHessian`, `posDef_initialApproxHessian`, `quasiNewtonDirection`,
  `mulVec_quasiNewtonDirection`, `dotProduct_quasiNewtonDirection_lt_zero`,
  `exists_backtracking_step_lt`, `exists_recurrentLoss_backtracking_step_lt`,
  `paperBacktrackingBound`, `backtrackingLineSearch`, `backtrackingLineSearch_spec`,
  `quasiNewtonEpochStep`, `quasiNewtonEpochStep_spec`, and `bfgsUpdate_of_quasiNewtonEpochStep`.

## Source correspondence

`main.tex` (`arXiv:2503.19036`), Section "Recurrent Loss and
Backpropagation" (`\label{sec:backprop}`, lines 332–444):
* Objective $J(\boldsymbol{\omega})$ and $J_{\tau q}(\boldsymbol{\omega})$: `recurrentLoss`,
  `stepLoss`, `stepLoss_eq_norm_sq`.
* Table 1: `deltaAdd`, `deltaConvStep`, `deltaReshape`, `deltaAssign`,
  `deltaInput`.
* Table 2: `deltaConvKickstart`, unified in `deltaConvAt`.
* Gradient formula (line 345) and chain rule: `backpropGrad`, `hasFDerivAt_recurrentLoss`.
* Quasi-Newton update (`\label{eq:line_search_step}`, Eq. 15), initial Hessian (line 363),
  descent condition (`\label{eq:line_search_condition}`, Eq. 16), and `(3/4)`-backtracking
  (line 371): `initialApproxHessian`, `quasiNewtonDirection`, `backtrackingLineSearch`,
  `quasiNewtonEpochStep`, and `bfgsUpdate_of_quasiNewtonEpochStep`.

## Formalization Notes

* **Section "Recurrent Loss and Backpropagation" (`arXiv:2503.19036`, line 345)**: the displayed
  gradient omits the transpose on $Z_\tau^R(lh_t; \boldsymbol{\omega})$. Since $Z_\tau^R$ has
  dimensions $(N + 1) \times n$ and $\boldsymbol{\delta}_{\tau q}^C$ has length $N + 1$, the
  untransposed product $Z_\tau^R \boldsymbol{\delta}_{\tau q}^C$ is dimensionally undefined when
  $N + 1 \neq n$ (including all parameter choices in the paper, where $n \ll N$). In the square
  centered periodic case $N + 1 = 2m + 1$ (`zetaReshapeAt_transpose_of_eq`), $Z_\tau^R$ is
  accidentally symmetric (`paperLiteralSquareBackpropStepGrad_eq_backpropStepGrad`); for a general
  non-symmetric `3 × 3` reshape matrix, the untransposed formula disagrees with the true Fréchet
  gradient (`paperLiteralConvLayerGrad_ne_true_grad`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2503_19036

private lemma continuous_finset_sum_local {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [AddCommMonoid F] [ContinuousAdd F] {ι : Type*} (S : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Recurrent Loss Function -/

section RecurrentLoss

/-- Single-step squared Euclidean loss `J_{τ q}(ω)` at rollout horizon `q` beyond the `s`
kickstart values. -/
noncomputable def stepLoss (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (N + 1),
    (zetaAdd P c ν N m s α h_t u₀ q ω k - u_target (s + q) k) ^ 2

/-- Definitional unfolding of `stepLoss`. -/
theorem stepLoss_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    stepLoss P c ν N m s α h_t u₀ u_target q ω =
      (1 / 2 : ℝ) * ∑ k : Fin (N + 1),
        (zetaAdd P c ν N m s α h_t u₀ q ω k - u_target (s + q) k) ^ 2 := rfl

/-- Euclidean-norm formulation of `stepLoss`:
`(1 / 2) * ‖WithLp.toLp 2 (zetaAdd ... q ω - u_target (s + q))‖ ^ 2`. -/
theorem stepLoss_eq_norm_sq (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    stepLoss P c ν N m s α h_t u₀ u_target q ω =
      (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 (zetaAdd P c ν N m s α h_t u₀ q ω - u_target (s + q))‖ ^ 2 := by
  rw [stepLoss_def, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `stepLoss`. -/
theorem stepLoss_nonneg (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    0 ≤ stepLoss P c ν N m s α h_t u₀ u_target q ω := by
  rw [stepLoss_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Vanishing characterization of `stepLoss`: `stepLoss ... = 0` if and only if the network
output matches `u_target (s + q)` at every spatial node. -/
theorem stepLoss_eq_zero_iff (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    stepLoss P c ν N m s α h_t u₀ u_target q ω = 0 ↔
      zetaAdd P c ν N m s α h_t u₀ q ω = u_target (s + q) := by
  rw [stepLoss_def, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [or_iff_right hhalf, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero, funext_iff]

private lemma contDiff_finset_sum_local {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (S : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ S, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smoothness (`C^∞`) of `stepLoss` in the parameter vector `ω`. -/
theorem contDiff_stepLoss (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (stepLoss P c ν N m s α h_t u₀ u_target q) := by
  have hfun : stepLoss P c ν N m s α h_t u₀ u_target q = fun ω ↦
      (1 / 2 : ℝ) * ∑ k : Fin (N + 1),
        (zetaAdd P c ν N m s α h_t u₀ q ω k - u_target (s + q) k) ^ 2 := rfl
  rw [hfun]
  refine contDiff_const.mul (contDiff_finset_sum_local Finset.univ _ fun k _ ↦ ?_)
  have hk := (contDiff_pi.mp (contDiff_zetaAdd P c ν N m s α h_t u₀ q)) k
  exact (hk.sub contDiff_const).pow 2

/-- Total recurrent loss `J(ω)` summed over `T` training trajectories and `Q` rollout steps. -/
noncomputable def recurrentLoss (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) : ℝ :=
  ∑ τ : Fin T, ∑ q : Fin Q, stepLoss P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω

/-- Definitional unfolding of `recurrentLoss`. -/
theorem recurrentLoss_def (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    recurrentLoss P c ν N m s T Q α h_t u₀ u_target ω =
      ∑ τ : Fin T, ∑ q : Fin Q, stepLoss P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω := rfl

/-- Nonnegativity of `recurrentLoss`. -/
theorem recurrentLoss_nonneg (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    0 ≤ recurrentLoss P c ν N m s T Q α h_t u₀ u_target ω := by
  rw [recurrentLoss_def]
  exact Finset.sum_nonneg fun τ _ ↦ Finset.sum_nonneg fun q _ ↦
    stepLoss_nonneg P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω

/-- Vanishing characterization of `recurrentLoss`: `recurrentLoss ... = 0` if and only if every
training trajectory matches its target across all `Q` rollout steps. -/
theorem recurrentLoss_eq_zero_iff (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    recurrentLoss P c ν N m s T Q α h_t u₀ u_target ω = 0 ↔
      ∀ (τ : Fin T) (q : Fin Q),
        zetaAdd P c ν N m s α h_t (u₀ τ) q.1 ω = u_target τ (s + q.1) := by
  rw [recurrentLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦
    Finset.sum_nonneg fun q _ ↦ stepLoss_nonneg P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun τ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    stepLoss_nonneg P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω]
  simp only [Finset.mem_univ, forall_true_left, stepLoss_eq_zero_iff]

/-- Smoothness (`C^∞`) of `recurrentLoss` in the parameter vector `ω`. -/
theorem contDiff_recurrentLoss (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (recurrentLoss P c ν N m s T Q α h_t u₀ u_target) := by
  have hfun : recurrentLoss P c ν N m s T Q α h_t u₀ u_target = fun ω ↦
      ∑ τ : Fin T, ∑ q : Fin Q, stepLoss P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω := rfl
  rw [hfun]
  exact contDiff_finset_sum_local Finset.univ _ fun τ _ ↦
    contDiff_finset_sum_local Finset.univ _ fun q _ ↦
      contDiff_stepLoss P c ν N m s α h_t (u₀ τ) (u_target τ) q.1

end RecurrentLoss

/-! ### 2. Backpropagation Intermediate Quantities (Tables 1 and 2) -/

section BackpropAdjoints

/-- Backward-pass additive-layer sensitivity `δ^+_{τ q}((s - 1 + l) h_t; ω)` for `0 ≤ l ≤ q`,
defined by downward recursion on `l` (terminating on `q - l`). -/
noncomputable def deltaAdd (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin (N + 1) → ℝ :=
  if _hlt : l < q then
    let dC : Fin (N + 1) → ℝ :=
      h_t • ∑ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j ↦ j.1 ≤ q - (l + 1)),
        α j • deltaAdd P c ν N m s α h_t u₀ u_target q (l + 1 + j.1) ω
    let dR : Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ :=
      Matrix.vecMulVec dC (networkStencilWeight P c ν N ω)
    let dA : Fin ((N + 1) * (2 * m + 1)) → ℝ :=
      ∑ j : Fin (2 * m + 1), (reshapeMatrix N (2 * m + 1) j)ᵀ *ᵥ (dR *ᵥ Pi.single j 1)
    deltaAdd P c ν N m s α h_t u₀ u_target q (l + 1) ω + (assignMatrix N m)ᵀ *ᵥ dA
  else if l = q then
    zetaAdd P c ν N m s α h_t u₀ q ω - u_target (s + q)
  else 0
termination_by q - l
decreasing_by all_goals omega

/-- Backward-pass rollout convolution-layer sensitivity `δ^C_{τ q}((s - 1 + l) h_t; ω)` for
`0 ≤ l ≤ q`. -/
noncomputable def deltaConvStep (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin (N + 1) → ℝ :=
  h_t • ∑ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j ↦ j.1 ≤ q - l),
    α j • deltaAdd P c ν N m s α h_t u₀ u_target q (l + j.1) ω

/-- Definitional unfolding of `deltaConvStep`. -/
theorem deltaConvStep_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvStep P c ν N m s α h_t u₀ u_target q l ω =
      h_t • ∑ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j ↦ j.1 ≤ q - l),
        α j • deltaAdd P c ν N m s α h_t u₀ u_target q (l + j.1) ω := rfl

/-- Backward-pass reshape-layer sensitivity `Δ^R_{τ q}((s - 1 + l) h_t; ω)`. -/
noncomputable def deltaReshape (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) : Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ :=
  Matrix.vecMulVec (deltaConvStep P c ν N m s α h_t u₀ u_target q l ω)
    (networkStencilWeight P c ν N ω)

/-- Definitional unfolding of `deltaReshape`. -/
theorem deltaReshape_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaReshape P c ν N m s α h_t u₀ u_target q l ω =
      Matrix.vecMulVec (deltaConvStep P c ν N m s α h_t u₀ u_target q l ω)
        (networkStencilWeight P c ν N ω) := rfl

@[simp, grind =]
theorem deltaReshape_apply (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) (i : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    deltaReshape P c ν N m s α h_t u₀ u_target q l ω i j =
      deltaConvStep P c ν N m s α h_t u₀ u_target q l ω i * networkStencilWeight P c ν N ω j :=
  rfl

/-- Backward-pass assignment-layer sensitivity `δ^A_{τ q}((s - 1 + l) h_t; ω)`. -/
noncomputable def deltaAssign (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin ((N + 1) * (2 * m + 1)) → ℝ :=
  ∑ j : Fin (2 * m + 1),
    (reshapeMatrix N (2 * m + 1) j)ᵀ *ᵥ
      (deltaReshape P c ν N m s α h_t u₀ u_target q l ω *ᵥ Pi.single j 1)

/-- Definitional unfolding of `deltaAssign`. -/
theorem deltaAssign_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaAssign P c ν N m s α h_t u₀ u_target q l ω =
      ∑ j : Fin (2 * m + 1),
        (reshapeMatrix N (2 * m + 1) j)ᵀ *ᵥ
          (deltaReshape P c ν N m s α h_t u₀ u_target q l ω *ᵥ Pi.single j 1) := rfl

@[simp]
theorem deltaAssign_assignIdx (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) (i : Fin (N + 1)) (j : Fin (2 * m + 1)) :
    deltaAssign P c ν N m s α h_t u₀ u_target q l ω (assignIdx N (2 * m + 1) i j) =
      deltaReshape P c ν N m s α h_t u₀ u_target q l ω i j :=
  sum_reshapeMatrix_transpose_mulVec_assignIdx N (2 * m + 1)
    (deltaReshape P c ν N m s α h_t u₀ u_target q l ω) i j

/-- Backward-pass input-layer sensitivity `δ^I_{τ q}((s - 1 + l) h_t; ω)`. -/
noncomputable def deltaInput (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin (N + 1) → ℝ :=
  deltaAdd P c ν N m s α h_t u₀ u_target q l ω +
    (assignMatrix N m)ᵀ *ᵥ deltaAssign P c ν N m s α h_t u₀ u_target q l ω

/-- Definitional unfolding of `deltaInput`. -/
theorem deltaInput_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaInput P c ν N m s α h_t u₀ u_target q l ω =
      deltaAdd P c ν N m s α h_t u₀ u_target q l ω +
        (assignMatrix N m)ᵀ *ᵥ deltaAssign P c ν N m s α h_t u₀ u_target q l ω := rfl

/-- Terminal adjoint boundary value (`l = q`):
`deltaAdd ... q q ω = zetaAdd ... q ω - u_target (s + q)`. -/
@[simp]
theorem deltaAdd_self (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaAdd P c ν N m s α h_t u₀ u_target q q ω =
      zetaAdd P c ν N m s α h_t u₀ q ω - u_target (s + q) := by
  rw [deltaAdd]; split_ifs <;> first | rfl | omega

/-- Backward additive-layer adjoint recurrence (`0 ≤ l < q`):
`deltaAdd ... q l ω = deltaInput ... q (l + 1) ω`. -/
theorem deltaAdd_lt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    {q l : ℕ} (hl : l < q) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaAdd P c ν N m s α h_t u₀ u_target q l ω =
      deltaInput P c ν N m s α h_t u₀ u_target q (l + 1) ω := by
  rw [deltaAdd]; split_ifs; rfl

/-- Vanishing of `deltaAdd` beyond horizon `q`. -/
theorem deltaAdd_of_gt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    {q l : ℕ} (hl : q < l) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaAdd P c ν N m s α h_t u₀ u_target q l ω = 0 := by
  rw [deltaAdd]; split_ifs <;> first | rfl | omega

/-- Explicit `Finset.Icc 0 (min (s - 1) (q - l))` form of `deltaConvStep` for `1 ≤ s`. -/
theorem deltaConvStep_eq_sum_Icc (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvStep P c ν N m s α h_t u₀ u_target q l ω =
      h_t • ∑ j ∈ Finset.Icc 0 (min (s - 1) (q - l)),
        if hj : j < s then
          α ⟨j, hj⟩ • deltaAdd P c ν N m s α h_t u₀ u_target q (l + j) ω
        else 0 := by
  rw [deltaConvStep_def]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Icc, Nat.zero_le, le_min_iff, true_and]
    exact ⟨by omega, hj⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_Icc, Nat.zero_le, le_min_iff, true_and] at hb
    refine ⟨⟨b, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hb.2
  · intro j _
    split_ifs with h
    · rfl
    · exact absurd j.isLt h

/-- Adjoint matrix identity for `deltaInput`: propagating through `deltaReshape` and `deltaAssign`
reduces to `(diffMatrix N m (networkStencilWeight P c ν N ω))ᵀ *ᵥ deltaConvStep ...`. -/
theorem deltaInput_eq_add_diffMatrix_transpose (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaInput P c ν N m s α h_t u₀ u_target q l ω =
      deltaAdd P c ν N m s α h_t u₀ u_target q l ω +
        (diffMatrix N m (networkStencilWeight P c ν N ω))ᵀ *ᵥ
          deltaConvStep P c ν N m s α h_t u₀ u_target q l ω := by
  rw [deltaInput_def, deltaAssign_def, deltaReshape_def,
    assignMatrix_transpose_sum_reshapeMatrix_transpose_vecMulVec]

/-- Backward-pass kickstart convolution sensitivity `δ^C_{τ q}(r h_t; ω)` for `0 ≤ r < s - 1`.
-/
noncomputable def deltaConvKickstart (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin (N + 1) → ℝ :=
  h_t • ∑ j ∈ Finset.Icc (s - r) (min s (s + q - r)),
    if hj : 1 ≤ j ∧ j - 1 < s then
      α ⟨j - 1, hj.2⟩ • deltaAdd P c ν N m s α h_t u₀ u_target q (r + j - s) ω
    else 0

/-- Definitional unfolding of `deltaConvKickstart`. -/
theorem deltaConvKickstart_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvKickstart P c ν N m s α h_t u₀ u_target q r ω =
      h_t • ∑ j ∈ Finset.Icc (s - r) (min s (s + q - r)),
        if hj : 1 ≤ j ∧ j - 1 < s then
          α ⟨j - 1, hj.2⟩ • deltaAdd P c ν N m s α h_t u₀ u_target q (r + j - s) ω
        else 0 := rfl

/-- Unified convolution-layer sensitivity `δ^C_{τ q}(r h_t; ω)` across both the kickstart regime
`r < s - 1` and the rollout regime `s - 1 ≤ r ≤ s - 1 + q`. -/
noncomputable def deltaConvAt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin (N + 1) → ℝ :=
  if r < s - 1 then deltaConvKickstart P c ν N m s α h_t u₀ u_target q r ω
  else if r ≤ s - 1 + q then deltaConvStep P c ν N m s α h_t u₀ u_target q (r - (s - 1)) ω
  else 0

/-- Definitional unfolding of `deltaConvAt`. -/
theorem deltaConvAt_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvAt P c ν N m s α h_t u₀ u_target q r ω =
      if r < s - 1 then deltaConvKickstart P c ν N m s α h_t u₀ u_target q r ω
      else if r ≤ s - 1 + q then deltaConvStep P c ν N m s α h_t u₀ u_target q (r - (s - 1)) ω
      else 0 := rfl

theorem deltaConvAt_of_lt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    {q r : ℕ} (hr : r < s - 1) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvAt P c ν N m s α h_t u₀ u_target q r ω =
      deltaConvKickstart P c ν N m s α h_t u₀ u_target q r ω := by
  rw [deltaConvAt_def]; split_ifs; rfl

theorem deltaConvAt_of_ge_of_le (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    {q r : ℕ} (hr1 : s - 1 ≤ r) (hr2 : r ≤ s - 1 + q) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvAt P c ν N m s α h_t u₀ u_target q r ω =
      deltaConvStep P c ν N m s α h_t u₀ u_target q (r - (s - 1)) ω := by
  rw [deltaConvAt_def]; split_ifs <;> first | rfl | omega

theorem deltaConvAt_of_gt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    {q r : ℕ} (hr : s - 1 + q < r) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvAt P c ν N m s α h_t u₀ u_target q r ω = 0 := by
  rw [deltaConvAt_def]; split_ifs <;> first | rfl | omega

/-- Unified index-reordering identity for `1 ≤ s`: at every time index `r`, `deltaConvAt` collects
all `(l, j)` pairs (`0 ≤ l ≤ q`, `j : Fin s`) whose convolution readout index `s - 1 + l - j`
equals `r`. -/
theorem deltaConvAt_eq_sum_range (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaConvAt P c ν N m s α h_t u₀ u_target q r ω =
      h_t • ∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
        if s - 1 + l - j.1 = r then
          α j • deltaAdd P c ν N m s α h_t u₀ u_target q l ω
        else 0 := by
  have hrhs_eq :
      (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
        if s - 1 + l - j.1 = r then
          α j • deltaAdd P c ν N m s α h_t u₀ u_target q l ω
        else 0) =
      ∑ p ∈ (Finset.range (q + 1) ×ˢ (Finset.univ : Finset (Fin s))).filter
          (fun p ↦ s - 1 + p.1 - p.2.1 = r),
        α p.2 • deltaAdd P c ν N m s α h_t u₀ u_target q p.1 ω := by
    rw [Finset.sum_filter, ← Finset.sum_product']
  rw [hrhs_eq]
  by_cases hr1 : r < s - 1
  · rw [deltaConvAt_of_lt P c ν N m s α h_t u₀ u_target hr1, deltaConvKickstart_def]
    congr 1
    refine (Finset.sum_bij (fun j _ ↦ (r + j - s, ⟨j - 1, by
        have := Finset.mem_Icc.mp ‹_›; omega⟩)) ?_ ?_ ?_ ?_)
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
        and_true]
      exact ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Icc] at hj₁ hj₂
      have h2 := congrArg (fun p : ℕ × Fin s ↦ p.2.1) heq
      dsimp only at h2
      omega
    · rintro ⟨l, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
        and_true] at hp
      refine ⟨j.1 + 1, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · ext
        · dsimp only; omega
        · dsimp only; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      split_ifs <;> first | rfl | omega
  · by_cases hr2 : r ≤ s - 1 + q
    · rw [deltaConvAt_of_ge_of_le P c ν N m s α h_t u₀ u_target (not_lt.mp hr1) hr2,
        deltaConvStep_def]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ (r - (s - 1) + j.1, j)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
          and_true]
        exact ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq
        exact congrArg Prod.snd heq
      · rintro ⟨l, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
          and_true] at hp
        refine ⟨j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext
          · dsimp only; omega
          · rfl
      · intro j _; rfl
    · rw [deltaConvAt_of_gt P c ν N m s α h_t u₀ u_target (not_le.mp hr2)]
      have hempty : ((Finset.range (q + 1) ×ˢ (Finset.univ : Finset (Fin s))).filter
          (fun p ↦ s - 1 + p.1 - p.2.1 = r)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨l, j⟩ hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp
        omega
      rw [hempty, Finset.sum_empty, smul_zero]

end BackpropAdjoints

/-! ### 3. Weight-Scaling Block Matrix and Exact Chain-Rule Gradient -/

section ChainRuleBackprop

/-- The `2n × n` parameter-scaling block matrix `[-(c / h_x) I_n ; (ν / h_x^2) I_n]`. -/
noncomputable def weightScaleMatrix (P c ν : ℝ) (N n : ℕ) :
    Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < n then
      if i.1 = j.1 then -(c / gridSpacing P N) else 0
    else
      if i.1 - n = j.1 then ν / gridSpacing P N ^ 2 else 0

/-- Definitional unfolding of `weightScaleMatrix`. -/
theorem weightScaleMatrix_def (P c ν : ℝ) (N n : ℕ) :
    weightScaleMatrix P c ν N n = Matrix.of fun i j ↦
      if i.1 < n then
        if i.1 = j.1 then -(c / gridSpacing P N) else 0
      else
        if i.1 - n = j.1 then ν / gridSpacing P N ^ 2 else 0 := rfl

@[simp, grind =]
theorem weightScaleMatrix_apply (P c ν : ℝ) (N n : ℕ) (i : Fin (2 * n)) (j : Fin n) :
    weightScaleMatrix P c ν N n i j =
      if i.1 < n then
        if i.1 = j.1 then -(c / gridSpacing P N) else 0
      else
        if i.1 - n = j.1 then ν / gridSpacing P N ^ 2 else 0 := rfl

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    (∑ i : Fin (2 * n), f i) =
      (∑ j : Fin n, f ⟨j.1, by omega⟩) + ∑ j : Fin n, f ⟨n + j.1, by omega⟩ := by
  let e : Fin (n + n) ≃ Fin (2 * n) := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_add]
  rfl

/-- Transpose action of `weightScaleMatrix`:
`(weightScaleMatrix P c ν N n)ᵀ *ᵥ dω = networkStencilWeight P c ν N dω`. -/
theorem weightScaleMatrix_transpose_mulVec (P c ν : ℝ) (N n : ℕ) (dω : Fin (2 * n) → ℝ) :
    (weightScaleMatrix P c ν N n)ᵀ *ᵥ dω = networkStencilWeight P c ν N dω := by
  ext j
  rw [Matrix.mulVec, dotProduct, sum_fin_two_mul n]
  simp only [Matrix.transpose_apply, weightScaleMatrix_apply, networkStencilWeight_apply]
  have h1 : (∑ k : Fin n, (if k.1 < n then if k.1 = j.1 then -(c / gridSpacing P N) else 0
      else if k.1 - n = j.1 then ν / gridSpacing P N ^ 2 else 0) * dω ⟨k.1, by omega⟩) =
      -(c / gridSpacing P N) * dω ⟨j.1, by omega⟩ := by
    rw [Finset.sum_eq_single j]
    · simp [j.isLt]
    · intro k _ hk
      have hne : k.1 ≠ j.1 := Fin.val_ne_of_ne hk
      simp [k.isLt, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have h2 : (∑ k : Fin n, (if n + k.1 < n then if n + k.1 = j.1 then -(c / gridSpacing P N) else 0
      else if n + k.1 - n = j.1 then ν / gridSpacing P N ^ 2 else 0) *
      dω ⟨n + k.1, by omega⟩) =
      (ν / gridSpacing P N ^ 2) * dω ⟨n + j.1, by omega⟩ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have hne : k.1 ≠ j.1 := Fin.val_ne_of_ne hk
      have hnot : ¬ n + k.1 < n := by omega
      simp [hnot, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [h1, h2]

/-- Adjoint pairing for `weightScaleMatrix`:
`(weightScaleMatrix P c ν N n *ᵥ v) ⬝ᵥ dω = v ⬝ᵥ networkStencilWeight P c ν N dω`. -/
theorem dotProduct_weightScaleMatrix_mulVec (P c ν : ℝ) (N n : ℕ)
    (v : Fin n → ℝ) (dω : Fin (2 * n) → ℝ) :
    (weightScaleMatrix P c ν N n *ᵥ v) ⬝ᵥ dω = v ⬝ᵥ networkStencilWeight P c ν N dω := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    weightScaleMatrix_transpose_mulVec, dotProduct_comm]

/-- Repaired single-step backpropagation gradient `∇_ω J_{τ q}(ω)` (including the transpose on
`zetaReshapeAt`). -/
noncomputable def backpropStepGrad (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin (2 * (2 * m + 1)) → ℝ :=
  weightScaleMatrix P c ν N (2 * m + 1) *ᵥ
    ∑ r ∈ Finset.range (s + q),
      (zetaReshapeAt P c ν N m s α h_t u₀ r ω)ᵀ *ᵥ
        deltaConvAt P c ν N m s α h_t u₀ u_target q r ω

/-- Definitional unfolding of `backpropStepGrad`. -/
theorem backpropStepGrad_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ) (q : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    backpropStepGrad P c ν N m s α h_t u₀ u_target q ω =
      weightScaleMatrix P c ν N (2 * m + 1) *ᵥ
        ∑ r ∈ Finset.range (s + q),
          (zetaReshapeAt P c ν N m s α h_t u₀ r ω)ᵀ *ᵥ
            deltaConvAt P c ν N m s α h_t u₀ u_target q r ω := rfl

/-- Repaired total backpropagation gradient `∇_ω J(ω)` (including the transpose on
`zetaReshapeAt`). -/
noncomputable def backpropGrad (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) : Fin (2 * (2 * m + 1)) → ℝ :=
  weightScaleMatrix P c ν N (2 * m + 1) *ᵥ
    ∑ τ : Fin T, ∑ q : Fin Q, ∑ r ∈ Finset.range (s + q.1),
      (zetaReshapeAt P c ν N m s α h_t (u₀ τ) r ω)ᵀ *ᵥ
        deltaConvAt P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 r ω

/-- Definitional unfolding of `backpropGrad`. -/
theorem backpropGrad_def (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    backpropGrad P c ν N m s T Q α h_t u₀ u_target ω =
      weightScaleMatrix P c ν N (2 * m + 1) *ᵥ
        ∑ τ : Fin T, ∑ q : Fin Q, ∑ r ∈ Finset.range (s + q.1),
          (zetaReshapeAt P c ν N m s α h_t (u₀ τ) r ω)ᵀ *ᵥ
            deltaConvAt P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 r ω := rfl

/-- Linearity decomposition of `backpropGrad` into the double sum of `backpropStepGrad`. -/
theorem backpropGrad_eq_sum_backpropStepGrad (P c ν : ℝ) (N m s T Q : ℕ) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ) (u_target : Fin T → ℕ → Fin (N + 1) → ℝ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    backpropGrad P c ν N m s T Q α h_t u₀ u_target ω =
      ∑ τ : Fin T, ∑ q : Fin Q,
        backpropStepGrad P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω := by
  rw [backpropGrad_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Matrix.mulVec_sum]
  rfl

/-- Continuous linear functional `v ↦ g ⬝ᵥ v` on `Fin d → ℝ` representing a Fréchet gradient. -/
def dotProductCLM {d : ℕ} (g : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ where
  toFun v := g ⬝ᵥ v
  map_add' _ _ := dotProduct_add g _ _
  map_smul' c v := by simp [dotProduct_smul, smul_eq_mul]
  cont := by
    exact continuous_finset_sum_local Finset.univ _ fun i _ ↦
      continuous_const.mul (continuous_apply i)

/-- Definitional unfolding of `dotProductCLM`. -/
theorem dotProductCLM_def {d : ℕ} (g : Fin d → ℝ) (v : Fin d → ℝ) :
    dotProductCLM g v = g ⬝ᵥ v := rfl

@[simp, grind =]
theorem dotProductCLM_apply {d : ℕ} (g v : Fin d → ℝ) :
    dotProductCLM g v = g ⬝ᵥ v := rfl

private noncomputable def stencilWeightCLM (P c ν : ℝ) (N n : ℕ) :
    (Fin (2 * n) → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun ω := networkStencilWeight P c ν N ω
  map_add' ω₁ ω₂ := by ext j; simp only [networkStencilWeight_apply, Pi.add_apply]; ring
  map_smul' a ω := by
    ext j
    simp only [networkStencilWeight_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  cont := continuous_pi fun j ↦
    (continuous_const.mul (continuous_apply (⟨j.1, by omega⟩ : Fin (2 * n)))).add
      (continuous_const.mul (continuous_apply (⟨n + j.1, by omega⟩ : Fin (2 * n))))

private noncomputable def diffMatrixStepCLM (P c ν : ℝ) (N m : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) (v : Fin (N + 1) → ℝ)
    (dv : (Fin (2 * (2 * m + 1)) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) :
    (Fin (2 * (2 * m + 1)) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) where
  toFun dω :=
    diffMatrix N m (networkStencilWeight P c ν N ω) *ᵥ dv dω +
      diffMatrix N m (networkStencilWeight P c ν N dω) *ᵥ v
  map_add' d₁ d₂ := by
    rw [map_add, Matrix.mulVec_add]
    have hlin := (stencilWeightCLM P c ν N (2 * m + 1)).map_add d₁ d₂
    change networkStencilWeight P c ν N (d₁ + d₂) =
      networkStencilWeight P c ν N d₁ + networkStencilWeight P c ν N d₂ at hlin
    rw [hlin, diffMatrix_add, Matrix.add_mulVec]; abel
  map_smul' a dω := by
    rw [map_smul, Matrix.mulVec_smul]
    have hsm := (stencilWeightCLM P c ν N (2 * m + 1)).map_smul a dω
    change networkStencilWeight P c ν N (a • dω) = a • networkStencilWeight P c ν N dω at hsm
    rw [hsm, diffMatrix_smul, Matrix.smul_mulVec, smul_add]; rfl
  cont := by
    refine Continuous.add ?_ ?_
    · refine continuous_pi fun _ ↦ continuous_finset_sum_local Finset.univ _ fun l _ ↦
        continuous_const.mul ((continuous_apply l).comp dv.continuous)
    · refine continuous_pi fun _ ↦ ?_
      simp_rw [diffMatrix_mulVec]
      exact continuous_finset_sum_local Finset.univ _ fun j _ ↦
        ((continuous_apply j).comp (stencilWeightCLM P c ν N (2 * m + 1)).continuous).mul
          continuous_const

private lemma hasFDerivAt_diffMatrix_mulVec (P c ν : ℝ) (N m : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ)
    {g : (Fin (2 * (2 * m + 1)) → ℝ) → Fin (N + 1) → ℝ}
    {dg : (Fin (2 * (2 * m + 1)) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)}
    (hg : HasFDerivAt g dg ω) :
    HasFDerivAt
      (fun ω' ↦ zetaConv P c ν N m ω' (zetaReshape N (2 * m + 1) (zetaAssign N m (g ω'))))
      (diffMatrixStepCLM P c ν N m ω (g ω) dg) ω := by
  let fCLM : Fin (N + 1) → (Fin (2 * (2 * m + 1)) → ℝ) →L[ℝ] ℝ := fun k ↦
    ∑ j : Fin (2 * m + 1),
      (networkStencilWeight P c ν N ω j •
          ((ContinuousLinearMap.proj (R := ℝ) (periodicStencilCol N m k j)).comp dg) +
        g ω (periodicStencilCol N m k j) •
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (stencilWeightCLM P c ν N (2 * m + 1))))
  have hpi : HasFDerivAt
      (fun ω' k ↦ ∑ j : Fin (2 * m + 1),
        networkStencilWeight P c ν N ω' j * g ω' (periodicStencilCol N m k j))
      (ContinuousLinearMap.pi fCLM) ω := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hw : HasFDerivAt (fun ω' ↦ networkStencilWeight P c ν N ω' j)
        ((ContinuousLinearMap.proj (R := ℝ) j).comp (stencilWeightCLM P c ν N (2 * m + 1))) ω :=
      ((ContinuousLinearMap.proj (R := ℝ) j).comp
        (stencilWeightCLM P c ν N (2 * m + 1))).hasFDerivAt
    have hgk : HasFDerivAt (fun ω' ↦ g ω' (periodicStencilCol N m k j))
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (N + 1) ↦ ℝ) (periodicStencilCol N m k j)).comp dg) ω :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (N + 1) ↦ ℝ) (periodicStencilCol N m k j)).hasFDerivAt.comp ω hg
    exact hw.mul hgk
  have hfun : (fun ω' ↦ zetaConv P c ν N m ω' (zetaReshape N (2 * m + 1) (zetaAssign N m (g ω')))) =
      fun ω' k ↦ ∑ j : Fin (2 * m + 1),
        networkStencilWeight P c ν N ω' j * g ω' (periodicStencilCol N m k j) := by
    funext ω' k; rw [zetaConv_zetaReshape_zetaAssign, diffMatrix_mulVec]
  rw [hfun]
  refine hpi.congr_fderiv ?_
  ext dω k
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_sum, add_apply, smul_apply, Finset.sum_apply,
    smul_eq_mul, diffMatrixStepCLM, stencilWeightCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, fCLM]
  rw [diffMatrix_mulVec, diffMatrix_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private noncomputable def fderivNetworkState (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    ℕ → ((Fin (2 * (2 * m + 1)) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
  | r =>
    if _hr : r < s then 0
    else if _hs : 0 < s then
      fderivNetworkState P c ν N m s α h_t u₀ ω (r - 1) +
        h_t • ∑ j : Fin s,
          α j • diffMatrixStepCLM P c ν N m ω
            (networkState P c ν N m s α h_t u₀ ω (r - 1 - j.1))
            (fderivNetworkState P c ν N m s α h_t u₀ ω (r - 1 - j.1))
    else 0
termination_by r => r
decreasing_by all_goals omega

private lemma fderivNetworkState_lt (P c ν : ℝ) (N m : ℕ) {s : ℕ} (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    {r : ℕ} (hr : r < s) :
    fderivNetworkState P c ν N m s α h_t u₀ ω r = 0 := by
  rw [fderivNetworkState]; split_ifs; rfl

private lemma fderivNetworkState_succ_of_le (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (α : Fin s → ℝ) (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    {k : ℕ} (hk : s - 1 ≤ k) :
    fderivNetworkState P c ν N m s α h_t u₀ ω (k + 1) =
      fderivNetworkState P c ν N m s α h_t u₀ ω k +
        h_t • ∑ j : Fin s,
          α j • diffMatrixStepCLM P c ν N m ω
            (networkState P c ν N m s α h_t u₀ ω (k - j.1))
            (fderivNetworkState P c ν N m s α h_t u₀ ω (k - j.1)) := by
  rw [fderivNetworkState]; split_ifs <;> first | rfl | omega

private lemma hasFDerivAt_networkState (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) (r : ℕ) :
    HasFDerivAt (fun ω' ↦ networkState P c ν N m s α h_t u₀ ω' r)
      (fderivNetworkState P c ν N m s α h_t u₀ ω r) ω := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have hfun : (fun ω' ↦ networkState P c ν N m s α h_t u₀ ω' r) =
        if hr : r < s then fun _ ↦ u₀ ⟨r, hr⟩
        else if _hs : 0 < s then fun ω' ↦
          networkState P c ν N m s α h_t u₀ ω' (r - 1) +
            h_t • ∑ j : Fin s,
              α j • zetaConv P c ν N m ω' (zetaReshape N (2 * m + 1)
                (zetaAssign N m (networkState P c ν N m s α h_t u₀ ω' (r - 1 - j.1))))
        else fun _ ↦ 0 := by
      funext ω'; rw [networkState_def]; split_ifs <;> rfl
    rw [hfun, fderivNetworkState]
    split_ifs with hr hs
    · exact hasFDerivAt_const _ _
    · refine (ih (r - 1) (by omega)).add (HasFDerivAt.const_smul ?_ h_t)
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      exact HasFDerivAt.const_smul
        (hasFDerivAt_diffMatrix_mulVec P c ν N m ω (ih (r - 1 - j.1) (by omega))) (α j)
    · exact hasFDerivAt_const _ _

private lemma diffMatrix_mulVec_eq_zetaReshapeAt_mulVec (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    (w : Fin (2 * m + 1) → ℝ) :
    diffMatrix N m w *ᵥ networkState P c ν N m s α h_t u₀ ω r =
      zetaReshapeAt P c ν N m s α h_t u₀ r ω *ᵥ w := by
  ext k; rw [diffMatrix_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zetaReshapeAt_def, zetaAssignAt_def, zetaReshape_zetaAssign, mul_comm]

private lemma adjoint_telescoping_identity (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (α : Fin s → ℝ) (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q : ℕ) (ω dω : Fin (2 * (2 * m + 1)) → ℝ) :
    deltaAdd P c ν N m s α h_t u₀ u_target q q ω ⬝ᵥ
        fderivNetworkState P c ν N m s α h_t u₀ ω (s + q) dω =
      backpropStepGrad P c ν N m s α h_t u₀ u_target q ω ⬝ᵥ dω := by
  let d : ℕ → Fin (N + 1) → ℝ := fun r ↦ fderivNetworkState P c ν N m s α h_t u₀ ω r dω
  let D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    diffMatrix N m (networkStencilWeight P c ν N ω)
  let dw : Fin (2 * m + 1) → ℝ := networkStencilWeight P c ν N dω
  let ZR : ℕ → Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ :=
    fun r ↦ zetaReshapeAt P c ν N m s α h_t u₀ r ω
  let δAdd : ℕ → Fin (N + 1) → ℝ := fun l ↦ deltaAdd P c ν N m s α h_t u₀ u_target q l ω
  let δConv : ℕ → Fin (N + 1) → ℝ := fun l ↦ deltaConvStep P c ν N m s α h_t u₀ u_target q l ω
  let δConvAt : ℕ → Fin (N + 1) → ℝ := fun r ↦ deltaConvAt P c ν N m s α h_t u₀ u_target q r ω
  have hd_lt : ∀ {r : ℕ}, r < s → d r = 0 := fun hr ↦ by
    simp only [d, fderivNetworkState_lt P c ν N m α h_t u₀ ω hr, zero_apply]
  have hd_step : ∀ l : ℕ, d (s + l) = d (s - 1 + l) +
      h_t • ∑ j : Fin s, α j • (D *ᵥ d (s - 1 + l - j.1) + ZR (s - 1 + l - j.1) *ᵥ dw) := by
    intro l
    have hsuc : s + l = (s - 1 + l) + 1 := by omega
    simp only [d]
    rw [hsuc, fderivNetworkState_succ_of_le P c ν N m hs α h_t u₀ ω (by omega)]
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, diffMatrixStepCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; rw [diffMatrix_mulVec_eq_zetaReshapeAt_mulVec]
  have hLHS_exp :
      (∑ l ∈ Finset.range (q + 1), δAdd l ⬝ᵥ d (s + l)) =
        (∑ l ∈ Finset.range (q + 1), δAdd l ⬝ᵥ d (s - 1 + l)) +
          (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
            (h_t * α j) * (δAdd l ⬝ᵥ (D *ᵥ d (s - 1 + l - j.1)))) +
          (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
            (h_t * α j) * (δAdd l ⬝ᵥ (ZR (s - 1 + l - j.1) *ᵥ dw))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hd_step l, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum, Finset.mul_sum]
    have hsplit : (∑ j : Fin s, h_t * (δAdd l ⬝ᵥ (α j • (D *ᵥ d (s - 1 + l - j.1) +
        ZR (s - 1 + l - j.1) *ᵥ dw)))) =
        (∑ j : Fin s, (h_t * α j) * (δAdd l ⬝ᵥ (D *ᵥ d (s - 1 + l - j.1)))) +
        (∑ j : Fin s, (h_t * α j) * (δAdd l ⬝ᵥ (ZR (s - 1 + l - j.1) *ᵥ dw))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_add]; ring
    rw [hsplit, add_assoc]
  have hTerm1 :
      (∑ l ∈ Finset.range (q + 1), δAdd l ⬝ᵥ d (s - 1 + l)) =
        ∑ k ∈ Finset.range q, δAdd (k + 1) ⬝ᵥ d (s + k) := by
    rw [Finset.sum_range_succ']
    have h0 : δAdd 0 ⬝ᵥ d (s - 1 + 0) = 0 := by rw [add_zero, hd_lt (by omega), dotProduct_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show s - 1 + (k + 1) = s + k by omega]
  have hregroup : ∀ (F : ℕ → Fin (N + 1) → ℝ),
      (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s, (h_t * α j) * (δAdd l ⬝ᵥ F (s - 1 + l - j.1))) =
        ∑ r ∈ Finset.range (s + q), δConvAt r ⬝ᵥ F r := by
    intro F
    have h1 : ∀ l ∈ Finset.range (q + 1), ∀ j : Fin s,
        (h_t * α j) * (δAdd l ⬝ᵥ F (s - 1 + l - j.1)) =
          ∑ r ∈ Finset.range (s + q),
            (if s - 1 + l - j.1 = r then (h_t • (α j • δAdd l)) else 0) ⬝ᵥ F r := by
      intro l hl j
      have hl' : l ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hr_mem : s - 1 + l - j.1 ∈ Finset.range (s + q) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (s - 1 + l - j.1)]
      · simp [smul_eq_mul, mul_assoc]
      · intro r _ hr; simp [Ne.symm hr]
      · intro hmem; exact False.elim (hmem hr_mem)
    calc
      (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
          (h_t * α j) * (δAdd l ⬝ᵥ F (s - 1 + l - j.1)))
          = ∑ l ∈ Finset.range (q + 1), ∑ j : Fin s, ∑ r ∈ Finset.range (s + q),
              (if s - 1 + l - j.1 = r then (h_t • (α j • δAdd l)) else 0) ⬝ᵥ F r := by
            refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun j _ ↦ h1 l hl j
      _ = ∑ r ∈ Finset.range (s + q), ∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
            (if s - 1 + l - j.1 = r then (h_t • (α j • δAdd l)) else 0) ⬝ᵥ F r := by
          rw [Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm]
          exact Finset.sum_comm
      _ = ∑ r ∈ Finset.range (s + q), δConvAt r ⬝ᵥ F r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [← sum_dotProduct]; congr 1
          dsimp only [δConvAt]
          rw [deltaConvAt_eq_sum_range P c ν N m hs α h_t u₀ u_target q r ω, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> first | rfl | simp [smul_zero]
  have hTerm2 :
      (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
          (h_t * α j) * (δAdd l ⬝ᵥ (D *ᵥ d (s - 1 + l - j.1)))) =
        ∑ k ∈ Finset.range q, (Dᵀ *ᵥ δConv (k + 1)) ⬝ᵥ d (s + k) := by
    rw [hregroup (fun r ↦ D *ᵥ d r), Finset.sum_range_add]
    have hkick0 : (∑ r ∈ Finset.range s, δConvAt r ⬝ᵥ (D *ᵥ d r)) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [hd_lt (Finset.mem_range.mp hr), Matrix.mulVec_zero, dotProduct_zero]
    rw [hkick0, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < q := Finset.mem_range.mp hk
    have hconv_eq : δConvAt (s + k) = δConv (k + 1) := by
      dsimp only [δConvAt, δConv]
      rw [deltaConvAt_of_ge_of_le P c ν N m s α h_t u₀ u_target (by omega) (by omega),
        show s + k - (s - 1) = k + 1 by omega]
    rw [hconv_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hTerm12 :
      (∑ l ∈ Finset.range (q + 1), δAdd l ⬝ᵥ d (s - 1 + l)) +
        (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
          (h_t * α j) * (δAdd l ⬝ᵥ (D *ᵥ d (s - 1 + l - j.1)))) =
        ∑ k ∈ Finset.range q, δAdd k ⬝ᵥ d (s + k) := by
    rw [hTerm1, hTerm2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← add_dotProduct]; congr 1
    have hstep := deltaInput_eq_add_diffMatrix_transpose P c ν N m s α h_t u₀ u_target q (k + 1) ω
    rw [← deltaAdd_lt P c ν N m s α h_t u₀ u_target (Finset.mem_range.mp hk) ω] at hstep
    exact hstep.symm
  have hTerm3 :
      (∑ l ∈ Finset.range (q + 1), ∑ j : Fin s,
          (h_t * α j) * (δAdd l ⬝ᵥ (ZR (s - 1 + l - j.1) *ᵥ dw))) =
        backpropStepGrad P c ν N m s α h_t u₀ u_target q ω ⬝ᵥ dω := by
    rw [hregroup (fun r ↦ ZR r *ᵥ dw), backpropStepGrad_def, dotProduct_weightScaleMatrix_mulVec,
      sum_dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hfull : (∑ k ∈ Finset.range q, δAdd k ⬝ᵥ d (s + k)) + δAdd q ⬝ᵥ d (s + q) =
      (∑ k ∈ Finset.range q, δAdd k ⬝ᵥ d (s + k)) +
        backpropStepGrad P c ν N m s α h_t u₀ u_target q ω ⬝ᵥ dω := by
    rw [← Finset.sum_range_succ, hLHS_exp, hTerm12, hTerm3]
  exact add_left_cancel hfull

/-- **Exact chain-rule backpropagation theorem for a single step loss** (`1 ≤ s`):
the Fréchet derivative of `ω ↦ stepLoss ... q ω` at `ω` is
`dotProductCLM (backpropStepGrad ... q ω)`. -/
theorem hasFDerivAt_stepLoss (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (u_target : ℕ → Fin (N + 1) → ℝ)
    (q : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    HasFDerivAt (stepLoss P c ν N m s α h_t u₀ u_target q)
      (dotProductCLM (backpropStepGrad P c ν N m s α h_t u₀ u_target q ω)) ω := by
  have hfun : stepLoss P c ν N m s α h_t u₀ u_target q = fun ω' ↦
      ∑ k : Fin (N + 1), (1 / 2 : ℝ) *
        (networkState P c ν N m s α h_t u₀ ω' (s + q) k - u_target (s + q) k) ^ 2 := by
    funext ω'; rw [stepLoss_def, zetaAdd_eq_networkState P c ν N m hs, Finset.mul_sum]
  rw [hfun]
  have hstate := hasFDerivAt_networkState P c ν N m s α h_t u₀ ω (s + q)
  set df := fderivNetworkState P c ν N m s α h_t u₀ ω (s + q)
  have hterm : ∀ k : Fin (N + 1),
      HasFDerivAt
        (fun ω' ↦ (1 / 2 : ℝ) * (networkState P c ν N m s α h_t u₀ ω' (s + q) k -
          u_target (s + q) k) ^ 2)
        ((networkState P c ν N m s α h_t u₀ ω (s + q) k - u_target (s + q) k) •
          ((ContinuousLinearMap.proj (R := ℝ) k).comp df)) ω := by
    intro k
    have hk := ((ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp ω hstate).sub_const
      (u_target (s + q) k)
    refine ((hk.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext dω
    simp [ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  refine hsum.congr_fderiv ?_
  ext dω
  simp only [dotProductCLM_apply, FunLike.coe_sum, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, smul_eq_mul]
  rw [← adjoint_telescoping_identity P c ν N m hs α h_t u₀ u_target q ω dω,
    deltaAdd_self, zetaAdd_eq_networkState P c ν N m hs]
  rfl

/-- **Exact chain-rule backpropagation theorem for the total recurrent loss** (`1 ≤ s`):
the Fréchet derivative of `ω ↦ recurrentLoss ... ω` at `ω` is `dotProductCLM (backpropGrad ... ω)`.
-/
theorem hasFDerivAt_recurrentLoss (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (T Q : ℕ)
    (α : Fin s → ℝ) (h_t : ℝ) (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ)
    (u_target : Fin T → ℕ → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    HasFDerivAt (recurrentLoss P c ν N m s T Q α h_t u₀ u_target)
      (dotProductCLM (backpropGrad P c ν N m s T Q α h_t u₀ u_target ω)) ω := by
  have hfun : recurrentLoss P c ν N m s T Q α h_t u₀ u_target = fun ω' ↦
      ∑ τ : Fin T, ∑ q : Fin Q, stepLoss P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω' := rfl
  rw [hfun]
  have hsum : HasFDerivAt
      (fun ω' ↦ ∑ τ : Fin T, ∑ q : Fin Q,
        stepLoss P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω')
      (∑ τ : Fin T, ∑ q : Fin Q,
        dotProductCLM (backpropStepGrad P c ν N m s α h_t (u₀ τ) (u_target τ) q.1 ω)) ω :=
    HasFDerivAt.fun_sum fun τ _ ↦ HasFDerivAt.fun_sum fun q _ ↦
      hasFDerivAt_stepLoss P c ν N m hs α h_t (u₀ τ) (u_target τ) q.1 ω
  refine hsum.congr_fderiv ?_
  ext dω
  rw [dotProductCLM_apply, backpropGrad_eq_sum_backpropStepGrad, sum_dotProduct]
  simp only [FunLike.coe_sum, Finset.sum_apply, dotProductCLM_apply, sum_dotProduct]

/-- Coordinatewise partial derivative corollary: differentiating `recurrentLoss` along the `i`-th
coordinate direction `Pi.single i 1` recovers `backpropGrad ... ω i`. -/
theorem hasDerivAt_recurrentLoss_coord (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (T Q : ℕ)
    (α : Fin s → ℝ) (h_t : ℝ) (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ)
    (u_target : Fin T → ℕ → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    (i : Fin (2 * (2 * m + 1))) :
    HasDerivAt
      (fun ε : ℝ ↦ recurrentLoss P c ν N m s T Q α h_t u₀ u_target (ω + ε • Pi.single i 1))
      (backpropGrad P c ν N m s T Q α h_t u₀ u_target ω i) 0 := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hlin : HasDerivAt (fun ε : ℝ ↦ ω + ε • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add ω
  have hF : HasFDerivAt (recurrentLoss P c ν N m s T Q α h_t u₀ u_target)
      (dotProductCLM (backpropGrad P c ν N m s T Q α h_t u₀ u_target ω))
      (ω + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hasFDerivAt_recurrentLoss P c ν N m hs T Q α h_t u₀ u_target ω
  refine (hF.comp (0 : ℝ) hlin.hasFDerivAt).congr_fderiv ?_
  ext
  simp [ContinuousLinearMap.toSpanSingleton_apply, dotProductCLM_apply, dotProduct_single]

end ChainRuleBackprop

/-! ### 4. Transpose Omission Analysis (Line 345) -/

section TransposeErratum

/-- In the square centered periodic case `N = 2 * m` (`N + 1 = 2 * m + 1`), the reshape matrix
`zetaReshapeAt` is accidentally symmetric because `(k + j - m) mod (2 * m + 1)` is symmetric in
`k` and `j`. -/
theorem zetaReshapeAt_transpose_of_eq (P c ν : ℝ) (m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (2 * m + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    (zetaReshapeAt P c ν (2 * m) m s α h_t u₀ r ω)ᵀ =
      zetaReshapeAt P c ν (2 * m) m s α h_t u₀ r ω := by
  ext k j
  rw [Matrix.transpose_apply, zetaReshapeAt_def, zetaAssignAt_def, zetaReshape_zetaAssign,
    zetaReshape_zetaAssign]
  congr 1; refine Fin.ext ?_; simp only [periodicStencilCol_def]; congr 2; ring

/-- Untransposed gradient expression in the square `N = 2, m = 1` case (`N + 1 = 3 = 2 * m + 1`). -/
noncomputable def paperLiteralSquareBackpropStepGrad (P c ν : ℝ) (s : ℕ) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin 3 → ℝ) (u_target : ℕ → Fin 3 → ℝ) (q : ℕ)
    (ω : Fin 6 → ℝ) : Fin 6 → ℝ :=
  weightScaleMatrix P c ν 2 3 *ᵥ
    ∑ r ∈ Finset.range (s + q),
      zetaReshapeAt P c ν 2 1 s α h_t u₀ r ω *ᵥ
        deltaConvAt P c ν 2 1 s α h_t u₀ u_target q r ω

/-- Because `zetaReshapeAt` at `N = 2, m = 1` is symmetric (`zetaReshapeAt_transpose_of_eq`), the
untransposed square expression accidentally equals `backpropStepGrad` on centered periodic grids. -/
theorem paperLiteralSquareBackpropStepGrad_eq_backpropStepGrad (P c ν : ℝ) (s : ℕ)
    (α : Fin s → ℝ) (h_t : ℝ) (u₀ : Fin s → Fin 3 → ℝ) (u_target : ℕ → Fin 3 → ℝ) (q : ℕ)
    (ω : Fin 6 → ℝ) :
    paperLiteralSquareBackpropStepGrad P c ν s α h_t u₀ u_target q ω =
      backpropStepGrad P c ν 2 1 s α h_t u₀ u_target q ω := by
  rw [paperLiteralSquareBackpropStepGrad, backpropStepGrad_def]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [zetaReshapeAt_transpose_of_eq P c ν 1 s α h_t u₀ r ω]

/-- Single-step convolution loss `(1 / 2) ‖Z *ᵥ w(ω) - u_target‖_2^2` for a general `(N + 1) × n`
reshape matrix `Z`. -/
noncomputable def reshapeConvStepLoss (P c ν : ℝ) (N n : ℕ)
    (Z : Matrix (Fin (N + 1)) (Fin n) ℝ) (u_target : Fin (N + 1) → ℝ)
    (ω : Fin (2 * n) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (N + 1), (Z *ᵥ networkStencilWeight P c ν N ω - u_target) k ^ 2

/-- Untransposed gradient formula `W *ᵥ (Z *ᵥ δ)` for a square `3 × 3` reshape matrix `Z`
(`N = 2`, `n = 3`), omitting the transpose on `Z`. -/
noncomputable def paperLiteralConvLayerGrad (P c ν : ℝ)
    (Z : Matrix (Fin 3) (Fin 3) ℝ) (u_target : Fin 3 → ℝ) (ω : Fin 6 → ℝ) : Fin 6 → ℝ :=
  weightScaleMatrix P c ν 2 3 *ᵥ
    (Z *ᵥ (Z *ᵥ networkStencilWeight P c ν 2 ω - u_target))

/-- Exact Fréchet derivative of `reshapeConvStepLoss`: the true gradient uses `Zᵀ *ᵥ δ`. -/
theorem hasFDerivAt_reshapeConvStepLoss (P c ν : ℝ) (N n : ℕ)
    (Z : Matrix (Fin (N + 1)) (Fin n) ℝ) (u_target : Fin (N + 1) → ℝ)
    (ω : Fin (2 * n) → ℝ) :
    HasFDerivAt (reshapeConvStepLoss P c ν N n Z u_target)
      (dotProductCLM (weightScaleMatrix P c ν N n *ᵥ
        (Zᵀ *ᵥ (Z *ᵥ networkStencilWeight P c ν N ω - u_target)))) ω := by
  let err : (Fin (2 * n) → ℝ) → (Fin (N + 1) → ℝ) :=
    fun ω' ↦ Z *ᵥ networkStencilWeight P c ν N ω' - u_target
  let derr : (Fin (2 * n) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun dω ↦ Z *ᵥ networkStencilWeight P c ν N dω
      map_add' := fun d₁ d₂ ↦ by
        have h := (stencilWeightCLM P c ν N n).map_add d₁ d₂
        change networkStencilWeight P c ν N (d₁ + d₂) =
          networkStencilWeight P c ν N d₁ + networkStencilWeight P c ν N d₂ at h
        rw [h, Matrix.mulVec_add]
      map_smul' := fun a dω ↦ by
        have h := (stencilWeightCLM P c ν N n).map_smul a dω
        change networkStencilWeight P c ν N (a • dω) = a • networkStencilWeight P c ν N dω at h
        rw [h, Matrix.mulVec_smul]; rfl
      cont := continuous_pi fun _ ↦ continuous_finset_sum_local Finset.univ _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp (stencilWeightCLM P c ν N n).continuous) }
  have herr : HasFDerivAt err derr ω := by
    let fCLM : Fin (N + 1) → (Fin (2 * n) → ℝ) →L[ℝ] ℝ := fun k ↦
      ∑ j : Fin n, Z k j •
        ((ContinuousLinearMap.proj (R := ℝ) j).comp (stencilWeightCLM P c ν N n))
    have hpi : HasFDerivAt
        (fun ω' k ↦ (∑ j : Fin n, Z k j * networkStencilWeight P c ν N ω' j) - u_target k)
        (ContinuousLinearMap.pi fCLM) ω := by
      refine hasFDerivAt_pi.mpr fun k ↦ ?_
      have hsum : HasFDerivAt
          (fun ω' ↦ ∑ j : Fin n, Z k j * networkStencilWeight P c ν N ω' j) (fCLM k) ω :=
        HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.const_mul
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (stencilWeightCLM P c ν N n)).hasFDerivAt
          (Z k j)
      exact hsum.sub_const (u_target k)
    have herr_fun : err = fun ω' k ↦
        (∑ j : Fin n, Z k j * networkStencilWeight P c ν N ω' j) - u_target k := rfl
    rw [herr_fun]
    refine hpi.congr_fderiv ?_
    ext dω k
    simp [derr, fCLM, stencilWeightCLM, Matrix.mulVec, dotProduct, smul_eq_mul]
  have hterm : ∀ k : Fin (N + 1),
      HasFDerivAt (fun ω' ↦ (1 / 2 : ℝ) * (err ω' k) ^ 2)
        (err ω k • ((ContinuousLinearMap.proj (R := ℝ) k).comp derr)) ω := by
    intro k
    have hk := (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp ω herr
    refine ((hk.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext dω; simp [ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hloss : HasFDerivAt (reshapeConvStepLoss P c ν N n Z u_target)
      (∑ k : Fin (N + 1), err ω k • ((ContinuousLinearMap.proj (R := ℝ) k).comp derr)) ω := by
    have hfn : reshapeConvStepLoss P c ν N n Z u_target =
        fun ω' ↦ ∑ k : Fin (N + 1), (1 / 2 : ℝ) * (err ω' k) ^ 2 := by
      funext ω'; simp only [reshapeConvStepLoss, err, Finset.mul_sum]
    rw [hfn]; exact HasFDerivAt.fun_sum fun k _ ↦ hterm k
  refine hloss.congr_fderiv ?_
  ext dω
  simp only [dotProductCLM_apply, FunLike.coe_sum, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, smul_eq_mul, derr,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [dotProduct_weightScaleMatrix_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  rfl

/-- Concrete counterexample showing the untransposed convolution-layer formula disagrees with the
true gradient: for a non-symmetric `3 × 3` reshape matrix
`Z = zetaReshape 2 3 ![0, 1, 0, 0, 0, 0, 0, 0, 0]` (`N = 2`, `n = 3`) with
`P = 1, c = 1, ν = 0`, `u_target = ![-1, 0, 0]`, and `ω = 0`, `paperLiteralConvLayerGrad` differs
from the Fréchet gradient of `reshapeConvStepLoss`. -/
theorem paperLiteralConvLayerGrad_ne_true_grad :
    let Z : Matrix (Fin 3) (Fin 3) ℝ := zetaReshape 2 3 ![0, 1, 0, 0, 0, 0, 0, 0, 0]
    let u_target : Fin 3 → ℝ := ![-1, 0, 0]
    let ω : Fin 6 → ℝ := 0
    let trueGrad : Fin 6 → ℝ :=
      weightScaleMatrix 1 1 0 2 3 *ᵥ (Zᵀ *ᵥ (Z *ᵥ networkStencilWeight 1 1 0 2 ω - u_target))
    HasFDerivAt (reshapeConvStepLoss 1 1 0 2 3 Z u_target) (dotProductCLM trueGrad) ω ∧
      paperLiteralConvLayerGrad 1 1 0 Z u_target ω ≠ trueGrad := by
  intro Z u_target ω trueGrad
  refine ⟨hasFDerivAt_reshapeConvStepLoss 1 1 0 2 3 Z u_target ω, ?_⟩
  intro heq
  have h1 := congrFun heq 1
  have hsp : gridSpacing 1 2 = 1 / 3 := by norm_num [gridSpacing_def]
  have hw0 : @networkStencilWeight 3 1 1 0 2 ω = 0 := by
    ext j; simp [ω, networkStencilWeight_apply]
  have hZ01 : Z 0 1 = 1 := by
    dsimp only [Z]; rw [zetaReshape_apply]
    change (![0, 1, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → ℝ) 1 = 1; norm_num
  have hZ10 : Z 1 0 = 0 := by
    dsimp only [Z]; rw [zetaReshape_apply]
    change (![0, 1, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → ℝ) 3 = 0; norm_num
  have hZ11 : Z 1 1 = 0 := by
    dsimp only [Z]; rw [zetaReshape_apply]
    change (![0, 1, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → ℝ) 4 = 0; norm_num
  have hZ12 : Z 1 2 = 0 := by
    dsimp only [Z]; rw [zetaReshape_apply]
    change (![0, 1, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → ℝ) 5 = 0; norm_num
  have hδ0 : (Z *ᵥ networkStencilWeight 1 1 0 2 ω - u_target) 0 = 1 := by simp [hw0, u_target]
  have hδ1 : (Z *ᵥ networkStencilWeight 1 1 0 2 ω - u_target) 1 = 0 := by simp [hw0, u_target]
  have hδ2 : (Z *ᵥ networkStencilWeight 1 1 0 2 ω - u_target) 2 = 0 := by simp [hw0, u_target]
  have hlit1 : paperLiteralConvLayerGrad 1 1 0 Z u_target ω 1 = 0 := by
    rw [paperLiteralConvLayerGrad, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [weightScaleMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hZ10, hZ11, hZ12]
  have htrue1 : trueGrad 1 = -3 := by
    dsimp only [trueGrad]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hZmv : (Zᵀ *ᵥ (Z *ᵥ networkStencilWeight 1 1 0 2 ω - u_target)) 1 = 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp [Matrix.transpose_apply, hZ01, hZ11, hδ0, hδ1, hδ2]
    rw [hZmv]
    norm_num [weightScaleMatrix_apply, hsp]
  rw [hlit1, htrue1] at h1
  norm_num at h1

end TransposeErratum

/-! ### 5. Quasi-Newton BFGS Optimization and `(3/4)`-Backtracking Line Search -/

section QuasiNewtonOptimization

/-- Initial quasi-Newton Hessian approximation `H^{(0)} = ‖g_0‖_2 I`. -/
noncomputable def initialApproxHessian {d : ℕ} (g₀ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt (g₀ ⬝ᵥ g₀) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `initialApproxHessian`. -/
theorem initialApproxHessian_def {d : ℕ} (g₀ : Fin d → ℝ) :
    initialApproxHessian g₀ = Real.sqrt (g₀ ⬝ᵥ g₀) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Euclidean-norm formulation `H^{(0)} = ‖WithLp.toLp 2 g₀‖ • I` of `initialApproxHessian`. -/
theorem initialApproxHessian_eq_norm_smul_one {d : ℕ} (g₀ : Fin d → ℝ) :
    initialApproxHessian g₀ = ‖WithLp.toLp 2 g₀‖ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [initialApproxHessian_def]; congr 1
  rw [EuclideanSpace.norm_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq]

/-- Symmetry of `initialApproxHessian`. -/
theorem isSymm_initialApproxHessian {d : ℕ} (g₀ : Fin d → ℝ) :
    (initialApproxHessian g₀).IsSymm := by
  rw [initialApproxHessian_def]
  exact Matrix.IsSymm.smul Matrix.isSymm_one _

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hne : ∃ i : Fin d, v i ≠ 0 := by
    by_contra h0; push Not at h0; exact hv (funext h0)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- Positive definiteness of `initialApproxHessian g₀` whenever `g₀ ≠ 0`. -/
theorem posDef_initialApproxHessian {d : ℕ} {g₀ : Fin d → ℝ} (hg₀ : g₀ ≠ 0) :
    (initialApproxHessian g₀).PosDef := by
  rw [initialApproxHessian_def]
  exact Matrix.PosDef.smul Matrix.PosDef.one
    (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hg₀))

/-- Quasi-Newton search direction `σ = -(H⁻¹ *ᵥ g)` solving `H *ᵥ σ = -g`. -/
noncomputable def quasiNewtonDirection {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (g : Fin d → ℝ) : Fin d → ℝ :=
  -(H⁻¹ *ᵥ g)

/-- Definitional unfolding of `quasiNewtonDirection`. -/
theorem quasiNewtonDirection_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    quasiNewtonDirection H g = -(H⁻¹ *ᵥ g) := rfl

/-- Exact linear-system solution `H *ᵥ quasiNewtonDirection H g = -g` for positive definite `H`. -/
theorem mulVec_quasiNewtonDirection {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (g : Fin d → ℝ) : H *ᵥ quasiNewtonDirection H g = -g := by
  have hU : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  rw [quasiNewtonDirection_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H hU, Matrix.one_mulVec]

/-- Uniqueness of the quasi-Newton direction for positive definite `H`. -/
theorem mulVec_eq_neg_iff_eq_quasiNewtonDirection {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (g σ : Fin d → ℝ) :
    H *ᵥ σ = -g ↔ σ = quasiNewtonDirection H g := by
  constructor
  · intro h
    have hU : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
    have hmul := congrArg (H⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hU, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
    exact hmul
  · rintro rfl; exact mulVec_quasiNewtonDirection hH g

/-- Strict descent property of `quasiNewtonDirection H g` for positive definite `H` and `g ≠ 0`. -/
theorem dotProduct_quasiNewtonDirection_lt_zero {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {g : Fin d → ℝ} (hg : g ≠ 0) :
    g ⬝ᵥ quasiNewtonDirection H g < 0 :=
  Optimization.dotProduct_neg_inv_mulVec_lt_zero hH hg

/-- Nonvanishing of `quasiNewtonDirection H g` for positive definite `H` and `g ≠ 0`. -/
theorem quasiNewtonDirection_ne_zero {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {g : Fin d → ℝ} (hg : g ≠ 0) : quasiNewtonDirection H g ≠ 0 := by
  intro h0
  have hlt := dotProduct_quasiNewtonDirection_lt_zero hH hg
  rw [h0, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- **Unconditional finite termination of `(3/4)`-backtracking**: for any differentiable objective
`J` at `ω` with Fréchet gradient `g` and any strict descent direction `σ` (`g ⬝ᵥ σ < 0`), there
exists `k : ℕ` with `(3 / 4 : ℝ) ^ k ∈ (0, 1]` satisfying the strict decrease condition
`J (ω + ((3 / 4 : ℝ) ^ k) • σ) < J ω`. -/
theorem exists_backtracking_step_lt {d : ℕ} {J : (Fin d → ℝ) → ℝ} {ω g σ : Fin d → ℝ}
    (hJ : HasFDerivAt J (dotProductCLM g) ω) (hσ : g ⬝ᵥ σ < 0) :
    ∃ k : ℕ, (3 / 4 : ℝ) ^ k ∈ Set.Ioc (0 : ℝ) 1 ∧
      J (ω + ((3 / 4 : ℝ) ^ k) • σ) < J ω := by
  let φ : ℝ → ℝ := fun t ↦ J (ω + t • σ)
  have hlin : HasDerivAt (fun t : ℝ ↦ ω + t • σ) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const σ).const_add ω
  have hJ' : HasFDerivAt J (dotProductCLM g) (ω + (0 : ℝ) • σ) := by simpa using hJ
  have hφ : HasDerivAt φ (g ⬝ᵥ σ) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hJ'.comp (0 : ℝ) hlin.hasFDerivAt).congr_fderiv ?_
    ext; simp [ContinuousLinearMap.toSpanSingleton_apply, dotProductCLM_apply]
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (g ⬝ᵥ σ)) := by
    simpa [slope, vsub_eq_sub, sub_zero, smul_eq_mul] using hφ.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t⁻¹ * (φ t - φ 0) < 0 :=
    hlim.eventually (Iio_mem_nhds hσ)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp hev
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
  have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ k := by positivity
  have hle : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hdist : dist ((3 / 4 : ℝ) ^ k) 0 < ε := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos hpos] using hk
  have hlt0 : ((3 / 4 : ℝ) ^ k)⁻¹ * (φ ((3 / 4 : ℝ) ^ k) - φ 0) < 0 := hmem hdist hpos
  have hφlt : φ ((3 / 4 : ℝ) ^ k) < φ 0 := by
    have hinv : 0 < ((3 / 4 : ℝ) ^ k)⁻¹ := inv_pos.mpr hpos
    by_contra! hge
    have : 0 ≤ ((3 / 4 : ℝ) ^ k)⁻¹ * (φ ((3 / 4 : ℝ) ^ k) - φ 0) :=
      mul_nonneg hinv.le (sub_nonneg.mpr hge)
    linarith
  refine ⟨k, ⟨hpos, hle⟩, ?_⟩
  simpa [φ] using hφlt

/-- Finite termination of `(3/4)`-backtracking specialized to `recurrentLoss` at any non-stationary
parameter vector `ω` (`1 ≤ s`, `H.PosDef`). -/
theorem exists_recurrentLoss_backtracking_step_lt (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (T Q : ℕ) (α : Fin s → ℝ) (h_t : ℝ) (u₀ : Fin T → Fin s → Fin (N + 1) → ℝ)
    (u_target : Fin T → ℕ → Fin (N + 1) → ℝ) {H : Matrix (Fin (2 * (2 * m + 1)))
      (Fin (2 * (2 * m + 1))) ℝ} (hH : H.PosDef) {ω : Fin (2 * (2 * m + 1)) → ℝ}
    (hg : backpropGrad P c ν N m s T Q α h_t u₀ u_target ω ≠ 0) :
    let σ := quasiNewtonDirection H (backpropGrad P c ν N m s T Q α h_t u₀ u_target ω)
    ∃ k : ℕ, (3 / 4 : ℝ) ^ k ∈ Set.Ioc (0 : ℝ) 1 ∧
      recurrentLoss P c ν N m s T Q α h_t u₀ u_target (ω + ((3 / 4 : ℝ) ^ k) • σ) <
        recurrentLoss P c ν N m s T Q α h_t u₀ u_target ω :=
  exists_backtracking_step_lt
    (hasFDerivAt_recurrentLoss P c ν N m hs T Q α h_t u₀ u_target ω)
    (dotProduct_quasiNewtonDirection_lt_zero hH hg)

/-- Lower bound `10^{-5}` on the backtracking line-search step parameter `ρ`. -/
noncomputable def paperBacktrackingBound : ℝ := (10 : ℝ) ^ (-5 : ℤ)

theorem paperBacktrackingBound_pos : 0 < paperBacktrackingBound := by
  norm_num [paperBacktrackingBound]

theorem three_div_four_pow_41_lt_paperBacktrackingBound :
    (3 / 4 : ℝ) ^ 41 < paperBacktrackingBound := by
  norm_num [paperBacktrackingBound]

/-- Bounded `(3/4)`-backtracking line search selecting the smallest `k ≤ maxSteps` with
`ρ_min ≤ (3 / 4)^k` and `J (ω + (3 / 4)^k • σ) < J ω`, returning `none` if none succeeds. -/
noncomputable def backtrackingLineSearch {d : ℕ} (J : (Fin d → ℝ) → ℝ)
    (ω σ : Fin d → ℝ) (ρ_min : ℝ) (maxSteps : ℕ) : Option ℝ :=
  let S := (Finset.range (maxSteps + 1)).filter
    (fun k ↦ ρ_min ≤ (3 / 4 : ℝ) ^ k ∧ J (ω + ((3 / 4 : ℝ) ^ k) • σ) < J ω)
  if hS : S.Nonempty then some ((3 / 4 : ℝ) ^ (S.min' hS)) else none

/-- Specification of `backtrackingLineSearch`: whenever it returns `some ρ`, `ρ ∈ [ρ_min, 1]`,
`0 < ρ`, `J (ω + ρ • σ) < J ω`, and every prior exponent `j < k` failed to decrease `J`. -/
theorem backtrackingLineSearch_spec {d : ℕ} {J : (Fin d → ℝ) → ℝ} {ω σ : Fin d → ℝ}
    {ρ_min : ℝ} {maxSteps : ℕ} {ρ : ℝ}
    (h : backtrackingLineSearch J ω σ ρ_min maxSteps = some ρ) :
    ρ ∈ Set.Icc ρ_min 1 ∧ 0 < ρ ∧ J (ω + ρ • σ) < J ω ∧
      ∃ k ≤ maxSteps, ρ = (3 / 4 : ℝ) ^ k ∧
        ∀ j < k, J ω ≤ J (ω + ((3 / 4 : ℝ) ^ j) • σ) := by
  classical
  dsimp only [backtrackingLineSearch] at h
  split_ifs at h with hS
  · cases h
    set S := (Finset.range (maxSteps + 1)).filter
      (fun k ↦ ρ_min ≤ (3 / 4 : ℝ) ^ k ∧ J (ω + ((3 / 4 : ℝ) ^ k) • σ) < J ω)
    set k := S.min' hS
    have hmem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hk_le : k ≤ maxSteps := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
    have hρ_min : ρ_min ≤ (3 / 4 : ℝ) ^ k := hmem.2.1
    refine ⟨⟨hρ_min, pow_le_one₀ (by norm_num) (by norm_num)⟩, by positivity, hmem.2.2,
      k, hk_le, rfl, fun j hj ↦ ?_⟩
    by_contra! hbad
    have hj_mem : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),
        hρ_min.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le), hbad⟩
    exact absurd (Finset.min'_le S j hj_mem) (not_le_of_gt hj)

/-- Existence of a successful step within `maxSteps` guarantees `backtrackingLineSearch` returns
`some ρ`. -/
theorem backtrackingLineSearch_eq_some_of_exists {d : ℕ} {J : (Fin d → ℝ) → ℝ} {ω σ : Fin d → ℝ}
    {ρ_min : ℝ} {maxSteps : ℕ}
    (hex : ∃ k ≤ maxSteps, ρ_min ≤ (3 / 4 : ℝ) ^ k ∧ J (ω + ((3 / 4 : ℝ) ^ k) • σ) < J ω) :
    ∃ ρ : ℝ, backtrackingLineSearch J ω σ ρ_min maxSteps = some ρ := by
  classical
  obtain ⟨k, hk1, hk2, hk3⟩ := hex
  set S := (Finset.range (maxSteps + 1)).filter
    (fun k ↦ ρ_min ≤ (3 / 4 : ℝ) ^ k ∧ J (ω + ((3 / 4 : ℝ) ^ k) • σ) < J ω)
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk2, hk3⟩⟩
  refine ⟨(3 / 4 : ℝ) ^ (S.min' hS), ?_⟩
  change (if h : S.Nonempty then some ((3 / 4 : ℝ) ^ (S.min' h)) else none) =
    some ((3 / 4 : ℝ) ^ (S.min' hS))
  split_ifs; rfl

/-- Single quasi-Newton epoch step pairing `quasiNewtonDirection H g` with `(3/4)`-backtracking,
returning `some (ω_next, ρ)` on success or `none` on termination. -/
noncomputable def quasiNewtonEpochStep {d : ℕ} (J : (Fin d → ℝ) → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (ω g : Fin d → ℝ) (ρ_min : ℝ) (maxSteps : ℕ) :
    Option ((Fin d → ℝ) × ℝ) :=
  let σ := quasiNewtonDirection H g
  (backtrackingLineSearch J ω σ ρ_min maxSteps).map fun ρ ↦ (ω + ρ • σ, ρ)

/-- Exact specification of `quasiNewtonEpochStep`: `ρ ∈ [ρ_min, 1]`, `0 < ρ`,
`ω_next = ω + ρ • quasiNewtonDirection H g`, and `J ω_next < J ω`. -/
theorem quasiNewtonEpochStep_spec {d : ℕ} {J : (Fin d → ℝ) → ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} {ω g : Fin d → ℝ} {ρ_min : ℝ} {maxSteps : ℕ}
    {ω_next : Fin d → ℝ} {ρ : ℝ}
    (h : quasiNewtonEpochStep J H ω g ρ_min maxSteps = some (ω_next, ρ)) :
    ρ ∈ Set.Icc ρ_min 1 ∧ 0 < ρ ∧ ω_next = ω + ρ • quasiNewtonDirection H g ∧
      J ω_next < J ω := by
  dsimp only [quasiNewtonEpochStep] at h
  cases hls : backtrackingLineSearch J ω (quasiNewtonDirection H g) ρ_min maxSteps with
  | none => rw [hls] at h; simp at h
  | some ρ' =>
    rw [hls] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hIcc, hpos, hdec, _⟩ := backtrackingLineSearch_spec hls
    exact ⟨hIcc, hpos, rfl, hdec⟩

/-- Nonvanishing of the step displacement `ω_next - ω` after a successful `quasiNewtonEpochStep`
when `H.PosDef` and `g ≠ 0`. -/
theorem quasiNewtonEpochStep_step_ne_zero {d : ℕ} {J : (Fin d → ℝ) → ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {ω g : Fin d → ℝ} (hg : g ≠ 0)
    {ρ_min : ℝ} {maxSteps : ℕ} {ω_next : Fin d → ℝ} {ρ : ℝ}
    (h : quasiNewtonEpochStep J H ω g ρ_min maxSteps = some (ω_next, ρ)) :
    ω_next - ω ≠ 0 := by
  obtain ⟨_, hpos, hupd, _⟩ := quasiNewtonEpochStep_spec h
  rw [hupd, add_sub_cancel_left]
  exact smul_ne_zero hpos.ne' (quasiNewtonDirection_ne_zero hH hg)

/-- Hereditary BFGS properties after a successful `quasiNewtonEpochStep`: whenever the curvature
condition `0 < (g_next - g) ⬝ᵥ (ω_next - ω)` holds, `Optimization.bfgsUpdate` preserves symmetry
and positive definiteness, satisfies the secant equation, and produces a strict descent direction
at `ω_next` whenever `g_next ≠ 0`. -/
theorem bfgsUpdate_of_quasiNewtonEpochStep {d : ℕ} {J : (Fin d → ℝ) → ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {ω g g_next : Fin d → ℝ} (hg : g ≠ 0)
    {ρ_min : ℝ} {maxSteps : ℕ} {ω_next : Fin d → ℝ} {ρ : ℝ}
    (hstep : quasiNewtonEpochStep J H ω g ρ_min maxSteps = some (ω_next, ρ))
    (hcurv : 0 < (g_next - g) ⬝ᵥ (ω_next - ω)) :
    let H_next := Optimization.bfgsUpdate H (ω_next - ω) (g_next - g)
    H_next.IsSymm ∧ H_next.PosDef ∧ H_next *ᵥ (ω_next - ω) = g_next - g ∧
      (g_next ≠ 0 → g_next ⬝ᵥ quasiNewtonDirection H_next g_next < 0) := by
  intro H_next
  have hd_ne : ω_next - ω ≠ 0 := quasiNewtonEpochStep_step_ne_zero hH hg hstep
  have hH_sym := Optimization.isSymm_bfgsUpdate hH.isHermitian.isSymm (ω_next - ω) (g_next - g)
  have hH_pd := Optimization.posDef_bfgsUpdate hH hd_ne hcurv
  have hdHd : (ω_next - ω) ⬝ᵥ (H *ᵥ (ω_next - ω)) ≠ 0 :=
    (show 0 < (ω_next - ω) ⬝ᵥ (H *ᵥ (ω_next - ω)) by
      simpa only [star_trivial] using hH.dotProduct_mulVec_pos hd_ne).ne'
  have hsec := Optimization.bfgsUpdate_mulVec hdHd hcurv.ne'
  refine ⟨hH_sym, hH_pd, hsec, fun hg_next ↦
    Optimization.bfgsUpdate_descent hH hd_ne hcurv hg_next⟩

end QuasiNewtonOptimization

end Papers.arxiv_2503_19036
