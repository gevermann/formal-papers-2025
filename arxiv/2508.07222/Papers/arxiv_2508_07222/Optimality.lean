module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Papers.arxiv_2508_07222.ActiveSetKKT
public import Papers.arxiv_2508_07222.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Assessment of KKT Optimality Conditions and First-Order Sensitivity Consistency

Formalization of Section 4 (`Assessment of the optimality conditions`) of Mordechay Buzaglo and
Nicolò Pollini, *First-order equivalent static loads for dynamic response structural optimization*
(`arXiv:2508.07222v1`, `manuscript.tex`), together with active-set
Lagrangian calculus and Karush–Kuhn–Tucker multiplier existence and uniqueness for nonlinear
programs whose inequality constraints are continuous everywhere and smooth on active indices.

## Main declarations

- **Active-set Lagrangian calculus & KKT necessity (`Papers.arxiv_2508_07222.NonlinearProgram`)**:
  `hasFDerivAt_lagrangian_of_active`, `fderiv_lagrangian_of_active`,
  `hasGradientAt_lagrangian_of_active`, `gradient_lagrangian_of_active`,
  `isKKTPoint_iff_fderiv_lagrangian_of_active`, `isKKTPoint_iff_gradient_lagrangian_of_active`,
  `exists_isKKTPoint_of_isLocalMinOn_active_hasLICQ`,
  `existsUnique_isKKTPoint_of_isLocalMinOn_active_hasLICQ`,
  `exists_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ`,
  `existsUnique_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ`,
  `exists_isKKTPoint_of_isLocalMinOn_active_hasMFCQ`,
  `exists_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasMFCQ`.
- **Section 4 ESL discrepancy vs F-ESL coincidence & asymptotic sensitivity convergence**:
  `fderiv_eslDispl_at_conv`, `vecPartialDeriv_eslDispl_at_conv`,
  `fderiv_eslDispl_at_conv_eq_sub`, `vecPartialDeriv_eslDispl_at_conv_eq_sub`,
  `fderiv_eslDispl_at_conv_eq_iff`, `vecPartialDeriv_eslDispl_at_conv_eq_iff`,
  `matrixFDeriv_inv_add_inv_mul_eq_zero`, `matrixPartialDeriv_inv_add_inv_mul_eq_zero`,
  `differentiableAt_feslDispl_left`, `contDiffAt_feslDispl_left`,
  `fderiv_feslDispl_at_conv`, `fderiv_feslDispl_at_conv_apply`,
  `vecPartialDeriv_feslDispl_at_conv`,
  `fderiv_feslDispl_of_isWithinStoppingTol_zero`,
  `vecPartialDeriv_feslDispl_of_isWithinStoppingTol_zero`,
  `tendsto_fderiv_feslDispl_at_conv`, `tendsto_vecPartialDeriv_feslDispl_at_conv`,
  `tendsto_fderiv_feslDispl_of_isWithinStoppingTol`,
  `tendsto_vecPartialDeriv_feslDispl_of_isWithinStoppingTol`.
- **Zeroth-order anchor agreement, composite chain rule, Lagrangian & KKT / LICQ / MFCQ transfer**:
  `eslSubproblemProgram_obj_self`, `feslSubproblemProgram_obj_self`,
  `eslSubproblemProgram_ineqCon_self`, `feslSubproblemProgram_ineqCon_self`,
  `eslSubproblemProgram_isFeasible_iff`, `feslSubproblemProgram_isFeasible_iff`,
  `eslSubproblemProgram_activeSet_self`, `feslSubproblemProgram_activeSet_self`,
  `eslSubproblemProgram_lagrangian_self`, `feslSubproblemProgram_lagrangian_self`,
  `differentiableAt_dynComposite`, `differentiableAt_feslComposite`,
  `contDiffAt_dynComposite`, `contDiffAt_feslComposite`,
  `fderiv_feslComposite_eq`, `gradient_feslComposite_eq`,
  `vecPartialDeriv_feslComposite_eq`, `differentiableAt_eslComposite`,
  `fderiv_eslComposite_sub_dynComposite`,
  `gradient_responseProgram_lagrangian_of_active`, `gradient_responseProgram_lagrangian`,
  `gradient_dynResponseProgram_lagrangian_of_active`, `gradient_dynResponseProgram_lagrangian`,
  `gradient_eslSubproblemProgram_lagrangian_of_active`,
  `gradient_feslSubproblemProgram_lagrangian_of_active`,
  `gradient_feslSubproblemProgram_lagrangian`,
  `fderiv_feslSubproblemProgram_lagrangian_eq_of_active`,
  `fderiv_feslSubproblemProgram_lagrangian_eq`,
  `gradient_feslSubproblemProgram_lagrangian_eq_of_active`,
  `gradient_feslSubproblemProgram_lagrangian_eq`,
  `feslSubproblemProgram_isKKTPoint_iff`, `feslSubproblemProgram_hasLICQ_iff`,
  `feslSubproblemProgram_hasMFCQ_iff`,
  `existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem`,
  `existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem_of_feslHasLICQ`,
  `exists_dynKKT_of_isLocalMinOn_feslSubproblem_of_hasMFCQ`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2508.07222v1`), Section 4:

- `\label{eq:KKT_stat_cond_def}`, `\label{eq:KKT_comp_cond_def}`:
  `NonlinearProgram.gradient_lagrangian_of_active`,
  `NonlinearProgram.isKKTPoint_iff_gradient_lagrangian_of_active`,
  `NonlinearProgram.existsUnique_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ`,
  `gradient_responseProgram_lagrangian_of_active`, `gradient_responseProgram_lagrangian`.
- `\label{eq:stat_cond_ref}`, `\label{eq:stat_cond_ESL_FESL}`:
  `gradient_dynResponseProgram_lagrangian_of_active`, `gradient_dynResponseProgram_lagrangian`,
  `gradient_eslSubproblemProgram_lagrangian_of_active`,
  `gradient_feslSubproblemProgram_lagrangian_of_active`,
  `gradient_feslSubproblemProgram_lagrangian`,
  `fderiv_feslSubproblemProgram_lagrangian_eq_of_active`,
  `gradient_feslSubproblemProgram_lagrangian_eq_of_active`,
  `feslSubproblemProgram_isKKTPoint_iff`, `feslSubproblemProgram_hasLICQ_iff`,
  `feslSubproblemProgram_hasMFCQ_iff`, `existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem`.
- `\label{eq:duESL_tilde_dx_atConv}`, `\label{eq:duESL_tilde_dx_atConv_2}`:
  `fderiv_eslDispl_at_conv`, `vecPartialDeriv_eslDispl_at_conv`, `fderiv_eslDispl_at_conv_eq_sub`,
  `vecPartialDeriv_eslDispl_at_conv_eq_sub`, `fderiv_eslDispl_at_conv_eq_iff`,
  `vecPartialDeriv_eslDispl_at_conv_eq_iff`, `fderiv_eslComposite_sub_dynComposite`.
- `\label{eq:duFESLf_tilde_dx_atConv}`, `\label{eq:duFESLf_tilde_dx_atConv2}`:
  `matrixFDeriv_inv_add_inv_mul_eq_zero`, `matrixPartialDeriv_inv_add_inv_mul_eq_zero`,
  `fderiv_feslDispl_at_conv`, `vecPartialDeriv_feslDispl_at_conv`,
  `fderiv_feslDispl_of_isWithinStoppingTol_zero`,
  `vecPartialDeriv_feslDispl_of_isWithinStoppingTol_zero`, `fderiv_feslComposite_eq`,
  `gradient_feslComposite_eq`, `tendsto_fderiv_feslDispl_at_conv`,
  `tendsto_fderiv_feslDispl_of_isWithinStoppingTol`.
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

/-! ### 1. Displacement Sensitivity Discrepancy (ESL) vs Coincidence (F-ESL) & Convergence -/

section SensitivityAtConvergence

private lemma inv_mulVec_eq_zero_iff {ν : Type*} [Fintype ν] [DecidableEq ν]
    {A : Matrix ν ν ℝ} (hA : IsUnit A) (v : ν → ℝ) : A⁻¹ *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (A * A⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA)]
    _ = A *ᵥ (A⁻¹ *ᵥ v) := (Matrix.mulVec_mulVec v A A⁻¹).symm
    _ = 0 := by rw [h, Matrix.mulVec_zero]

section NormedSensitivity
variable {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν] [DecidableEq ν]

/-- Directional Fréchet derivative of `eslDispl` at anchor `xStar`. -/
theorem fderiv_eslDispl_at_conv {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ)) {xStar : E}
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar) (dir : E) :
    fderiv ℝ (fun y ↦ eslDispl K u y xStar) xStar dir =
      matrixFDeriv (fun y ↦ (K y)⁻¹) xStar dir *ᵥ eslLoad K u xStar :=
  fderiv_eslDispl_eq u hx hK xStar dir

/-- **ESL displacement sensitivity discrepancy at convergence**: differs from `fderiv ℝ u xStar dir`
by $-\mathbf{K}(x^*)^{-1} D\mathbf{f}^{\mathrm{eq}}_k(x^*)(dir)$. -/
theorem fderiv_eslDispl_at_conv_eq_sub {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {xStar : E}
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) (dir : E) :
    fderiv ℝ (fun y ↦ eslDispl K u y xStar) xStar dir =
      fderiv ℝ u xStar dir - (K xStar)⁻¹ *ᵥ fderiv ℝ (equivStaticLoad K u) xStar dir := by
  rw [fderiv_eslDispl_at_conv u hx hK dir, eslLoad_apply, fderiv_dynDispl_eq hx hK hu dir]; abel

/-- ESL displacement sensitivity at `xStar` matches `fderiv ℝ u xStar` iff
`fderiv ℝ (equivStaticLoad K u) xStar = 0`. -/
theorem fderiv_eslDispl_at_conv_eq_iff {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {xStar : E}
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) :
    fderiv ℝ (fun y ↦ eslDispl K u y xStar) xStar = fderiv ℝ u xStar ↔
      fderiv ℝ (equivStaticLoad K u) xStar = 0 := by
  rw [ContinuousLinearMap.ext_iff, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun dir ↦ ?_
  rw [fderiv_eslDispl_at_conv_eq_sub hx hK hu dir, sub_eq_self, inv_mulVec_eq_zero_iff hx]; rfl

/-- Cancellation identity $D(\mathbf{K}^{-1})(x^*)(dir) +
\mathbf{K}(x^*)^{-1} D\mathbf{K}(x^*)(dir) \mathbf{K}(x^*)^{-1} = 0$. -/
theorem matrixFDeriv_inv_add_inv_mul_eq_zero {K : E → Matrix ν ν ℝ} {xStar : E}
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar) (dir : E) :
    matrixFDeriv (fun y ↦ (K y)⁻¹) xStar dir +
      (K xStar)⁻¹ * matrixFDeriv K xStar dir * (K xStar)⁻¹ = 0 := by
  rw [matrixFDeriv_inv hx hK dir, neg_add_cancel]

/-- Fréchet differentiability of `y ↦ feslDispl K u y xW` at `x`. -/
theorem differentiableAt_feslDispl_left {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ)) {x : E}
    (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x) (xW : E) :
    DifferentiableAt ℝ (fun y ↦ feslDispl K u y xW) x := by
  let L : E →L[ℝ] (ν → ℝ) := fderiv ℝ (equivStaticLoad K u) xW
  have hf : DifferentiableAt ℝ (fun y ↦ feslLoad K u y xW) x := by
    rw [show (fun y ↦ feslLoad K u y xW) = fun y ↦ equivStaticLoad K u xW + L (y - xW) from
      funext fun y ↦ feslLoad_apply K u y xW]
    exact (differentiableAt_const _).add
      (L.differentiableAt.comp x (differentiableAt_id.sub_const xW))
  rw [show (fun y ↦ feslDispl K u y xW) = fun y ↦ (K y)⁻¹ *ᵥ feslLoad K u y xW from
    funext fun y ↦ feslDispl_apply K u y xW]
  exact differentiableAt_mulVec (isMatrixDifferentiableAt_inv hx hK) hf

/-- $C^k$ regularity of `y ↦ feslDispl K u y xW` at `x`. -/
theorem contDiffAt_feslDispl_left {k : WithTop ℕ∞} {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ))
    {x : E} (hx : IsUnit (K x)) (hK : IsMatrixContDiffAt k K x) (xW : E) :
    ContDiffAt ℝ k (fun y ↦ feslDispl K u y xW) x := by
  let L : E →L[ℝ] (ν → ℝ) := fderiv ℝ (equivStaticLoad K u) xW
  have hf : ContDiffAt ℝ k (fun y ↦ feslLoad K u y xW) x := by
    rw [show (fun y ↦ feslLoad K u y xW) = fun y ↦ equivStaticLoad K u xW + L (y - xW) from
      funext fun y ↦ feslLoad_apply K u y xW]
    exact contDiffAt_const.add (L.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
  rw [show (fun y ↦ feslDispl K u y xW) = fun y ↦ (K y)⁻¹ *ᵥ feslLoad K u y xW from
    funext fun y ↦ feslDispl_apply K u y xW]
  exact contDiffAt_mulVec (isMatrixContDiffAt_inv hx hK) hf

/-- **Exact first-order sensitivity coincidence of F-ESL at convergence**: at `xStar`,
`fderiv ℝ (fun y ↦ feslDispl K u y xStar) xStar = fderiv ℝ u xStar`. -/
theorem fderiv_feslDispl_at_conv {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {xStar : E}
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) :
    fderiv ℝ (fun y ↦ feslDispl K u y xStar) xStar = fderiv ℝ u xStar := by
  ext dir a
  have hexp := fderiv_feslDispl_eq_expanded hx hx hK hK hu dir
  rw [matrixFDeriv_inv_add_inv_mul_eq_zero hx hK dir, Matrix.zero_mulVec, zero_add, sub_self,
    map_zero, Matrix.mulVec_zero, zero_add,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hx), Matrix.one_mulVec] at hexp
  exact congr_fun hexp a

/-- Directional version of `fderiv_feslDispl_at_conv`. -/
theorem fderiv_feslDispl_at_conv_apply {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {xStar : E}
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) (dir : E) :
    fderiv ℝ (fun y ↦ feslDispl K u y xStar) xStar dir = fderiv ℝ u xStar dir :=
  DFunLike.congr_fun (fderiv_feslDispl_at_conv hx hK hu) dir

/-- Zero stopping tolerance (`IsWithinStoppingTol 0 x xStar`) version of `fderiv_feslDispl_at_conv`.
-/
theorem fderiv_feslDispl_of_isWithinStoppingTol_zero {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)}
    {x xStar : E} (htol : IsWithinStoppingTol (0 : ℝ) x xStar) (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : DifferentiableAt ℝ u xStar) :
    fderiv ℝ (fun y ↦ feslDispl K u y xStar) x = fderiv ℝ u xStar := by
  rcases (isWithinStoppingTol_zero_iff x xStar).1 htol with rfl
  exact fderiv_feslDispl_at_conv hx hK hu

end NormedSensitivity

section CoordSensitivity
variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ}

/-- Coordinate partial derivative of `eslDispl` at anchor `xStar`. -/
theorem vecPartialDeriv_eslDispl_at_conv (u : EuclideanSpace ℝ ι → (ν → ℝ))
    {xStar : EuclideanSpace ℝ ι} (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (i : ι) :
    vecPartialDeriv (fun y ↦ eslDispl K u y xStar) xStar i =
      matrixPartialDeriv (fun y ↦ (K y)⁻¹) xStar i *ᵥ eslLoad K u xStar := by
  rw [vecPartialDeriv_apply, matrixPartialDeriv_def]
  exact fderiv_eslDispl_at_conv u hx hK (EuclideanSpace.single i 1)

/-- Coordinate partial derivative form of the ESL sensitivity discrepancy at `xStar`. -/
theorem vecPartialDeriv_eslDispl_at_conv_eq_sub {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) (i : ι) :
    vecPartialDeriv (fun y ↦ eslDispl K u y xStar) xStar i =
      vecPartialDeriv u xStar i - (K xStar)⁻¹ *ᵥ vecPartialDeriv (equivStaticLoad K u) xStar i := by
  simp_rw [vecPartialDeriv_apply]
  exact fderiv_eslDispl_at_conv_eq_sub hx hK hu (EuclideanSpace.single i 1)

/-- Coordinate partial derivative characterization of ESL sensitivity agreement at `xStar`. -/
theorem vecPartialDeriv_eslDispl_at_conv_eq_iff {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) (i : ι) :
    vecPartialDeriv (fun y ↦ eslDispl K u y xStar) xStar i = vecPartialDeriv u xStar i ↔
      vecPartialDeriv (equivStaticLoad K u) xStar i = 0 := by
  rw [vecPartialDeriv_eslDispl_at_conv_eq_sub hx hK hu i, sub_eq_self, inv_mulVec_eq_zero_iff hx]

/-- Coordinate partial derivative cancellation identity for `K⁻¹` at `xStar`. -/
theorem matrixPartialDeriv_inv_add_inv_mul_eq_zero {xStar : EuclideanSpace ℝ ι}
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar) (i : ι) :
    matrixPartialDeriv (fun y ↦ (K y)⁻¹) xStar i +
      (K xStar)⁻¹ * matrixPartialDeriv K xStar i * (K xStar)⁻¹ = 0 := by
  simp_rw [matrixPartialDeriv_def]
  exact matrixFDeriv_inv_add_inv_mul_eq_zero hx hK (EuclideanSpace.single i 1)

/-- Coordinate partial derivative coincidence of F-ESL at `xStar`. -/
theorem vecPartialDeriv_feslDispl_at_conv {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) (i : ι) :
    vecPartialDeriv (fun y ↦ feslDispl K u y xStar) xStar i = vecPartialDeriv u xStar i := by
  rw [vecPartialDeriv_apply, fderiv_feslDispl_at_conv hx hK hu, vecPartialDeriv_apply]

/-- Coordinate partial derivative version of `fderiv_feslDispl_of_isWithinStoppingTol_zero`. -/
theorem vecPartialDeriv_feslDispl_of_isWithinStoppingTol_zero {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {x xStar : EuclideanSpace ℝ ι} (htol : IsWithinStoppingTol (0 : ℝ) x xStar)
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : DifferentiableAt ℝ u xStar) (i : ι) :
    vecPartialDeriv (fun y ↦ feslDispl K u y xStar) x i = vecPartialDeriv u xStar i := by
  rcases (isWithinStoppingTol_zero_iff x xStar).1 htol with rfl
  exact vecPartialDeriv_feslDispl_at_conv hx hK hu i

end CoordSensitivity

private lemma tendsto_mulVec {α m n : Type*} [Fintype n] {l : Filter α}
    {A : α → Matrix m n ℝ} {B : Matrix m n ℝ} {v : α → n → ℝ} {w : n → ℝ}
    (hA : ∀ i j, Tendsto (fun k ↦ A k i j) l (𝓝 (B i j))) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun k ↦ A k *ᵥ v k) l (𝓝 (B *ᵥ w)) := by
  rw [tendsto_pi_nhds]; intro i; simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum _ fun j _ ↦ (hA i j).mul ((tendsto_pi_nhds.1 hv) j)

/-- **Asymptotic displacement sensitivity convergence of F-ESL**: as `xSeq` and `xWSeq` converge to
`xStar`, directional F-ESL sensitivities converge to `fderiv ℝ u xStar dir`. -/
theorem tendsto_fderiv_feslDispl_at_conv {α E ν : Type*} [Preorder α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν] [DecidableEq ν]
    {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {xStar : E} {xSeq xWSeq : α → E}
    (hx : IsUnit (K xStar)) (hK : IsMatrixContDiffAt 1 K xStar)
    (hu : ContDiffAt ℝ 1 u xStar) (hxSeq : Tendsto xSeq atTop (𝓝 xStar))
    (hxWSeq : Tendsto xWSeq atTop (𝓝 xStar)) (dir : E) :
    Tendsto (fun W ↦ fderiv ℝ (fun y ↦ feslDispl K u y (xWSeq W)) (xSeq W) dir)
      atTop (𝓝 (fderiv ℝ u xStar dir)) := by
  rw [isMatrixContDiffAt_iff] at hK
  have hKinv_cd : IsMatrixContDiffAt 1 (fun y ↦ (K y)⁻¹) xStar :=
    isMatrixContDiffAt_inv hx (isMatrixContDiffAt_iff _ _ _ |>.2 hK)
  rw [isMatrixContDiffAt_iff] at hKinv_cd
  have heq_cd : ContDiffAt ℝ 1 (equivStaticLoad K u) xStar := by
    rw [equivStaticLoad_def]
    exact contDiffAt_mulVec ((isMatrixContDiffAt_iff 1 K xStar).2 hK) hu
  have hevt_unit : ∀ᶠ W in atTop, IsUnit (K (xSeq W)) :=
    hxSeq.eventually (eventually_isUnit_of_continuousAt hx fun a b ↦ (hK a b).continuousAt)
  have hevt_diff : ∀ᶠ W in atTop, IsMatrixDifferentiableAt K (xSeq W) := by
    have hK_ev : ∀ᶠ y in 𝓝 xStar, IsMatrixDifferentiableAt K y := by
      simp only [isMatrixDifferentiableAt_iff, Filter.eventually_all]
      intro a b
      exact ((hK a b).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
    exact hxSeq.eventually hK_ev
  have hKinv_deriv_tend : ∀ a b : ν,
      Tendsto (fun W ↦ matrixFDeriv (fun y ↦ (K y)⁻¹) (xSeq W) dir a b) atTop
        (𝓝 (matrixFDeriv (fun y ↦ (K y)⁻¹) xStar dir a b)) := by
    intro a b
    simp_rw [matrixFDeriv_apply]
    exact ((ContinuousLinearMap.apply ℝ ℝ dir).continuous.continuousAt.comp
      ((hKinv_cd a b).continuousAt_fderiv one_ne_zero)).tendsto.comp hxSeq
  have hKinv_tend : ∀ a b : ν, Tendsto (fun W ↦ (K (xSeq W))⁻¹ a b) atTop
      (𝓝 ((K xStar)⁻¹ a b)) := fun a b ↦ (hKinv_cd a b).continuousAt.tendsto.comp hxSeq
  have hdiff_zero : Tendsto (fun W ↦ xSeq W - xWSeq W) atTop (𝓝 (0 : E)) := by
    simpa [sub_self] using hxSeq.sub hxWSeq
  have hfeq_deriv_cont : ContinuousAt (fderiv ℝ (equivStaticLoad K u)) xStar :=
    heq_cd.continuousAt_fderiv one_ne_zero
  have hrem_zero : Tendsto (fun W ↦ fderiv ℝ (equivStaticLoad K u) (xWSeq W) (xSeq W - xWSeq W))
      atTop (𝓝 (0 : ν → ℝ)) := by
    have hbilin := (isBoundedBilinearMap_apply (E := E) (F := ν → ℝ) (𝕜 := ℝ)).continuous
    have hcomp := (hbilin.tendsto (fderiv ℝ (equivStaticLoad K u) xStar, (0 : E))).comp
      ((hfeq_deriv_cont.tendsto.comp hxWSeq).prodMk_nhds hdiff_zero)
    rwa [show (fderiv ℝ (equivStaticLoad K u) xStar) 0 = 0 from map_zero _] at hcomp
  have hload_tend : Tendsto (fun W ↦ feslLoad K u (xSeq W) (xWSeq W)) atTop
      (𝓝 (equivStaticLoad K u xStar)) := by
    simpa only [feslLoad_apply, Function.comp_def, add_zero] using
      (heq_cd.continuousAt.tendsto.comp hxWSeq).add hrem_zero
  have hdir_tend : Tendsto (fun W ↦ fderiv ℝ (equivStaticLoad K u) (xWSeq W) dir) atTop
      (𝓝 (fderiv ℝ (equivStaticLoad K u) xStar dir)) :=
    ((ContinuousLinearMap.apply ℝ (ν → ℝ) dir).continuous.continuousAt.comp
      hfeq_deriv_cont).tendsto.comp hxWSeq
  have hrhs_tend : Tendsto
      (fun W ↦ matrixFDeriv (fun y ↦ (K y)⁻¹) (xSeq W) dir *ᵥ feslLoad K u (xSeq W) (xWSeq W) +
        (K (xSeq W))⁻¹ *ᵥ fderiv ℝ (equivStaticLoad K u) (xWSeq W) dir)
      atTop (𝓝 (fderiv ℝ u xStar dir)) := by
    rw [fderiv_dynDispl_eq hx (((isMatrixContDiffAt_iff 1 K xStar).2 hK).isMatrixDifferentiableAt
      one_ne_zero) (hu.differentiableAt one_ne_zero) dir]
    exact (tendsto_mulVec hKinv_deriv_tend hload_tend).add (tendsto_mulVec hKinv_tend hdir_tend)
  refine hrhs_tend.congr' ?_
  filter_upwards [hevt_unit, hevt_diff] with W hunit hdiff
  exact (fderiv_feslDispl_eq u hunit hdiff (xWSeq W) dir).symm

/-- Coordinate partial derivative version of `tendsto_fderiv_feslDispl_at_conv`. -/
theorem tendsto_vecPartialDeriv_feslDispl_at_conv {α ι ν : Type*} [Preorder α]
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} {xSeq xWSeq : α → EuclideanSpace ℝ ι}
    (hx : IsUnit (K xStar)) (hK : IsMatrixContDiffAt 1 K xStar)
    (hu : ContDiffAt ℝ 1 u xStar) (hxSeq : Tendsto xSeq atTop (𝓝 xStar))
    (hxWSeq : Tendsto xWSeq atTop (𝓝 xStar)) (i : ι) :
    Tendsto (fun W ↦ vecPartialDeriv (fun y ↦ feslDispl K u y (xWSeq W)) (xSeq W) i)
      atTop (𝓝 (vecPartialDeriv u xStar i)) := by
  simp_rw [vecPartialDeriv_apply]
  exact tendsto_fderiv_feslDispl_at_conv hx hK hu hxSeq hxWSeq (EuclideanSpace.single i 1)

/-- Stopping-tolerance corollary for asymptotic F-ESL sensitivity convergence when `ε W → 0` and
`xWSeq W → xStar`. -/
theorem tendsto_fderiv_feslDispl_of_isWithinStoppingTol {α E ν : Type*} [Preorder α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν] [DecidableEq ν]
    {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {xStar : E} {xSeq xWSeq : α → E} {ε : α → ℝ}
    (hx : IsUnit (K xStar)) (hK : IsMatrixContDiffAt 1 K xStar)
    (hu : ContDiffAt ℝ 1 u xStar) (htol : ∀ W, IsWithinStoppingTol (ε W) (xSeq W) (xWSeq W))
    (hε : Tendsto ε atTop (𝓝 0)) (hxWSeq : Tendsto xWSeq atTop (𝓝 xStar)) (dir : E) :
    Tendsto (fun W ↦ fderiv ℝ (fun y ↦ feslDispl K u y (xWSeq W)) (xSeq W) dir)
      atTop (𝓝 (fderiv ℝ u xStar dir)) := by
  have hsub : Tendsto (fun W ↦ xSeq W - xWSeq W) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun W ↦ (isWithinStoppingTol_iff _ _ _).1 (htol W)) hε
  exact tendsto_fderiv_feslDispl_at_conv hx hK hu
    (by simpa only [sub_add_cancel, zero_add] using hsub.add hxWSeq) hxWSeq dir

/-- Coordinate partial derivative version of `tendsto_fderiv_feslDispl_of_isWithinStoppingTol`. -/
theorem tendsto_vecPartialDeriv_feslDispl_of_isWithinStoppingTol {α ι ν : Type*} [Preorder α]
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} {xSeq xWSeq : α → EuclideanSpace ℝ ι} {ε : α → ℝ}
    (hx : IsUnit (K xStar)) (hK : IsMatrixContDiffAt 1 K xStar)
    (hu : ContDiffAt ℝ 1 u xStar) (htol : ∀ W, IsWithinStoppingTol (ε W) (xSeq W) (xWSeq W))
    (hε : Tendsto ε atTop (𝓝 0)) (hxWSeq : Tendsto xWSeq atTop (𝓝 xStar)) (i : ι) :
    Tendsto (fun W ↦ vecPartialDeriv (fun y ↦ feslDispl K u y (xWSeq W)) (xSeq W) i)
      atTop (𝓝 (vecPartialDeriv u xStar i)) := by
  simp_rw [vecPartialDeriv_apply]
  exact tendsto_fderiv_feslDispl_of_isWithinStoppingTol hx hK hu htol hε hxWSeq
    (EuclideanSpace.single i 1)

end SensitivityAtConvergence

/-! ### 2. Zeroth-Order Anchor Agreement & Composite Chain-Rule Sensitivity -/

section ZerothOrderAgreement
variable {ι κ ν μIneq : Type*} [Fintype ν] [DecidableEq ν]
  (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
  (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
  {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
  {xStar : EuclideanSpace ℝ ι}

/-- Objective agreement at `xStar` between `eslSubproblemProgram` and `dynResponseProgram`. -/
theorem eslSubproblemProgram_obj_self (hx : IsUnit (K xStar)) :
    (eslSubproblemProgram xMin xMax fc g K u xStar).obj xStar =
      (dynResponseProgram xMin xMax fc g u).obj xStar := by
  simp only [eslSubproblemProgram_def, dynResponseProgram_def, responseProgram_obj,
    eslDispl_self _ hx]

/-- Objective agreement at `xStar` between `feslSubproblemProgram` and `dynResponseProgram`. -/
theorem feslSubproblemProgram_obj_self [Fintype ι] (hx : IsUnit (K xStar)) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).obj xStar =
      (dynResponseProgram xMin xMax fc g u).obj xStar := by
  simp only [feslSubproblemProgram_def, dynResponseProgram_def, responseProgram_obj,
    feslDispl_self _ hx]

/-- Inequality constraint agreement at `xStar` between `eslSubproblemProgram` and
`dynResponseProgram`. -/
theorem eslSubproblemProgram_ineqCon_self (hx : IsUnit (K xStar))
    (j : μIneq ⊕ (ι ⊕ ι)) :
    (eslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j xStar =
      (dynResponseProgram xMin xMax fc g u).ineqCon j xStar := by
  rcases j with m | (i | i) <;>
    simp only [eslSubproblemProgram_def, dynResponseProgram_def, responseProgram_ineqCon_inl,
      responseProgram_ineqCon_lower, responseProgram_ineqCon_upper, eslDispl_self _ hx]

/-- Inequality constraint agreement at `xStar` between `feslSubproblemProgram` and
`dynResponseProgram`. -/
theorem feslSubproblemProgram_ineqCon_self [Fintype ι] (hx : IsUnit (K xStar))
    (j : μIneq ⊕ (ι ⊕ ι)) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j xStar =
      (dynResponseProgram xMin xMax fc g u).ineqCon j xStar := by
  rcases j with m | (i | i) <;>
    simp only [feslSubproblemProgram_def, dynResponseProgram_def, responseProgram_ineqCon_inl,
      responseProgram_ineqCon_lower, responseProgram_ineqCon_upper, feslDispl_self _ hx]

/-- Feasibility equivalence at `xStar` between `eslSubproblemProgram` and `dynResponseProgram`. -/
theorem eslSubproblemProgram_isFeasible_iff (hx : IsUnit (K xStar)) :
    (eslSubproblemProgram xMin xMax fc g K u xStar).IsFeasible xStar ↔
      (dynResponseProgram xMin xMax fc g u).IsFeasible xStar := by
  simp [NonlinearProgram.isFeasible_iff, eslSubproblemProgram_ineqCon_self xMin xMax fc g u hx]

/-- Feasibility equivalence at `xStar` between `feslSubproblemProgram` and `dynResponseProgram`. -/
theorem feslSubproblemProgram_isFeasible_iff [Fintype ι] (hx : IsUnit (K xStar)) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).IsFeasible xStar ↔
      (dynResponseProgram xMin xMax fc g u).IsFeasible xStar := by
  simp [NonlinearProgram.isFeasible_iff, feslSubproblemProgram_ineqCon_self xMin xMax fc g u hx]

/-- Active-set equality at `xStar` between `eslSubproblemProgram` and `dynResponseProgram`. -/
theorem eslSubproblemProgram_activeSet_self (hx : IsUnit (K xStar)) :
    (eslSubproblemProgram xMin xMax fc g K u xStar).activeSet xStar =
      (dynResponseProgram xMin xMax fc g u).activeSet xStar := by
  ext j; simp [eslSubproblemProgram_ineqCon_self xMin xMax fc g u hx]

/-- Active-set equality at `xStar` between `feslSubproblemProgram` and `dynResponseProgram`. -/
theorem feslSubproblemProgram_activeSet_self [Fintype ι] (hx : IsUnit (K xStar)) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).activeSet xStar =
      (dynResponseProgram xMin xMax fc g u).activeSet xStar := by
  ext j; simp [feslSubproblemProgram_ineqCon_self xMin xMax fc g u hx]

/-- Zeroth-order Lagrangian agreement at `xStar` for `eslSubproblemProgram`. -/
theorem eslSubproblemProgram_lagrangian_self [Fintype ι] [Fintype μIneq]
    (hx : IsUnit (K xStar)) (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) :
    (eslSubproblemProgram xMin xMax fc g K u xStar).lagrangian xStar μ lam =
      (dynResponseProgram xMin xMax fc g u).lagrangian xStar μ lam := by
  rw [NonlinearProgram.lagrangian_apply, NonlinearProgram.lagrangian_apply,
    eslSubproblemProgram_obj_self xMin xMax fc g u hx]
  simp only [eslSubproblemProgram_eqCon, dynResponseProgram_eqCon,
    eslSubproblemProgram_ineqCon_self xMin xMax fc g u hx]

/-- Zeroth-order Lagrangian agreement at `xStar` for `feslSubproblemProgram`. -/
theorem feslSubproblemProgram_lagrangian_self [Fintype ι] [Fintype μIneq]
    (hx : IsUnit (K xStar)) (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian xStar μ lam =
      (dynResponseProgram xMin xMax fc g u).lagrangian xStar μ lam := by
  rw [NonlinearProgram.lagrangian_apply, NonlinearProgram.lagrangian_apply,
    feslSubproblemProgram_obj_self xMin xMax fc g u hx]
  simp only [feslSubproblemProgram_eqCon, dynResponseProgram_eqCon,
    feslSubproblemProgram_ineqCon_self xMin xMax fc g u hx]

end ZerothOrderAgreement

section CompositeChainRule

private lemma hasFDerivAt_respComposite {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν]
    {h : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ}
    {resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)} {xStar : EuclideanSpace ℝ ι}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ resp k xStar))
    (hresp : ∀ k, DifferentiableAt ℝ (resp k) xStar) :
    HasFDerivAt (fun x ↦ h x (fun k ↦ resp k x))
      ((fderiv ℝ (Function.uncurry h) (xStar, fun k ↦ resp k xStar)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
          (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (resp k) xStar))) xStar := by
  cases nonempty_fintype ι; cases nonempty_fintype κ; cases nonempty_fintype ν
  exact HasFDerivAt.comp (g := Function.uncurry h) (f := fun x ↦ (x, fun k ↦ resp k x)) xStar
    hh.hasFDerivAt ((hasFDerivAt_id xStar).prodMk (hasFDerivAt_pi.2 fun k ↦ (hresp k).hasFDerivAt))

/-- Fréchet differentiability of `x ↦ h x (fun k ↦ u k x)` at `xStar`. -/
theorem differentiableAt_dynComposite {ι κ ν : Type*} [Finite ι] [Finite κ] [Finite ν]
    {h : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ} {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar)) :
    DifferentiableAt ℝ (fun x ↦ h x (fun k ↦ u k x)) xStar :=
  (hasFDerivAt_respComposite hh hu).differentiableAt

/-- $C^1$ regularity of `x ↦ h x (fun k ↦ u k x)` at `xStar`. -/
theorem contDiffAt_dynComposite {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {h : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ} {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} (hu : ∀ k, ContDiffAt ℝ 1 (u k) xStar)
    (hh : ContDiffAt ℝ 1 (Function.uncurry h) (xStar, fun k ↦ u k xStar)) :
    ContDiffAt ℝ 1 (fun x ↦ h x (fun k ↦ u k x)) xStar :=
  ContDiffAt.comp (g := Function.uncurry h) (f := fun x ↦ (x, fun k ↦ u k x)) xStar hh
    (contDiffAt_id.prodMk (contDiffAt_pi.2 hu))

/-- $C^1$ regularity of `x ↦ h x (fun k ↦ feslDispl K (u k) x xStar)` at `xStar`. -/
theorem contDiffAt_feslComposite {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ν] {h : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ}
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} (hx : IsUnit (K xStar)) (hK : IsMatrixContDiffAt 1 K xStar)
    (hh : ContDiffAt ℝ 1 (Function.uncurry h) (xStar, fun k ↦ u k xStar)) :
    ContDiffAt ℝ 1 (fun x ↦ h x (fun k ↦ feslDispl K (u k) x xStar)) xStar := by
  have hh' : ContDiffAt ℝ 1 (Function.uncurry h)
      (xStar, fun k ↦ feslDispl K (u k) xStar xStar) := by simpa only [feslDispl_self _ hx] using hh
  exact ContDiffAt.comp (g := Function.uncurry h)
    (f := fun x ↦ (x, fun k ↦ feslDispl K (u k) x xStar)) xStar hh'
    (contDiffAt_id.prodMk (contDiffAt_pi.2 fun k ↦ contDiffAt_feslDispl_left (u k) hx hK xStar))

section FESLAndESLComposite
variable {ι κ ν : Type*} [Fintype ι] [Finite κ] [Fintype ν] [DecidableEq ν]
  {h : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ}
  {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)}
  {xStar : EuclideanSpace ℝ ι}

/-- Fréchet differentiability of `x ↦ h x (fun k ↦ feslDispl K (u k) x xStar)` at `xStar`. -/
theorem differentiableAt_feslComposite (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar)) :
    DifferentiableAt ℝ (fun x ↦ h x (fun k ↦ feslDispl K (u k) x xStar)) xStar := by
  have hh' : DifferentiableAt ℝ (Function.uncurry h)
      (xStar, fun k ↦ feslDispl K (u k) xStar xStar) := by simpa only [feslDispl_self _ hx] using hh
  exact (hasFDerivAt_respComposite (resp := fun k x ↦ feslDispl K (u k) x xStar) hh'
    fun k ↦ differentiableAt_feslDispl_left (u k) hx hK xStar).differentiableAt

/-- **Composite Fréchet derivative coincidence for F-ESL** at `xStar`. -/
theorem fderiv_feslComposite_eq (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar)) :
    fderiv ℝ (fun x ↦ h x (fun k ↦ feslDispl K (u k) x xStar)) xStar =
      fderiv ℝ (fun x ↦ h x (fun k ↦ u k x)) xStar := by
  have hh' : DifferentiableAt ℝ (Function.uncurry h)
      (xStar, fun k ↦ feslDispl K (u k) xStar xStar) := by simpa only [feslDispl_self _ hx] using hh
  rw [(hasFDerivAt_respComposite (resp := fun k x ↦ feslDispl K (u k) x xStar) hh'
      fun k ↦ differentiableAt_feslDispl_left (u k) hx hK xStar).fderiv,
    (hasFDerivAt_respComposite hh hu).fderiv]
  simp only [feslDispl_self _ hx, fun k ↦ fderiv_feslDispl_at_conv hx hK (hu k)]

/-- **Composite gradient coincidence for F-ESL** at `xStar`. -/
theorem gradient_feslComposite_eq (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar)) :
    ∇ (fun x ↦ h x (fun k ↦ feslDispl K (u k) x xStar)) xStar =
      ∇ (fun x ↦ h x (fun k ↦ u k x)) xStar :=
  congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    (fderiv_feslComposite_eq hx hK hu hh)

/-- Coordinate partial derivative coincidence for composite F-ESL functionals at `xStar`. -/
theorem vecPartialDeriv_feslComposite_eq [DecidableEq ι] (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar)) (i : ι) :
    vecPartialDeriv (fun x ↦ h x (fun k ↦ feslDispl K (u k) x xStar)) xStar i =
      vecPartialDeriv (fun x ↦ h x (fun k ↦ u k x)) xStar i := by
  rw [vecPartialDeriv_apply, fderiv_feslComposite_eq hx hK hu hh, vecPartialDeriv_apply]

/-- Fréchet differentiability of `x ↦ h x (fun k ↦ eslDispl K (u k) x xStar)` at `xStar`. -/
theorem differentiableAt_eslComposite (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar)) :
    DifferentiableAt ℝ (fun x ↦ h x (fun k ↦ eslDispl K (u k) x xStar)) xStar := by
  have hh' : DifferentiableAt ℝ (Function.uncurry h)
      (xStar, fun k ↦ eslDispl K (u k) xStar xStar) := by simpa only [eslDispl_self _ hx] using hh
  have hesl : ∀ k, DifferentiableAt ℝ (fun x ↦ eslDispl K (u k) x xStar) xStar := fun k ↦ by
    rw [show (fun x ↦ eslDispl K (u k) x xStar) = fun x ↦ (K x)⁻¹ *ᵥ eslLoad K (u k) xStar from
      funext fun x ↦ eslDispl_apply K (u k) x xStar]
    exact differentiableAt_mulVec (isMatrixDifferentiableAt_inv hx hK) (differentiableAt_const _)
  exact (hasFDerivAt_respComposite (resp := fun k x ↦ eslDispl K (u k) x xStar) hh'
    hesl).differentiableAt

/-- **ESL composite Fréchet discrepancy formula** at `xStar`. -/
theorem fderiv_eslComposite_sub_dynComposite (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar))
    (dir : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun x ↦ h x (fun k ↦ eslDispl K (u k) x xStar)) xStar dir -
        fderiv ℝ (fun x ↦ h x (fun k ↦ u k x)) xStar dir =
      fderiv ℝ (Function.uncurry h) (xStar, fun k ↦ u k xStar)
        (0, fun k ↦ -(K xStar)⁻¹ *ᵥ fderiv ℝ (equivStaticLoad K (u k)) xStar dir) := by
  have hh' : DifferentiableAt ℝ (Function.uncurry h)
      (xStar, fun k ↦ eslDispl K (u k) xStar xStar) := by simpa only [eslDispl_self _ hx] using hh
  have hesl : ∀ k, DifferentiableAt ℝ (fun x ↦ eslDispl K (u k) x xStar) xStar := fun k ↦ by
    rw [show (fun x ↦ eslDispl K (u k) x xStar) = fun x ↦ (K x)⁻¹ *ᵥ eslLoad K (u k) xStar from
      funext fun x ↦ eslDispl_apply K (u k) x xStar]
    exact differentiableAt_mulVec (isMatrixDifferentiableAt_inv hx hK) (differentiableAt_const _)
  rw [(hasFDerivAt_respComposite (resp := fun k x ↦ eslDispl K (u k) x xStar) hh' hesl).fderiv,
    (hasFDerivAt_respComposite hh hu).fderiv]
  simp only [eslDispl_self _ hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ← map_sub]
  congr 1
  refine Prod.ext (sub_self dir) (funext fun k ↦ ?_)
  simp only [Prod.snd_sub, Pi.sub_apply, ContinuousLinearMap.pi_apply]
  rw [fderiv_eslDispl_at_conv_eq_sub hx hK (hu k) dir, Matrix.neg_mulVec]; abel

end FESLAndESLComposite

end CompositeChainRule

/-! ### 3. Lagrangian Stationarity, KKT / LICQ / MFCQ Equivalence & Optimality Recognition -/

section LagrangianAndKKTEquivalence

private noncomputable abbrev euclidProj {ι : Type*} (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma gradient_fun_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) : ∇ (fun y ↦ -f y) x = -∇ f x :=
  (InnerProductSpace.toDual ℝ E).injective <| by
    rw [map_neg, toDual_gradient, toDual_gradient, fderiv_fun_neg]

private lemma gradient_box_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (xMin : ι → ℝ)
    (i : ι) (x : EuclideanSpace ℝ ι) :
    ∇ (fun y : EuclideanSpace ℝ ι ↦ y i - xMin i) x = EuclideanSpace.single i 1 := by
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ y i - xMin i)
      (EuclideanSpace.single i 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single i 1) =
        euclidProj i := by
      ext y; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
        euclidProj]
    rw [hdual]; exact (euclidProj i).hasFDerivAt.sub_const (xMin i)
  exact hgrad.gradient

private lemma gradient_box_upper {ι : Type*} [Fintype ι] [DecidableEq ι] (xMax : ι → ℝ)
    (i : ι) (x : EuclideanSpace ℝ ι) :
    ∇ (fun y : EuclideanSpace ℝ ι ↦ xMax i - y i) x = -EuclideanSpace.single i 1 := by
  have heq : (fun y : EuclideanSpace ℝ ι ↦ xMax i - y i) = fun y ↦ -(y i - xMax i) :=
    funext fun y ↦ by ring
  rw [heq, gradient_fun_neg, gradient_box_lower]

private lemma differentiableAt_box_ineqCon {ι κ ν μIneq : Type*} [Finite ι]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (x : EuclideanSpace ℝ ι) (b : ι ⊕ ι) :
    DifferentiableAt ℝ ((responseProgram xMin xMax fc g resp).ineqCon (Sum.inr b)) x := by
  cases nonempty_fintype ι; rcases b with i | i
  · have heq : (responseProgram xMin xMax fc g resp).ineqCon (Sum.inr (Sum.inl i)) =
        fun y ↦ y i - xMin i := funext fun y ↦ responseProgram_ineqCon_lower xMin xMax fc g resp i y
    rw [heq]; exact (euclidProj i).differentiableAt.sub_const (xMin i)
  · have heq : (responseProgram xMin xMax fc g resp).ineqCon (Sum.inr (Sum.inr i)) =
        fun y ↦ xMax i - y i := funext fun y ↦ responseProgram_ineqCon_upper xMin xMax fc g resp i y
    rw [heq]; exact (differentiableAt_const (xMax i)).sub (euclidProj i).differentiableAt

section LagrangianGradients
variable {ι κ ν μIneq : Type*} [Fintype ι] [DecidableEq ι] [Fintype μIneq]
  (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
  (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)

private lemma gradient_responseProgram_lagrangian_of_or_zero
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) {x : EuclideanSpace ℝ ι}
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ)
    (hfc : DifferentiableAt ℝ (fun y ↦ fc y (fun k ↦ resp k y)) x)
    (hg : ∀ m, DifferentiableAt ℝ (fun y ↦ g m y (fun k ↦ resp k y)) x ∨ lam (Sum.inl m) = 0) :
    ∇ (fun y ↦ (responseProgram xMin xMax fc g resp).lagrangian y μ lam) x =
      ∇ (fun y ↦ fc y (fun k ↦ resp k y)) x +
        ∑ m : μIneq, lam (Sum.inl m) • ∇ (fun y ↦ g m y (fun k ↦ resp k y)) x -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
  let P := responseProgram xMin xMax fc g resp
  have hobj_eq : P.obj = fun y ↦ fc y (fun k ↦ resp k y) :=
    funext fun y ↦ responseProgram_obj xMin xMax fc g resp y
  have hfderiv := NonlinearProgram.fderiv_lagrangian_of_or_zero P μ lam
    (by rw [hobj_eq]; exact hfc) isEmptyElim fun j ↦ match j with
      | Sum.inl m => (hg m).imp_left fun hm ↦ by
          have heq : P.ineqCon (Sum.inl m) = fun y ↦ -g m y (fun k ↦ resp k y) :=
            funext fun y ↦ responseProgram_ineqCon_inl xMin xMax fc g resp m y
          rw [heq]; exact hm.neg
      | Sum.inr b => Or.inl (differentiableAt_box_ineqCon xMin xMax fc g resp x b)
  have hgrad : ∇ (fun y ↦ P.lagrangian y μ lam) x =
      ∇ P.obj x - ∑ j : μIneq ⊕ (ι ⊕ ι), lam j • ∇ (P.ineqCon j) x := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
    rw [toDual_gradient, hfderiv]; simp [map_sub, map_sum, map_smul]
  rw [hgrad, hobj_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hm_sum : ∑ m : μIneq, lam (Sum.inl m) • ∇ (P.ineqCon (Sum.inl m)) x =
      -∑ m : μIneq, lam (Sum.inl m) • ∇ (fun y ↦ g m y (fun k ↦ resp k y)) x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have heq : P.ineqCon (Sum.inl m) = fun y ↦ -g m y (fun k ↦ resp k y) :=
        funext fun y ↦ responseProgram_ineqCon_inl xMin xMax fc g resp m y
      rw [heq, gradient_fun_neg, smul_neg]
  have hlow_sum : ∑ i : ι, lam (Sum.inr (Sum.inl i)) • ∇ (P.ineqCon (Sum.inr (Sum.inl i))) x =
      ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have heq : P.ineqCon (Sum.inr (Sum.inl i)) = fun y ↦ y i - xMin i :=
        funext fun y ↦ responseProgram_ineqCon_lower xMin xMax fc g resp i y
      rw [heq, gradient_box_lower]
  have hupp_sum : ∑ i : ι, lam (Sum.inr (Sum.inr i)) • ∇ (P.ineqCon (Sum.inr (Sum.inr i))) x =
      -∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have heq : P.ineqCon (Sum.inr (Sum.inr i)) = fun y ↦ xMax i - y i :=
        funext fun y ↦ responseProgram_ineqCon_upper xMin xMax fc g resp i y
      rw [heq, gradient_box_upper, smul_neg]
  rw [hm_sum, hlow_sum, hupp_sum]; abel

/-- Active-set Lagrangian gradient formula for `responseProgram`. -/
theorem gradient_responseProgram_lagrangian_of_active (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    {x : EuclideanSpace ℝ ι} (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ)
    (hfc : DifferentiableAt ℝ (fun y ↦ fc y (fun k ↦ resp k y)) x)
    (hg : ∀ m, g m x (fun k ↦ resp k x) = 0 →
      DifferentiableAt ℝ (fun y ↦ g m y (fun k ↦ resp k y)) x)
    (hlam : ∀ m, g m x (fun k ↦ resp k x) ≠ 0 → lam (Sum.inl m) = 0) :
    ∇ (fun y ↦ (responseProgram xMin xMax fc g resp).lagrangian y μ lam) x =
      ∇ (fun y ↦ fc y (fun k ↦ resp k y)) x +
        ∑ m : μIneq, lam (Sum.inl m) • ∇ (fun y ↦ g m y (fun k ↦ resp k y)) x -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
  classical
  exact gradient_responseProgram_lagrangian_of_or_zero xMin xMax fc g resp μ lam hfc fun m ↦
    if hm : g m x (fun k ↦ resp k x) = 0 then Or.inl (hg m hm) else Or.inr (hlam m hm)

/-- Everywhere-differentiable Lagrangian gradient formula for `responseProgram`. -/
theorem gradient_responseProgram_lagrangian (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    {x : EuclideanSpace ℝ ι} (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ)
    (hfc : DifferentiableAt ℝ (fun y ↦ fc y (fun k ↦ resp k y)) x)
    (hg : ∀ m, DifferentiableAt ℝ (fun y ↦ g m y (fun k ↦ resp k y)) x) :
    ∇ (fun y ↦ (responseProgram xMin xMax fc g resp).lagrangian y μ lam) x =
      ∇ (fun y ↦ fc y (fun k ↦ resp k y)) x +
        ∑ m : μIneq, lam (Sum.inl m) • ∇ (fun y ↦ g m y (fun k ↦ resp k y)) x -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) :=
  gradient_responseProgram_lagrangian_of_or_zero xMin xMax fc g resp μ lam hfc fun m ↦ Or.inl (hg m)

/-- Active-set Lagrangian gradient formula for `dynResponseProgram` at `xStar`. -/
theorem gradient_dynResponseProgram_lagrangian_of_active [Finite κ] [Finite ν]
    {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)} {xStar : EuclideanSpace ℝ ι}
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hlam : ∀ m, g m xStar (fun k ↦ u k xStar) ≠ 0 → lam (Sum.inl m) = 0) :
    ∇ (fun y ↦ (dynResponseProgram xMin xMax fc g u).lagrangian y μ lam) xStar =
      ∇ (fun y ↦ fc y (fun k ↦ u k y)) xStar +
        ∑ m : μIneq, lam (Sum.inl m) • ∇ (fun y ↦ g m y (fun k ↦ u k y)) xStar -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
  rw [dynResponseProgram_def]
  exact gradient_responseProgram_lagrangian_of_active xMin xMax fc g u μ lam
    (differentiableAt_dynComposite hu hfc)
    (fun m hm ↦ differentiableAt_dynComposite hu (hg m hm)) hlam

/-- Everywhere-differentiable Lagrangian gradient formula for `dynResponseProgram` at `xStar`. -/
theorem gradient_dynResponseProgram_lagrangian [Finite κ] [Finite ν]
    {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)} {xStar : EuclideanSpace ℝ ι}
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    ∇ (fun y ↦ (dynResponseProgram xMin xMax fc g u).lagrangian y μ lam) xStar =
      ∇ (fun y ↦ fc y (fun k ↦ u k y)) xStar +
        ∑ m : μIneq, lam (Sum.inl m) • ∇ (fun y ↦ g m y (fun k ↦ u k y)) xStar -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
  rw [dynResponseProgram_def]
  exact gradient_responseProgram_lagrangian xMin xMax fc g u μ lam
    (differentiableAt_dynComposite hu hfc) fun m ↦ differentiableAt_dynComposite hu (hg m)

/-- Active-set Lagrangian gradient formula for `eslSubproblemProgram` at anchor `xStar`. -/
theorem gradient_eslSubproblemProgram_lagrangian_of_active [Finite κ] [Fintype ν] [DecidableEq ν]
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    {xStar : EuclideanSpace ℝ ι} (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ)
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hlam : ∀ m, g m xStar (fun k ↦ u k xStar) ≠ 0 → lam (Sum.inl m) = 0) :
    ∇ (fun y ↦ (eslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      ∇ (fun y ↦ fc y (fun k ↦ eslDispl K (u k) y xStar)) xStar +
        ∑ m : μIneq, lam (Sum.inl m) •
          ∇ (fun y ↦ g m y (fun k ↦ eslDispl K (u k) y xStar)) xStar -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
  rw [eslSubproblemProgram_def]
  refine gradient_responseProgram_lagrangian_of_active xMin xMax fc g
    (fun k y ↦ eslDispl K (u k) y xStar) μ lam (differentiableAt_eslComposite hx hK hfc)
    (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · simp_rw [eslDispl_self _ hx] at hm; exact differentiableAt_eslComposite hx hK (hg m hm)
  · simp_rw [eslDispl_self _ hx] at hm; exact hlam m hm

/-- Active-set Lagrangian gradient formula for `feslSubproblemProgram` at anchor `xStar`. -/
theorem gradient_feslSubproblemProgram_lagrangian_of_active [Finite κ] [Fintype ν] [DecidableEq ν]
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    {xStar : EuclideanSpace ℝ ι} (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ)
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hlam : ∀ m, g m xStar (fun k ↦ u k xStar) ≠ 0 → lam (Sum.inl m) = 0) :
    ∇ (fun y ↦ (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      ∇ (fun y ↦ fc y (fun k ↦ feslDispl K (u k) y xStar)) xStar +
        ∑ m : μIneq, lam (Sum.inl m) •
          ∇ (fun y ↦ g m y (fun k ↦ feslDispl K (u k) y xStar)) xStar -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
  rw [feslSubproblemProgram_def]
  refine gradient_responseProgram_lagrangian_of_active xMin xMax fc g
    (fun k y ↦ feslDispl K (u k) y xStar) μ lam (differentiableAt_feslComposite hx hK hfc)
    (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · simp_rw [feslDispl_self _ hx] at hm; exact differentiableAt_feslComposite hx hK (hg m hm)
  · simp_rw [feslDispl_self _ hx] at hm; exact hlam m hm

/-- Everywhere-differentiable Lagrangian gradient formula for `feslSubproblemProgram` at `xStar`. -/
theorem gradient_feslSubproblemProgram_lagrangian [Finite κ] [Fintype ν] [DecidableEq ν]
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    {xStar : EuclideanSpace ℝ ι} (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ)
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    ∇ (fun y ↦ (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      ∇ (fun y ↦ fc y (fun k ↦ feslDispl K (u k) y xStar)) xStar +
        ∑ m : μIneq, lam (Sum.inl m) •
          ∇ (fun y ↦ g m y (fun k ↦ feslDispl K (u k) y xStar)) xStar -
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) • EuclideanSpace.single i (1 : ℝ) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) • EuclideanSpace.single i (1 : ℝ) := by
  rw [feslSubproblemProgram_def]
  exact gradient_responseProgram_lagrangian xMin xMax fc g
    (fun k y ↦ feslDispl K (u k) y xStar) μ lam (differentiableAt_feslComposite hx hK hfc)
    fun m ↦ differentiableAt_feslComposite hx hK (hg m)

end LagrangianGradients

private lemma continuousAt_feslSubproblemProgram_ineqCon {ι κ ν μIneq : Type*} [Fintype ι]
    [Fintype ν] [DecidableEq ν] (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)}
    {xStar : EuclideanSpace ℝ ι} (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hgCont : ∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (j : μIneq ⊕ (ι ⊕ ι)) :
    ContinuousAt ((feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j) xStar := by
  rcases j with m | b
  · have hpair : ContinuousAt
        (fun x : EuclideanSpace ℝ ι ↦ (x, fun k ↦ feslDispl K (u k) x xStar)) xStar :=
      continuousAt_id.prodMk (continuousAt_pi.2 fun k ↦
        (differentiableAt_feslDispl_left (u k) hx hK xStar).continuousAt)
    have hg' : ContinuousAt (Function.uncurry (g m))
        (xStar, fun k ↦ feslDispl K (u k) xStar xStar) := by
      simpa only [feslDispl_self _ hx] using hgCont m
    have heq : (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon (Sum.inl m) =
        fun x ↦ -(Function.uncurry (g m) (x, fun k ↦ feslDispl K (u k) x xStar)) := by
      ext x; simp [feslSubproblemProgram_def]
    rw [heq]
    exact ContinuousAt.neg <| ContinuousAt.comp
      (g := Function.uncurry (g m)) (f := fun x ↦ (x, fun k ↦ feslDispl K (u k) x xStar)) hg' hpair
  · rw [feslSubproblemProgram_def]
    exact (differentiableAt_box_ineqCon xMin xMax fc g _ xStar b).continuousAt

section FESLEquivalence
variable {ι κ ν μIneq : Type*} [Fintype ι] [Finite κ] [Fintype ν] [DecidableEq ν]
  (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
  (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
  {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)}
  {xStar : EuclideanSpace ℝ ι}

private lemma fderiv_feslSubproblemProgram_ineqCon_eq_of_diff (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    {j : μIneq ⊕ (ι ⊕ ι)}
    (hj : ∀ m, j = Sum.inl m →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    fderiv ℝ ((feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j) xStar =
      fderiv ℝ ((dynResponseProgram xMin xMax fc g u).ineqCon j) xStar := by
  rcases j with m | b
  · have h1 : (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon (Sum.inl m) =
        fun x ↦ -g m x (fun k ↦ feslDispl K (u k) x xStar) := by
      ext x; simp [feslSubproblemProgram_def]
    have h2 : (dynResponseProgram xMin xMax fc g u).ineqCon (Sum.inl m) =
        fun x ↦ -g m x (fun k ↦ u k x) := by ext x; simp [dynResponseProgram_def]
    rw [h1, h2, fderiv_fun_neg, fderiv_fun_neg, fderiv_feslComposite_eq hx hK hu (hj m rfl)]
  · have hb : (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon (Sum.inr b) =
        (dynResponseProgram xMin xMax fc g u).ineqCon (Sum.inr b) := by
      rcases b with i | i <;> (ext x; simp [feslSubproblemProgram_def, dynResponseProgram_def])
    rw [hb]

private lemma fderiv_feslSubproblemProgram_ineqCon_eq_of_active (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    {j : μIneq ⊕ (ι ⊕ ι)} (hj : (dynResponseProgram xMin xMax fc g u).ineqCon j xStar = 0) :
    fderiv ℝ ((feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j) xStar =
      fderiv ℝ ((dynResponseProgram xMin xMax fc g u).ineqCon j) xStar :=
  fderiv_feslSubproblemProgram_ineqCon_eq_of_diff xMin xMax fc g hx hK hu fun m hm ↦ by
    subst hm; exact hg m (neg_eq_zero.1 (by simpa [dynResponseProgram_def] using hj))

private lemma fderiv_feslSubproblemProgram_lagrangian_eq_of_or_zero [Fintype μIneq]
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar) ∨
      lam (Sum.inl m) = 0) :
    fderiv ℝ (fun y ↦ (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      fderiv ℝ (fun y ↦ (dynResponseProgram xMin xMax fc g u).lagrangian y μ lam) xStar := by
  let PF := feslSubproblemProgram xMin xMax fc g K u xStar
  let PD := dynResponseProgram xMin xMax fc g u
  have hobjF : PF.obj = fun x ↦ fc x (fun k ↦ feslDispl K (u k) x xStar) :=
    funext fun x ↦ feslSubproblemProgram_obj xMin xMax fc g K u xStar x
  have hobjD : PD.obj = fun x ↦ fc x (fun k ↦ u k x) :=
    funext fun x ↦ dynResponseProgram_obj xMin xMax fc g u x
  have hfF := NonlinearProgram.fderiv_lagrangian_of_or_zero PF μ lam
    (by rw [hobjF]; exact differentiableAt_feslComposite hx hK hfc) isEmptyElim fun j ↦ match j with
      | Sum.inl m => (hg m).imp_left fun hm ↦ by
          have heq : PF.ineqCon (Sum.inl m) = fun x ↦ -g m x (fun k ↦ feslDispl K (u k) x xStar) :=
            funext fun x ↦ feslSubproblemProgram_ineqCon_inl xMin xMax fc g K u xStar m x
          rw [heq]; exact (differentiableAt_feslComposite hx hK hm).neg
      | Sum.inr b => Or.inl (by
          rw [show PF = responseProgram xMin xMax fc g (fun k x ↦ feslDispl K (u k) x xStar) from
            feslSubproblemProgram_def xMin xMax fc g K u xStar]
          exact differentiableAt_box_ineqCon xMin xMax fc g _ xStar b)
  have hfD := NonlinearProgram.fderiv_lagrangian_of_or_zero PD μ lam
    (by rw [hobjD]; exact differentiableAt_dynComposite hu hfc) isEmptyElim fun j ↦ match j with
      | Sum.inl m => (hg m).imp_left fun hm ↦ by
          have heq : PD.ineqCon (Sum.inl m) = fun x ↦ -g m x (fun k ↦ u k x) :=
            funext fun x ↦ dynResponseProgram_ineqCon_inl xMin xMax fc g u m x
          rw [heq]; exact (differentiableAt_dynComposite hu hm).neg
      | Sum.inr b => Or.inl (by
          rw [show PD = responseProgram xMin xMax fc g u from
            dynResponseProgram_def xMin xMax fc g u]
          exact differentiableAt_box_ineqCon xMin xMax fc g _ xStar b)
  rw [hfF, hfD, hobjF, hobjD, fderiv_feslComposite_eq hx hK hu hfc]
  simp only [Fintype.sum_empty, sub_zero]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rcases j with m | b
  · rcases hg m with hm | hm0
    · rw [fderiv_feslSubproblemProgram_ineqCon_eq_of_diff xMin xMax fc g hx hK hu
        fun m' hm' ↦ Sum.inl.inj hm' ▸ hm]
    · rw [hm0, zero_smul, zero_smul]
  · rw [fderiv_feslSubproblemProgram_ineqCon_eq_of_diff xMin xMax fc g hx hK hu
      fun _ hm ↦ by cases hm]

/-- **Active-set Lagrangian Fréchet derivative equality at `xStar`**. -/
theorem fderiv_feslSubproblemProgram_lagrangian_eq_of_active [Fintype μIneq]
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hlam : ∀ m, g m xStar (fun k ↦ u k xStar) ≠ 0 → lam (Sum.inl m) = 0) :
    fderiv ℝ (fun y ↦ (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      fderiv ℝ (fun y ↦ (dynResponseProgram xMin xMax fc g u).lagrangian y μ lam) xStar := by
  classical
  exact fderiv_feslSubproblemProgram_lagrangian_eq_of_or_zero xMin xMax fc g μ lam hx hK hu hfc
    fun m ↦ if hm : g m xStar (fun k ↦ u k xStar) = 0 then Or.inl (hg m hm) else Or.inr (hlam m hm)

/-- Everywhere-differentiable Lagrangian Fréchet derivative equality at `xStar`. -/
theorem fderiv_feslSubproblemProgram_lagrangian_eq [Fintype μIneq]
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    fderiv ℝ (fun y ↦ (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      fderiv ℝ (fun y ↦ (dynResponseProgram xMin xMax fc g u).lagrangian y μ lam) xStar :=
  fderiv_feslSubproblemProgram_lagrangian_eq_of_or_zero xMin xMax fc g μ lam hx hK hu hfc fun m ↦
    Or.inl (hg m)

/-- **Active-set Lagrangian gradient equality at `xStar`**. -/
theorem gradient_feslSubproblemProgram_lagrangian_eq_of_active [Fintype μIneq]
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hlam : ∀ m, g m xStar (fun k ↦ u k xStar) ≠ 0 → lam (Sum.inl m) = 0) :
    ∇ (fun y ↦ (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      ∇ (fun y ↦ (dynResponseProgram xMin xMax fc g u).lagrangian y μ lam) xStar :=
  congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    (fderiv_feslSubproblemProgram_lagrangian_eq_of_active xMin xMax fc g μ lam hx hK hu hfc hg hlam)

/-- Everywhere-differentiable Lagrangian gradient equality at `xStar`. -/
theorem gradient_feslSubproblemProgram_lagrangian_eq [Fintype μIneq]
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    ∇ (fun y ↦ (feslSubproblemProgram xMin xMax fc g K u xStar).lagrangian y μ lam) xStar =
      ∇ (fun y ↦ (dynResponseProgram xMin xMax fc g u).lagrangian y μ lam) xStar :=
  congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    (fderiv_feslSubproblemProgram_lagrangian_eq xMin xMax fc g μ lam hx hK hu hfc hg)

/-- **KKT equivalence between `feslSubproblemProgram` and `dynResponseProgram` at `xStar`**,
requiring differentiability of `g m` only on active constraints `g m xStar (fun k ↦ u k xStar) = 0`.
-/
theorem feslSubproblemProgram_isKKTPoint_iff [Fintype μIneq]
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).IsKKTPoint xStar μ lam ↔
      (dynResponseProgram xMin xMax fc g u).IsKKTPoint xStar μ lam := by
  rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isKKTPoint_iff,
    feslSubproblemProgram_isFeasible_iff xMin xMax fc g u hx]
  simp_rw [feslSubproblemProgram_ineqCon_self xMin xMax fc g u hx]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hcomp ↦ ?_
  have hobjF : (feslSubproblemProgram xMin xMax fc g K u xStar).obj =
      fun x ↦ fc x (fun k ↦ feslDispl K (u k) x xStar) :=
    funext fun x ↦ feslSubproblemProgram_obj xMin xMax fc g K u xStar x
  have hobjD : (dynResponseProgram xMin xMax fc g u).obj = fun x ↦ fc x (fun k ↦ u k x) :=
    funext fun x ↦ dynResponseProgram_obj xMin xMax fc g u x
  have hobj : fderiv ℝ (feslSubproblemProgram xMin xMax fc g K u xStar).obj xStar =
      fderiv ℝ (dynResponseProgram xMin xMax fc g u).obj xStar := by
    rw [hobjF, hobjD]; exact fderiv_feslComposite_eq hx hK hu hfc
  have hsum : ∑ j : μIneq ⊕ (ι ⊕ ι), lam j •
      fderiv ℝ ((feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j) xStar =
      ∑ j : μIneq ⊕ (ι ⊕ ι), lam j •
        fderiv ℝ ((dynResponseProgram xMin xMax fc g u).ineqCon j) xStar :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : (dynResponseProgram xMin xMax fc g u).ineqCon j xStar = 0
      · rw [fderiv_feslSubproblemProgram_ineqCon_eq_of_active xMin xMax fc g hx hK hu hg hj]
      · rw [(mul_eq_zero.1 (hcomp j)).resolve_right hj, zero_smul, zero_smul]
  simp only [Fintype.sum_empty, sub_zero, hobj, hsum]

/-- **LICQ equivalence between `feslSubproblemProgram` and `dynResponseProgram` at `xStar`**,
requiring differentiability of `g m` only on active constraints. -/
theorem feslSubproblemProgram_hasLICQ_iff (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).HasLICQ xStar ↔
      (dynResponseProgram xMin xMax fc g u).HasLICQ xStar := by
  rw [NonlinearProgram.hasLICQ_iff, NonlinearProgram.hasLICQ_iff]
  let e : Empty ⊕ {j : μIneq ⊕ (ι ⊕ ι) //
      (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j xStar = 0} ≃
      Empty ⊕ {j : μIneq ⊕ (ι ⊕ ι) //
        (dynResponseProgram xMin xMax fc g u).ineqCon j xStar = 0} :=
    Equiv.sumCongr (Equiv.refl Empty) (Equiv.subtypeEquivRight fun j ↦ by
      rw [feslSubproblemProgram_ineqCon_self xMin xMax fc g u hx j])
  have hcomp : Sum.elim
      (fun i : Empty ↦ fderiv ℝ ((feslSubproblemProgram xMin xMax fc g K u xStar).eqCon i) xStar)
      (fun j : {j // (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j xStar = 0} ↦
        fderiv ℝ ((feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j.1) xStar) =
      Sum.elim
        (fun i : Empty ↦ fderiv ℝ ((dynResponseProgram xMin xMax fc g u).eqCon i) xStar)
        (fun j : {j // (dynResponseProgram xMin xMax fc g u).ineqCon j xStar = 0} ↦
          fderiv ℝ ((dynResponseProgram xMin xMax fc g u).ineqCon j.1) xStar) ∘ e := by
    funext s; rcases s with i | ⟨j, hj⟩
    · exact isEmptyElim i
    · exact fderiv_feslSubproblemProgram_ineqCon_eq_of_active xMin xMax fc g hx hK hu hg
        (by rwa [← feslSubproblemProgram_ineqCon_self xMin xMax fc g u hx j])
  rw [hcomp]; exact linearIndependent_equiv e

/-- **MFCQ equivalence between `feslSubproblemProgram` and `dynResponseProgram` at `xStar`**,
requiring differentiability of `g m` only on active constraints. -/
theorem feslSubproblemProgram_hasMFCQ_iff (hx : IsUnit (K xStar))
    (hK : IsMatrixDifferentiableAt K xStar) (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) :
    (feslSubproblemProgram xMin xMax fc g K u xStar).HasMFCQ xStar ↔
      (dynResponseProgram xMin xMax fc g u).HasMFCQ xStar := by
  rw [NonlinearProgram.hasMFCQ_iff, NonlinearProgram.hasMFCQ_iff,
    feslSubproblemProgram_activeSet_self xMin xMax fc g u hx]
  refine and_congr ?_ (exists_congr fun d ↦ and_congr ?_ (forall_congr' fun j ↦
    imp_congr_right fun hj ↦ ?_))
  · simp [feslSubproblemProgram_eqCon, dynResponseProgram_eqCon]
  · simp [feslSubproblemProgram_eqCon, dynResponseProgram_eqCon]
  · rw [NonlinearProgram.mem_activeSet_iff] at hj
    rw [fderiv_feslSubproblemProgram_ineqCon_eq_of_active xMin xMax fc g hx hK hu hg hj]

/-- **End-to-end F-ESL fixed-point optimality recognition under dynamic MFCQ**. -/
theorem exists_dynKKT_of_isLocalMinOn_feslSubproblem_of_hasMFCQ [Fintype μIneq]
    (hfeas : (feslSubproblemProgram xMin xMax fc g K u xStar).IsFeasible xStar)
    (hmin : IsLocalMinOn (feslSubproblemProgram xMin xMax fc g K u xStar).obj
      (feslSubproblemProgram xMin xMax fc g K u xStar).feasibleSet xStar)
    (hx : IsUnit (K xStar)) (hK : IsMatrixDifferentiableAt K xStar)
    (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hgCont : ∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hgDiff : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hmfcq : (dynResponseProgram xMin xMax fc g u).HasMFCQ xStar) :
    ∃ (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ),
      (feslSubproblemProgram xMin xMax fc g K u xStar).IsKKTPoint xStar μ lam ∧
        (dynResponseProgram xMin xMax fc g u).IsKKTPoint xStar μ lam := by
  have hmfcq_F := (feslSubproblemProgram_hasMFCQ_iff xMin xMax fc g hx hK hu hgDiff).2 hmfcq
  have hIneqDiff_F : ∀ j ∈ (feslSubproblemProgram xMin xMax fc g K u xStar).activeSet xStar,
      DifferentiableAt ℝ ((feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j) xStar := by
    intro j hj
    rcases j with m | b
    · have hm0 : g m xStar (fun k ↦ u k xStar) = 0 := by
        rw [feslSubproblemProgram_activeSet_self xMin xMax fc g u hx,
          NonlinearProgram.mem_activeSet_iff] at hj
        exact neg_eq_zero.1 (by simpa [dynResponseProgram_def] using hj)
      have heq : (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon (Sum.inl m) =
          fun x ↦ -g m x (fun k ↦ feslDispl K (u k) x xStar) :=
        funext fun x ↦ feslSubproblemProgram_ineqCon_inl xMin xMax fc g K u xStar m x
      rw [heq]; exact (differentiableAt_feslComposite hx hK (hgDiff m hm0)).neg
    · rw [feslSubproblemProgram_def]
      exact differentiableAt_box_ineqCon xMin xMax fc g _ xStar b
  have hobj_eq : (feslSubproblemProgram xMin xMax fc g K u xStar).obj =
      fun x ↦ fc x (fun k ↦ feslDispl K (u k) x xStar) :=
    funext fun x ↦ feslSubproblemProgram_obj xMin xMax fc g K u xStar x
  obtain ⟨μ, lam, hkkt_F⟩ :=
    NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_active_hasMFCQ
      (feslSubproblemProgram xMin xMax fc g K u xStar) hfeas hmin
      (by rw [hobj_eq]; exact differentiableAt_feslComposite hx hK hfc) isEmptyElim
      (continuousAt_feslSubproblemProgram_ineqCon xMin xMax fc g hx hK hgCont)
      hIneqDiff_F hmfcq_F
  exact ⟨μ, lam, hkkt_F,
    (feslSubproblemProgram_isKKTPoint_iff xMin xMax fc g μ lam hx hK hu hfc hgDiff).1 hkkt_F⟩

end FESLEquivalence

section FESLRecognitionLICQ
variable {ι κ ν μIneq : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν]
  (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
  (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
  {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : κ → EuclideanSpace ℝ ι → (ν → ℝ)}
  {xStar : EuclideanSpace ℝ ι}

private lemma contDiffAt_feslSubproblemProgram_ineqCon_of_active (hx : IsUnit (K xStar))
    (hK : IsMatrixContDiffAt 1 K xStar)
    (hgSmooth : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      ContDiffAt ℝ 1 (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    {j : μIneq ⊕ (ι ⊕ ι)}
    (hj : j ∈ (feslSubproblemProgram xMin xMax fc g K u xStar).activeSet xStar) :
    ContDiffAt ℝ 1 ((feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon j) xStar := by
  rcases j with m | (i | i)
  · have hm0 : g m xStar (fun k ↦ u k xStar) = 0 := by
      rw [feslSubproblemProgram_activeSet_self xMin xMax fc g u hx,
        NonlinearProgram.mem_activeSet_iff] at hj
      exact neg_eq_zero.1 (by simpa [dynResponseProgram_def] using hj)
    have heq : (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon (Sum.inl m) =
        fun x ↦ -g m x (fun k ↦ feslDispl K (u k) x xStar) :=
      funext fun x ↦ feslSubproblemProgram_ineqCon_inl xMin xMax fc g K u xStar m x
    rw [heq]
    exact (contDiffAt_feslComposite hx hK (hgSmooth m hm0)).neg
  · have heq : (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon (Sum.inr (Sum.inl i)) =
        fun x ↦ x i - xMin i :=
      funext fun x ↦ feslSubproblemProgram_ineqCon_lower xMin xMax fc g K u xStar i x
    rw [heq]; exact (euclidProj i).contDiff.contDiffAt.sub contDiffAt_const
  · have heq : (feslSubproblemProgram xMin xMax fc g K u xStar).ineqCon (Sum.inr (Sum.inr i)) =
        fun x ↦ xMax i - x i :=
      funext fun x ↦ feslSubproblemProgram_ineqCon_upper xMin xMax fc g K u xStar i x
    rw [heq]; exact contDiffAt_const.sub (euclidProj i).contDiff.contDiffAt

/-- **End-to-end F-ESL fixed-point optimality recognition under F-ESL LICQ**: if `xStar` is a
feasible local minimizer of `feslSubproblemProgram ... xStar` satisfying LICQ, then there exists a
unique multiplier pair `p = (μ, lam)` certifying KKT optimality for both `feslSubproblemProgram`
and `dynResponseProgram`. -/
theorem existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem_of_feslHasLICQ [Fintype μIneq]
    (hfeas : (feslSubproblemProgram xMin xMax fc g K u xStar).IsFeasible xStar)
    (hmin : IsLocalMinOn (feslSubproblemProgram xMin xMax fc g K u xStar).obj
      (feslSubproblemProgram xMin xMax fc g K u xStar).feasibleSet xStar)
    (hx : IsUnit (K xStar)) (hK : IsMatrixContDiffAt 1 K xStar)
    (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hgCont : ∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hgSmooth : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      ContDiffAt ℝ 1 (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hlicq : (feslSubproblemProgram xMin xMax fc g K u xStar).HasLICQ xStar) :
    ∃! p : (Empty → ℝ) × (μIneq ⊕ (ι ⊕ ι) → ℝ),
      (feslSubproblemProgram xMin xMax fc g K u xStar).IsKKTPoint xStar p.1 p.2 ∧
        (dynResponseProgram xMin xMax fc g u).IsKKTPoint xStar p.1 p.2 := by
  have hK_diff : IsMatrixDifferentiableAt K xStar := hK.isMatrixDifferentiableAt one_ne_zero
  have hg_diff : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar) :=
    fun m hm ↦ (hgSmooth m hm).differentiableAt one_ne_zero
  have hobj_eq : (feslSubproblemProgram xMin xMax fc g K u xStar).obj =
      fun x ↦ fc x (fun k ↦ feslDispl K (u k) x xStar) :=
    funext fun x ↦ feslSubproblemProgram_obj xMin xMax fc g K u xStar x
  obtain ⟨p, hp, huniq⟩ :=
    NonlinearProgram.existsUnique_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ
      (feslSubproblemProgram xMin xMax fc g K u xStar) hfeas hmin
      (by rw [hobj_eq]; exact differentiableAt_feslComposite hx hK_diff hfc) isEmptyElim
      (continuousAt_feslSubproblemProgram_ineqCon xMin xMax fc g hx hK_diff hgCont)
      (fun _ hj ↦ contDiffAt_feslSubproblemProgram_ineqCon_of_active xMin xMax fc g hx hK
        hgSmooth hj) hlicq
  exact ⟨p, ⟨hp, (feslSubproblemProgram_isKKTPoint_iff xMin xMax fc g p.1 p.2 hx hK_diff hu
    hfc hg_diff).1 hp⟩, fun q hq ↦ huniq q hq.1⟩

/-- **End-to-end F-ESL fixed-point optimality recognition under dynamic LICQ**: if `xStar` is a
feasible local minimizer of `feslSubproblemProgram ... xStar` and `dynResponseProgram` satisfies
LICQ at `xStar`, then there exists a unique multiplier pair `p = (μ, lam)` certifying KKT
optimality for both `feslSubproblemProgram` and `dynResponseProgram`. -/
theorem existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem [Fintype μIneq]
    (hfeas : (feslSubproblemProgram xMin xMax fc g K u xStar).IsFeasible xStar)
    (hmin : IsLocalMinOn (feslSubproblemProgram xMin xMax fc g K u xStar).obj
      (feslSubproblemProgram xMin xMax fc g K u xStar).feasibleSet xStar)
    (hx : IsUnit (K xStar)) (hK : IsMatrixContDiffAt 1 K xStar)
    (hu : ∀ k, DifferentiableAt ℝ (u k) xStar)
    (hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar))
    (hgCont : ∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hgSmooth : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      ContDiffAt ℝ 1 (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar))
    (hlicq : (dynResponseProgram xMin xMax fc g u).HasLICQ xStar) :
    ∃! p : (Empty → ℝ) × (μIneq ⊕ (ι ⊕ ι) → ℝ),
      (feslSubproblemProgram xMin xMax fc g K u xStar).IsKKTPoint xStar p.1 p.2 ∧
        (dynResponseProgram xMin xMax fc g u).IsKKTPoint xStar p.1 p.2 :=
  existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem_of_feslHasLICQ xMin xMax fc g hfeas hmin
    hx hK hu hfc hgCont hgSmooth
    ((feslSubproblemProgram_hasLICQ_iff xMin xMax fc g hx
      (hK.isMatrixDifferentiableAt one_ne_zero) hu
      (fun m hm ↦ (hgSmooth m hm).differentiableAt one_ne_zero)).2 hlicq)

end FESLRecognitionLICQ

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for
`exists_dynKKT_of_isLocalMinOn_feslSubproblem_of_hasMFCQ` on a 1D structural program (`ι = Fin 1`,
`κ = Fin 1`, `ν = Fin 1`, `μIneq = Fin 1`) with an active inequality constraint, MFCQ, nonzero
stiffness `K x ≠ 0`, and nonzero dynamic response `u ≠ 0`. -/
theorem exists_dynKKT_of_isLocalMinOn_feslSubproblem_of_hasMFCQ_witness :
    ∃ (xMin xMax : Fin 1 → ℝ)
      (fc : EuclideanSpace ℝ (Fin 1) → (Fin 1 → Fin 1 → ℝ) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → (Fin 1 → Fin 1 → ℝ) → ℝ)
      (K : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (u : Fin 1 → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ))
      (xStar : EuclideanSpace ℝ (Fin 1)),
      K xStar ≠ 0 ∧ u 0 xStar ≠ 0 ∧
      (Sum.inl (0 : Fin 1) : Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ∈
        (feslSubproblemProgram xMin xMax fc g K u xStar).activeSet xStar ∧
      (feslSubproblemProgram xMin xMax fc g K u xStar).IsFeasible xStar ∧
      IsLocalMinOn (feslSubproblemProgram xMin xMax fc g K u xStar).obj
        (feslSubproblemProgram xMin xMax fc g K u xStar).feasibleSet xStar ∧
      IsUnit (K xStar) ∧ IsMatrixDifferentiableAt K xStar ∧
      (∀ k, DifferentiableAt ℝ (u k) xStar) ∧
      DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar) ∧
      (∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) ∧
      (∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
        DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar)) ∧
      (dynResponseProgram xMin xMax fc g u).HasMFCQ xStar ∧
      ∃ (μ : Empty → ℝ) (lam : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → ℝ),
        (feslSubproblemProgram xMin xMax fc g K u xStar).IsKKTPoint xStar μ lam ∧
          (dynResponseProgram xMin xMax fc g u).IsKKTPoint xStar μ lam := by
  let xMin : Fin 1 → ℝ := fun _ ↦ 0
  let xMax : Fin 1 → ℝ := fun _ ↦ 4
  let fc : EuclideanSpace ℝ (Fin 1) → (Fin 1 → Fin 1 → ℝ) → ℝ := fun x _ ↦ x 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → (Fin 1 → Fin 1 → ℝ) → ℝ := fun _ x _ ↦ 1 - x 0
  let K : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x ↦ Matrix.of fun _ _ ↦ x 0
  let u : Fin 1 → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := fun _ x _ ↦ 1 / x 0
  let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx0 : xStar 0 = 1 := by simp [xStar]
  have hK_ne : K xStar ≠ 0 := by
    intro h
    have h0 : K xStar 0 0 = 0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    simp [K, hx0] at h0
  have hu_ne : u 0 xStar ≠ 0 := by
    intro h
    have h0 : u 0 xStar 0 = 0 := congrFun h 0
    simp [u, hx0] at h0
  have hK_unit : IsUnit (K xStar) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (K xStar).det = 1 := by
      simp [K, hx0]
    rw [hdet]
    exact isUnit_one
  have hK_diff : IsMatrixDifferentiableAt K xStar := by
    rw [isMatrixDifferentiableAt_iff]
    intro _ _
    exact (euclidProj (0 : Fin 1)).differentiableAt
  have hu_diff : ∀ k, DifferentiableAt ℝ (u k) xStar := fun k ↦ by
    rw [differentiableAt_pi]; intro i
    have heq : (fun x ↦ u k x i) = fun x ↦ (euclidProj (0 : Fin 1) x)⁻¹ :=
      funext fun y ↦ one_div (y 0)
    rw [heq]
    exact (euclidProj (0 : Fin 1)).differentiableAt.inv (by simp [hx0])
  have hfc_diff : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar) :=
    (euclidProj (0 : Fin 1)).differentiableAt.comp _ differentiableAt_fst
  have hg_diff_all : ∀ m, DifferentiableAt ℝ (Function.uncurry (g m))
      (xStar, fun k ↦ u k xStar) := fun _ ↦
    (differentiableAt_const (1 : ℝ)).sub
      ((euclidProj (0 : Fin 1)).differentiableAt.comp _ differentiableAt_fst)
  have hg_cont : ∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar) :=
    fun m ↦ (hg_diff_all m).continuousAt
  have hg_diff : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar) :=
    fun m _ ↦ hg_diff_all m
  have hact : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ∈
      (feslSubproblemProgram xMin xMax fc g K u xStar).activeSet xStar := by
    rw [NonlinearProgram.mem_activeSet_iff]
    simp [feslSubproblemProgram_def, g, hx0]
  have hfeas : (feslSubproblemProgram xMin xMax fc g K u xStar).IsFeasible xStar := by
    rw [NonlinearProgram.isFeasible_iff]
    refine ⟨isEmptyElim, fun j ↦ ?_⟩
    rcases j with m | (i | i)
    · simp [feslSubproblemProgram_def, g, hx0]
    · fin_cases i; simp [feslSubproblemProgram_def, xMin, hx0]
    · fin_cases i; simp [feslSubproblemProgram_def, xMax, hx0]
  have hmin : IsLocalMinOn (feslSubproblemProgram xMin xMax fc g K u xStar).obj
      (feslSubproblemProgram xMin xMax fc g K u xStar).feasibleSet xStar := by
    rw [IsLocalMinOn, IsMinFilter]
    refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff] at hy
    have h0 := hy.2 (Sum.inl 0)
    simp only [feslSubproblemProgram_ineqCon_inl, g] at h0
    simp only [feslSubproblemProgram_obj, fc, hx0]
    linarith
  have hmfcq : (dynResponseProgram xMin xMax fc g u).HasMFCQ xStar := by
    refine ⟨linearIndependent_empty_type, EuclideanSpace.single 0 1, isEmptyElim, fun j hj ↦ ?_⟩
    rw [NonlinearProgram.mem_activeSet_iff] at hj
    rcases j with m | (i | i)
    · have hinl : (dynResponseProgram xMin xMax fc g u).ineqCon (Sum.inl m) =
          fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - 1 := by
        ext y; simp [dynResponseProgram_def, g]
      rw [hinl]
      have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - 1) xStar =
          euclidProj (0 : Fin 1) :=
        ((euclidProj (0 : Fin 1)).hasFDerivAt.sub_const 1).fderiv
      rw [hfderiv]
      simp [euclidProj]
    · fin_cases i; exfalso; simp [dynResponseProgram_def, xMin, hx0] at hj
    · fin_cases i; exfalso; simp [dynResponseProgram_def, xMax, hx0] at hj; norm_num at hj
  refine ⟨xMin, xMax, fc, g, K, u, xStar, hK_ne, hu_ne, hact, hfeas, hmin, hK_unit, hK_diff,
    hu_diff, hfc_diff, hg_cont, hg_diff, hmfcq,
    exists_dynKKT_of_isLocalMinOn_feslSubproblem_of_hasMFCQ xMin xMax fc g hfeas hmin hK_unit
      hK_diff hu_diff hfc_diff hg_cont hg_diff hmfcq⟩

end NonVacuityWitness

end LagrangianAndKKTEquivalence

end Papers.arxiv_2508_07222
