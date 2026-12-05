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

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralizedAlpha
public import Papers.arxiv_2508_07222.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Direct Sensitivity Analysis and Multi-Step Newmark-$\beta$ Rollout

Formalization of Appendix A.1 (Direct Sensitivity Analysis and Newmark-$\beta$ time integration)
of Mordechay Buzaglo and Nicolò Pollini,
*First-order equivalent static loads for dynamic response structural optimization*
(`arXiv:2508.07222v1`, `manuscript.tex`).

## Main declarations

- `Papers.arxiv_2508_07222.directSensPseudoLoad`,
  `Papers.arxiv_2508_07222.directSensPseudoLoad_single_eq`,
  `Papers.arxiv_2508_07222.isDynamicEquilibrium_fderiv`,
  `Papers.arxiv_2508_07222.isDynamicEquilibrium_vecPartialDeriv`,
  `Papers.arxiv_2508_07222.hasZeroInitialState_fderiv_of_const`,
  `Papers.arxiv_2508_07222.hasZeroInitialState_vecPartialDeriv_of_const`.
- `Papers.arxiv_2508_07222.newmarkStep`,
  `Papers.arxiv_2508_07222.newmarkRollout`,
  `Papers.arxiv_2508_07222.newmarkDispl`,
  `Papers.arxiv_2508_07222.newmarkVel`,
  `Papers.arxiv_2508_07222.newmarkAccel`,
  `Papers.arxiv_2508_07222.hasZeroInitialState_newmarkRollout`.
- `Papers.arxiv_2508_07222.isDynamicEquilibrium_newmarkRollout_succ`,
  `Papers.arxiv_2508_07222.isDynamicEquilibrium_newmarkRollout_succ_of_isAdmissible`.
- `Papers.arxiv_2508_07222.contDiffAt_newmarkRollout`,
  `Papers.arxiv_2508_07222.differentiableAt_newmarkRollout`,
  `Papers.arxiv_2508_07222.fderiv_newmarkDispl_eq_directSens`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_newmarkDispl_eq_directSens`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2508.07222v1`), Appendix A.1:

- `\label{eq:dynamic_ODE}`, `\label{eq:directsen_ODE_initialcond}`:
  `directSensPseudoLoad`, `directSensPseudoLoad_single_eq`, `isDynamicEquilibrium_fderiv`,
  `isDynamicEquilibrium_vecPartialDeriv`, `hasZeroInitialState_fderiv_of_const`,
  `hasZeroInitialState_vecPartialDeriv_of_const`, `newmarkRollout`,
  `fderiv_newmarkDispl_eq_directSens`, `vecPartialDeriv_newmarkDispl_eq_directSens`.
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix
open scoped Topology ContDiff

/-! ### 1. Direct Sensitivity Equilibrium Equation -/

section DirectSensitivity

/-- Pseudo-load $\bar{\mathbf{p}}_k$ for Direct Sensitivity Analysis in direction `dir`:
$\bar{\mathbf{p}}_k = -(D\mathbf{M}(x)(dir))\mathbf{a}_k(x) - (D\mathbf{C}(x)(dir))\mathbf{v}_k(x)
- (D\mathbf{K}(x)(dir))\mathbf{u}_k(x) + D\mathbf{p}_k(x)(dir)$. -/
noncomputable def directSensPseudoLoad {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] (M C K : E → Matrix ν ν ℝ) (u v a p : E → (ν → ℝ)) (x dir : E) : ν → ℝ :=
  -(matrixFDeriv M x dir *ᵥ a x) - matrixFDeriv C x dir *ᵥ v x -
    matrixFDeriv K x dir *ᵥ u x + fderiv ℝ p x dir

/-- Definitional unfolding of `directSensPseudoLoad`. -/
theorem directSensPseudoLoad_def {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] (M C K : E → Matrix ν ν ℝ) (u v a p : E → (ν → ℝ)) :
    directSensPseudoLoad M C K u v a p = fun x dir ↦
      -(matrixFDeriv M x dir *ᵥ a x) - matrixFDeriv C x dir *ᵥ v x -
        matrixFDeriv K x dir *ᵥ u x + fderiv ℝ p x dir := by rfl

@[simp, grind =] theorem directSensPseudoLoad_apply {E ν : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ν] (M C K : E → Matrix ν ν ℝ) (u v a p : E → (ν → ℝ))
    (x dir : E) :
    directSensPseudoLoad M C K u v a p x dir =
      -(matrixFDeriv M x dir *ᵥ a x) - matrixFDeriv C x dir *ᵥ v x -
        matrixFDeriv K x dir *ᵥ u x + fderiv ℝ p x dir := by rfl

/-- Coordinate-direction pseudo-load $\bar{\mathbf{p}}_k$ along `EuclideanSpace.single i 1`,
expressed in terms of `matrixPartialDeriv` and `vecPartialDeriv`. -/
theorem directSensPseudoLoad_single_eq {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    (M C K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u v a p : EuclideanSpace ℝ ι → (ν → ℝ))
    (x : EuclideanSpace ℝ ι) (i : ι) :
    directSensPseudoLoad M C K u v a p x (EuclideanSpace.single i 1) =
      -(matrixPartialDeriv M x i *ᵥ a x) - matrixPartialDeriv C x i *ᵥ v x -
        matrixPartialDeriv K x i *ᵥ u x + vecPartialDeriv p x i := by
  simp only [directSensPseudoLoad_apply, matrixPartialDeriv_def, vecPartialDeriv_apply]

/-- Differentiating the dynamic equilibrium equation along a local dynamic equilibrium family
yields the Direct Sensitivity dynamic equilibrium equation for `(Du, Dv, Da)` driven by
`directSensPseudoLoad`. -/
theorem isDynamicEquilibrium_fderiv {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] {M C K : E → Matrix ν ν ℝ} {u v a p : E → (ν → ℝ)} {x : E}
    (hevt : ∀ᶠ y in 𝓝 x, IsDynamicEquilibrium (M y) (C y) (K y) (u y) (v y) (a y) (p y))
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hK : IsMatrixDifferentiableAt K x) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (ha : DifferentiableAt ℝ a x) (dir : E) :
    IsDynamicEquilibrium (M x) (C x) (K x)
      (fderiv ℝ u x dir) (fderiv ℝ v x dir) (fderiv ℝ a x dir)
      (directSensPseudoLoad M C K u v a p x dir) := by
  have hevt_eq : (fun y ↦ M y *ᵥ a y + C y *ᵥ v y + K y *ᵥ u y) =ᶠ[𝓝 x] p :=
    hevt.mono fun _ hy ↦ (isDynamicEquilibrium_iff ..).mp hy
  have hMa : DifferentiableAt ℝ (fun y ↦ M y *ᵥ a y) x := differentiableAt_mulVec hM ha
  have hCv : DifferentiableAt ℝ (fun y ↦ C y *ᵥ v y) x := differentiableAt_mulVec hC hv
  have hKu : DifferentiableAt ℝ (fun y ↦ K y *ᵥ u y) x := differentiableAt_mulVec hK hu
  have hL : fderiv ℝ (fun y ↦ M y *ᵥ a y + C y *ᵥ v y + K y *ᵥ u y) x dir =
      fderiv ℝ p x dir := congrArg (fun L : E →L[ℝ] (ν → ℝ) ↦ L dir) hevt_eq.fderiv_eq
  have hadd1 : fderiv ℝ (fun y ↦ M y *ᵥ a y + C y *ᵥ v y) x =
      fderiv ℝ (fun y ↦ M y *ᵥ a y) x + fderiv ℝ (fun y ↦ C y *ᵥ v y) x :=
    fderiv_fun_add hMa hCv
  have hadd2 : fderiv ℝ (fun y ↦ M y *ᵥ a y + C y *ᵥ v y + K y *ᵥ u y) x =
      fderiv ℝ (fun y ↦ M y *ᵥ a y + C y *ᵥ v y) x + fderiv ℝ (fun y ↦ K y *ᵥ u y) x :=
    fderiv_fun_add (hMa.add hCv) hKu
  rw [hadd2, add_apply, hadd1, add_apply,
    fderiv_mulVec_apply hM ha dir, fderiv_mulVec_apply hC hv dir,
    fderiv_mulVec_apply hK hu dir] at hL
  rw [isDynamicEquilibrium_iff, directSensPseudoLoad_apply, ← hL]
  abel

/-- Coordinate partial-derivative form of `isDynamicEquilibrium_fderiv`: differentiating dynamic
equilibrium with respect to design coordinate `i` yields the Direct Sensitivity dynamic equilibrium
equation for `(∂u/∂x_i, ∂v/∂x_i, ∂a/∂x_i)` driven by `directSensPseudoLoad` along
`EuclideanSpace.single i 1`. -/
theorem isDynamicEquilibrium_vecPartialDeriv {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] {M C K : EuclideanSpace ℝ ι → Matrix ν ν ℝ}
    {u v a p : EuclideanSpace ℝ ι → (ν → ℝ)} {x : EuclideanSpace ℝ ι}
    (hevt : ∀ᶠ y in 𝓝 x, IsDynamicEquilibrium (M y) (C y) (K y) (u y) (v y) (a y) (p y))
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hK : IsMatrixDifferentiableAt K x) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (ha : DifferentiableAt ℝ a x) (i : ι) :
    IsDynamicEquilibrium (M x) (C x) (K x)
      (vecPartialDeriv u x i) (vecPartialDeriv v x i) (vecPartialDeriv a x i)
      (directSensPseudoLoad M C K u v a p x (EuclideanSpace.single i 1)) := by
  simpa only [vecPartialDeriv_apply] using
    isDynamicEquilibrium_fderiv hevt hM hC hK hu hv ha (EuclideanSpace.single i 1)

/-- Constant initial conditions `(u₀, v₀)` have zero Fréchet sensitivity initial state. -/
theorem hasZeroInitialState_fderiv_of_const {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ v₀ : ν → ℝ) (x dir : E) :
    HasZeroInitialState (fderiv ℝ (fun _ : E ↦ u₀) x dir) (fderiv ℝ (fun _ : E ↦ v₀) x dir) := by
  rw [hasZeroInitialState_iff]
  simp

/-- Constant initial conditions `(u₀, v₀)` have zero coordinate-partial sensitivity initial state.
-/
theorem hasZeroInitialState_vecPartialDeriv_of_const {ι ν : Type*} [Finite ι] [DecidableEq ι]
    [Fintype ν] (u₀ v₀ : ν → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    HasZeroInitialState (vecPartialDeriv (fun _ : EuclideanSpace ℝ ι ↦ u₀) x i)
      (vecPartialDeriv (fun _ : EuclideanSpace ℝ ι ↦ v₀) x i) := by
  cases nonempty_fintype ι
  simpa only [vecPartialDeriv_apply] using
    hasZeroInitialState_fderiv_of_const u₀ v₀ x (EuclideanSpace.single i 1)

end DirectSensitivity

/-! ### 2. Multi-Step Newmark-$\beta$ Rollout and Direct Sensitivity Recurrence -/

section NewmarkRollout

/-- Single Newmark-$\beta$ predictor-corrector step advancing `(u_k, v_k, a_k)` to
`(u_{k+1}, v_{k+1}, a_{k+1})` under load `p_next` at design `x`. -/
noncomputable def newmarkStep {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (pNext : E → (ν → ℝ)) (x : E) (state : (ν → ℝ) × (ν → ℝ) × (ν → ℝ)) :
    (ν → ℝ) × (ν → ℝ) × (ν → ℝ) :=
  let uPred := scheme.displPred state.1 state.2.1 state.2.2
  let vPred := scheme.velPred state.2.1 state.2.2
  let aNext := (scheme.accelEffectiveMatrix (M x) (C x) (K x))⁻¹ *ᵥ
    (pNext x - C x *ᵥ vPred - K x *ᵥ uPred)
  (scheme.displUpdate state.1 state.2.1 state.2.2 aNext,
    scheme.velUpdate state.2.1 state.2.2 aNext, aNext)

/-- Definitional unfolding of `newmarkStep`. -/
theorem newmarkStep_def {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (pNext : E → (ν → ℝ)) (x : E) (state : (ν → ℝ) × (ν → ℝ) × (ν → ℝ)) :
    newmarkStep scheme M C K pNext x state =
      let uPred := scheme.displPred state.1 state.2.1 state.2.2
      let vPred := scheme.velPred state.2.1 state.2.2
      let aNext := (scheme.accelEffectiveMatrix (M x) (C x) (K x))⁻¹ *ᵥ
        (pNext x - C x *ᵥ vPred - K x *ᵥ uPred)
      (scheme.displUpdate state.1 state.2.1 state.2.2 aNext,
        scheme.velUpdate state.2.1 state.2.2 aNext, aNext) := by rfl

/-- Multi-step Newmark-$\beta$ rollout from zero initial displacement and velocity and initial
acceleration `a₀ x`. -/
noncomputable def newmarkRollout {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) : ℕ → E → (ν → ℝ) × (ν → ℝ) × (ν → ℝ)
  | 0, x => (0, 0, a₀ x)
  | k + 1, x => newmarkStep scheme M C K (p (k + 1)) x (newmarkRollout scheme M C K p a₀ k x)

/-- Definitional unfolding of `newmarkRollout`. -/
theorem newmarkRollout_def {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) :
    newmarkRollout scheme M C K p a₀ =
      Nat.rec (fun x ↦ (0, 0, a₀ x))
        (fun k ih x ↦ newmarkStep scheme M C K (p (k + 1)) x (ih x)) := by
  funext k x
  induction k with
  | zero => rfl
  | succ k ih => simp [newmarkRollout, ih]

/-- Displacement trajectory extracted from `newmarkRollout`. -/
noncomputable def newmarkDispl {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (k : ℕ) (x : E) : ν → ℝ :=
  (newmarkRollout scheme M C K p a₀ k x).1

/-- Definitional unfolding of `newmarkDispl`. -/
theorem newmarkDispl_def {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) :
    newmarkDispl scheme M C K p a₀ =
      fun k x ↦ (newmarkRollout scheme M C K p a₀ k x).1 := by rfl

/-- Velocity trajectory extracted from `newmarkRollout`. -/
noncomputable def newmarkVel {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (k : ℕ) (x : E) : ν → ℝ :=
  (newmarkRollout scheme M C K p a₀ k x).2.1

/-- Definitional unfolding of `newmarkVel`. -/
theorem newmarkVel_def {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) :
    newmarkVel scheme M C K p a₀ =
      fun k x ↦ (newmarkRollout scheme M C K p a₀ k x).2.1 := by rfl

/-- Acceleration trajectory extracted from `newmarkRollout`. -/
noncomputable def newmarkAccel {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (k : ℕ) (x : E) : ν → ℝ :=
  (newmarkRollout scheme M C K p a₀ k x).2.2

/-- Definitional unfolding of `newmarkAccel`. -/
theorem newmarkAccel_def {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) :
    newmarkAccel scheme M C K p a₀ =
      fun k x ↦ (newmarkRollout scheme M C K p a₀ k x).2.2 := by rfl

@[simp] theorem newmarkRollout_zero {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (x : E) :
    newmarkRollout scheme M C K p a₀ 0 x = (0, 0, a₀ x) := by rfl

@[simp] theorem newmarkRollout_succ {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (k : ℕ) (x : E) :
    newmarkRollout scheme M C K p a₀ (k + 1) x =
      newmarkStep scheme M C K (p (k + 1)) x (newmarkRollout scheme M C K p a₀ k x) := by rfl

@[simp] theorem newmarkDispl_zero {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (x : E) :
    newmarkDispl scheme M C K p a₀ 0 x = 0 := by rfl

@[simp] theorem newmarkVel_zero {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (x : E) :
    newmarkVel scheme M C K p a₀ 0 x = 0 := by rfl

@[simp] theorem newmarkAccel_zero {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (x : E) :
    newmarkAccel scheme M C K p a₀ 0 x = a₀ x := by rfl

/-- Step `0` of `newmarkRollout` satisfies `HasZeroInitialState`. -/
theorem hasZeroInitialState_newmarkRollout {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (x : E) :
    HasZeroInitialState (newmarkDispl scheme M C K p a₀ 0 x)
      (newmarkVel scheme M C K p a₀ 0 x) :=
  (hasZeroInitialState_iff ..).2 ⟨rfl, rfl⟩

/-- At every step `k + 1`, a classical Newmark-$\beta$ rollout with invertible effective matrix
satisfies `IsDynamicEquilibrium` at load `p (k + 1) x`. -/
theorem isDynamicEquilibrium_newmarkRollout_succ {E ν : Type*} [Fintype ν] [DecidableEq ν]
    {scheme : GeneralizedAlphaScheme ℝ} (hnew : scheme.IsNewmark) (M C K : E → Matrix ν ν ℝ)
    (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) (k : ℕ) {x : E}
    (hunit : IsUnit (scheme.accelEffectiveMatrix (M x) (C x) (K x))) :
    IsDynamicEquilibrium (M x) (C x) (K x)
      (newmarkDispl scheme M C K p a₀ (k + 1) x)
      (newmarkVel scheme M C K p a₀ (k + 1) x)
      (newmarkAccel scheme M C K p a₀ (k + 1) x)
      (p (k + 1) x) := by
  let st := newmarkRollout scheme M C K p a₀ k x
  let uPred := scheme.displPred st.1 st.2.1 st.2.2
  let vPred := scheme.velPred st.2.1 st.2.2
  let Aeff := scheme.accelEffectiveMatrix (M x) (C x) (K x)
  let aNext := Aeff⁻¹ *ᵥ (p (k + 1) x - C x *ᵥ vPred - K x *ᵥ uPred)
  have hRHS : scheme.accelEffectiveRHS (M x) (C x) (K x) st.1 st.2.1 st.2.2 uPred vPred
      (p (k + 1) x) = p (k + 1) x - C x *ᵥ vPred - K x *ᵥ uPred := by
    rw [GeneralizedAlphaScheme.accelEffectiveRHS_apply, hnew.alphaM_eq_zero, zero_smul, sub_zero,
      hnew.alphaFCombo_eq, hnew.alphaFCombo_eq]
  have hAeff : Aeff *ᵥ aNext = p (k + 1) x - C x *ᵥ vPred - K x *ᵥ uPred := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), Matrix.one_mulVec]
  have hLHS := (scheme.accelEffectiveMatrix_mulVec_eq_add_iff (M x) (C x) (K x)
    st.1 st.2.1 st.2.2 uPred vPred aNext (p (k + 1) x) 0).1 (by rw [add_zero, hRHS, hAeff])
  rw [GeneralizedAlphaScheme.generalizedAlphaLHS_apply, hnew.alphaMCombo_eq,
    hnew.alphaFCombo_eq, hnew.alphaFCombo_eq, ← scheme.displUpdate_eq_displCorr_displPred,
    ← scheme.velUpdate_eq_velCorr_velPred, add_zero] at hLHS
  exact (isDynamicEquilibrium_iff ..).2 hLHS

/-- Automatic dynamic equilibrium corollary for admissible Newmark schemes with SPD mass matrix
and PSD damping and stiffness matrices. -/
theorem isDynamicEquilibrium_newmarkRollout_succ_of_isAdmissible {E ν : Type*} [Fintype ν]
    [DecidableEq ν] {scheme : GeneralizedAlphaScheme ℝ} (hnew : scheme.IsNewmark)
    (hadm : scheme.IsAdmissible) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) (k : ℕ) {x : E} (hM : (M x).PosDef) (hC : (C x).PosSemidef)
    (hK : (K x).PosSemidef) :
    IsDynamicEquilibrium (M x) (C x) (K x)
      (newmarkDispl scheme M C K p a₀ (k + 1) x)
      (newmarkVel scheme M C K p a₀ (k + 1) x)
      (newmarkAccel scheme M C K p a₀ (k + 1) x)
      (p (k + 1) x) :=
  isDynamicEquilibrium_newmarkRollout_succ hnew M C K p a₀ k
    (scheme.isUnit_accelEffectiveMatrix hadm hM hC hK)

private lemma isMatrixContDiffAt_accelEffectiveMatrix {E ν : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : WithTop ℕ∞} (scheme : GeneralizedAlphaScheme ℝ)
    {M C K : E → Matrix ν ν ℝ} {x : E}
    (hM : IsMatrixContDiffAt r M x) (hC : IsMatrixContDiffAt r C x)
    (hK : IsMatrixContDiffAt r K x) :
    IsMatrixContDiffAt r (fun y ↦ scheme.accelEffectiveMatrix (M y) (C y) (K y)) x := by
  rw [isMatrixContDiffAt_iff] at hM hC hK ⊢
  intro a b
  simpa only [GeneralizedAlphaScheme.accelEffectiveMatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] using
    ((contDiffAt_const.mul (hM a b)).add (contDiffAt_const.mul (hC a b))).add
      (contDiffAt_const.mul (hK a b))

private lemma isMatrixDifferentiableAt_accelEffectiveMatrix {E ν : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (scheme : GeneralizedAlphaScheme ℝ) {M C K : E → Matrix ν ν ℝ} {x : E}
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hK : IsMatrixDifferentiableAt K x) :
    IsMatrixDifferentiableAt (fun y ↦ scheme.accelEffectiveMatrix (M y) (C y) (K y)) x := by
  rw [isMatrixDifferentiableAt_iff] at hM hC hK ⊢
  intro a b
  simp only [GeneralizedAlphaScheme.accelEffectiveMatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact (((hM a b).const_mul (1 - scheme.alphaM)).add
    ((hC a b).const_mul (scheme.gamma * scheme.dt * (1 - scheme.alphaF)))).add
    ((hK a b).const_mul (scheme.beta * scheme.dt ^ 2 * (1 - scheme.alphaF)))

/-- $C^r$ regularity propagation across all steps of `newmarkRollout`. -/
theorem contDiffAt_newmarkRollout {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {r : WithTop ℕ∞} (scheme : GeneralizedAlphaScheme ℝ)
    {M C K : E → Matrix ν ν ℝ} {p : ℕ → E → (ν → ℝ)} {a₀ : E → (ν → ℝ)} {x : E}
    (hM : IsMatrixContDiffAt r M x) (hC : IsMatrixContDiffAt r C x)
    (hK : IsMatrixContDiffAt r K x) (hp : ∀ k, ContDiffAt ℝ r (p k) x)
    (ha₀ : ContDiffAt ℝ r a₀ x)
    (hunit : IsUnit (scheme.accelEffectiveMatrix (M x) (C x) (K x))) :
    ∀ k, ContDiffAt ℝ r (newmarkDispl scheme M C K p a₀ k) x ∧
      ContDiffAt ℝ r (newmarkVel scheme M C K p a₀ k) x ∧
      ContDiffAt ℝ r (newmarkAccel scheme M C K p a₀ k) x := by
  have hAeff_cd : IsMatrixContDiffAt r
      (fun y ↦ scheme.accelEffectiveMatrix (M y) (C y) (K y)) x :=
    isMatrixContDiffAt_accelEffectiveMatrix scheme hM hC hK
  have hAeff_inv_cd : IsMatrixContDiffAt r
      (fun y ↦ (scheme.accelEffectiveMatrix (M y) (C y) (K y))⁻¹) x :=
    isMatrixContDiffAt_inv hunit hAeff_cd
  intro k
  induction k with
  | zero => exact ⟨contDiffAt_const, contDiffAt_const, ha₀⟩
  | succ k ih =>
    rcases ih with ⟨hu, hv, ha⟩
    have huPred : ContDiffAt ℝ r
        (fun y ↦ scheme.displPred (newmarkDispl scheme M C K p a₀ k y)
          (newmarkVel scheme M C K p a₀ k y) (newmarkAccel scheme M C K p a₀ k y)) x := by
      simp only [GeneralizedAlphaScheme.displPred_apply]
      exact (hu.add (hv.const_smul scheme.dt)).add
        (ha.const_smul (scheme.dt ^ 2 / 2 * (1 - 2 * scheme.beta)))
    have hvPred : ContDiffAt ℝ r
        (fun y ↦ scheme.velPred (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y)) x := by
      simp only [GeneralizedAlphaScheme.velPred_apply]
      exact hv.add (ha.const_smul (scheme.dt * (1 - scheme.gamma)))
    have hrhs : ContDiffAt ℝ r
        (fun y ↦ p (k + 1) y - C y *ᵥ scheme.velPred (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y) - K y *ᵥ scheme.displPred
          (newmarkDispl scheme M C K p a₀ k y) (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y)) x :=
      ((hp (k + 1)).sub (contDiffAt_mulVec hC hvPred)).sub (contDiffAt_mulVec hK huPred)
    have haNext : ContDiffAt ℝ r (newmarkAccel scheme M C K p a₀ (k + 1)) x := by
      change ContDiffAt ℝ r (fun y ↦ (scheme.accelEffectiveMatrix (M y) (C y) (K y))⁻¹ *ᵥ
        (p (k + 1) y - C y *ᵥ scheme.velPred (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y) - K y *ᵥ scheme.displPred
          (newmarkDispl scheme M C K p a₀ k y) (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y))) x
      exact contDiffAt_mulVec hAeff_inv_cd hrhs
    have huNext : ContDiffAt ℝ r (newmarkDispl scheme M C K p a₀ (k + 1)) x := by
      change ContDiffAt ℝ r (fun y ↦ newmarkDispl scheme M C K p a₀ k y +
        scheme.dt • newmarkVel scheme M C K p a₀ k y +
        (scheme.dt ^ 2 / 2) • ((1 - 2 * scheme.beta) • newmarkAccel scheme M C K p a₀ k y +
          (2 * scheme.beta) • newmarkAccel scheme M C K p a₀ (k + 1) y)) x
      exact (hu.add (hv.const_smul scheme.dt)).add
        (((ha.const_smul (1 - 2 * scheme.beta)).add
          (haNext.const_smul (2 * scheme.beta))).const_smul (scheme.dt ^ 2 / 2))
    have hvNext : ContDiffAt ℝ r (newmarkVel scheme M C K p a₀ (k + 1)) x := by
      change ContDiffAt ℝ r (fun y ↦ newmarkVel scheme M C K p a₀ k y +
        scheme.dt • ((1 - scheme.gamma) • newmarkAccel scheme M C K p a₀ k y +
          scheme.gamma • newmarkAccel scheme M C K p a₀ (k + 1) y)) x
      exact hv.add (((ha.const_smul (1 - scheme.gamma)).add
        (haNext.const_smul scheme.gamma)).const_smul scheme.dt)
    exact ⟨huNext, hvNext, haNext⟩

/-- Fréchet differentiability propagation across all steps of `newmarkRollout`. -/
theorem differentiableAt_newmarkRollout {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] (scheme : GeneralizedAlphaScheme ℝ)
    {M C K : E → Matrix ν ν ℝ} (p : ℕ → E → (ν → ℝ)) (a₀ : E → (ν → ℝ)) {x : E}
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hK : IsMatrixDifferentiableAt K x) (hp : ∀ k, DifferentiableAt ℝ (p k) x)
    (ha₀ : DifferentiableAt ℝ a₀ x)
    (hunit : IsUnit (scheme.accelEffectiveMatrix (M x) (C x) (K x))) :
    ∀ k, DifferentiableAt ℝ (newmarkDispl scheme M C K p a₀ k) x ∧
      DifferentiableAt ℝ (newmarkVel scheme M C K p a₀ k) x ∧
      DifferentiableAt ℝ (newmarkAccel scheme M C K p a₀ k) x := by
  have hAeff_diff : IsMatrixDifferentiableAt
      (fun y ↦ scheme.accelEffectiveMatrix (M y) (C y) (K y)) x :=
    isMatrixDifferentiableAt_accelEffectiveMatrix scheme hM hC hK
  have hAeff_inv_diff : IsMatrixDifferentiableAt
      (fun y ↦ (scheme.accelEffectiveMatrix (M y) (C y) (K y))⁻¹) x :=
    isMatrixDifferentiableAt_inv hunit hAeff_diff
  intro k
  induction k with
  | zero => exact ⟨differentiableAt_const _, differentiableAt_const _, ha₀⟩
  | succ k ih =>
    rcases ih with ⟨hu, hv, ha⟩
    have huPred : DifferentiableAt ℝ
        (fun y ↦ scheme.displPred (newmarkDispl scheme M C K p a₀ k y)
          (newmarkVel scheme M C K p a₀ k y) (newmarkAccel scheme M C K p a₀ k y)) x := by
      simp only [GeneralizedAlphaScheme.displPred_apply]
      exact (hu.add (hv.const_smul scheme.dt)).add
        (ha.const_smul (scheme.dt ^ 2 / 2 * (1 - 2 * scheme.beta)))
    have hvPred : DifferentiableAt ℝ
        (fun y ↦ scheme.velPred (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y)) x := by
      simp only [GeneralizedAlphaScheme.velPred_apply]
      exact hv.add (ha.const_smul (scheme.dt * (1 - scheme.gamma)))
    have hrhs : DifferentiableAt ℝ
        (fun y ↦ p (k + 1) y - C y *ᵥ scheme.velPred (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y) - K y *ᵥ scheme.displPred
          (newmarkDispl scheme M C K p a₀ k y) (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y)) x :=
      ((hp (k + 1)).sub (differentiableAt_mulVec hC hvPred)).sub
        (differentiableAt_mulVec hK huPred)
    have haNext : DifferentiableAt ℝ (newmarkAccel scheme M C K p a₀ (k + 1)) x := by
      change DifferentiableAt ℝ (fun y ↦ (scheme.accelEffectiveMatrix (M y) (C y) (K y))⁻¹ *ᵥ
        (p (k + 1) y - C y *ᵥ scheme.velPred (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y) - K y *ᵥ scheme.displPred
          (newmarkDispl scheme M C K p a₀ k y) (newmarkVel scheme M C K p a₀ k y)
          (newmarkAccel scheme M C K p a₀ k y))) x
      exact differentiableAt_mulVec hAeff_inv_diff hrhs
    have huNext : DifferentiableAt ℝ (newmarkDispl scheme M C K p a₀ (k + 1)) x := by
      change DifferentiableAt ℝ (fun y ↦ newmarkDispl scheme M C K p a₀ k y +
        scheme.dt • newmarkVel scheme M C K p a₀ k y +
        (scheme.dt ^ 2 / 2) • ((1 - 2 * scheme.beta) • newmarkAccel scheme M C K p a₀ k y +
          (2 * scheme.beta) • newmarkAccel scheme M C K p a₀ (k + 1) y)) x
      exact (hu.add (hv.const_smul scheme.dt)).add
        (((ha.const_smul (1 - 2 * scheme.beta)).add
          (haNext.const_smul (2 * scheme.beta))).const_smul (scheme.dt ^ 2 / 2))
    have hvNext : DifferentiableAt ℝ (newmarkVel scheme M C K p a₀ (k + 1)) x := by
      change DifferentiableAt ℝ (fun y ↦ newmarkVel scheme M C K p a₀ k y +
        scheme.dt • ((1 - scheme.gamma) • newmarkAccel scheme M C K p a₀ k y +
          scheme.gamma • newmarkAccel scheme M C K p a₀ (k + 1) y)) x
      exact hv.add (((ha.const_smul (1 - scheme.gamma)).add
        (haNext.const_smul scheme.gamma)).const_smul scheme.dt)
    exact ⟨huNext, hvNext, haNext⟩

private lemma fderiv_linear_combo_three {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u v a : E → W} {x dir : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (ha : DifferentiableAt ℝ a x)
    (c₁ c₂ : ℝ) :
    fderiv ℝ (fun y ↦ u y + c₁ • v y + c₂ • a y) x dir =
      fderiv ℝ u x dir + c₁ • fderiv ℝ v x dir + c₂ • fderiv ℝ a x dir := by
  have h1 : fderiv ℝ (fun y ↦ u y + c₁ • v y) x = fderiv ℝ u x + c₁ • fderiv ℝ v x :=
    (hu.hasFDerivAt.add (hv.hasFDerivAt.const_smul c₁)).fderiv
  have h2 : fderiv ℝ (fun y ↦ u y + c₁ • v y + c₂ • a y) x =
      fderiv ℝ (fun y ↦ u y + c₁ • v y) x + c₂ • fderiv ℝ a x :=
    ((hu.add (hv.const_smul c₁)).hasFDerivAt.add (ha.hasFDerivAt.const_smul c₂)).fderiv
  rw [h2, add_apply, h1, add_apply, smul_apply, smul_apply]

private lemma fderiv_linear_combo_two {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {v a : E → W} {x dir : E}
    (hv : DifferentiableAt ℝ v x) (ha : DifferentiableAt ℝ a x) (c : ℝ) :
    fderiv ℝ (fun y ↦ v y + c • a y) x dir = fderiv ℝ v x dir + c • fderiv ℝ a x dir := by
  have h1 : fderiv ℝ (fun y ↦ v y + c • a y) x = fderiv ℝ v x + c • fderiv ℝ a x :=
    (hv.hasFDerivAt.add (ha.hasFDerivAt.const_smul c)).fderiv
  rw [h1, add_apply, smul_apply]

private lemma fderiv_newmarkRollout_eq {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {scheme : GeneralizedAlphaScheme ℝ}
    (hnew : scheme.IsNewmark) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) {x : E}
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hK : IsMatrixDifferentiableAt K x) (hp : ∀ k, DifferentiableAt ℝ (p k) x)
    (ha₀ : DifferentiableAt ℝ a₀ x)
    (hunit : IsUnit (scheme.accelEffectiveMatrix (M x) (C x) (K x))) (dir : E) :
    ∀ k,
      fderiv ℝ (newmarkDispl scheme M C K p a₀ k) x dir =
        newmarkDispl scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x)
          (fun m _ ↦ directSensPseudoLoad M C K (newmarkDispl scheme M C K p a₀ m)
            (newmarkVel scheme M C K p a₀ m) (newmarkAccel scheme M C K p a₀ m) (p m) x dir)
          (fun _ ↦ fderiv ℝ a₀ x dir) k x ∧
      fderiv ℝ (newmarkVel scheme M C K p a₀ k) x dir =
        newmarkVel scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x)
          (fun m _ ↦ directSensPseudoLoad M C K (newmarkDispl scheme M C K p a₀ m)
            (newmarkVel scheme M C K p a₀ m) (newmarkAccel scheme M C K p a₀ m) (p m) x dir)
          (fun _ ↦ fderiv ℝ a₀ x dir) k x ∧
      fderiv ℝ (newmarkAccel scheme M C K p a₀ k) x dir =
        newmarkAccel scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x)
          (fun m _ ↦ directSensPseudoLoad M C K (newmarkDispl scheme M C K p a₀ m)
            (newmarkVel scheme M C K p a₀ m) (newmarkAccel scheme M C K p a₀ m) (p m) x dir)
          (fun _ ↦ fderiv ℝ a₀ x dir) k x := by
  let pBar : ℕ → E → (ν → ℝ) := fun m _ ↦
    directSensPseudoLoad M C K (newmarkDispl scheme M C K p a₀ m)
      (newmarkVel scheme M C K p a₀ m) (newmarkAccel scheme M C K p a₀ m) (p m) x dir
  let a0Bar : E → (ν → ℝ) := fun _ ↦ fderiv ℝ a₀ x dir
  have hdiff_all := differentiableAt_newmarkRollout scheme p a₀ hM hC hK hp ha₀ hunit
  have hAeff_diff : IsMatrixDifferentiableAt
      (fun y ↦ scheme.accelEffectiveMatrix (M y) (C y) (K y)) x :=
    isMatrixDifferentiableAt_accelEffectiveMatrix scheme hM hC hK
  intro k
  induction k with
  | zero =>
    change fderiv ℝ (fun _ : E ↦ (0 : ν → ℝ)) x dir = 0 ∧
      fderiv ℝ (fun _ : E ↦ (0 : ν → ℝ)) x dir = 0 ∧
      fderiv ℝ a₀ x dir = fderiv ℝ a₀ x dir
    simp
  | succ k ih =>
    rcases ih with ⟨ihu, ihv, iha⟩
    rcases hdiff_all k with ⟨hu_k, hv_k, ha_k⟩
    have ha_k1 := (hdiff_all (k + 1)).2.2
    let u_k := newmarkDispl scheme M C K p a₀ k
    let v_k := newmarkVel scheme M C K p a₀ k
    let a_k := newmarkAccel scheme M C K p a₀ k
    let u_k1 := newmarkDispl scheme M C K p a₀ (k + 1)
    let v_k1 := newmarkVel scheme M C K p a₀ (k + 1)
    let a_k1 := newmarkAccel scheme M C K p a₀ (k + 1)
    let Su_k := newmarkDispl scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x) pBar a0Bar k x
    let Sv_k := newmarkVel scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x) pBar a0Bar k x
    let Sa_k := newmarkAccel scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x) pBar a0Bar k x
    let uPredFun : E → (ν → ℝ) := fun y ↦ scheme.displPred (u_k y) (v_k y) (a_k y)
    let vPredFun : E → (ν → ℝ) := fun y ↦ scheme.velPred (v_k y) (a_k y)
    have huPred_diff : DifferentiableAt ℝ uPredFun x := by
      simp only [uPredFun, GeneralizedAlphaScheme.displPred_apply]
      exact (hu_k.add (hv_k.const_smul scheme.dt)).add
        (ha_k.const_smul (scheme.dt ^ 2 / 2 * (1 - 2 * scheme.beta)))
    have hvPred_diff : DifferentiableAt ℝ vPredFun x := by
      simp only [vPredFun, GeneralizedAlphaScheme.velPred_apply]
      exact hv_k.add (ha_k.const_smul (scheme.dt * (1 - scheme.gamma)))
    have huPred_deriv : fderiv ℝ uPredFun x dir = scheme.displPred Su_k Sv_k Sa_k := by
      change fderiv ℝ (fun y ↦ u_k y + scheme.dt • v_k y +
        (scheme.dt ^ 2 / 2 * (1 - 2 * scheme.beta)) • a_k y) x dir = _
      rw [fderiv_linear_combo_three hu_k hv_k ha_k, ihu, ihv, iha]
      rfl
    have hvPred_deriv : fderiv ℝ vPredFun x dir = scheme.velPred Sv_k Sa_k := by
      change fderiv ℝ (fun y ↦ v_k y + (scheme.dt * (1 - scheme.gamma)) • a_k y) x dir = _
      rw [fderiv_linear_combo_two hv_k ha_k, ihv, iha]
      rfl
    have hevt_eq : (fun y ↦ M y *ᵥ a_k1 y + C y *ᵥ v_k1 y + K y *ᵥ u_k1 y) =ᶠ[𝓝 x] p (k + 1) := by
      have hevt_unit : ∀ᶠ y in 𝓝 x, IsUnit (scheme.accelEffectiveMatrix (M y) (C y) (K y)) :=
        eventually_isUnit_of_continuousAt hunit fun a b ↦
          ((isMatrixDifferentiableAt_iff ..).mp hAeff_diff a b).continuousAt
      filter_upwards [hevt_unit] with y hy
      exact (isDynamicEquilibrium_iff ..).mp
        (isDynamicEquilibrium_newmarkRollout_succ hnew M C K p a₀ k hy)
    have hu_k1_diff := (hdiff_all (k + 1)).1
    have hv_k1_diff := (hdiff_all (k + 1)).2.1
    have hMa_k1 : DifferentiableAt ℝ (fun y ↦ M y *ᵥ a_k1 y) x :=
      differentiableAt_mulVec hM ha_k1
    have hCv_k1 : DifferentiableAt ℝ (fun y ↦ C y *ᵥ v_k1 y) x :=
      differentiableAt_mulVec hC hv_k1_diff
    have hKu_k1 : DifferentiableAt ℝ (fun y ↦ K y *ᵥ u_k1 y) x :=
      differentiableAt_mulVec hK hu_k1_diff
    have heq_fderiv := congrArg (fun L : E →L[ℝ] (ν → ℝ) ↦ L dir) hevt_eq.fderiv_eq
    have hadd1 : fderiv ℝ (fun y ↦ M y *ᵥ a_k1 y + C y *ᵥ v_k1 y) x =
        fderiv ℝ (fun y ↦ M y *ᵥ a_k1 y) x + fderiv ℝ (fun y ↦ C y *ᵥ v_k1 y) x :=
      (hMa_k1.hasFDerivAt.add hCv_k1.hasFDerivAt).fderiv
    have hadd2 : fderiv ℝ (fun y ↦ M y *ᵥ a_k1 y + C y *ᵥ v_k1 y + K y *ᵥ u_k1 y) x =
        fderiv ℝ (fun y ↦ M y *ᵥ a_k1 y + C y *ᵥ v_k1 y) x +
          fderiv ℝ (fun y ↦ K y *ᵥ u_k1 y) x :=
      ((hMa_k1.add hCv_k1).hasFDerivAt.add hKu_k1.hasFDerivAt).fderiv
    rw [hadd2, add_apply, hadd1, add_apply,
      fderiv_mulVec_apply hM ha_k1 dir, fderiv_mulVec_apply hC hv_k1_diff dir,
      fderiv_mulVec_apply hK hu_k1_diff dir] at heq_fderiv
    have hdu_rel : fderiv ℝ u_k1 x dir =
        scheme.displPred Su_k Sv_k Sa_k + (scheme.beta * scheme.dt ^ 2) • fderiv ℝ a_k1 x dir := by
      have hu_eq : u_k1 = fun y ↦ uPredFun y + (scheme.beta * scheme.dt ^ 2) • a_k1 y := by
        ext y i
        have hstep : u_k1 y = scheme.displPred (u_k y) (v_k y) (a_k y) +
            (scheme.beta * scheme.dt ^ 2) • a_k1 y := by
          simpa [u_k1, u_k, v_k, a_k, a_k1, newmarkDispl, newmarkVel, newmarkAccel,
            newmarkRollout_succ, newmarkStep_def, GeneralizedAlphaScheme.displCorr_apply] using
            scheme.displUpdate_eq_displCorr_displPred (u_k y) (v_k y) (a_k y) (a_k1 y)
        exact congrFun hstep i
      rw [hu_eq, fderiv_linear_combo_two huPred_diff ha_k1, huPred_deriv]
    have hdv_rel : fderiv ℝ v_k1 x dir =
        scheme.velPred Sv_k Sa_k + (scheme.gamma * scheme.dt) • fderiv ℝ a_k1 x dir := by
      have hv_eq : v_k1 = fun y ↦ vPredFun y + (scheme.gamma * scheme.dt) • a_k1 y := by
        ext y i
        have hstep : v_k1 y = scheme.velPred (v_k y) (a_k y) +
            (scheme.gamma * scheme.dt) • a_k1 y := by
          simpa [v_k1, v_k, a_k, a_k1, newmarkVel, newmarkAccel, newmarkRollout_succ,
            newmarkStep_def, GeneralizedAlphaScheme.velCorr_apply] using
            scheme.velUpdate_eq_velCorr_velPred (v_k y) (a_k y) (a_k1 y)
        exact congrFun hstep i
      rw [hv_eq, fderiv_linear_combo_two hvPred_diff ha_k1, hvPred_deriv]
    have hAeff_da : scheme.accelEffectiveMatrix (M x) (C x) (K x) *ᵥ fderiv ℝ a_k1 x dir =
        pBar (k + 1) x - C x *ᵥ scheme.velPred Sv_k Sa_k -
          K x *ᵥ scheme.displPred Su_k Sv_k Sa_k := by
      rw [hnew.accelEffectiveMatrix_eq, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec]
      have hdyn : M x *ᵥ fderiv ℝ a_k1 x dir + C x *ᵥ fderiv ℝ v_k1 x dir +
          K x *ᵥ fderiv ℝ u_k1 x dir = pBar (k + 1) x := by
        change _ = -(matrixFDeriv M x dir *ᵥ a_k1 x) - matrixFDeriv C x dir *ᵥ v_k1 x -
          matrixFDeriv K x dir *ᵥ u_k1 x + fderiv ℝ (p (k + 1)) x dir
        rw [← heq_fderiv]
        abel
      rw [hdv_rel, hdu_rel, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul] at hdyn
      rw [← hdyn]
      abel
    have ha_eq : fderiv ℝ a_k1 x dir =
        newmarkAccel scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x) pBar a0Bar (k + 1) x := by
      have hinv := congrArg ((scheme.accelEffectiveMatrix (M x) (C x) (K x))⁻¹ *ᵥ ·) hAeff_da
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
        Matrix.one_mulVec] at hinv
      exact hinv
    refine ⟨?_, ?_, ha_eq⟩
    · rw [hdu_rel, ha_eq]
      change scheme.displPred Su_k Sv_k Sa_k +
          (scheme.beta * scheme.dt ^ 2) • newmarkAccel scheme (fun _ ↦ M x) (fun _ ↦ C x)
            (fun _ ↦ K x) pBar a0Bar (k + 1) x =
        scheme.displUpdate Su_k Sv_k Sa_k
          (newmarkAccel scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x) pBar a0Bar (k + 1) x)
      exact (scheme.displUpdate_eq_displCorr_displPred Su_k Sv_k Sa_k _).symm
    · rw [hdv_rel, ha_eq]
      change scheme.velPred Sv_k Sa_k +
          (scheme.gamma * scheme.dt) • newmarkAccel scheme (fun _ ↦ M x) (fun _ ↦ C x)
            (fun _ ↦ K x) pBar a0Bar (k + 1) x =
        scheme.velUpdate Sv_k Sa_k
          (newmarkAccel scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x) pBar a0Bar (k + 1) x)
      exact (scheme.velUpdate_eq_velCorr_velPred Sv_k Sa_k _).symm

/-- **Direct Sensitivity Analysis theorem for Newmark-$\beta$**: the Fréchet derivative of the
Newmark-$\beta$ displacement trajectory `newmarkDispl` in direction `dir` equals the Newmark-$\beta$
displacement trajectory driven by the constant-at-`x` system matrices `(M x, C x, K x)`,
initial sensitivity acceleration `Da₀(x)(dir)`, and pseudo-load `directSensPseudoLoad`. -/
theorem fderiv_newmarkDispl_eq_directSens {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {scheme : GeneralizedAlphaScheme ℝ}
    (hnew : scheme.IsNewmark) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) {x : E}
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hK : IsMatrixDifferentiableAt K x) (hp : ∀ k, DifferentiableAt ℝ (p k) x)
    (ha₀ : DifferentiableAt ℝ a₀ x)
    (hunit : IsUnit (scheme.accelEffectiveMatrix (M x) (C x) (K x))) (dir : E) (k : ℕ) :
    fderiv ℝ (newmarkDispl scheme M C K p a₀ k) x dir =
      newmarkDispl scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x)
        (fun m _ ↦ directSensPseudoLoad M C K (newmarkDispl scheme M C K p a₀ m)
          (newmarkVel scheme M C K p a₀ m) (newmarkAccel scheme M C K p a₀ m) (p m) x dir)
        (fun _ ↦ fderiv ℝ a₀ x dir) k x :=
  (fderiv_newmarkRollout_eq hnew M C K p a₀ hM hC hK hp ha₀ hunit dir k).1

/-- Coordinate partial-derivative form of `fderiv_newmarkDispl_eq_directSens`: the partial
derivative $\frac{\partial \mathbf{u}_k}{\partial x_i}(x)$ of the Newmark-$\beta$ displacement
trajectory equals the Newmark-$\beta$ displacement trajectory driven by `(M x, C x, K x)`,
initial sensitivity acceleration `vecPartialDeriv a₀ x i`, and pseudo-load `directSensPseudoLoad`
along `EuclideanSpace.single i 1`. -/
theorem vecPartialDeriv_newmarkDispl_eq_directSens {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] {scheme : GeneralizedAlphaScheme ℝ}
    (hnew : scheme.IsNewmark) (M C K : EuclideanSpace ℝ ι → Matrix ν ν ℝ)
    (p : ℕ → EuclideanSpace ℝ ι → (ν → ℝ)) (a₀ : EuclideanSpace ℝ ι → (ν → ℝ))
    {x : EuclideanSpace ℝ ι}
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hK : IsMatrixDifferentiableAt K x) (hp : ∀ k, DifferentiableAt ℝ (p k) x)
    (ha₀ : DifferentiableAt ℝ a₀ x)
    (hunit : IsUnit (scheme.accelEffectiveMatrix (M x) (C x) (K x))) (i : ι) (k : ℕ) :
    vecPartialDeriv (newmarkDispl scheme M C K p a₀ k) x i =
      newmarkDispl scheme (fun _ ↦ M x) (fun _ ↦ C x) (fun _ ↦ K x)
        (fun m _ ↦ directSensPseudoLoad M C K (newmarkDispl scheme M C K p a₀ m)
          (newmarkVel scheme M C K p a₀ m) (newmarkAccel scheme M C K p a₀ m) (p m) x
          (EuclideanSpace.single i 1))
        (fun _ ↦ vecPartialDeriv a₀ x i) k x := by
  simpa only [vecPartialDeriv_apply] using
    fderiv_newmarkDispl_eq_directSens hnew M C K p a₀ hM hC hK hp ha₀ hunit
      (EuclideanSpace.single i 1) k

end NewmarkRollout

end Papers.arxiv_2508_07222
