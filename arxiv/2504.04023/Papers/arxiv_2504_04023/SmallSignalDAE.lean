module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, Abdullah Al Maruf,
   "Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks",
   arXiv:2504.04023 (v1), https://arxiv.org/abs/2504.04023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Small-Signal Power System Dynamics and Differential-Algebraic Linearization

This module formalizes the small-signal continuous-time power system state-space model,
differential-algebraic Schur-complement linearization around an operating point, and static
full-state feedback interconnection from `arXiv:2504.04023v1` under standard Lean axioms:

1. **Small-signal state-space plant and static state feedback**: `SmallSignalPlant`, closed-loop
   feedback interconnection `SmallSignalPlant.closedLoop` with additive composition laws
   `closedLoop_zero` and `closedLoop_add`, and complexified system matrices `complexStateMat`,
   `complexInputMat`, and `complexOutputMat`.
2. **Differential-algebraic Schur-complement linearization around an operating point**: continuous
   linear Schur-complement operators `daeSchurStateOp`, `daeSchurInputOp`, and `daeSchurOutputOp`,
   matrix realization `daeLinearizedPlant`, operating-point Fréchet linearization
   `dae_operating_point_linearization` and its matrix form
   `dae_operating_point_linearization_matrix`, algebraic perturbation elimination
   `dae_variational_elimination`, and trajectory tangent elimination `dae_tangent_elimination`.
3. **Concrete nonlinear swing-angle differential-algebraic witness**:
   `exists_nonlinear_dae_linearization_witness` exhibiting a genuinely nonlinear sinusoidal
   swing-angle and bus-angle differential-algebraic system around equilibrium jointly satisfying
   all hypotheses of `dae_operating_point_linearization_matrix` with nonzero linearized state,
   input, and output matrices.

## Main declarations

- `Papers.«arxiv-2504.04023».SmallSignalPlant`, `Papers.«arxiv-2504.04023».closedLoop`,
  `Papers.«arxiv-2504.04023».closedLoop_zero`, `Papers.«arxiv-2504.04023».closedLoop_add`,
  `Papers.«arxiv-2504.04023».complexStateMat`, `Papers.«arxiv-2504.04023».complexInputMat`,
  `Papers.«arxiv-2504.04023».complexOutputMat`.
- `Papers.«arxiv-2504.04023».daeSchurStateOp`, `Papers.«arxiv-2504.04023».daeSchurInputOp`,
  `Papers.«arxiv-2504.04023».daeSchurOutputOp`, `Papers.«arxiv-2504.04023».daeLinearizedPlant`.
- `Papers.«arxiv-2504.04023».dae_variational_elimination`,
  `Papers.«arxiv-2504.04023».dae_operating_point_linearization`,
  `Papers.«arxiv-2504.04023».dae_operating_point_linearization_matrix`,
  `Papers.«arxiv-2504.04023».dae_tangent_elimination`.
- `Papers.«arxiv-2504.04023».exists_nonlinear_dae_linearization_witness`.

## Source correspondence

Formalizes the opening of Section II (`\label{sec: prelims}`) and Section III feedback
interconnection of `main.tex` (`arXiv:2504.04023v1`):
- `\eqref{eq: DAE power equations}` (`\eqref{eq: DAE1}`–`\eqref{eq: DAE3}`) to
  `\eqref{eq: linear systems}`: `SmallSignalPlant`, `daeSchurStateOp`, `daeSchurInputOp`,
  `daeSchurOutputOp`, `daeLinearizedPlant`, `dae_variational_elimination`,
  `dae_operating_point_linearization`, `dae_operating_point_linearization_matrix`,
  `dae_tangent_elimination`, and `exists_nonlinear_dae_linearization_witness`.
- Section III (`\label{sec: problem setup1}`) and Section IV (`\label{sec: eigenstructure}`)
  full-state feedback interconnection $\mathbf{A} + \mathbf{B}\mathbf{F}$: `closedLoop`,
  `closedLoop_zero`, `closedLoop_add`, `closedLoop_stateMat_mulVec`, and
  `complexStateMat_closedLoop`.
-/

public section

namespace Papers.arxiv_2504_04023

open scoped Matrix

/-! ### 1. Small-signal state-space plant and closed-loop interconnection -/

section Plant

/-- Linearized small-signal continuous-time power system state-space plant
$\Delta \dot{x}(t) = \mathbf{A} \Delta x(t) + \mathbf{B} u(t)$ and
$\Delta y(t) = \mathbf{C} \Delta x(t)$ over $\mathbb{R}$ with $n$-indexed states,
$q$-indexed control inputs, and $p$-indexed measurements. -/
@[ext]
structure SmallSignalPlant (n q p : Type*) [Fintype n] [Fintype q] [Fintype p] where
  /-- State matrix $\mathbf{A} \in \mathbb{R}^{n \times n}$. -/
  stateMat : Matrix n n ℝ
  /-- Input matrix $\mathbf{B} \in \mathbb{R}^{n \times q}$. -/
  inputMat : Matrix n q ℝ
  /-- Output matrix $\mathbf{C} \in \mathbb{R}^{p \times n}$. -/
  outputMat : Matrix p n ℝ

namespace SmallSignalPlant

variable {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]

/-- Closed-loop small-signal plant under static full-state feedback $u(t) = \mathbf{F} \Delta x(t)$,
sending $(\mathbf{A}, \mathbf{B}, \mathbf{C}) \mapsto
(\mathbf{A} + \mathbf{B}\mathbf{F}, \mathbf{B}, \mathbf{C})$. -/
def closedLoop (plant : SmallSignalPlant n q p) (F : Matrix q n ℝ) :
    SmallSignalPlant n q p where
  stateMat := plant.stateMat + plant.inputMat * F
  inputMat := plant.inputMat
  outputMat := plant.outputMat

/-- Defining record expression for `closedLoop`. -/
theorem closedLoop_def (plant : SmallSignalPlant n q p) (F : Matrix q n ℝ) :
    plant.closedLoop F =
      ⟨plant.stateMat + plant.inputMat * F, plant.inputMat, plant.outputMat⟩ := by rfl

/-- Closed-loop state matrix $\mathbf{A}_{\mathrm{cl}} = \mathbf{A} + \mathbf{B}\mathbf{F}$. -/
@[simp, grind =] lemma closedLoop_stateMat (plant : SmallSignalPlant n q p) (F : Matrix q n ℝ) :
    (plant.closedLoop F).stateMat = plant.stateMat + plant.inputMat * F := by rfl

/-- Closed-loop input matrix equals the open-loop input matrix $\mathbf{B}$. -/
@[simp, grind =] lemma closedLoop_inputMat (plant : SmallSignalPlant n q p) (F : Matrix q n ℝ) :
    (plant.closedLoop F).inputMat = plant.inputMat := by rfl

/-- Closed-loop output matrix equals the open-loop output matrix $\mathbf{C}$. -/
@[simp, grind =] lemma closedLoop_outputMat (plant : SmallSignalPlant n q p) (F : Matrix q n ℝ) :
    (plant.closedLoop F).outputMat = plant.outputMat := by rfl

/-- Zero state feedback leaves the small-signal plant unchanged. -/
@[simp] theorem closedLoop_zero (plant : SmallSignalPlant n q p) : plant.closedLoop 0 = plant := by
  ext <;> simp

/-- Sequential static full-state feedback gains add: applying $\mathbf{F}_2$ to the closed-loop
plant under $\mathbf{F}_1$ yields the closed-loop plant under $\mathbf{F}_1 + \mathbf{F}_2$. -/
@[simp] theorem closedLoop_add (plant : SmallSignalPlant n q p) (F₁ F₂ : Matrix q n ℝ) :
    (plant.closedLoop F₁).closedLoop F₂ = plant.closedLoop (F₁ + F₂) := by
  ext <;> simp [Matrix.mul_add, add_assoc]

/-- Under static full-state feedback $u = \mathbf{F} \Delta x$, the closed-loop unforced state
velocity $(\mathbf{A} + \mathbf{B}\mathbf{F}) \Delta x$ equals
$\mathbf{A} \Delta x + \mathbf{B} (\mathbf{F} \Delta x)$. -/
theorem closedLoop_stateMat_mulVec (plant : SmallSignalPlant n q p)
    (F : Matrix q n ℝ) (dx : n → ℝ) :
    (plant.closedLoop F).stateMat *ᵥ dx =
      plant.stateMat *ᵥ dx + plant.inputMat *ᵥ (F *ᵥ dx) := by
  rw [closedLoop_stateMat, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Complexified state matrix $\mathbf{A}_{\mathbb{C}} \in \mathbb{C}^{n \times n}$ via the
canonical real-to-complex ring homomorphism. -/
noncomputable def complexStateMat (plant : SmallSignalPlant n q p) : Matrix n n ℂ :=
  plant.stateMat.map (algebraMap ℝ ℂ)

/-- Defining matrix map expression for `complexStateMat`. -/
theorem complexStateMat_def (plant : SmallSignalPlant n q p) :
    plant.complexStateMat = plant.stateMat.map (algebraMap ℝ ℂ) := by rfl

/-- Entrywise evaluation of `complexStateMat`. -/
@[simp, grind =] lemma complexStateMat_apply (plant : SmallSignalPlant n q p) (i j : n) :
    plant.complexStateMat i j = (plant.stateMat i j : ℂ) := by rfl

/-- Complexified input matrix $\mathbf{B}_{\mathbb{C}} \in \mathbb{C}^{n \times q}$ via the
canonical real-to-complex ring homomorphism. -/
noncomputable def complexInputMat (plant : SmallSignalPlant n q p) : Matrix n q ℂ :=
  plant.inputMat.map (algebraMap ℝ ℂ)

/-- Defining matrix map expression for `complexInputMat`. -/
theorem complexInputMat_def (plant : SmallSignalPlant n q p) :
    plant.complexInputMat = plant.inputMat.map (algebraMap ℝ ℂ) := by rfl

/-- Entrywise evaluation of `complexInputMat`. -/
@[simp, grind =] lemma complexInputMat_apply (plant : SmallSignalPlant n q p) (i : n) (j : q) :
    plant.complexInputMat i j = (plant.inputMat i j : ℂ) := by rfl

/-- Complexified output matrix $\mathbf{C}_{\mathbb{C}} \in \mathbb{C}^{p \times n}$ via the
canonical real-to-complex ring homomorphism. -/
noncomputable def complexOutputMat (plant : SmallSignalPlant n q p) : Matrix p n ℂ :=
  plant.outputMat.map (algebraMap ℝ ℂ)

/-- Defining matrix map expression for `complexOutputMat`. -/
theorem complexOutputMat_def (plant : SmallSignalPlant n q p) :
    plant.complexOutputMat = plant.outputMat.map (algebraMap ℝ ℂ) := by rfl

/-- Entrywise evaluation of `complexOutputMat`. -/
@[simp, grind =] lemma complexOutputMat_apply (plant : SmallSignalPlant n q p) (i : p) (j : n) :
    plant.complexOutputMat i j = (plant.outputMat i j : ℂ) := by rfl

/-- Complexification of the closed-loop state matrix distributes over addition and matrix
multiplication. -/
@[simp, grind =]
theorem complexStateMat_closedLoop (plant : SmallSignalPlant n q p) (F : Matrix q n ℝ) :
    (plant.closedLoop F).complexStateMat =
      plant.complexStateMat + plant.complexInputMat * F.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply]

/-- Complexification of the closed-loop input matrix equals `plant.complexInputMat`. -/
@[simp, grind =] lemma complexInputMat_closedLoop (plant : SmallSignalPlant n q p)
    (F : Matrix q n ℝ) : (plant.closedLoop F).complexInputMat = plant.complexInputMat := by rfl

/-- Complexification of the closed-loop output matrix equals `plant.complexOutputMat`. -/
@[simp, grind =] lemma complexOutputMat_closedLoop (plant : SmallSignalPlant n q p)
    (F : Matrix q n ℝ) : (plant.closedLoop F).complexOutputMat = plant.complexOutputMat := by rfl

/-- Action of `plant.complexStateMat` on an embedded real vector `v : n → ℝ`. -/
theorem complexStateMat_mulVec_ofReal (plant : SmallSignalPlant n q p) (v : n → ℝ) :
    plant.complexStateMat *ᵥ (fun k ↦ (v k : ℂ)) = fun i ↦ ((plant.stateMat *ᵥ v) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Action of `plant.complexInputMat` on an embedded real input vector `u : q → ℝ`. -/
theorem complexInputMat_mulVec_ofReal (plant : SmallSignalPlant n q p) (u : q → ℝ) :
    plant.complexInputMat *ᵥ (fun k ↦ (u k : ℂ)) = fun i ↦ ((plant.inputMat *ᵥ u) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Action of `plant.complexOutputMat` on an embedded real state vector `v : n → ℝ`. -/
theorem complexOutputMat_mulVec_ofReal (plant : SmallSignalPlant n q p) (v : n → ℝ) :
    plant.complexOutputMat *ᵥ (fun k ↦ (v k : ℂ)) = fun j ↦ ((plant.outputMat *ᵥ v) j : ℂ) := by
  ext j; simp [Matrix.mulVec, dotProduct]

end SmallSignalPlant

export SmallSignalPlant
  (closedLoop closedLoop_def closedLoop_stateMat closedLoop_inputMat closedLoop_outputMat
   closedLoop_zero closedLoop_add closedLoop_stateMat_mulVec complexStateMat complexStateMat_def
   complexStateMat_apply complexInputMat complexInputMat_def complexInputMat_apply
   complexOutputMat complexOutputMat_def complexOutputMat_apply complexStateMat_closedLoop
   complexInputMat_closedLoop complexOutputMat_closedLoop complexStateMat_mulVec_ofReal
   complexInputMat_mulVec_ofReal complexOutputMat_mulVec_ofReal)

end Plant

/-! ### 2. Nonlinear differential-algebraic Schur-complement linearization -/

section DAESchurOperators
variable {n r q p : Type*}

/-- Schur-complement linearized state operator $f_x - f_z \circ g_z^{-1} \circ g_x$ obtained by
eliminating the algebraic variable perturbation from a differential-algebraic system. -/
def daeSchurStateOp (fx : (n → ℝ) →L[ℝ] (n → ℝ)) (fz : (r → ℝ) →L[ℝ] (n → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gx : (n → ℝ) →L[ℝ] (r → ℝ)) : (n → ℝ) →L[ℝ] (n → ℝ) :=
  fx - fz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gx)

/-- Defining continuous linear map expression for `daeSchurStateOp`. -/
theorem daeSchurStateOp_def (fx : (n → ℝ) →L[ℝ] (n → ℝ)) (fz : (r → ℝ) →L[ℝ] (n → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gx : (n → ℝ) →L[ℝ] (r → ℝ)) :
    daeSchurStateOp fx fz gz gx =
      fx - fz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gx) := by rfl

/-- Pointwise evaluation of `daeSchurStateOp`. -/
@[simp, grind =]
lemma daeSchurStateOp_apply (fx : (n → ℝ) →L[ℝ] (n → ℝ)) (fz : (r → ℝ) →L[ℝ] (n → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gx : (n → ℝ) →L[ℝ] (r → ℝ)) (v : n → ℝ) :
    daeSchurStateOp fx fz gz gx v = fx v - fz (gz.symm (gx v)) := by rfl

/-- Schur-complement linearized input operator $f_u - f_z \circ g_z^{-1} \circ g_u$ obtained by
eliminating the algebraic variable perturbation from a differential-algebraic system. -/
def daeSchurInputOp (fu : (q → ℝ) →L[ℝ] (n → ℝ)) (fz : (r → ℝ) →L[ℝ] (n → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gu : (q → ℝ) →L[ℝ] (r → ℝ)) : (q → ℝ) →L[ℝ] (n → ℝ) :=
  fu - fz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gu)

/-- Defining continuous linear map expression for `daeSchurInputOp`. -/
theorem daeSchurInputOp_def (fu : (q → ℝ) →L[ℝ] (n → ℝ)) (fz : (r → ℝ) →L[ℝ] (n → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gu : (q → ℝ) →L[ℝ] (r → ℝ)) :
    daeSchurInputOp fu fz gz gu =
      fu - fz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gu) := by rfl

/-- Pointwise evaluation of `daeSchurInputOp`. -/
@[simp, grind =]
lemma daeSchurInputOp_apply (fu : (q → ℝ) →L[ℝ] (n → ℝ)) (fz : (r → ℝ) →L[ℝ] (n → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gu : (q → ℝ) →L[ℝ] (r → ℝ)) (w : q → ℝ) :
    daeSchurInputOp fu fz gz gu w = fu w - fz (gz.symm (gu w)) := by rfl

/-- Schur-complement linearized output operator $h_x - h_z \circ g_z^{-1} \circ g_x$ obtained by
eliminating the algebraic variable perturbation from a differential-algebraic system. -/
def daeSchurOutputOp (hx : (n → ℝ) →L[ℝ] (p → ℝ)) (hz : (r → ℝ) →L[ℝ] (p → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gx : (n → ℝ) →L[ℝ] (r → ℝ)) : (n → ℝ) →L[ℝ] (p → ℝ) :=
  hx - hz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gx)

/-- Defining continuous linear map expression for `daeSchurOutputOp`. -/
theorem daeSchurOutputOp_def (hx : (n → ℝ) →L[ℝ] (p → ℝ)) (hz : (r → ℝ) →L[ℝ] (p → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gx : (n → ℝ) →L[ℝ] (r → ℝ)) :
    daeSchurOutputOp hx hz gz gx =
      hx - hz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gx) := by rfl

/-- Pointwise evaluation of `daeSchurOutputOp`. -/
@[simp, grind =]
lemma daeSchurOutputOp_apply (hx : (n → ℝ) →L[ℝ] (p → ℝ)) (hz : (r → ℝ) →L[ℝ] (p → ℝ))
    (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gx : (n → ℝ) →L[ℝ] (r → ℝ)) (v : n → ℝ) :
    daeSchurOutputOp hx hz gz gx v = hx v - hz (gz.symm (gx v)) := by rfl

end DAESchurOperators

section DAEMatrixRealization
variable {n r q p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype p]
  (fx : (n → ℝ) →L[ℝ] (n → ℝ)) (fz : (r → ℝ) →L[ℝ] (n → ℝ)) (fu : (q → ℝ) →L[ℝ] (n → ℝ))
  (gx : (n → ℝ) →L[ℝ] (r → ℝ)) (gz : (r → ℝ) ≃L[ℝ] (r → ℝ)) (gu : (q → ℝ) →L[ℝ] (r → ℝ))
  (hx : (n → ℝ) →L[ℝ] (p → ℝ)) (hz : (r → ℝ) →L[ℝ] (p → ℝ))

/-- Small-signal state-space plant $(\mathbf{A}, \mathbf{B}, \mathbf{C})$ formed by taking the
standard-basis matrices of the Schur-complement operators `daeSchurStateOp`, `daeSchurInputOp`,
and `daeSchurOutputOp`. -/
noncomputable def daeLinearizedPlant : SmallSignalPlant n q p where
  stateMat := LinearMap.toMatrix' (daeSchurStateOp fx fz gz gx).toLinearMap
  inputMat := LinearMap.toMatrix' (daeSchurInputOp fu fz gz gu).toLinearMap
  outputMat := LinearMap.toMatrix' (daeSchurOutputOp hx hz gz gx).toLinearMap

/-- Defining record expression for `daeLinearizedPlant`. -/
theorem daeLinearizedPlant_def :
    daeLinearizedPlant fx fz fu gx gz gu hx hz =
      ⟨LinearMap.toMatrix' (daeSchurStateOp fx fz gz gx).toLinearMap,
       LinearMap.toMatrix' (daeSchurInputOp fu fz gz gu).toLinearMap,
       LinearMap.toMatrix' (daeSchurOutputOp hx hz gz gx).toLinearMap⟩ := by rfl

/-- Matrix-vector multiplication by `(daeLinearizedPlant ...).stateMat` agrees with
`daeSchurStateOp`. -/
@[simp]
theorem daeLinearizedPlant_stateMat_mulVec (v : n → ℝ) :
    (daeLinearizedPlant fx fz fu gx gz gu hx hz).stateMat *ᵥ v =
      daeSchurStateOp fx fz gz gx v := by
  exact LinearMap.toMatrix'_mulVec (daeSchurStateOp fx fz gz gx).toLinearMap v

/-- Matrix-vector multiplication by `(daeLinearizedPlant ...).inputMat` agrees with
`daeSchurInputOp`. -/
@[simp]
theorem daeLinearizedPlant_inputMat_mulVec (w : q → ℝ) :
    (daeLinearizedPlant fx fz fu gx gz gu hx hz).inputMat *ᵥ w =
      daeSchurInputOp fu fz gz gu w := by
  exact LinearMap.toMatrix'_mulVec (daeSchurInputOp fu fz gz gu).toLinearMap w

/-- Matrix-vector multiplication by `(daeLinearizedPlant ...).outputMat` agrees with
`daeSchurOutputOp`. -/
@[simp]
theorem daeLinearizedPlant_outputMat_mulVec (v : n → ℝ) :
    (daeLinearizedPlant fx fz fu gx gz gu hx hz).outputMat *ᵥ v =
      daeSchurOutputOp hx hz gz gx v := by
  exact LinearMap.toMatrix'_mulVec (daeSchurOutputOp hx hz gz gx).toLinearMap v

end DAEMatrixRealization

section DAELinearization

private lemma hasDerivAt_prodMk_tvs {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {f₁ : ℝ → E} {f₁' : E} {f₂ : ℝ → F} {f₂' : F} {t : ℝ}
    (hf₁ : HasDerivAt f₁ f₁' t) (hf₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (f₁ s, f₂ s)) (f₁', f₂') t :=
  ⟨hf₁.isLittleOTVS.prodMk hf₂.isLittleOTVS⟩

private lemma hasFDerivAt_comp_hasDerivAt_tvs {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousSMul ℝ G]
    {Φ : F → G} {Φ' : F →L[ℝ] G} {f : ℝ → F} {f' : F} {t : ℝ}
    (hΦ : HasFDerivAt Φ Φ' (f t)) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Φ (f s)) (Φ' f') t := by
  refine ⟨?_⟩
  have hterm1 : (fun p : ℝ × ℝ ↦ Φ (f p.1) - Φ (f p.2) - Φ' (f p.1 - f p.2))
      =o[ℝ; nhds t ×ˢ pure t] (fun p ↦ p.1 - p.2) := by
    calc
      (fun p : ℝ × ℝ ↦ Φ (f p.1) - Φ (f p.2) - Φ' (f p.1 - f p.2))
        =o[ℝ; nhds t ×ˢ pure t] (fun p ↦ f p.1 - f p.2) :=
          (hΦ.hasFDerivAtFilter le_rfl).isLittleOTVS.comp_tendsto (k := Prod.map f f)
            ((HasFDerivAt.continuousAt hf).tendsto.prodMap (Filter.tendsto_pure_pure f t))
      _ =O[ℝ; nhds t ×ˢ pure t] (fun p ↦ p.1 - p.2) :=
          hf.hasFDerivAtFilter.isBigOTVS_sub
  have hterm2 : (fun p : ℝ × ℝ ↦
      Φ' (f p.1 - f p.2 - (ContinuousLinearMap.toSpanSingleton ℝ f') (p.1 - p.2)))
      =o[ℝ; nhds t ×ˢ pure t] (fun p ↦ p.1 - p.2) :=
    Φ'.isBigOTVS_comp.trans_isLittleOTVS hf.hasFDerivAtFilter.isLittleOTVS
  have hsum := hterm1.add hterm2
  have heq : (fun p : ℝ × ℝ ↦ Φ (f p.1) - Φ (f p.2) -
      (ContinuousLinearMap.toSpanSingleton ℝ (Φ' f')) (p.1 - p.2)) =
      (fun p : ℝ × ℝ ↦ Φ (f p.1) - Φ (f p.2) - Φ' (f p.1 - f p.2)) +
        (fun p : ℝ × ℝ ↦
          Φ' (f p.1 - f p.2 - (ContinuousLinearMap.toSpanSingleton ℝ f') (p.1 - p.2))) := by
    ext p
    simp only [Pi.add_apply, ContinuousLinearMap.toSpanSingleton_apply, map_sub, map_smul]
    abel
  rwa [heq]

private lemma hasDerivAt_coprod_triple {n r q k : Type*}
    {Φ : (n → ℝ) → (r → ℝ) → (q → ℝ) → (k → ℝ)}
    {L₁ : (n → ℝ) →L[ℝ] (k → ℝ)} {L₂ : (r → ℝ) →L[ℝ] (k → ℝ)} {L₃ : (q → ℝ) →L[ℝ] (k → ℝ)}
    {x : ℝ → n → ℝ} {z : ℝ → r → ℝ} {u : ℝ → q → ℝ}
    {dx : n → ℝ} {dz : r → ℝ} {du : q → ℝ} {t : ℝ}
    (hΦ : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ Φ m.1 m.2.1 m.2.2)
      (L₁.coprod (L₂.coprod L₃)) (x t, z t, u t))
    (htriple : HasDerivAt (fun s ↦ (x s, z s, u s)) (dx, dz, du) t) :
    HasDerivAt (fun s ↦ Φ (x s) (z s) (u s)) (L₁ dx + L₂ dz + L₃ du) t := by
  have hcomp := hasFDerivAt_comp_hasDerivAt_tvs hΦ htriple
  have hval : (L₁.coprod (L₂.coprod L₃)) (dx, dz, du) = L₁ dx + L₂ dz + L₃ du := by
    simp only [ContinuousLinearMap.coprod_apply]
    abel
  rwa [hval] at hcomp

private lemma deriv_eq_zero_of_hasDerivAt_pi {ι : Type*} {v : ι → ℝ} {t : ℝ}
    (h : HasDerivAt (fun _ : ℝ ↦ (0 : ι → ℝ)) v t) : v = 0 := by
  simpa using DFunLike.congr_fun (HasFDerivAt.unique h (hasFDerivAt_const (0 : ι → ℝ) t)) 1

private lemma deriv_eq_of_hasDerivAt_pi {ι : Type*} {φ : ℝ → ι → ℝ} {v₁ v₂ : ι → ℝ} {t : ℝ}
    (h₁ : HasDerivAt φ v₁ t) (h₂ : HasDerivAt φ v₂ t) : v₁ = v₂ := by
  simpa using DFunLike.congr_fun (HasFDerivAt.unique h₁ h₂) 1

section EliminationTheorems
variable {n r q p : Type*}
  {fx : (n → ℝ) →L[ℝ] (n → ℝ)} {fz : (r → ℝ) →L[ℝ] (n → ℝ)} {fu : (q → ℝ) →L[ℝ] (n → ℝ)}
  {gx : (n → ℝ) →L[ℝ] (r → ℝ)} {gz : (r → ℝ) ≃L[ℝ] (r → ℝ)} {gu : (q → ℝ) →L[ℝ] (r → ℝ)}
  {hx : (n → ℝ) →L[ℝ] (p → ℝ)} {hz : (r → ℝ) →L[ℝ] (p → ℝ)}

/-- Algebraic tangent-space elimination for linearized differential-algebraic perturbations
$(\Delta x, \Delta z, \Delta u)$ satisfying $\Delta \dot{x} = f_x \Delta x + f_z \Delta z +
f_u \Delta u$, $0 = g_x \Delta x + g_z \Delta z + g_u \Delta u$, and
$\Delta y = h_x \Delta x + h_z \Delta z$ with zero indirect feedthrough
$h_z \circ g_z^{-1} \circ g_u = 0$. -/
theorem dae_variational_elimination
    (hfeed : hz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gu) = 0)
    {dx : n → ℝ} {dz : r → ℝ} {du : q → ℝ} {ddx : n → ℝ} {dy : p → ℝ}
    (hstate : ddx = fx dx + fz dz + fu du)
    (halg : gx dx + gz dz + gu du = 0)
    (hout : dy = hx dx + hz dz) :
    dz = -gz.symm (gx dx + gu du) ∧
      ddx = daeSchurStateOp fx fz gz gx dx + daeSchurInputOp fu fz gz gu du ∧
      dy = daeSchurOutputOp hx hz gz gx dx := by
  have hgz_dz : gz dz = -(gx dx + gu du) := by
    rw [eq_neg_iff_add_eq_zero]
    calc
      gz dz + (gx dx + gu du) = gx dx + gz dz + gu du := by abel
      _ = 0 := halg
  have hdz : dz = -gz.symm (gx dx + gu du) := by
    calc
      dz = gz.symm (gz dz) := (gz.symm_apply_apply dz).symm
      _ = gz.symm (-(gx dx + gu du)) := by rw [hgz_dz]
      _ = -gz.symm (gx dx + gu du) := map_neg gz.symm (gx dx + gu du)
  refine ⟨hdz, ?_, ?_⟩
  · rw [hstate, hdz]
    simp only [daeSchurStateOp_apply, daeSchurInputOp_apply, map_neg, map_add]
    abel
  · have hfeed_du : hz (gz.symm (gu du)) = 0 := by
      change (hz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gu)) du = 0
      rw [hfeed, zero_apply]
    rw [hout, hdz]
    simp only [daeSchurOutputOp_apply, map_neg, map_add, hfeed_du, add_zero]
    abel

section NonlinearCurves
variable {f : (n → ℝ) → (r → ℝ) → (q → ℝ) → (n → ℝ)}
  {g : (n → ℝ) → (r → ℝ) → (q → ℝ) → (r → ℝ)}
  {h : (n → ℝ) → (r → ℝ) → (q → ℝ) → (p → ℝ)}

section OperatingPoint
variable {x₀ : n → ℝ} {z₀ : r → ℝ} {u₀ : q → ℝ}
  {x_ε xdot_ε : ℝ → n → ℝ} {z_ε : ℝ → r → ℝ} {u_ε : ℝ → q → ℝ} {y_ε : ℝ → p → ℝ}
  {dx ddx : n → ℝ} {dz : r → ℝ} {du : q → ℝ} {dy : p → ℝ}

/-- Small-signal operating-point linearization of a nonlinear differential-algebraic system
$\dot{x} = f(x, z, u)$, $0 = g(x, z, u)$, $y = h(x, z, u)$ around an operating point
$(x_0, z_0, u_0)$ (with baseline output $y_0 = h(x_0, z_0, u_0) = y_\varepsilon(0)$): given
Fréchet derivatives of $f$, $g$, and $h$ at $(x_0, z_0, u_0)$ with nonsingular algebraic Jacobian
$g_z$, zero direct output feedthrough $h_u = 0$, and zero indirect feedthrough
$h_z \circ g_z^{-1} \circ g_u = 0$, any differentiable one-parameter perturbation family
$(x_\varepsilon, z_\varepsilon, u_\varepsilon, y_\varepsilon)$ passing through $(x_0, z_0, u_0)$
at $\varepsilon = 0$ with state velocity $\dot{x}_\varepsilon(\varepsilon) =
f(x_\varepsilon(\varepsilon), z_\varepsilon(\varepsilon), u_\varepsilon(\varepsilon))$ satisfies
$\Delta z = -g_z^{-1}(g_x \Delta x + g_u \Delta u)$,
$\Delta \dot{x} = (f_x - f_z g_z^{-1} g_x) \Delta x + (f_u - f_z g_z^{-1} g_u) \Delta u$, and
$\Delta y = (h_x - h_z g_z^{-1} g_x) \Delta x$. -/
theorem dae_operating_point_linearization
    (hf : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ f m.1 m.2.1 m.2.2)
      (fx.coprod (fz.coprod fu)) (x₀, z₀, u₀))
    (hg : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ g m.1 m.2.1 m.2.2)
      (gx.coprod ((gz : (r → ℝ) →L[ℝ] (r → ℝ)).coprod gu)) (x₀, z₀, u₀))
    (hh : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ h m.1 m.2.1 m.2.2)
      (hx.coprod (hz.coprod (0 : (q → ℝ) →L[ℝ] (p → ℝ)))) (x₀, z₀, u₀))
    (hfeed : hz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gu) = 0)
    (hx₀ : x_ε 0 = x₀) (hz₀ : z_ε 0 = z₀) (hu₀ : u_ε 0 = u₀)
    (hdx : HasDerivAt x_ε dx 0) (hdz : HasDerivAt z_ε dz 0) (hdu : HasDerivAt u_ε du 0)
    (hddx : HasDerivAt xdot_ε ddx 0) (hdy : HasDerivAt y_ε dy 0)
    (hxdot : ∀ ε, xdot_ε ε = f (x_ε ε) (z_ε ε) (u_ε ε))
    (halg : ∀ ε, g (x_ε ε) (z_ε ε) (u_ε ε) = 0)
    (hy : ∀ ε, y_ε ε = h (x_ε ε) (z_ε ε) (u_ε ε)) :
    dz = -gz.symm (gx dx + gu du) ∧
      ddx = daeSchurStateOp fx fz gz gx dx + daeSchurInputOp fu fz gz gu du ∧
      dy = daeSchurOutputOp hx hz gz gx dx := by
  have htriple : HasDerivAt (fun ε ↦ (x_ε ε, z_ε ε, u_ε ε)) (dx, dz, du) 0 :=
    hasDerivAt_prodMk_tvs hdx (hasDerivAt_prodMk_tvs hdz hdu)
  have hpt : (x_ε 0, z_ε 0, u_ε 0) = (x₀, z₀, u₀) := by rw [hx₀, hz₀, hu₀]
  have hf_deriv : HasDerivAt xdot_ε (fx dx + fz dz + fu du) 0 := by
    rw [funext hxdot]; exact hasDerivAt_coprod_triple (hpt.symm ▸ hf) htriple
  have hg_deriv : HasDerivAt (fun _ : ℝ ↦ (0 : r → ℝ)) (gx dx + gz dz + gu du) 0 := by
    rw [← funext halg]; exact hasDerivAt_coprod_triple (hpt.symm ▸ hg) htriple
  have hh_deriv : HasDerivAt y_ε (hx dx + hz dz) 0 := by
    rw [funext hy]; have hcomp := hasDerivAt_coprod_triple (hpt.symm ▸ hh) htriple
    rwa [zero_apply, add_zero] at hcomp
  exact dae_variational_elimination hfeed
    (deriv_eq_of_hasDerivAt_pi hddx hf_deriv)
    (deriv_eq_zero_of_hasDerivAt_pi hg_deriv)
    (deriv_eq_of_hasDerivAt_pi hdy hh_deriv)

/-- Finite-dimensional matrix realization of small-signal operating-point differential-algebraic
linearization: eliminating the algebraic perturbation yields the state-space equations
$\Delta \dot{x} = \mathbf{A} \Delta x + \mathbf{B} \Delta u$ and
$\Delta y = \mathbf{C} \Delta x$ for `daeLinearizedPlant fx fz fu gx gz gu hx hz`. -/
theorem dae_operating_point_linearization_matrix
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype p]
    (hf : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ f m.1 m.2.1 m.2.2)
      (fx.coprod (fz.coprod fu)) (x₀, z₀, u₀))
    (hg : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ g m.1 m.2.1 m.2.2)
      (gx.coprod ((gz : (r → ℝ) →L[ℝ] (r → ℝ)).coprod gu)) (x₀, z₀, u₀))
    (hh : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ h m.1 m.2.1 m.2.2)
      (hx.coprod (hz.coprod (0 : (q → ℝ) →L[ℝ] (p → ℝ)))) (x₀, z₀, u₀))
    (hfeed : hz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gu) = 0)
    (hx₀ : x_ε 0 = x₀) (hz₀ : z_ε 0 = z₀) (hu₀ : u_ε 0 = u₀)
    (hdx : HasDerivAt x_ε dx 0) (hdz : HasDerivAt z_ε dz 0) (hdu : HasDerivAt u_ε du 0)
    (hddx : HasDerivAt xdot_ε ddx 0) (hdy : HasDerivAt y_ε dy 0)
    (hxdot : ∀ ε, xdot_ε ε = f (x_ε ε) (z_ε ε) (u_ε ε))
    (halg : ∀ ε, g (x_ε ε) (z_ε ε) (u_ε ε) = 0)
    (hy : ∀ ε, y_ε ε = h (x_ε ε) (z_ε ε) (u_ε ε)) :
    dz = -gz.symm (gx dx + gu du) ∧
      ddx = (daeLinearizedPlant fx fz fu gx gz gu hx hz).stateMat *ᵥ dx +
        (daeLinearizedPlant fx fz fu gx gz gu hx hz).inputMat *ᵥ du ∧
      dy = (daeLinearizedPlant fx fz fu gx gz gu hx hz).outputMat *ᵥ dx := by
  obtain ⟨hdz_eq, hddx_eq, hdy_eq⟩ := dae_operating_point_linearization
    hf hg hh hfeed hx₀ hz₀ hu₀ hdx hdz hdu hddx hdy hxdot halg hy
  simp only [daeLinearizedPlant_stateMat_mulVec, daeLinearizedPlant_inputMat_mulVec,
    daeLinearizedPlant_outputMat_mulVec]
  exact ⟨hdz_eq, hddx_eq, hdy_eq⟩

end OperatingPoint

/-- Tangent elimination along a differentiable trajectory of a differential-algebraic system
$\dot{x}(t) = f(x(t), z(t), u(t))$, $0 = g(x(t), z(t), u(t))$, $y(t) = h(x(t), z(t), u(t))$
with nonsingular algebraic Jacobian $g_z$, zero direct output feedthrough $h_u = 0$, and zero
indirect algebraic input feedthrough $h_z \circ g_z^{-1} \circ g_u = 0$: differentiating the
algebraic constraint yields $\dot{z}(t) = -g_z^{-1}(g_x \dot{x}(t) + g_u \dot{u}(t))$ and reduces
the state acceleration and output velocity to `daeSchurStateOp`, `daeSchurInputOp`, and
`daeSchurOutputOp`. -/
theorem dae_tangent_elimination
    {x : ℝ → n → ℝ} {z : ℝ → r → ℝ} {u : ℝ → q → ℝ} {y : ℝ → p → ℝ}
    {t : ℝ} {dx : n → ℝ} {dz : r → ℝ} {du : q → ℝ}
    (hdx : HasDerivAt x dx t) (hdz : HasDerivAt z dz t) (hdu : HasDerivAt u du t)
    (hf : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ f m.1 m.2.1 m.2.2)
      (fx.coprod (fz.coprod fu)) (x t, z t, u t))
    (hg : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ g m.1 m.2.1 m.2.2)
      (gx.coprod ((gz : (r → ℝ) →L[ℝ] (r → ℝ)).coprod gu)) (x t, z t, u t))
    (hh : HasFDerivAt (fun m : (n → ℝ) × (r → ℝ) × (q → ℝ) ↦ h m.1 m.2.1 m.2.2)
      (hx.coprod (hz.coprod (0 : (q → ℝ) →L[ℝ] (p → ℝ)))) (x t, z t, u t))
    (hfeed : hz.comp ((gz.symm : (r → ℝ) →L[ℝ] (r → ℝ)).comp gu) = 0)
    (halg : ∀ s, g (x s) (z s) (u s) = 0)
    (hode : dx = f (x t) (z t) (u t))
    (hy : ∀ s, y s = h (x s) (z s) (u s)) :
    dz = -gz.symm (gx dx + gu du) ∧
      HasDerivAt (fun s ↦ f (x s) (z s) (u s))
        (daeSchurStateOp fx fz gz gx (f (x t) (z t) (u t)) +
          daeSchurInputOp fu fz gz gu du) t ∧
      HasDerivAt y (daeSchurOutputOp hx hz gz gx dx) t := by
  have htriple : HasDerivAt (fun s ↦ (x s, z s, u s)) (dx, dz, du) t :=
    hasDerivAt_prodMk_tvs hdx (hasDerivAt_prodMk_tvs hdz hdu)
  have hg_deriv : HasDerivAt (fun _ : ℝ ↦ (0 : r → ℝ)) (gx dx + gz dz + gu du) t := by
    rw [← funext halg]; exact hasDerivAt_coprod_triple hg htriple
  have halg_lin : gx dx + gz dz + gu du = 0 := deriv_eq_zero_of_hasDerivAt_pi hg_deriv
  obtain ⟨hdz_elim, hddx_val, hdy_val⟩ :=
    dae_variational_elimination (fx := fx) (fz := fz) (fu := fu) (hx := hx) hfeed rfl halg_lin rfl
  refine ⟨hdz_elim, ?_, ?_⟩
  · rw [← hode, ← hddx_val]; exact hasDerivAt_coprod_triple hf htriple
  · rw [funext hy, ← hdy_val]
    have hh_deriv := hasDerivAt_coprod_triple hh htriple
    rwa [zero_apply, add_zero] at hh_deriv

end NonlinearCurves
end EliminationTheorems
end DAELinearization

/-! ### 3. Concrete nonlinear swing-angle differential-algebraic operating-point witness -/

section NonlinearDAEWitness

/-- Concrete nonlinear swing-angle and lossless bus-angle differential-algebraic witness
($n = \mathrm{Fin}\ 2$, $r = \mathrm{Fin}\ 1$, $q = \mathrm{Fin}\ 1$, $p = \mathrm{Fin}\ 1$) around
an equilibrium $(x_0, z_0, u_0)$: exhibits genuinely nonlinear vector fields $(f, g, h)$ and a
smooth perturbation family jointly satisfying every hypothesis of
`dae_operating_point_linearization_matrix` with nonzero linearized `stateMat`, `inputMat`, and
`outputMat`. -/
theorem exists_nonlinear_dae_linearization_witness :
    ∃ (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (g h : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (x₀ : Fin 2 → ℝ) (z₀ u₀ : Fin 1 → ℝ)
      (fx : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (fz fu : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ))
      (gx hx : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ)) (gz : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ))
      (gu hz : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))
      (x_ε xdot_ε : ℝ → Fin 2 → ℝ) (z_ε u_ε y_ε : ℝ → Fin 1 → ℝ)
      (dx ddx : Fin 2 → ℝ) (dz du dy : Fin 1 → ℝ),
      f x₀ z₀ u₀ = 0 ∧ g x₀ z₀ u₀ = 0 ∧ h x₀ z₀ u₀ = 0 ∧
      (∃ x₁ x₂ : Fin 2 → ℝ, f (x₁ + x₂) z₀ u₀ ≠ f x₁ z₀ u₀ + f x₂ z₀ u₀) ∧
      HasFDerivAt (fun m : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f m.1 m.2.1 m.2.2)
        (fx.coprod (fz.coprod fu)) (x₀, z₀, u₀) ∧
      HasFDerivAt (fun m : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ g m.1 m.2.1 m.2.2)
        (gx.coprod ((gz : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)).coprod gu)) (x₀, z₀, u₀) ∧
      HasFDerivAt (fun m : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ h m.1 m.2.1 m.2.2)
        (hx.coprod (hz.coprod (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)))) (x₀, z₀, u₀) ∧
      hz.comp ((gz.symm : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)).comp gu) = 0 ∧
      x_ε 0 = x₀ ∧ z_ε 0 = z₀ ∧ u_ε 0 = u₀ ∧
      HasDerivAt x_ε dx 0 ∧ HasDerivAt z_ε dz 0 ∧ HasDerivAt u_ε du 0 ∧
      HasDerivAt xdot_ε ddx 0 ∧ HasDerivAt y_ε dy 0 ∧
      (∀ ε, xdot_ε ε = f (x_ε ε) (z_ε ε) (u_ε ε)) ∧
      (∀ ε, g (x_ε ε) (z_ε ε) (u_ε ε) = 0) ∧
      (∀ ε, y_ε ε = h (x_ε ε) (z_ε ε) (u_ε ε)) ∧
      (daeLinearizedPlant fx fz fu gx gz gu hx hz).stateMat ≠ 0 ∧
      (daeLinearizedPlant fx fz fu gx gz gu hx hz).inputMat ≠ 0 ∧
      (daeLinearizedPlant fx fz fu gx gz gu hx hz).outputMat ≠ 0 ∧
      ddx = (daeLinearizedPlant fx fz fu gx gz gu hx hz).stateMat *ᵥ dx +
        (daeLinearizedPlant fx fz fu gx gz gu hx hz).inputMat *ᵥ du ∧
      dy = (daeLinearizedPlant fx fz fu gx gz gu hx hz).outputMat *ᵥ dx := by
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun x z u ↦ ![x 1, u 0 - Real.sin (x 0 - z 0) - x 1]
  let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x z _ ↦ ![2 * z 0 - Real.sin (x 0)]
  let h : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun _ z _ ↦ ![Real.sin (z 0)]
  let px0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let px1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let fx : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![px1, -px0 - px1]
  let fz : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![0, p0]
  let fu : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![0, p0]
  let gx : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi ![-px0]
  let gz : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ) :=
    { toLinearEquiv :=
        { toFun := fun z ↦ (2 : ℝ) • z, map_add' := fun a b ↦ smul_add 2 a b
          map_smul' := fun c a ↦ smul_comm 2 c a, invFun := fun z ↦ (1 / 2 : ℝ) • z
          left_inv := fun z ↦ by ext i; simp, right_inv := fun z ↦ by ext i; simp }
      continuous_toFun := continuous_id.const_smul (2 : ℝ)
      continuous_invFun := continuous_id.const_smul (1 / 2 : ℝ) }
  let gu : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := 0
  let hx : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) := 0
  let hz : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
  let p₀ : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0, 0)
  let Lx0 := px0.comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))
  let Lx1 := px1.comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))
  let Lz0 := p0.comp ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
  let Lu0 := p0.comp ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
  have hsin0 : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hpi_mk {k : ℕ} {Φ : ((Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) → Fin k → ℝ}
      {Φ' : ((Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] Fin k → ℝ}
      (h : ∀ i : Fin k, HasFDerivAt (fun m ↦ Φ m i) ((ContinuousLinearMap.proj i).comp Φ') p₀) :
      HasFDerivAt Φ Φ' p₀ :=
    (ContinuousLinearMap.ext fun _ ↦ rfl :
      ContinuousLinearMap.pi (fun i ↦ (ContinuousLinearMap.proj i).comp Φ') = Φ') ▸
      hasFDerivAt_pi.mpr h
  have hf : HasFDerivAt (fun m : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f m.1 m.2.1 m.2.2)
      (fx.coprod (fz.coprod fu)) p₀ := hpi_mk fun i ↦ by
    fin_cases i
    · have h0 : (ContinuousLinearMap.proj (0 : Fin 2)).comp (fx.coprod (fz.coprod fu)) = Lx1 :=
        ContinuousLinearMap.ext fun ⟨x, z, u⟩ ↦ by simp [fx, fz, fu, px1, Lx1]
      exact h0 ▸ Lx1.hasFDerivAt
    · have hpt0 : (Lx0 - Lz0) p₀ = 0 := by simp [p₀, Lx0, Lz0, px0, p0]
      have hsub := (hpt0.symm ▸ hsin0).comp_hasFDerivAt p₀ (Lx0 - Lz0).hasFDerivAt
      have h1 : (ContinuousLinearMap.proj (1 : Fin 2)).comp (fx.coprod (fz.coprod fu)) =
          Lu0 - (1 : ℝ) • (Lx0 - Lz0) - Lx1 :=
        ContinuousLinearMap.ext fun ⟨x, z, u⟩ ↦ by
          simp [fx, fz, fu, px0, px1, p0, Lx0, Lx1, Lz0, Lu0]; ring
      exact h1 ▸ (Lu0.hasFDerivAt.sub hsub).sub Lx1.hasFDerivAt
  have hg : HasFDerivAt (fun m : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ g m.1 m.2.1 m.2.2)
      (gx.coprod ((gz : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)).coprod gu)) p₀ := hpi_mk fun i ↦ by
    fin_cases i
    have hpt0 : Lx0 p₀ = 0 := by simp [p₀, Lx0, px0]
    have h0 : (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (gx.coprod ((gz : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)).coprod gu)) =
        (2 : ℝ) • Lz0 - (1 : ℝ) • Lx0 :=
      ContinuousLinearMap.ext fun ⟨x, z, u⟩ ↦ by simp [gx, gz, gu, px0, p0, Lx0, Lz0]; ring
    exact h0 ▸ ((2 : ℝ) • Lz0).hasFDerivAt.sub ((hpt0.symm ▸ hsin0).comp_hasFDerivAt p₀
      Lx0.hasFDerivAt)
  have hh : HasFDerivAt (fun m : (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ h m.1 m.2.1 m.2.2)
      (hx.coprod (hz.coprod (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)))) p₀ := hpi_mk fun i ↦ by
    fin_cases i
    have hpt0 : Lz0 p₀ = 0 := by simp [p₀, Lz0, p0]
    have h0 : (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (hx.coprod (hz.coprod (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)))) = (1 : ℝ) • Lz0 :=
      ContinuousLinearMap.ext fun ⟨x, z, u⟩ ↦ by simp [hx, hz, p0, Lz0]
    exact h0 ▸ (hpt0.symm ▸ hsin0).comp_hasFDerivAt p₀ Lz0.hasFDerivAt
  let Lx : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0]
  let Lz : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi ![(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ]
  let Lu : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ]
  let x_ε : ℝ → Fin 2 → ℝ := Lx
  let z_ε : ℝ → Fin 1 → ℝ := fun ε ↦ Lz (Real.sin ε)
  let u_ε : ℝ → Fin 1 → ℝ := Lu
  let xdot_ε : ℝ → Fin 2 → ℝ := fun ε ↦ f (x_ε ε) (z_ε ε) (u_ε ε)
  let y_ε : ℝ → Fin 1 → ℝ := fun ε ↦ h (x_ε ε) (z_ε ε) (u_ε ε)
  let dx : Fin 2 → ℝ := Lx 1
  let dz : Fin 1 → ℝ := Lz 1
  let du : Fin 1 → ℝ := Lu 1
  let ddx : Fin 2 → ℝ := fx dx + fz dz + fu du
  let dy : Fin 1 → ℝ := hx dx + hz dz + (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) du
  have hx₀ : x_ε 0 = 0 := by ext i; fin_cases i <;> simp [x_ε, Lx]
  have hz₀ : z_ε 0 = 0 := by ext i; fin_cases i; simp [z_ε, Lz]
  have hu₀ : u_ε 0 = 0 := by ext i; fin_cases i; simp [u_ε, Lu]
  have hdx : HasDerivAt x_ε dx 0 := Lx.hasFDerivAt.hasDerivAt
  have hdz : HasDerivAt z_ε dz 0 := hasFDerivAt_comp_hasDerivAt_tvs Lz.hasFDerivAt hsin0
  have hdu : HasDerivAt u_ε du 0 := Lu.hasFDerivAt.hasDerivAt
  have htriple : HasDerivAt (fun ε ↦ (x_ε ε, z_ε ε, u_ε ε)) (dx, dz, du) 0 :=
    hasDerivAt_prodMk_tvs hdx (hasDerivAt_prodMk_tvs hdz hdu)
  have hpt : (x_ε 0, z_ε 0, u_ε 0) = p₀ := by rw [hx₀, hz₀, hu₀]
  have hddx : HasDerivAt xdot_ε ddx 0 := hasDerivAt_coprod_triple (hpt.symm ▸ hf) htriple
  have hdy : HasDerivAt y_ε dy 0 := hasDerivAt_coprod_triple (hpt.symm ▸ hh) htriple
  have hfeed : hz.comp ((gz.symm : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)).comp gu) = 0 := by
    ext v i; simp [gu]
  have halg : ∀ ε, g (x_ε ε) (z_ε ε) (u_ε ε) = 0 := fun ε ↦ by
    ext i; fin_cases i; simp [g, x_ε, z_ε, Lx, Lz]
  obtain ⟨_, hddx_mat, hdy_mat⟩ := dae_operating_point_linearization_matrix
    hf hg hh hfeed hx₀ hz₀ hu₀ hdx hdz hdu hddx hdy (fun _ ↦ rfl) halg (fun _ ↦ rfl)
  have hnonlin : ∃ x₁ x₂ : Fin 2 → ℝ, f (x₁ + x₂) 0 0 ≠ f x₁ 0 0 + f x₂ 0 0 := by
    refine ⟨![Real.pi / 2, 0], ![Real.pi / 2, 0], fun heq ↦ ?_⟩
    have h1 := congrFun heq 1
    simp [f, add_halves] at h1
    linarith
  have hgz_symm (w : Fin 1 → ℝ) : gz.symm w = (1 / 2 : ℝ) • w := rfl
  have hA_ne : (daeLinearizedPlant fx fz fu gx gz gu hx hz).stateMat ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrArg (fun M ↦ M *ᵥ dx) h0) 1
    simp [daeLinearizedPlant_stateMat_mulVec, hgz_symm, fx, fz, gx, px0, px1, p0, dx, Lx] at hv
    norm_num at hv
  have hB_ne : (daeLinearizedPlant fx fz fu gx gz gu hx hz).inputMat ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrArg (fun M ↦ M *ᵥ du) h0) 1
    simp [daeLinearizedPlant_inputMat_mulVec, fu, fz, gz, gu, p0, du, Lu] at hv
  have hC_ne : (daeLinearizedPlant fx fz fu gx gz gu hx hz).outputMat ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrArg (fun M ↦ M *ᵥ dx) h0) 0
    simp [daeLinearizedPlant_outputMat_mulVec, hgz_symm, hx, hz, gx, px0, dx, Lx] at hv
  refine ⟨f, g, h, 0, 0, 0, fx, fz, fu, gx, hx, gz, gu, hz, x_ε, xdot_ε, z_ε, u_ε, y_ε,
    dx, ddx, dz, du, dy, ?_, ?_, ?_, hnonlin, hf, hg, hh, hfeed, hx₀, hz₀, hu₀,
    hdx, hdz, hdu, hddx, hdy, fun _ ↦ rfl, halg, fun _ ↦ rfl,
    hA_ne, hB_ne, hC_ne, hddx_mat, hdy_mat⟩
  · ext i; fin_cases i <;> simp [f]
  · ext i; fin_cases i; simp [g]
  · ext i; fin_cases i; simp [h]

end NonlinearDAEWitness

end Papers.arxiv_2504_04023

end
