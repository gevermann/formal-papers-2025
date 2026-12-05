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

public import Papers.arxiv_2508_07222.DirectSensitivity
public import Papers.arxiv_2508_07222.Optimality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Two-Bar 1-DOF Mechanics, Static Convexity, KKT Equivalence, and ESL Collapse

Formalization under standard Lean axioms of the two-bar 1-DOF structural model (Section 5.1),
compliance objective sensitivity (Appendix A.2), feasible polygon geometry, universal LICQ,
convexity of the
static ESL and F-ESL sub-problems, F-ESL KKT equivalence, and exact closed-form ESL collapse to
$(0.85, 0.1)$ from Mordechay Buzaglo and Nicolò Pollini, *First-order equivalent static loads for
dynamic response structural optimization* (`arXiv:2508.07222v1`,
`manuscript.tex`). See `TwoBarSeparation` for the concrete
single-step and multi-step KKT separation and dynamic non-convexity counterexamples.

## Main declarations

- **Constants & 1-DOF two-bar mechanics**:
  `Papers.arxiv_2508_07222.twoBarLength₁`,
  `Papers.arxiv_2508_07222.twoBarLength₁_def`,
  `Papers.arxiv_2508_07222.twoBarLength₂`,
  `Papers.arxiv_2508_07222.twoBarLength₂_def`,
  `Papers.arxiv_2508_07222.twoBarVMax`,
  `Papers.arxiv_2508_07222.twoBarXMin`,
  `Papers.arxiv_2508_07222.twoBarXMax`,
  `Papers.arxiv_2508_07222.twoBarDamping`,
  `Papers.arxiv_2508_07222.twoBarLoadAmp`,
  `Papers.arxiv_2508_07222.twoBarFreq`,
  `Papers.arxiv_2508_07222.twoBarDt`,
  `Papers.arxiv_2508_07222.twoBarInitDesign`,
  `Papers.arxiv_2508_07222.twoBarOptDesign`,
  `Papers.arxiv_2508_07222.twoBarEslDesign`,
  `Papers.arxiv_2508_07222.twoBarEslDesign_ne_twoBarOptDesign`,
  `Papers.arxiv_2508_07222.twoBarEslDesign_ne_twoBarInitDesign`,
  `Papers.arxiv_2508_07222.twoBarStiffness`,
  `Papers.arxiv_2508_07222.twoBarMass`,
  `Papers.arxiv_2508_07222.twoBarStiffnessMat`,
  `Papers.arxiv_2508_07222.twoBarMassMat`,
  `Papers.arxiv_2508_07222.twoBarDampingMat`,
  `Papers.arxiv_2508_07222.twoBarLoad`,
  `Papers.arxiv_2508_07222.twoBarNewmarkDispl`,
  `Papers.arxiv_2508_07222.twoBarNewmarkVel`,
  `Papers.arxiv_2508_07222.twoBarNewmarkAccel`,
  `Papers.arxiv_2508_07222.contDiffAt_twoBarNewmarkDispl`,
  `Papers.arxiv_2508_07222.differentiableAt_twoBarNewmarkDispl`,
  `Papers.arxiv_2508_07222.isDynamicEquilibrium_twoBarNewmark`.
- **Programs & Appendix A.2 sensitivity**:
  `Papers.arxiv_2508_07222.twoBarVolumeCon`,
  `Papers.arxiv_2508_07222.twoBarComplianceObj`,
  `Papers.arxiv_2508_07222.TwoBarWindow`,
  `Papers.arxiv_2508_07222.twoBarDynProgram`,
  `Papers.arxiv_2508_07222.twoBarEslProgram`,
  `Papers.arxiv_2508_07222.twoBarFeslProgram`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_twoBarStepCompliance`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_twoBarComplianceObj`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_twoBarDynProgram_obj`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_twoBarEslProgram_obj`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_twoBarFeslProgram_obj`.
- **Feasible polygon, universal LICQ, static convexity, KKT equivalence & ESL collapse**:
  `Papers.arxiv_2508_07222.twoBarFeasibleSet`,
  `Papers.arxiv_2508_07222.convex_twoBarFeasibleSet`,
  `Papers.arxiv_2508_07222.isCompact_twoBarFeasibleSet`,
  `Papers.arxiv_2508_07222.hasLICQ_twoBarDynProgram`,
  `Papers.arxiv_2508_07222.hasLICQ_twoBarEslProgram`,
  `Papers.arxiv_2508_07222.hasLICQ_twoBarFeslProgram`,
  `Papers.arxiv_2508_07222.convexOn_twoBarEslProgram`,
  `Papers.arxiv_2508_07222.convexOn_twoBarFeslProgram`,
  `Papers.arxiv_2508_07222.isMinOn_twoBarEslProgram_of_isKKTPoint`,
  `Papers.arxiv_2508_07222.isMinOn_twoBarFeslProgram_of_isKKTPoint`,
  `Papers.arxiv_2508_07222.twoBarFeslProgram_isKKTPoint_iff`,
  `Papers.arxiv_2508_07222.existsUnique_twoBarDynKKT_of_isLocalMinOn_fesl`,
  `Papers.arxiv_2508_07222.twoBarEslProgram_strictMin_twoBarEslDesign`,
  `Papers.arxiv_2508_07222.isMinOn_twoBarEslProgram_twoBarEslDesign`,
  `Papers.arxiv_2508_07222.twoBarEslStep`,
  `Papers.arxiv_2508_07222.twoBarEslStep_def`,
  `Papers.arxiv_2508_07222.twoBarEslStep_apply`,
  `Papers.arxiv_2508_07222.twoBarEslStep_spec`,
  `Papers.arxiv_2508_07222.twoBarEsl_outerIterSeq_collapse`,
  `Papers.arxiv_2508_07222.twoBarEsl_outerIterSeq_collapse_from_init`,
  `Papers.arxiv_2508_07222.twoBarEslStep_outerIterSeq_collapse_from_init`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2508.07222v1`):

- `\label{subsec:studycasedes}`, `\label{eq:dynoptform_example1}` ($(\mathcal{P}^1_D)$):
  `twoBarVolumeCon`, `twoBarComplianceObj`, `TwoBarWindow`, `twoBarDynProgram`,
  `twoBarFeasibleSet`.
- `\label{eq:stiff_example1}`, `\label{eq:mass_example1}`: `twoBarStiffness`, `twoBarMass`,
  `twoBarStiffnessMat`, `twoBarMassMat`, `twoBarDampingMat`.
- `\label{eq:statoptform_example1}` ($(\mathcal{P}^1_{S,W})$): `twoBarEslProgram`,
  `twoBarFeslProgram`, `convexOn_twoBarEslProgram`, `convexOn_twoBarFeslProgram`,
  `twoBarEslProgram_strictMin_twoBarEslDesign`, `twoBarFeslProgram_isKKTPoint_iff`,
  `twoBarEslStep`, `twoBarEslStep_spec`, `twoBarEsl_outerIterSeq_collapse`,
  `twoBarEsl_outerIterSeq_collapse_from_init`.
- `\label{subsec:compobjsen_andx}`, `\label{eq:objsen_example1}`:
  `vecPartialDeriv_twoBarStepCompliance`, `vecPartialDeriv_twoBarComplianceObj`,
  `vecPartialDeriv_twoBarDynProgram_obj`, `vecPartialDeriv_twoBarEslProgram_obj`,
  `vecPartialDeriv_twoBarFeslProgram_obj`.

## Formalization notes

In Section 5.1 (`\label{subsec:studycasedes}`, line 482 of `arXiv:2508.07222v1`), the text states
that both the dynamic response optimization problem and its static sub-problems are convex. While
the ESL and F-ESL static sub-problems $(\mathcal{P}^1_{S,W})$ are indeed convex on the feasible
polygon (`convexOn_twoBarEslProgram`, `convexOn_twoBarFeslProgram`), the reduced dynamic
compliance objective of $(\mathcal{P}^1_D)$ is non-convex on the feasible polygon (proved in
`TwoBarSeparation`).
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix Set
open scoped Topology BigOperators ContDiff

noncomputable section

/-! ### 1. Two-Bar Parameters, 1-DOF Mechanics, and Newmark-$\beta$ Rollout -/

section Mechanics

private lemma contDiff_twoBarCoord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma hasFDerivAt_twoBarAffine (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0 + b * y 1 + c)
      (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul a |>.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul b)).add_const c

/-- Length $l_1 = 1$ of bar 1 in Section 5.1. -/
def twoBarLength₁ : ℝ := 1
theorem twoBarLength₁_def : twoBarLength₁ = 1 := by rfl
/-- Length $l_2 = 3/2$ of bar 2 in Section 5.1. -/
def twoBarLength₂ : ℝ := 3 / 2
theorem twoBarLength₂_def : twoBarLength₂ = 3 / 2 := by rfl
/-- Maximum allowable volume $V_{\max} = 1$ in Section 5.1. -/
def twoBarVMax : ℝ := 1
theorem twoBarVMax_def : twoBarVMax = 1 := by rfl
/-- Lower design variable bound $x_i^{\min} = 0.1$ in Section 5.1. -/
def twoBarXMin : ℝ := 1 / 10
theorem twoBarXMin_def : twoBarXMin = 1 / 10 := by rfl
/-- Upper design variable bound $x_i^{\max} = 1$ in Section 5.1. -/
def twoBarXMax : ℝ := 1
theorem twoBarXMax_def : twoBarXMax = 1 := by rfl
/-- Constant viscous damping $c = 0.1$ at the free DOF in Section 5.1. -/
def twoBarDamping : ℝ := 1 / 10
theorem twoBarDamping_def : twoBarDamping = 1 / 10 := by rfl
/-- Sinusoidal load amplitude $r_0 = 1$ in Section 5.1. -/
def twoBarLoadAmp : ℝ := 1
theorem twoBarLoadAmp_def : twoBarLoadAmp = 1 := by rfl
/-- Sinusoidal excitation frequency $\omega = \pi / 2$ in Section 5.1. -/
def twoBarFreq : ℝ := Real.pi / 2
theorem twoBarFreq_def : twoBarFreq = Real.pi / 2 := by rfl
/-- Integration time step $\Delta t = 0.2$ in Section 5.1. -/
def twoBarDt : ℝ := 1 / 5
theorem twoBarDt_def : twoBarDt = 1 / 5 := by rfl
@[simp] theorem twoBarDt_pos : 0 < twoBarDt := by norm_num [twoBarDt_def]

/-- Initial feasible design $\mathbf{x}^0 = (0.2, 0.2)$ in Section 5.1. -/
def twoBarInitDesign : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 1 / 5]
theorem twoBarInitDesign_def : twoBarInitDesign = WithLp.toLp 2 ![1 / 5, 1 / 5] := by rfl
@[simp, grind =] theorem twoBarInitDesign_apply_zero : twoBarInitDesign 0 = 1 / 5 := by rfl
@[simp, grind =] theorem twoBarInitDesign_apply_one : twoBarInitDesign 1 = 1 / 5 := by rfl
/-- Dynamic optimal design $\mathbf{x}^*_{\mathrm{opt}} = (0.1, 0.6)$ in Section 5.1. -/
def twoBarOptDesign : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 3 / 5]
theorem twoBarOptDesign_def : twoBarOptDesign = WithLp.toLp 2 ![1 / 10, 3 / 5] := by rfl
@[simp, grind =] theorem twoBarOptDesign_apply_zero : twoBarOptDesign 0 = 1 / 10 := by rfl
@[simp, grind =] theorem twoBarOptDesign_apply_one : twoBarOptDesign 1 = 3 / 5 := by rfl
/-- Zeroth-order ESL stationary design $\mathbf{x}^*_{\mathrm{ESL}} = (0.85, 0.1)$ in Section 5.1.
-/
def twoBarEslDesign : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![17 / 20, 1 / 10]
theorem twoBarEslDesign_def : twoBarEslDesign = WithLp.toLp 2 ![17 / 20, 1 / 10] := by rfl
@[simp, grind =] theorem twoBarEslDesign_apply_zero : twoBarEslDesign 0 = 17 / 20 := by rfl
@[simp, grind =] theorem twoBarEslDesign_apply_one : twoBarEslDesign 1 = 1 / 10 := by rfl

/-- Distinctness of `twoBarEslDesign` and `twoBarOptDesign`. -/
theorem twoBarEslDesign_ne_twoBarOptDesign : twoBarEslDesign ≠ twoBarOptDesign := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [twoBarEslDesign_apply_zero, twoBarOptDesign_apply_zero] at h0
  norm_num at h0

/-- Distinctness of `twoBarEslDesign` and `twoBarInitDesign`. -/
theorem twoBarEslDesign_ne_twoBarInitDesign : twoBarEslDesign ≠ twoBarInitDesign := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [twoBarEslDesign_apply_zero, twoBarInitDesign_apply_zero] at h0
  norm_num at h0

/-- Equivalent 1-DOF stiffness $k(\mathbf{x}) = x_1 + \frac{2}{3} x_2$. -/
def twoBarStiffness (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 + (2 / 3) * x 1
theorem twoBarStiffness_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarStiffness x = x 0 + (2 / 3) * x 1 := by rfl
/-- Strict positivity of `twoBarStiffness x` when `0 < x 0` and `0 < x 1`. -/
theorem twoBarStiffness_pos {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    0 < twoBarStiffness x := by rw [twoBarStiffness_def]; positivity
/-- Smoothness of `twoBarStiffness` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_twoBarStiffness : ContDiff ℝ ⊤ twoBarStiffness := by
  rw [show twoBarStiffness = fun x ↦ x 0 + (2 / 3) * x 1 from funext twoBarStiffness_def]
  simpa only [smul_eq_mul] using
    (contDiff_twoBarCoord 0).add ((contDiff_twoBarCoord 1).const_smul (2 / 3 : ℝ))
/-- Fréchet derivative of `twoBarStiffness`. -/
theorem fderiv_twoBarStiffness (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ twoBarStiffness x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (2 / 3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  rw [show twoBarStiffness = fun y ↦ 1 * y 0 + (2 / 3) * y 1 + 0 from
    funext fun y ↦ by rw [twoBarStiffness_def]; ring]
  simpa using (hasFDerivAt_twoBarAffine 1 (2 / 3) 0 x).fderiv
/-- Partial derivative of `twoBarStiffness` with respect to $x_1$ equals `1`. -/
@[grind =] theorem vecPartialDeriv_twoBarStiffness_zero (x : EuclideanSpace ℝ (Fin 2)) :
    vecPartialDeriv twoBarStiffness x 0 = 1 := by
  rw [vecPartialDeriv_apply, fderiv_twoBarStiffness]; simp [EuclideanSpace.proj]
/-- Partial derivative of `twoBarStiffness` with respect to $x_2$ equals `2 / 3`. -/
@[grind =] theorem vecPartialDeriv_twoBarStiffness_one (x : EuclideanSpace ℝ (Fin 2)) :
    vecPartialDeriv twoBarStiffness x 1 = 2 / 3 := by
  rw [vecPartialDeriv_apply, fderiv_twoBarStiffness]; simp [EuclideanSpace.proj]

/-- Equivalent 1-DOF lumped mass $m(\mathbf{x}) = \frac{1}{2} x_1 + \frac{3}{4} x_2$. -/
def twoBarMass (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2) * x 0 + (3 / 4) * x 1
theorem twoBarMass_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarMass x = (1 / 2) * x 0 + (3 / 4) * x 1 := by rfl
/-- Strict positivity of `twoBarMass x` when `0 < x 0` and `0 < x 1`. -/
theorem twoBarMass_pos {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    0 < twoBarMass x := by rw [twoBarMass_def]; positivity
/-- Smoothness of `twoBarMass` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_twoBarMass : ContDiff ℝ ⊤ twoBarMass := by
  rw [show twoBarMass = fun x ↦ (1 / 2) * x 0 + (3 / 4) * x 1 from funext twoBarMass_def]
  simpa only [smul_eq_mul] using ((contDiff_twoBarCoord 0).const_smul (1 / 2 : ℝ)).add
    ((contDiff_twoBarCoord 1).const_smul (3 / 4 : ℝ))

/-- $1 \times 1$ stiffness matrix $\mathbf{K}(\mathbf{x})$ for the 1-DOF two-bar structure. -/
def twoBarStiffnessMat (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ twoBarStiffness x
theorem twoBarStiffnessMat_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarStiffnessMat x = Matrix.of fun _ _ ↦ twoBarStiffness x := by rfl
@[simp, grind =] theorem twoBarStiffnessMat_apply (x : EuclideanSpace ℝ (Fin 2)) (a b : Fin 1) :
    twoBarStiffnessMat x a b = twoBarStiffness x := by rfl
/-- $1 \times 1$ mass matrix $\mathbf{M}(\mathbf{x})$ for the 1-DOF two-bar structure. -/
def twoBarMassMat (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ twoBarMass x
theorem twoBarMassMat_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarMassMat x = Matrix.of fun _ _ ↦ twoBarMass x := by rfl
@[simp, grind =] theorem twoBarMassMat_apply (x : EuclideanSpace ℝ (Fin 2)) (a b : Fin 1) :
    twoBarMassMat x a b = twoBarMass x := by rfl
/-- Constant $1 \times 1$ damping matrix $\mathbf{C}$ for the 1-DOF two-bar structure. -/
def twoBarDampingMat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ twoBarDamping
theorem twoBarDampingMat_def : twoBarDampingMat = Matrix.of fun _ _ ↦ twoBarDamping := by rfl
@[simp, grind =] theorem twoBarDampingMat_apply (a b : Fin 1) :
    twoBarDampingMat a b = twoBarDamping := by rfl

private lemma posDef_oneByOne {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
    Matrix.of_apply]
  have hsq : 0 < v 0 * v 0 := mul_self_pos.2 hv0; nlinarith

/-- Positive definiteness of `twoBarStiffnessMat x` for `0 < x 0` and `0 < x 1`. -/
theorem posDef_twoBarStiffnessMat {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    (twoBarStiffnessMat x).PosDef := posDef_oneByOne (twoBarStiffness_pos hx₀ hx₁)
/-- Invertibility (`IsUnit`) of `twoBarStiffnessMat x` for `0 < x 0` and `0 < x 1`. -/
theorem isUnit_twoBarStiffnessMat {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    IsUnit (twoBarStiffnessMat x) := (posDef_twoBarStiffnessMat hx₀ hx₁).isUnit
/-- Positive definiteness of `twoBarMassMat x` for `0 < x 0` and `0 < x 1`. -/
theorem posDef_twoBarMassMat {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    (twoBarMassMat x).PosDef := posDef_oneByOne (twoBarMass_pos hx₀ hx₁)
/-- Positive definiteness of `twoBarDampingMat`. -/
theorem posDef_twoBarDampingMat : twoBarDampingMat.PosDef :=
  posDef_oneByOne (by norm_num [twoBarDamping_def])
/-- Entrywise $C^\infty$ smoothness of `twoBarStiffnessMat`. -/
theorem isMatrixContDiffAt_twoBarStiffnessMat (x : EuclideanSpace ℝ (Fin 2)) :
    IsMatrixContDiffAt ⊤ twoBarStiffnessMat x :=
  (isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiff_twoBarStiffness.contDiffAt
/-- Entrywise $C^\infty$ smoothness of `twoBarMassMat`. -/
theorem isMatrixContDiffAt_twoBarMassMat (x : EuclideanSpace ℝ (Fin 2)) :
    IsMatrixContDiffAt ⊤ twoBarMassMat x :=
  (isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiff_twoBarMass.contDiffAt
/-- Entrywise $C^\infty$ smoothness of `twoBarDampingMat`. -/
theorem isMatrixContDiffAt_twoBarDampingMat (x : EuclideanSpace ℝ (Fin 2)) :
    IsMatrixContDiffAt ⊤ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ twoBarDampingMat) x :=
  (isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const

/-- Sinusoidal excitation force $r(t_k) = r_0 \sin(\omega k \Delta t)$. -/
def twoBarLoad (dt : ℝ) (k : ℕ) : Fin 1 → ℝ :=
  fun _ ↦ twoBarLoadAmp * Real.sin (twoBarFreq * (k * dt))
theorem twoBarLoad_def (dt : ℝ) (k : ℕ) :
    twoBarLoad dt k = fun _ ↦ twoBarLoadAmp * Real.sin (twoBarFreq * (k * dt)) := by rfl
@[simp, grind =] theorem twoBarLoad_apply (dt : ℝ) (k : ℕ) (i : Fin 1) :
    twoBarLoad dt k i = twoBarLoadAmp * Real.sin (twoBarFreq * (k * dt)) := by rfl
@[simp] theorem twoBarLoad_zero (dt : ℝ) : twoBarLoad dt 0 = 0 := by
  ext i; simp [twoBarLoad_apply]

/-- Average-acceleration Newmark-$\beta$ displacement trajectory $u_k(\mathbf{x})$. -/
def twoBarNewmarkDispl (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  newmarkDispl (averageAccelerationScheme dt) twoBarMassMat (fun _ ↦ twoBarDampingMat)
    twoBarStiffnessMat (fun m _ ↦ twoBarLoad dt m) 0 k x
/-- Average-acceleration Newmark-$\beta$ velocity trajectory $\dot{u}_k(\mathbf{x})$. -/
def twoBarNewmarkVel (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  newmarkVel (averageAccelerationScheme dt) twoBarMassMat (fun _ ↦ twoBarDampingMat)
    twoBarStiffnessMat (fun m _ ↦ twoBarLoad dt m) 0 k x
/-- Average-acceleration Newmark-$\beta$ acceleration trajectory $\ddot{u}_k(\mathbf{x})$. -/
def twoBarNewmarkAccel (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  newmarkAccel (averageAccelerationScheme dt) twoBarMassMat (fun _ ↦ twoBarDampingMat)
    twoBarStiffnessMat (fun m _ ↦ twoBarLoad dt m) 0 k x
theorem twoBarNewmarkDispl_def (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarNewmarkDispl dt k x = newmarkDispl (averageAccelerationScheme dt) twoBarMassMat
      (fun _ ↦ twoBarDampingMat) twoBarStiffnessMat (fun m _ ↦ twoBarLoad dt m) 0 k x := by rfl
theorem twoBarNewmarkVel_def (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarNewmarkVel dt k x = newmarkVel (averageAccelerationScheme dt) twoBarMassMat
      (fun _ ↦ twoBarDampingMat) twoBarStiffnessMat (fun m _ ↦ twoBarLoad dt m) 0 k x := by rfl
theorem twoBarNewmarkAccel_def (dt : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarNewmarkAccel dt k x = newmarkAccel (averageAccelerationScheme dt) twoBarMassMat
      (fun _ ↦ twoBarDampingMat) twoBarStiffnessMat (fun m _ ↦ twoBarLoad dt m) 0 k x := by rfl
@[simp] theorem twoBarNewmarkDispl_zero (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarNewmarkDispl dt 0 x = 0 := newmarkDispl_zero _ _ _ _ _ _ _
@[simp] theorem twoBarNewmarkVel_zero (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarNewmarkVel dt 0 x = 0 := newmarkVel_zero _ _ _ _ _ _ _
@[simp] theorem twoBarNewmarkAccel_zero (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarNewmarkAccel dt 0 x = 0 := newmarkAccel_zero _ _ _ _ _ _ _

/-- $C^\infty$ regularity of `twoBarNewmarkDispl dt k` when `0 < dt` and `0 < x 0 ∧ 0 < x 1`. -/
theorem contDiffAt_twoBarNewmarkDispl {dt : ℝ} (hdt : 0 < dt) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    ContDiffAt ℝ ⊤ (twoBarNewmarkDispl dt k) x := by
  have hadm := GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt
  have hunit := (averageAccelerationScheme dt).isUnit_accelEffectiveMatrix hadm
    (posDef_twoBarMassMat hx₀ hx₁) posDef_twoBarDampingMat.posSemidef
    (posDef_twoBarStiffnessMat hx₀ hx₁).posSemidef
  exact (contDiffAt_newmarkRollout (averageAccelerationScheme dt)
    (isMatrixContDiffAt_twoBarMassMat x) (isMatrixContDiffAt_twoBarDampingMat x)
    (isMatrixContDiffAt_twoBarStiffnessMat x) (fun _ ↦ contDiffAt_const) contDiffAt_const
    hunit k).1

/-- Fréchet differentiability of `twoBarNewmarkDispl dt k` when `0 < dt` and `0 < x 0 ∧ 0 < x 1`.
-/
theorem differentiableAt_twoBarNewmarkDispl {dt : ℝ} (hdt : 0 < dt) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    DifferentiableAt ℝ (twoBarNewmarkDispl dt k) x :=
  (contDiffAt_twoBarNewmarkDispl hdt k hx₀ hx₁).differentiableAt (by simp)

/-- Step-wise dynamic equilibrium of the two-bar Newmark rollout at every step `k + 1`. -/
theorem isDynamicEquilibrium_twoBarNewmark {dt : ℝ} (hdt : 0 < dt) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    IsDynamicEquilibrium (twoBarMassMat x) twoBarDampingMat (twoBarStiffnessMat x)
      (twoBarNewmarkDispl dt (k + 1) x) (twoBarNewmarkVel dt (k + 1) x)
      (twoBarNewmarkAccel dt (k + 1) x) (twoBarLoad dt (k + 1)) :=
  isDynamicEquilibrium_newmarkRollout_succ_of_isAdmissible
    (GeneralizedAlphaScheme.isNewmark_averageAccelerationScheme dt)
    (GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt)
    twoBarMassMat (fun _ ↦ twoBarDampingMat) twoBarStiffnessMat (fun m _ ↦ twoBarLoad dt m) 0 k
    (posDef_twoBarMassMat hx₀ hx₁) posDef_twoBarDampingMat.posSemidef
    (posDef_twoBarStiffnessMat hx₀ hx₁).posSemidef

end Mechanics

/-! ### 2. Compliance Objective, Volume Constraint, Time Window, and Optimization Programs -/

section Programs

/-- Normalized volume constraint $g(\mathbf{x}) = \frac{x_1 l_1}{V_{\max}} +
\frac{x_2 l_2}{V_{\max}} - 1$. -/
def twoBarVolumeCon (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * twoBarLength₁ / twoBarVMax + x 1 * twoBarLength₂ / twoBarVMax - 1
theorem twoBarVolumeCon_def (x : EuclideanSpace ℝ (Fin 2)) : twoBarVolumeCon x =
    x 0 * twoBarLength₁ / twoBarVMax + x 1 * twoBarLength₂ / twoBarVMax - 1 := by rfl
/-- Simplified arithmetic form $g(\mathbf{x}) = x_1 + \frac{3}{2} x_2 - 1$. -/
theorem twoBarVolumeCon_eq (x : EuclideanSpace ℝ (Fin 2)) :
    twoBarVolumeCon x = x 0 + (3 / 2) * x 1 - 1 := by
  rw [twoBarVolumeCon_def, twoBarLength₁_def, twoBarLength₂_def, twoBarVMax_def]; ring
/-- Smoothness of `twoBarVolumeCon` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_twoBarVolumeCon : ContDiff ℝ ⊤ twoBarVolumeCon := by
  rw [show twoBarVolumeCon = fun x ↦ x 0 + (3 / 2) * x 1 - 1 from funext twoBarVolumeCon_eq]
  simpa only [smul_eq_mul] using
    ((contDiff_twoBarCoord 0).add ((contDiff_twoBarCoord 1).const_smul (3 / 2 : ℝ))).sub
      contDiff_const
/-- Fréchet derivative of `twoBarVolumeCon`. -/
theorem fderiv_twoBarVolumeCon (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ twoBarVolumeCon x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (3 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  rw [show twoBarVolumeCon = fun y ↦ 1 * y 0 + (3 / 2) * y 1 + (-1) from
    funext fun y ↦ by rw [twoBarVolumeCon_eq]; ring]
  simpa using (hasFDerivAt_twoBarAffine 1 (3 / 2) (-1) x).fderiv

/-- Discrete-time structural compliance objective
$f_c(\mathbf{x}, u) = \Delta t \sum_{k} k(\mathbf{x}) u_k^2$. -/
def twoBarComplianceObj (dt : ℝ) {κ : Type*} [Fintype κ] (x : EuclideanSpace ℝ (Fin 2))
    (u : κ → Fin 1 → ℝ) : ℝ := dt * ∑ k : κ, twoBarStiffness x * (u k 0) ^ 2
theorem twoBarComplianceObj_def (dt : ℝ) {κ : Type*} [Fintype κ] (x : EuclideanSpace ℝ (Fin 2))
    (u : κ → Fin 1 → ℝ) :
    twoBarComplianceObj dt x u = dt * ∑ k : κ, twoBarStiffness x * (u k 0) ^ 2 := by rfl

/-- Joint smoothness of `Function.uncurry (twoBarComplianceObj dt)` in `(x, u)`. -/
theorem contDiff_twoBarComplianceObj (dt : ℝ) {κ : Type*} [Fintype κ] :
    ContDiff ℝ ⊤ (Function.uncurry (twoBarComplianceObj dt (κ := κ))) := by
  have hk : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × (κ → Fin 1 → ℝ) ↦
      twoBarStiffness p.1) := contDiff_twoBarStiffness.comp contDiff_fst
  have hu : ∀ k : κ, ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) × (κ → Fin 1 → ℝ) ↦ p.2 k 0) := fun k ↦
    contDiff_pi.1 (contDiff_pi.1 contDiff_snd k) 0
  rw [show Function.uncurry (twoBarComplianceObj dt (κ := κ)) =
      fun p ↦ dt * ∑ k : κ, twoBarStiffness p.1 * (p.2 k 0) ^ 2 from rfl]
  exact contDiff_const.mul (ContDiff.sum fun k _ ↦ hk.mul ((hu k).pow 2))

private lemma differentiableAt_twoBarComplianceObj (dt : ℝ) {κ : Type*} [Fintype κ]
    (p : EuclideanSpace ℝ (Fin 2) × (κ → Fin 1 → ℝ)) :
    DifferentiableAt ℝ (Function.uncurry (twoBarComplianceObj dt (κ := κ))) p :=
  (contDiff_twoBarComplianceObj dt).differentiable (by simp) p

/-- Discrete time window $\{k \in \{0, \dots, n_t\} \mid s_t \le k\}$ for the compliance sum. -/
abbrev TwoBarWindow (s_t n_t : ℕ) : Type := {k : Fin (n_t + 1) // s_t ≤ k.1}

/-- Dynamic response optimization problem $(\mathcal{P}^1_D)$.
-/
def twoBarDynProgram (dt : ℝ) (s_t n_t : ℕ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Unit ⊕ (Fin 2 ⊕ Fin 2)) :=
  dynResponseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
    (fun _ x _ ↦ twoBarVolumeCon x) (fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1)
theorem twoBarDynProgram_def (dt : ℝ) (s_t n_t : ℕ) :
    twoBarDynProgram dt s_t n_t = dynResponseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax)
      (twoBarComplianceObj dt) (fun _ x _ ↦ twoBarVolumeCon x)
      (fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1) := by rfl

attribute [irreducible] twoBarDynProgram

/-- Zeroth-order ESL static optimization sub-problem $(\mathcal{P}^1_{S,W})$ anchored at `xW`. -/
def twoBarEslProgram (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 2)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Unit ⊕ (Fin 2 ⊕ Fin 2)) :=
  eslSubproblemProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
    (fun _ x _ ↦ twoBarVolumeCon x) twoBarStiffnessMat
    (fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1) xW
theorem twoBarEslProgram_def (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 2)) :
    twoBarEslProgram dt s_t n_t xW = eslSubproblemProgram (fun _ ↦ twoBarXMin)
      (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt) (fun _ x _ ↦ twoBarVolumeCon x)
      twoBarStiffnessMat (fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1) xW := by
  rfl

/-- First-order F-ESL static optimization sub-problem $(\mathcal{P}^1_{S,W})$ anchored at `xW`. -/
def twoBarFeslProgram (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 2)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Unit ⊕ (Fin 2 ⊕ Fin 2)) :=
  feslSubproblemProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
    (fun _ x _ ↦ twoBarVolumeCon x) twoBarStiffnessMat
    (fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1) xW
theorem twoBarFeslProgram_def (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 2)) :
    twoBarFeslProgram dt s_t n_t xW = feslSubproblemProgram (fun _ ↦ twoBarXMin)
      (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt) (fun _ x _ ↦ twoBarVolumeCon x)
      twoBarStiffnessMat (fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1) xW := by
  rfl

end Programs

/-! ### 3. Appendix A.2 Compliance Sensitivity -/

section Sensitivity

/-- Step-wise two-bar compliance sensitivity identity. -/
theorem vecPartialDeriv_twoBarStepCompliance {u : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    vecPartialDeriv (fun y ↦ twoBarStiffness y * (u y 0) ^ 2) x i =
      vecPartialDeriv twoBarStiffness x i * (u x 0) ^ 2 +
        2 * twoBarStiffness x * u x 0 * vecPartialDeriv (fun y ↦ u y 0) x i := by
  have hk : HasFDerivAt twoBarStiffness (fderiv ℝ twoBarStiffness x) x :=
    (contDiff_twoBarStiffness.differentiable (by simp) x).hasFDerivAt
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x := (differentiableAt_pi.1 hu) 0
  have hsq : HasFDerivAt (fun y ↦ (u y 0) ^ 2)
      ((2 * u x 0) • fderiv ℝ (fun y ↦ u y 0) x) x := by
    simpa [pow_one, mul_comm] using (hu0.hasFDerivAt.pow 2)
  have hval := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
    L (EuclideanSpace.single i 1)) (hk.fun_mul hsq).fderiv
  rw [vecPartialDeriv_apply, vecPartialDeriv_apply, vecPartialDeriv_apply, hval]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- General finite-window compliance sensitivity formula for `twoBarComplianceObj`. -/
theorem vecPartialDeriv_twoBarComplianceObj (dt : ℝ) {κ : Type*} [Fintype κ]
    {u : κ → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ k, DifferentiableAt ℝ (u k) x) (i : Fin 2) :
    vecPartialDeriv (fun y ↦ twoBarComplianceObj dt y (fun k ↦ u k y)) x i =
      dt * ∑ k : κ, (vecPartialDeriv twoBarStiffness x i * (u k x 0) ^ 2 +
        2 * twoBarStiffness x * u k x 0 * vecPartialDeriv (fun y ↦ u k y 0) x i) := by
  have hterm : ∀ k : κ, DifferentiableAt ℝ (fun y ↦ twoBarStiffness y * (u k y 0) ^ 2) x :=
    fun k ↦ (contDiff_twoBarStiffness.differentiable (by simp) x).mul
      (((differentiableAt_pi.1 (hu k)) 0).pow 2)
  rw [vecPartialDeriv_apply, show (fun y ↦ twoBarComplianceObj dt y (fun k ↦ u k y)) =
      fun y ↦ dt * ∑ k : κ, twoBarStiffness y * (u k y 0) ^ 2 from rfl,
    fderiv_const_mul (DifferentiableAt.fun_sum fun k _ ↦ hterm k), smul_apply, smul_eq_mul,
    fderiv_fun_sum (u := Finset.univ) (A := fun k y ↦ twoBarStiffness y * (u k y 0) ^ 2)
      fun k _ ↦ hterm k, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [← vecPartialDeriv_apply]
  exact congrArg (dt * ·) (Finset.sum_congr rfl fun k _ ↦
    vecPartialDeriv_twoBarStepCompliance (hu k) i)

/-- Sensitivity formula for the dynamic program objective `(twoBarDynProgram dt s_t n_t).obj`. -/
theorem vecPartialDeriv_twoBarDynProgram_obj {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) (i : Fin 2) :
    vecPartialDeriv (twoBarDynProgram dt s_t n_t).obj x i =
      dt * ∑ k : TwoBarWindow s_t n_t,
        (vecPartialDeriv twoBarStiffness x i * (twoBarNewmarkDispl dt k.1.1 x 0) ^ 2 +
          2 * twoBarStiffness x * twoBarNewmarkDispl dt k.1.1 x 0 *
            vecPartialDeriv (fun y ↦ twoBarNewmarkDispl dt k.1.1 y 0) x i) := by
  rw [show (twoBarDynProgram dt s_t n_t).obj = fun y ↦ twoBarComplianceObj dt y
      (fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1 y) from funext fun y ↦ by
      rw [twoBarDynProgram_def, dynResponseProgram_def, responseProgram_obj]]
  exact vecPartialDeriv_twoBarComplianceObj dt
    (u := fun k : TwoBarWindow s_t n_t ↦ twoBarNewmarkDispl dt k.1.1)
    (fun k ↦ differentiableAt_twoBarNewmarkDispl hdt k.1.1 hx₀ hx₁) i

/-- Sensitivity formula for the ESL sub-problem objective `(twoBarEslProgram dt s_t n_t xW).obj`.
-/
theorem vecPartialDeriv_twoBarEslProgram_obj (dt : ℝ) (s_t n_t : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1)
    (xW : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    vecPartialDeriv (twoBarEslProgram dt s_t n_t xW).obj x i =
      dt * ∑ k : TwoBarWindow s_t n_t,
        (vecPartialDeriv twoBarStiffness x i *
            (eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) x xW 0) ^ 2 +
          2 * twoBarStiffness x *
            eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) x xW 0 *
            vecPartialDeriv
              (fun y ↦ eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW 0) x i) := by
  rw [show (twoBarEslProgram dt s_t n_t xW).obj = fun y ↦ twoBarComplianceObj dt y
      (fun k : TwoBarWindow s_t n_t ↦
        eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW) from funext fun y ↦ by
      rw [twoBarEslProgram_def, eslSubproblemProgram_def, responseProgram_obj]]
  have hKinv := isMatrixDifferentiableAt_inv (isUnit_twoBarStiffnessMat hx₀ hx₁)
    ((isMatrixContDiffAt_twoBarStiffnessMat x).isMatrixDifferentiableAt (by simp))
  refine vecPartialDeriv_twoBarComplianceObj dt
    (u := fun k : TwoBarWindow s_t n_t ↦
      fun y ↦ eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW) (fun k ↦ ?_) i
  rw [show (fun y ↦ eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW) = fun y ↦
    (twoBarStiffnessMat y)⁻¹ *ᵥ eslLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) xW
    from funext fun y ↦ eslDispl_apply _ _ y xW]
  exact differentiableAt_mulVec hKinv (differentiableAt_const _)

/-- Sensitivity formula for the F-ESL sub-problem objective
`(twoBarFeslProgram dt s_t n_t xW).obj`. -/
theorem vecPartialDeriv_twoBarFeslProgram_obj (dt : ℝ) (s_t n_t : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1)
    (xW : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    vecPartialDeriv (twoBarFeslProgram dt s_t n_t xW).obj x i =
      dt * ∑ k : TwoBarWindow s_t n_t,
        (vecPartialDeriv twoBarStiffness x i *
            (feslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) x xW 0) ^ 2 +
          2 * twoBarStiffness x *
            feslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) x xW 0 *
            vecPartialDeriv
              (fun y ↦ feslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW 0) x i) := by
  rw [show (twoBarFeslProgram dt s_t n_t xW).obj = fun y ↦ twoBarComplianceObj dt y
      (fun k : TwoBarWindow s_t n_t ↦
        feslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW) from funext fun y ↦ by
      rw [twoBarFeslProgram_def, feslSubproblemProgram_def, responseProgram_obj]]
  exact vecPartialDeriv_twoBarComplianceObj dt
    (u := fun k : TwoBarWindow s_t n_t ↦
      fun y ↦ feslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW)
    (fun k ↦ differentiableAt_feslDispl_left _ (isUnit_twoBarStiffnessMat hx₀ hx₁)
      ((isMatrixContDiffAt_twoBarStiffnessMat x).isMatrixDifferentiableAt (by simp)) xW) i

end Sensitivity

/-! ### 4. Feasible Polygon, Universal LICQ, Static Convexity, KKT Equivalence, and ESL Collapse
-/

section PolygonAndSubproblems

/-- Feasible design polygon $\{x \in \mathbb{R}^2 \mid g(x) \le 0,\ 0.1 \le x_i \le 1\}$. -/
def twoBarFeasibleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | twoBarVolumeCon x ≤ 0 ∧ ∀ i, twoBarXMin ≤ x i ∧ x i ≤ twoBarXMax}
theorem twoBarFeasibleSet_def : twoBarFeasibleSet =
    {x | twoBarVolumeCon x ≤ 0 ∧ ∀ i, twoBarXMin ≤ x i ∧ x i ≤ twoBarXMax} := by rfl
@[simp] theorem mem_twoBarFeasibleSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoBarFeasibleSet ↔
      twoBarVolumeCon x ≤ 0 ∧ ∀ i, twoBarXMin ≤ x i ∧ x i ≤ twoBarXMax := by exact Iff.rfl

/-- Coordinate positivity on `twoBarFeasibleSet`. -/
theorem twoBarFeasibleSet_pos_coords {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ twoBarFeasibleSet) : 0 < x 0 ∧ 0 < x 1 := by
  rw [mem_twoBarFeasibleSet_iff] at hx
  have hmin : (0 : ℝ) < twoBarXMin := by norm_num [twoBarXMin_def]
  exact ⟨lt_of_lt_of_le hmin (hx.2 0).1, lt_of_lt_of_le hmin (hx.2 1).1⟩

private theorem responseProgram_twoBar_feasibleSet {dt : ℝ} {s_t n_t : ℕ}
    (resp : TwoBarWindow s_t n_t → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ)) :
    (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
      (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).feasibleSet = twoBarFeasibleSet := by
  ext x; rw [NonlinearProgram.mem_feasibleSet_iff, responseProgram_isFeasible_iff,
    mem_twoBarFeasibleSet_iff]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ h (), fun h _ ↦ h⟩

@[simp] theorem twoBarDynProgram_feasibleSet (dt : ℝ) (s_t n_t : ℕ) :
    (twoBarDynProgram dt s_t n_t).feasibleSet = twoBarFeasibleSet := by
  rw [twoBarDynProgram_def, dynResponseProgram_def]; exact responseProgram_twoBar_feasibleSet _
@[simp] theorem twoBarEslProgram_feasibleSet (dt : ℝ) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 2)) :
    (twoBarEslProgram dt s_t n_t xW).feasibleSet = twoBarFeasibleSet := by
  rw [twoBarEslProgram_def, eslSubproblemProgram_def]; exact responseProgram_twoBar_feasibleSet _
@[simp] theorem twoBarFeslProgram_feasibleSet (dt : ℝ) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 2)) :
    (twoBarFeslProgram dt s_t n_t xW).feasibleSet = twoBarFeasibleSet := by
  rw [twoBarFeslProgram_def, feslSubproblemProgram_def]; exact responseProgram_twoBar_feasibleSet _

/-- Feasibility of `twoBarInitDesign = (0.2, 0.2)`. -/
theorem twoBarInitDesign_mem_feasibleSet : twoBarInitDesign ∈ twoBarFeasibleSet := by
  rw [mem_twoBarFeasibleSet_iff, twoBarVolumeCon_eq]
  exact ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [twoBarXMin_def, twoBarXMax_def] <;> norm_num⟩
/-- Feasibility of `twoBarOptDesign = (0.1, 0.6)`. -/
theorem twoBarOptDesign_mem_feasibleSet : twoBarOptDesign ∈ twoBarFeasibleSet := by
  rw [mem_twoBarFeasibleSet_iff, twoBarVolumeCon_eq]
  exact ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [twoBarXMin_def, twoBarXMax_def] <;> norm_num⟩
/-- Feasibility of `twoBarEslDesign = (0.85, 0.1)`. -/
theorem twoBarEslDesign_mem_feasibleSet : twoBarEslDesign ∈ twoBarFeasibleSet := by
  rw [mem_twoBarFeasibleSet_iff, twoBarVolumeCon_eq]
  exact ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [twoBarXMin_def, twoBarXMax_def] <;> norm_num⟩

/-- Convexity of the feasible polygon `twoBarFeasibleSet`. -/
theorem convex_twoBarFeasibleSet : Convex ℝ twoBarFeasibleSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_twoBarFeasibleSet_iff] at hx hy ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [twoBarVolumeCon_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.1, hy.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx' := hx.2 i; have hy' := hy.2 i
    rw [twoBarXMin_def, twoBarXMax_def] at hx' hy' ⊢; exact ⟨by nlinarith, by nlinarith⟩

/-- Compactness of the feasible polygon `twoBarFeasibleSet`. -/
theorem isCompact_twoBarFeasibleSet : IsCompact twoBarFeasibleSet := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hbox : IsCompact (e '' Set.pi Set.univ fun _ ↦ Set.Icc twoBarXMin twoBarXMax) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
  have hsub : twoBarFeasibleSet ⊆ e '' Set.pi Set.univ fun _ ↦ Set.Icc twoBarXMin twoBarXMax :=
    fun x hx ↦ ⟨(EuclideanSpace.equiv (Fin 2) ℝ) x, fun i _ ↦ (mem_twoBarFeasibleSet_iff.1 hx).2 i,
      e.apply_symm_apply x⟩
  have hclosed_box : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
      ∀ i, twoBarXMin ≤ x i ∧ x i ≤ twoBarXMax} := by
    rw [show {x : EuclideanSpace ℝ (Fin 2) | ∀ i, twoBarXMin ≤ x i ∧ x i ≤ twoBarXMax} =
        ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | twoBarXMin ≤ x i ∧ x i ≤ twoBarXMax} from
      Set.ext fun x ↦ by simp]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact hbox.of_isClosed_subset (by rw [twoBarFeasibleSet_def]; exact
    (isClosed_Iic.preimage contDiff_twoBarVolumeCon.continuous).inter hclosed_box) hsub

private lemma fderiv_twoBarVolIneq (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -twoBarVolumeCon y) x =
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (3 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ -twoBarVolumeCon y) =
      fun y ↦ (-1) * y 0 + (-(3 / 2)) * y 1 + 1 from
      funext fun y ↦ by rw [twoBarVolumeCon_eq]; ring]
  rw [(hasFDerivAt_twoBarAffine (-1) (-(3 / 2)) 1 x).fderiv]
  ext v; simp [EuclideanSpace.proj]; ring

private theorem hasLICQ_responseProgram_twoBar {dt : ℝ} {s_t n_t : ℕ}
    (resp : TwoBarWindow s_t n_t → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ twoBarFeasibleSet) :
    (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
      (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).HasLICQ x := by
  let P := responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
    (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp
  rw [mem_twoBarFeasibleSet_iff, twoBarVolumeCon_eq] at hx
  rw [P.hasLICQ_iff_forall_sum_eq_zero x]
  intro μ lam hzero hsum
  have hx_lt_0 : x 0 < twoBarXMax := by
    linarith [hx.1, (hx.2 1).1, show twoBarXMin = 1 / 10 from rfl, show twoBarXMax = 1 from rfl]
  have hx_lt_1 : x 1 < twoBarXMax := by
    linarith [hx.1, (hx.2 0).1, show twoBarXMin = 1 / 10 from rfl, show twoBarXMax = 1 from rfl]
  have hc0 : lam (Sum.inr (Sum.inr 0)) = 0 := hzero _ (by
    rw [NonlinearProgram.mem_activeSet_iff, responseProgram_ineqCon_upper]
    exact sub_ne_zero.2 hx_lt_0.ne')
  have hc1 : lam (Sum.inr (Sum.inr 1)) = 0 := hzero _ (by
    rw [NonlinearProgram.mem_activeSet_iff, responseProgram_ineqCon_upper]
    exact sub_ne_zero.2 hx_lt_1.ne')
  have hd_vol : fderiv ℝ (P.ineqCon (Sum.inl ())) x =
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (3 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    rw [show P.ineqCon (Sum.inl ()) = fun y ↦ -twoBarVolumeCon y from
      funext fun y ↦ responseProgram_ineqCon_inl _ _ _ _ _ () y, fderiv_twoBarVolIneq]
  have hd_low : ∀ i : Fin 2,
      fderiv ℝ (P.ineqCon (Sum.inr (Sum.inl i))) x = EuclideanSpace.proj (𝕜 := ℝ) i := fun i ↦ by
    have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i - twoBarXMin)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x) |>.sub_const twoBarXMin
    rw [show P.ineqCon (Sum.inr (Sum.inl i)) = fun y ↦ y i - twoBarXMin from
      funext fun y ↦ responseProgram_ineqCon_lower _ _ _ _ _ i y, hpi.fderiv]
  simp only [Fintype.sum_empty, zero_add, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_unique, PUnit.default_eq_unit, hc0, hc1, zero_smul, add_zero,
    hd_vol, hd_low] at hsum
  have he0 := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
    L (EuclideanSpace.single 0 1)) hsum
  have he1 := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
    L (EuclideanSpace.single 1 1)) hsum
  simp only [add_apply, smul_apply, neg_apply, zero_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply] at he0 he1
  have hs00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have hs01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have hs10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have hs11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  rw [hs00, hs01] at he0; rw [hs10, hs11] at he1
  simp only [mul_one, mul_zero, add_zero, zero_add] at he0 he1
  change lam (Sum.inl ()) * -1 + lam (Sum.inr (Sum.inl 0)) = 0 at he0
  change lam (Sum.inl ()) * -(3 / 2) + lam (Sum.inr (Sum.inl 1)) = 0 at he1
  have ha : lam (Sum.inl ()) = 0 := by
    by_contra ha_ne
    have hact_vol : P.ineqCon (Sum.inl ()) x = 0 :=
      by_contra fun hn ↦ ha_ne (hzero _ (by rwa [NonlinearProgram.mem_activeSet_iff]))
    have hact_0 : P.ineqCon (Sum.inr (Sum.inl 0)) x = 0 := by
      by_contra hn; have hb0 := hzero _ (by rwa [NonlinearProgram.mem_activeSet_iff])
      exact ha_ne (by linarith)
    have hact_1 : P.ineqCon (Sum.inr (Sum.inl 1)) x = 0 := by
      by_contra hn; have hb1 := hzero _ (by rwa [NonlinearProgram.mem_activeSet_iff])
      exact ha_ne (by linarith)
    simp only [P, responseProgram_ineqCon_inl, responseProgram_ineqCon_lower,
      twoBarVolumeCon_eq, twoBarXMin_def, neg_eq_zero, sub_eq_zero] at hact_vol hact_0 hact_1
    linarith
  refine ⟨funext isEmptyElim, funext fun j ↦ ?_⟩
  rcases j with ⟨⟩ | (i | i)
  · exact ha
  · fin_cases i
    · dsimp; linarith
    · dsimp; linarith
  · fin_cases i <;> assumption

/-- Universal LICQ for `(twoBarDynProgram dt s_t n_t)` at every feasible point. -/
theorem hasLICQ_twoBarDynProgram (dt : ℝ) (s_t n_t : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ twoBarFeasibleSet) : (twoBarDynProgram dt s_t n_t).HasLICQ x := by
  rw [twoBarDynProgram_def, dynResponseProgram_def]; exact hasLICQ_responseProgram_twoBar _ hx
/-- Universal LICQ for `(twoBarEslProgram dt s_t n_t xW)` at every feasible point. -/
theorem hasLICQ_twoBarEslProgram (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ twoBarFeasibleSet) :
    (twoBarEslProgram dt s_t n_t xW).HasLICQ x := by
  rw [twoBarEslProgram_def, eslSubproblemProgram_def]; exact hasLICQ_responseProgram_twoBar _ hx
/-- Universal LICQ for `(twoBarFeslProgram dt s_t n_t xW)` at every feasible point. -/
theorem hasLICQ_twoBarFeslProgram (dt : ℝ) (s_t n_t : ℕ) (xW : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ twoBarFeasibleSet) :
    (twoBarFeslProgram dt s_t n_t xW).HasLICQ x := by
  rw [twoBarFeslProgram_def, feslSubproblemProgram_def]; exact hasLICQ_responseProgram_twoBar _ hx

private lemma twoBarStiffnessMat_inv_mulVec_apply {x : EuclideanSpace ℝ (Fin 2)}
    (hx : twoBarStiffness x ≠ 0) (v : Fin 1 → ℝ) :
    ((twoBarStiffnessMat x)⁻¹ *ᵥ v) 0 = (twoBarStiffness x)⁻¹ * v 0 := by
  have hunit : IsUnit (twoBarStiffnessMat x).det := by
    have hdet : (twoBarStiffnessMat x).det = twoBarStiffness x := by simp [twoBarStiffnessMat_apply]
    rwa [hdet, isUnit_iff_ne_zero]
  have hmul : (twoBarStiffnessMat x * (twoBarStiffnessMat x)⁻¹) 0 0 = 1 := by
    rw [Matrix.mul_nonsing_inv _ hunit]; simp
  rw [Matrix.mul_apply, Fin.sum_univ_one, twoBarStiffnessMat_apply] at hmul
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, eq_inv_of_mul_eq_one_right hmul]

private lemma convexOn_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : ι → E → ℝ} (T : Finset ι)
    (hf : ∀ i ∈ T, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ T, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab

private lemma convexOn_twoBarQuadOverLin (c : ℝ) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (xW : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ twoBarFeasibleSet (fun x ↦ (c + L (x - xW)) ^ 2 / twoBarStiffness x) := by
  refine ⟨convex_twoBarFeasibleSet, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxpos := twoBarStiffness_pos (twoBarFeasibleSet_pos_coords hx).1
    (twoBarFeasibleSet_pos_coords hx).2
  have hypos := twoBarStiffness_pos (twoBarFeasibleSet_pos_coords hy).1
    (twoBarFeasibleSet_pos_coords hy).2
  have hk_aff : twoBarStiffness (a • x + b • y) =
      a * twoBarStiffness x + b * twoBarStiffness y := by
    simp only [twoBarStiffness_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hL_aff : c + L ((a • x + b • y) - xW) = a * (c + L (x - xW)) + b * (c + L (y - xW)) := by
    have hsub : (a • x + b • y) - xW = a • (x - xW) + b • (y - xW) := by
      calc (a • x + b • y) - xW = (a • x + b • y) - (a + b) • xW := by rw [hab, one_smul]
        _ = a • (x - xW) + b • (y - xW) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc c + (a * L (x - xW) + b * L (y - xW))
        = (a + b) * c + (a * L (x - xW) + b * L (y - xW)) := by rw [hab, one_mul]
      _ = a * (c + L (x - xW)) + b * (c + L (y - xW)) := by ring
  have hk_mid_pos : 0 < a * twoBarStiffness x + b * twoBarStiffness y := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0); nlinarith
  have hid :
      a * ((c + L (x - xW)) ^ 2 / twoBarStiffness x) +
          b * ((c + L (y - xW)) ^ 2 / twoBarStiffness y) -
        (a * (c + L (x - xW)) + b * (c + L (y - xW))) ^ 2 /
          (a * twoBarStiffness x + b * twoBarStiffness y) =
      a * b * ((c + L (x - xW)) * twoBarStiffness y -
          (c + L (y - xW)) * twoBarStiffness x) ^ 2 /
        (twoBarStiffness x * twoBarStiffness y *
          (a * twoBarStiffness x + b * twoBarStiffness y)) := by
    field_simp [hxpos.ne', hypos.ne', hk_mid_pos.ne']; ring
  have hnonneg : 0 ≤ a * b * ((c + L (x - xW)) * twoBarStiffness y -
      (c + L (y - xW)) * twoBarStiffness x) ^ 2 /
      (twoBarStiffness x * twoBarStiffness y *
        (a * twoBarStiffness x + b * twoBarStiffness y)) := by positivity
  simp only [smul_eq_mul]; rw [hk_aff, hL_aff]; linarith

/-- Convexity of the ESL static sub-problem objective `(twoBarEslProgram dt s_t n_t xW).obj` on
`twoBarFeasibleSet` (`\label{eq:statoptform_example1}`, Section 5.1 line 482). -/
theorem convexOn_twoBarEslProgram {dt : ℝ} (hdt : 0 ≤ dt) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ twoBarFeasibleSet (twoBarEslProgram dt s_t n_t xW).obj := by
  have heq : Set.EqOn (twoBarEslProgram dt s_t n_t xW).obj
      (fun x ↦ dt * ∑ k : TwoBarWindow s_t n_t,
        (eslLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) xW 0 +
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x - xW)) ^ 2 / twoBarStiffness x)
      twoBarFeasibleSet := fun x hx ↦ by
    have hkpos := twoBarStiffness_pos (twoBarFeasibleSet_pos_coords hx).1
      (twoBarFeasibleSet_pos_coords hx).2
    rw [twoBarEslProgram_def, eslSubproblemProgram_def, responseProgram_obj,
      twoBarComplianceObj_def]
    refine congrArg (dt * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [eslDispl_apply, twoBarStiffnessMat_inv_mulVec_apply hkpos.ne']
    simp only [zero_apply, add_zero]; field_simp [hkpos.ne']
  exact ((convexOn_sum convex_twoBarFeasibleSet Finset.univ
    fun k _ ↦ convexOn_twoBarQuadOverLin _ 0 xW).smul hdt).congr heq.symm

/-- Convexity of the F-ESL static sub-problem objective `(twoBarFeslProgram dt s_t n_t xW).obj`
on `twoBarFeasibleSet` (`\label{eq:statoptform_example1}`, Section 5.1 line 482). -/
theorem convexOn_twoBarFeslProgram {dt : ℝ} (hdt : 0 ≤ dt) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ twoBarFeasibleSet (twoBarFeslProgram dt s_t n_t xW).obj := by
  let L : TwoBarWindow s_t n_t → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (0 : Fin 1)).comp
      (fderiv ℝ (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1)) xW)
  have heq : Set.EqOn (twoBarFeslProgram dt s_t n_t xW).obj
      (fun x ↦ dt * ∑ k : TwoBarWindow s_t n_t,
        (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) xW 0 +
          L k (x - xW)) ^ 2 / twoBarStiffness x)
      twoBarFeasibleSet := fun x hx ↦ by
    have hkpos := twoBarStiffness_pos (twoBarFeasibleSet_pos_coords hx).1
      (twoBarFeasibleSet_pos_coords hx).2
    rw [twoBarFeslProgram_def, feslSubproblemProgram_def, responseProgram_obj,
      twoBarComplianceObj_def]
    refine congrArg (dt * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [feslDispl_apply, twoBarStiffnessMat_inv_mulVec_apply hkpos.ne', feslLoad_apply]
    have hL : (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) xW +
        fderiv ℝ (equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1)) xW (x - xW)) 0 =
        equivStaticLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) xW 0 + L k (x - xW) := rfl
    rw [hL]; field_simp [hkpos.ne']
  exact ((convexOn_sum convex_twoBarFeasibleSet Finset.univ
    fun k _ ↦ convexOn_twoBarQuadOverLin _ (L k) xW).smul hdt).congr heq.symm

private lemma isMinOn_twoBar_of_isKKTPoint_of_convexOn {dt : ℝ} {s_t n_t : ℕ}
    (resp : TwoBarWindow s_t n_t → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ))
    {xStar : EuclideanSpace ℝ (Fin 2)} {μ : Empty → ℝ}
    {lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ}
    (hconv : ConvexOn ℝ twoBarFeasibleSet
      (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
        (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).obj)
    (hdiff : DifferentiableAt ℝ
      (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
        (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).obj xStar)
    (hkkt : (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
      (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).IsKKTPoint xStar μ lam) :
    IsMinOn (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
      (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).obj twoBarFeasibleSet xStar := by
  let P := responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt)
    (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp
  have hxStar : xStar ∈ twoBarFeasibleSet := by
    rw [← responseProgram_twoBar_feasibleSet resp, NonlinearProgram.mem_feasibleSet_iff]
    exact hkkt.1
  intro y hy
  have hy_feas : P.IsFeasible y := by
    rw [← NonlinearProgram.mem_feasibleSet_iff, responseProgram_twoBar_feasibleSet resp]; exact hy
  have hineq_aff : ∀ j : Unit ⊕ (Fin 2 ⊕ Fin 2),
      fderiv ℝ (P.ineqCon j) xStar (y - xStar) = P.ineqCon j y - P.ineqCon j xStar := by
    intro j; rcases j with ⟨⟩ | (i | i)
    · rw [show P.ineqCon (Sum.inl ()) = fun z ↦ (-1) * z 0 + (-(3 / 2)) * z 1 + 1 from
        funext fun z ↦ by rw [responseProgram_ineqCon_inl, twoBarVolumeCon_eq]; ring]
      rw [(hasFDerivAt_twoBarAffine (-1) (-(3 / 2)) 1 xStar).fderiv]
      simp [EuclideanSpace.proj, PiLp.proj_apply]; ring
    · have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i - twoBarXMin)
          (EuclideanSpace.proj (𝕜 := ℝ) i) xStar :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := xStar) |>.sub_const twoBarXMin
      rw [show P.ineqCon (Sum.inr (Sum.inl i)) = fun z ↦ z i - twoBarXMin from
        funext fun z ↦ responseProgram_ineqCon_lower _ _ _ _ _ i z, hpi.fderiv]
      simp [EuclideanSpace.proj, PiLp.proj_apply]
    · have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ twoBarXMax - z i)
          (0 - EuclideanSpace.proj (𝕜 := ℝ) i) xStar :=
        (hasFDerivAt_const twoBarXMax xStar).fun_sub
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := xStar))
      rw [show P.ineqCon (Sum.inr (Sum.inr i)) = fun z ↦ twoBarXMax - z i from
        funext fun z ↦ responseProgram_ineqCon_upper _ _ _ _ _ i z, hpi.fderiv]
      simp [EuclideanSpace.proj, PiLp.proj_apply]
  have hf_nonneg : 0 ≤ fderiv ℝ P.obj xStar (y - xStar) := by
    have hstat := hkkt.stationarity; simp only [Fintype.sum_empty, sub_zero] at hstat
    rw [eq_of_sub_eq_zero hstat, sum_apply]; simp only [smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [hineq_aff j, mul_sub, hkkt.compl_slackness j, sub_zero]
    exact mul_nonneg (hkkt.2.1 j) (hy_feas.2 j)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • xStar + t • y
  have hγ_eq : γ = fun t ↦ xStar + t • (y - xStar) := funext fun t ↦ by dsimp only [γ]; module
  have hγ_deriv : HasDerivAt γ (y - xStar) 0 := by
    rw [hγ_eq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
  have hdiff0 : HasFDerivAt P.obj (fderiv ℝ P.obj xStar) (γ 0) := by
    rw [show γ 0 = xStar by simp [γ]]; exact hdiff.hasFDerivAt
  have hcomp : HasDerivAt (P.obj ∘ γ) (fderiv ℝ P.obj xStar (y - xStar)) 0 :=
    hdiff0.comp_hasDerivAt 0 hγ_deriv
  have hslope : Tendsto (fun t : ℝ ↦ (P.obj (γ t) - P.obj xStar) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ P.obj xStar (y - xStar))) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field, γ]
  have hle_slope : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (P.obj (γ t) - P.obj xStar) / t ≤ P.obj y - P.obj xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hconv_t := hconv.2 hxStar hy (sub_nonneg.2 ht1.le) ht0.le (by ring)
    simp only [smul_eq_mul] at hconv_t; rw [div_le_iff₀ ht0]; linarith
  change P.obj xStar ≤ P.obj y; linarith [le_of_tendsto hslope hle_slope]

private lemma differentiableAt_twoBarRespObj {dt : ℝ} {s_t n_t : ℕ}
    {resp : TwoBarWindow s_t n_t → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ)}
    {xStar : EuclideanSpace ℝ (Fin 2)} (hresp : ∀ k, DifferentiableAt ℝ (resp k) xStar) :
    DifferentiableAt ℝ (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax)
      (twoBarComplianceObj dt) (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).obj xStar := by
  have heq : (responseProgram (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax)
      (twoBarComplianceObj dt) (fun (_ : Unit) x _ ↦ twoBarVolumeCon x) resp).obj =
      fun y ↦ dt * ∑ k : TwoBarWindow s_t n_t, twoBarStiffness y * (resp k y 0) ^ 2 :=
    funext fun y ↦ by rw [responseProgram_obj, twoBarComplianceObj_def]
  rw [heq]
  refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).const_mul dt
  exact (contDiff_twoBarStiffness.differentiable (by simp) xStar).mul
    (((differentiableAt_pi.1 (hresp k)) 0).pow 2)

/-- Any KKT point of the convex ESL sub-problem `twoBarEslProgram dt s_t n_t xW` with `0 ≤ dt`
is a global minimizer on `twoBarFeasibleSet`. -/
theorem isMinOn_twoBarEslProgram_of_isKKTPoint {dt : ℝ} (hdt : 0 ≤ dt) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 2)) {xStar : EuclideanSpace ℝ (Fin 2)}
    {μ : Empty → ℝ} {lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ}
    (hkkt : (twoBarEslProgram dt s_t n_t xW).IsKKTPoint xStar μ lam) :
    IsMinOn (twoBarEslProgram dt s_t n_t xW).obj twoBarFeasibleSet xStar := by
  have hxmem : xStar ∈ twoBarFeasibleSet := by
    rw [← twoBarEslProgram_feasibleSet dt s_t n_t xW, NonlinearProgram.mem_feasibleSet_iff]
    exact hkkt.1
  obtain ⟨hx₀, hx₁⟩ := twoBarFeasibleSet_pos_coords hxmem
  have hKinv : IsMatrixDifferentiableAt (fun y ↦ (twoBarStiffnessMat y)⁻¹) xStar :=
    isMatrixDifferentiableAt_inv (isUnit_twoBarStiffnessMat hx₀ hx₁)
      ((isMatrixContDiffAt_twoBarStiffnessMat xStar).isMatrixDifferentiableAt (by simp))
  have hdiff : DifferentiableAt ℝ (twoBarEslProgram dt s_t n_t xW).obj xStar := by
    rw [twoBarEslProgram_def, eslSubproblemProgram_def]
    refine differentiableAt_twoBarRespObj fun k ↦ ?_
    rw [show (fun y ↦ eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW) = fun y ↦
      (twoBarStiffnessMat y)⁻¹ *ᵥ eslLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) xW
      from funext fun y ↦ eslDispl_apply _ _ y xW]
    exact differentiableAt_mulVec hKinv (differentiableAt_const _)
  have hconv := convexOn_twoBarEslProgram hdt s_t n_t xW
  rw [twoBarEslProgram_def, eslSubproblemProgram_def] at hdiff hkkt hconv ⊢
  exact isMinOn_twoBar_of_isKKTPoint_of_convexOn
    (fun k y ↦ eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW) hconv hdiff hkkt

/-- Any KKT point of the convex F-ESL sub-problem `twoBarFeslProgram dt s_t n_t xW` with `0 ≤ dt`
is a global minimizer on `twoBarFeasibleSet`. -/
theorem isMinOn_twoBarFeslProgram_of_isKKTPoint {dt : ℝ} (hdt : 0 ≤ dt) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 2)) {xStar : EuclideanSpace ℝ (Fin 2)}
    {μ : Empty → ℝ} {lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ}
    (hkkt : (twoBarFeslProgram dt s_t n_t xW).IsKKTPoint xStar μ lam) :
    IsMinOn (twoBarFeslProgram dt s_t n_t xW).obj twoBarFeasibleSet xStar := by
  have hxmem : xStar ∈ twoBarFeasibleSet := by
    rw [← twoBarFeslProgram_feasibleSet dt s_t n_t xW, NonlinearProgram.mem_feasibleSet_iff]
    exact hkkt.1
  obtain ⟨hx₀, hx₁⟩ := twoBarFeasibleSet_pos_coords hxmem
  have hdiff : DifferentiableAt ℝ (twoBarFeslProgram dt s_t n_t xW).obj xStar := by
    rw [twoBarFeslProgram_def, feslSubproblemProgram_def]
    exact differentiableAt_twoBarRespObj fun k ↦
      differentiableAt_feslDispl_left _ (isUnit_twoBarStiffnessMat hx₀ hx₁)
        ((isMatrixContDiffAt_twoBarStiffnessMat xStar).isMatrixDifferentiableAt (by simp)) xW
  have hconv := convexOn_twoBarFeslProgram hdt s_t n_t xW
  rw [twoBarFeslProgram_def, feslSubproblemProgram_def] at hdiff hkkt hconv ⊢
  exact isMinOn_twoBar_of_isKKTPoint_of_convexOn
    (fun k y ↦ feslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) y xW) hconv hdiff hkkt

/-- **F-ESL KKT equivalence on the two-bar problem**
(`Papers.arxiv_2508_07222.feslSubproblemProgram_isKKTPoint_iff`). -/
theorem twoBarFeslProgram_isKKTPoint_iff {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 2)} (hxStar : xStar ∈ twoBarFeasibleSet)
    (μ : Empty → ℝ) (lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ) :
    (twoBarFeslProgram dt s_t n_t xStar).IsKKTPoint xStar μ lam ↔
      (twoBarDynProgram dt s_t n_t).IsKKTPoint xStar μ lam := by
  have hxpos := twoBarFeasibleSet_pos_coords hxStar
  rw [twoBarFeslProgram_def, twoBarDynProgram_def]
  exact feslSubproblemProgram_isKKTPoint_iff (fun _ ↦ twoBarXMin) (fun _ ↦ twoBarXMax)
    (twoBarComplianceObj dt) (fun _ x _ ↦ twoBarVolumeCon x) μ lam
    (isUnit_twoBarStiffnessMat hxpos.1 hxpos.2)
    ((isMatrixContDiffAt_twoBarStiffnessMat xStar).isMatrixDifferentiableAt (by simp))
    (fun k ↦ differentiableAt_twoBarNewmarkDispl hdt k.1.1 hxpos.1 hxpos.2)
    (differentiableAt_twoBarComplianceObj dt _)
    (fun _ _ ↦ (contDiff_twoBarVolumeCon.comp contDiff_fst).differentiable (by simp) _)

/-- **F-ESL local minimizer optimality recognition on the two-bar problem**. -/
theorem existsUnique_twoBarDynKKT_of_isLocalMinOn_fesl {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {xStar : EuclideanSpace ℝ (Fin 2)} (hxStar : xStar ∈ twoBarFeasibleSet)
    (hmin : IsLocalMinOn (twoBarFeslProgram dt s_t n_t xStar).obj twoBarFeasibleSet xStar) :
    ∃! p : (Empty → ℝ) × (Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (twoBarFeslProgram dt s_t n_t xStar).IsKKTPoint xStar p.1 p.2 ∧
        (twoBarDynProgram dt s_t n_t).IsKKTPoint xStar p.1 p.2 := by
  have hxpos := twoBarFeasibleSet_pos_coords hxStar
  have hfeas : (twoBarFeslProgram dt s_t n_t xStar).IsFeasible xStar := by
    rwa [← NonlinearProgram.mem_feasibleSet_iff, twoBarFeslProgram_feasibleSet]
  have hmin' : IsLocalMinOn (twoBarFeslProgram dt s_t n_t xStar).obj
      (twoBarFeslProgram dt s_t n_t xStar).feasibleSet xStar := by
    rwa [twoBarFeslProgram_feasibleSet]
  have hlicq := hasLICQ_twoBarDynProgram dt s_t n_t hxStar
  rw [twoBarFeslProgram_def] at hfeas hmin' ⊢; rw [twoBarDynProgram_def] at hlicq ⊢
  exact existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem (fun _ ↦ twoBarXMin)
    (fun _ ↦ twoBarXMax) (twoBarComplianceObj dt) (fun _ x _ ↦ twoBarVolumeCon x)
    hfeas hmin' (isUnit_twoBarStiffnessMat hxpos.1 hxpos.2)
    ((isMatrixContDiffAt_iff 1 twoBarStiffnessMat xStar).2 fun _ _ ↦
      contDiff_twoBarStiffness.contDiffAt.of_le le_top)
    (fun k ↦ differentiableAt_twoBarNewmarkDispl hdt k.1.1 hxpos.1 hxpos.2)
    (differentiableAt_twoBarComplianceObj dt _)
    (fun _ ↦ (contDiff_twoBarVolumeCon.comp contDiff_fst).continuous.continuousAt)
    (fun _ _ ↦ ((contDiff_twoBarVolumeCon.comp contDiff_fst).of_le le_top).contDiffAt)
    hlicq

/-- Closed-form maximum stiffness on `twoBarFeasibleSet`: `twoBarStiffness x ≤ 11 / 12`, with
equality iff `x = twoBarEslDesign`. -/
theorem twoBarStiffness_le_twoBarEslDesign {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ twoBarFeasibleSet) :
    twoBarStiffness x ≤ twoBarStiffness twoBarEslDesign ∧
      (twoBarStiffness x = twoBarStiffness twoBarEslDesign ↔ x = twoBarEslDesign) := by
  rw [mem_twoBarFeasibleSet_iff, twoBarVolumeCon_eq] at hx
  have hvol : x 0 + (3 / 2) * x 1 ≤ 1 := by linarith [hx.1]
  have hx1 : 1 / 10 ≤ x 1 := by simpa [twoBarXMin_def] using (hx.2 1).1
  have hk_esl : twoBarStiffness twoBarEslDesign = 11 / 12 := by rw [twoBarStiffness_def]; norm_num
  have hid : twoBarStiffness x = (x 0 + (3 / 2) * x 1) - (5 / 6) * x 1 := by
    rw [twoBarStiffness_def]; ring
  rw [hk_esl]
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hxe ↦ by rw [hxe, hk_esl]⟩⟩
  have hx1_eq : x 1 = 1 / 10 := by linarith
  have hx0_eq : x 0 = 17 / 20 := by linarith
  ext i; fin_cases i <;> simp [hx0_eq, hx1_eq]

/-- **Strict unique global optimality of `twoBarEslDesign = (0.85, 0.1)` for ESL**. -/
theorem twoBarEslProgram_strictMin_twoBarEslDesign {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {xW : EuclideanSpace ℝ (Fin 2)} (hxW₀ : 0 < xW 0) (hxW₁ : 0 < xW 1)
    (hnz : ∃ k : TwoBarWindow s_t n_t, twoBarNewmarkDispl dt k.1.1 xW 0 ≠ 0) :
    ∀ x ∈ twoBarFeasibleSet, x ≠ twoBarEslDesign →
      (twoBarEslProgram dt s_t n_t xW).obj twoBarEslDesign <
        (twoBarEslProgram dt s_t n_t xW).obj x := by
  let C : ℝ := dt * ∑ k : TwoBarWindow s_t n_t,
    (twoBarStiffness xW * twoBarNewmarkDispl dt k.1.1 xW 0) ^ 2
  have hC_pos : 0 < C := by
    obtain ⟨k₀, hk₀⟩ := hnz
    exact mul_pos hdt (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero
        (mul_ne_zero (twoBarStiffness_pos hxW₀ hxW₁).ne' hk₀)⟩)
  have hformula : ∀ x ∈ twoBarFeasibleSet,
      (twoBarEslProgram dt s_t n_t xW).obj x = C / twoBarStiffness x := fun x hx ↦ by
    have hkpos := twoBarStiffness_pos (twoBarFeasibleSet_pos_coords hx).1
      (twoBarFeasibleSet_pos_coords hx).2
    rw [twoBarEslProgram_def, eslSubproblemProgram_def, responseProgram_obj,
      twoBarComplianceObj_def]
    have hsum : ∑ k : TwoBarWindow s_t n_t,
        twoBarStiffness x * (eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) x xW 0) ^ 2 =
        (∑ k : TwoBarWindow s_t n_t,
          (twoBarStiffness xW * twoBarNewmarkDispl dt k.1.1 xW 0) ^ 2) / twoBarStiffness x := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eslDispl_apply, twoBarStiffnessMat_inv_mulVec_apply hkpos.ne', eslLoad_apply,
        equivStaticLoad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        twoBarStiffnessMat_apply]
      field_simp [hkpos.ne']
    rw [hsum]; simp only [C]; ring
  intro x hx hne
  have hk_x_pos := twoBarStiffness_pos (twoBarFeasibleSet_pos_coords hx).1
    (twoBarFeasibleSet_pos_coords hx).2
  have hlt : twoBarStiffness x < twoBarStiffness twoBarEslDesign :=
    lt_of_le_of_ne (twoBarStiffness_le_twoBarEslDesign hx).1
      (mt (twoBarStiffness_le_twoBarEslDesign hx).2.1 hne)
  rw [hformula twoBarEslDesign twoBarEslDesign_mem_feasibleSet, hformula x hx]
  exact div_lt_div_of_pos_left hC_pos hk_x_pos hlt

/-- Global minimality of `twoBarEslDesign = (0.85, 0.1)` for `twoBarEslProgram` on
`twoBarFeasibleSet`. -/
theorem isMinOn_twoBarEslProgram_twoBarEslDesign {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    {xW : EuclideanSpace ℝ (Fin 2)} (hxW₀ : 0 < xW 0) (hxW₁ : 0 < xW 1) :
    IsMinOn (twoBarEslProgram dt s_t n_t xW).obj twoBarFeasibleSet twoBarEslDesign := by
  by_cases hnz : ∃ k : TwoBarWindow s_t n_t, twoBarNewmarkDispl dt k.1.1 xW 0 ≠ 0
  · intro x hx
    by_cases hxe : x = twoBarEslDesign
    · rw [hxe]; exact le_rfl
    · exact (twoBarEslProgram_strictMin_twoBarEslDesign hdt s_t n_t hxW₀ hxW₁ hnz x hx hxe).le
  · push Not at hnz
    have hzero : ∀ x ∈ twoBarFeasibleSet, (twoBarEslProgram dt s_t n_t xW).obj x = 0 := by
      intro x _
      rw [twoBarEslProgram_def, eslSubproblemProgram_def, responseProgram_obj,
        twoBarComplianceObj_def]
      have hsum : ∑ k : TwoBarWindow s_t n_t,
          twoBarStiffness x *
            (eslDispl twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) x xW 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hload : eslLoad twoBarStiffnessMat (twoBarNewmarkDispl dt k.1.1) xW = 0 := by
            ext i; fin_cases i
            simp [eslLoad_apply, equivStaticLoad_apply, Matrix.mulVec, dotProduct, hnz k]
          rw [eslDispl_apply, hload, Matrix.mulVec_zero]; simp
      rw [hsum, mul_zero]
    intro x hx
    change (twoBarEslProgram dt s_t n_t xW).obj twoBarEslDesign ≤
      (twoBarEslProgram dt s_t n_t xW).obj x
    rw [hzero twoBarEslDesign twoBarEslDesign_mem_feasibleSet, hzero x hx]

/-- Explicit zeroth-order ESL outer-loop step function returning `twoBarEslDesign`. -/
def twoBarEslStep (_dt : ℝ) (_s_t _n_t : ℕ) (_xW : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  twoBarEslDesign

/-- Definitional unfolding of `twoBarEslStep`. -/
theorem twoBarEslStep_def (dt : ℝ) (s_t n_t : ℕ) :
    twoBarEslStep dt s_t n_t = fun _ ↦ twoBarEslDesign := by rfl

@[simp] theorem twoBarEslStep_apply (dt : ℝ) (s_t n_t : ℕ)
    (xW : EuclideanSpace ℝ (Fin 2)) :
    twoBarEslStep dt s_t n_t xW = twoBarEslDesign := by rfl

/-- Specification of `twoBarEslStep`: for `0 < dt` and any `xW ∈ twoBarFeasibleSet`,
`twoBarEslStep dt s_t n_t xW` belongs to `twoBarFeasibleSet` and globally minimizes
`(twoBarEslProgram dt s_t n_t xW).obj` over `twoBarFeasibleSet`. -/
theorem twoBarEslStep_spec {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ) :
    ∀ xW ∈ twoBarFeasibleSet,
      twoBarEslStep dt s_t n_t xW ∈ twoBarFeasibleSet ∧
        IsMinOn (twoBarEslProgram dt s_t n_t xW).obj twoBarFeasibleSet
          (twoBarEslStep dt s_t n_t xW) := by
  intro xW hxW
  have hxpos := twoBarFeasibleSet_pos_coords hxW
  exact ⟨twoBarEslDesign_mem_feasibleSet,
    isMinOn_twoBarEslProgram_twoBarEslDesign hdt s_t n_t hxpos.1 hxpos.2⟩

/-- **ESL outer-loop collapse from `twoBarOptDesign`**. -/
theorem twoBarEsl_outerIterSeq_collapse {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    (hnz_opt : ∃ k : TwoBarWindow s_t n_t, twoBarNewmarkDispl dt k.1.1 twoBarOptDesign 0 ≠ 0)
    (hnz_esl : ∃ k : TwoBarWindow s_t n_t, twoBarNewmarkDispl dt k.1.1 twoBarEslDesign 0 ≠ 0)
    (step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hstep : ∀ xW ∈ twoBarFeasibleSet,
      step xW ∈ twoBarFeasibleSet ∧
        IsMinOn (twoBarEslProgram dt s_t n_t xW).obj twoBarFeasibleSet (step xW)) :
    outerIterSeq step twoBarOptDesign 1 = twoBarEslDesign ∧
      outerIterSeq step twoBarOptDesign 1 ≠ twoBarOptDesign ∧
      outerIterSeq step twoBarOptDesign 2 = twoBarEslDesign ∧
      ∀ ε : ℝ, 0 ≤ ε →
        IsWithinStoppingTol ε (outerIterSeq step twoBarOptDesign 2)
          (outerIterSeq step twoBarOptDesign 1) := by
  have hstep_eq : ∀ {xW : EuclideanSpace ℝ (Fin 2)}, 0 < xW 0 → 0 < xW 1 →
      xW ∈ twoBarFeasibleSet →
      (∃ k : TwoBarWindow s_t n_t, twoBarNewmarkDispl dt k.1.1 xW 0 ≠ 0) →
      step xW = twoBarEslDesign := by
    intro xW hx0 hx1 hxW hnz
    obtain ⟨hmem, hmin⟩ := hstep xW hxW; by_contra hne
    exact absurd (hmin twoBarEslDesign_mem_feasibleSet)
      (not_le.mpr (twoBarEslProgram_strictMin_twoBarEslDesign hdt s_t n_t hx0 hx1 hnz
        (step xW) hmem hne))
  have h1 : outerIterSeq step twoBarOptDesign 1 = twoBarEslDesign := by
    rw [outerIterSeq_succ, outerIterSeq_zero]
    exact hstep_eq (by norm_num) (by norm_num) twoBarOptDesign_mem_feasibleSet hnz_opt
  have h2 : outerIterSeq step twoBarOptDesign 2 = twoBarEslDesign := by
    rw [outerIterSeq_succ, h1]
    exact hstep_eq (by norm_num) (by norm_num) twoBarEslDesign_mem_feasibleSet hnz_esl
  refine ⟨h1, by rw [h1]; exact twoBarEslDesign_ne_twoBarOptDesign, h2, fun ε hε ↦ ?_⟩
  rw [isWithinStoppingTol_iff, h1, h2, sub_self, norm_zero]; exact hε

/-- **2-iteration ESL outer-loop collapse from `twoBarInitDesign = (0.2, 0.2)`**: for any
feasible global ESL step map `step`, iterating from `twoBarInitDesign` jumps to
`twoBarEslDesign = (0.85, 0.1)` at step 1, remains at `twoBarEslDesign` at step 2, satisfies
`IsWithinStoppingTol ε` for every `ε ≥ 0`, and certifies
`IsFirstRepairedStop ε step twoBarInitDesign 1` (`W = 1`) whenever
`0 ≤ ε < ‖twoBarEslDesign - twoBarInitDesign‖`. -/
theorem twoBarEsl_outerIterSeq_collapse_from_init {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ)
    (hnz_init : ∃ k : TwoBarWindow s_t n_t,
      twoBarNewmarkDispl dt k.1.1 twoBarInitDesign 0 ≠ 0)
    (hnz_esl : ∃ k : TwoBarWindow s_t n_t,
      twoBarNewmarkDispl dt k.1.1 twoBarEslDesign 0 ≠ 0)
    (step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hstep : ∀ xW ∈ twoBarFeasibleSet,
      step xW ∈ twoBarFeasibleSet ∧
        IsMinOn (twoBarEslProgram dt s_t n_t xW).obj twoBarFeasibleSet (step xW)) :
    outerIterSeq step twoBarInitDesign 1 = twoBarEslDesign ∧
      outerIterSeq step twoBarInitDesign 1 ≠ twoBarInitDesign ∧
      outerIterSeq step twoBarInitDesign 2 = twoBarEslDesign ∧
      (∀ ε : ℝ, 0 ≤ ε →
        IsWithinStoppingTol ε (outerIterSeq step twoBarInitDesign 2)
          (outerIterSeq step twoBarInitDesign 1)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < ‖twoBarEslDesign - twoBarInitDesign‖ →
        IsFirstRepairedStop ε step twoBarInitDesign 1) := by
  have hstep_eq : ∀ {xW : EuclideanSpace ℝ (Fin 2)}, 0 < xW 0 → 0 < xW 1 →
      xW ∈ twoBarFeasibleSet →
      (∃ k : TwoBarWindow s_t n_t, twoBarNewmarkDispl dt k.1.1 xW 0 ≠ 0) →
      step xW = twoBarEslDesign := by
    intro xW hx0 hx1 hxW hnz
    obtain ⟨hmem, hmin⟩ := hstep xW hxW; by_contra hne
    exact absurd (hmin twoBarEslDesign_mem_feasibleSet)
      (not_le.mpr (twoBarEslProgram_strictMin_twoBarEslDesign hdt s_t n_t hx0 hx1 hnz
        (step xW) hmem hne))
  have h1 : outerIterSeq step twoBarInitDesign 1 = twoBarEslDesign := by
    rw [outerIterSeq_succ, outerIterSeq_zero]
    exact hstep_eq (by simp) (by simp) twoBarInitDesign_mem_feasibleSet hnz_init
  have h2 : outerIterSeq step twoBarInitDesign 2 = twoBarEslDesign := by
    rw [outerIterSeq_succ, h1]
    exact hstep_eq (by simp) (by simp) twoBarEslDesign_mem_feasibleSet hnz_esl
  refine ⟨h1, by rw [h1]; exact twoBarEslDesign_ne_twoBarInitDesign, h2, fun ε hε ↦ ?_,
    fun ε hε hlt ↦ ?_⟩
  · rw [isWithinStoppingTol_iff, h1, h2, sub_self, norm_zero]; exact hε
  · have hs1 : step twoBarInitDesign = twoBarEslDesign := by
      simpa [outerIterSeq_succ, outerIterSeq_zero] using h1
    have hs2 : step (step twoBarInitDesign) = twoBarEslDesign := by
      simpa [outerIterSeq_succ, outerIterSeq_zero] using h2
    exact isFirstRepairedStop_of_two_step_collapse hε (by rwa [hs1]) (hs2.trans hs1.symm)

/-- Unconditional 2-iteration ESL collapse witness for the explicit step map `twoBarEslStep`
starting from `twoBarInitDesign = (0.2, 0.2)`. -/
theorem twoBarEslStep_outerIterSeq_collapse_from_init {dt : ℝ} (hdt : 0 < dt) (s_t n_t : ℕ) :
    (∀ xW ∈ twoBarFeasibleSet,
      twoBarEslStep dt s_t n_t xW ∈ twoBarFeasibleSet ∧
        IsMinOn (twoBarEslProgram dt s_t n_t xW).obj twoBarFeasibleSet
          (twoBarEslStep dt s_t n_t xW)) ∧
      outerIterSeq (twoBarEslStep dt s_t n_t) twoBarInitDesign 1 = twoBarEslDesign ∧
      outerIterSeq (twoBarEslStep dt s_t n_t) twoBarInitDesign 1 ≠ twoBarInitDesign ∧
      outerIterSeq (twoBarEslStep dt s_t n_t) twoBarInitDesign 2 = twoBarEslDesign ∧
      (∀ ε : ℝ, 0 ≤ ε →
        IsWithinStoppingTol ε (outerIterSeq (twoBarEslStep dt s_t n_t) twoBarInitDesign 2)
          (outerIterSeq (twoBarEslStep dt s_t n_t) twoBarInitDesign 1)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < ‖twoBarEslDesign - twoBarInitDesign‖ →
        IsFirstRepairedStop ε (twoBarEslStep dt s_t n_t) twoBarInitDesign 1) := by
  have h1 : outerIterSeq (twoBarEslStep dt s_t n_t) twoBarInitDesign 1 = twoBarEslDesign := by simp
  have h2 : outerIterSeq (twoBarEslStep dt s_t n_t) twoBarInitDesign 2 = twoBarEslDesign := by simp
  refine ⟨twoBarEslStep_spec hdt s_t n_t, h1, by rw [h1]; exact twoBarEslDesign_ne_twoBarInitDesign,
    h2, fun ε hε ↦ ?_, fun ε hε hlt ↦ ?_⟩
  · rw [isWithinStoppingTol_iff, h1, h2, sub_self, norm_zero]; exact hε
  · exact isFirstRepairedStop_of_two_step_collapse hε (by simpa using hlt) (by simp)

end PolygonAndSubproblems

end

end Papers.arxiv_2508_07222
