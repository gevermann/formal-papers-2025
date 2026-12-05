module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.LoopTransferRecovery.TransferFunction
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2502_10889.ControlDesignModel

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearization, Controllability, Observability, and Minimum-Phase Analysis of the SMIB CDM

Formalization of the Jacobian linearization of the fifth-order single-machine infinite-bus (SMIB)
control-design model (CDM), its symbolic Popov–Belevitch–Hautus (PBH) controllability and
observability criteria, its Rosenbrock system-matrix determinant and minimum-phase / transfer-matrix
invertibility, and evaluation at Operating Points I and II in Lean with standard axioms.

## Main declarations

- `smibDf1Dx3`, `smibDf2Dx1`, `smibDf2Dx3`, `smibLinearT1`, `smibLinearT2`, `smibLinearA`,
  `smibLinearB`, `smibLinearC`, `smibLinearD`: Jacobian linearization matrices $(A, B, C, D)$ of
  the fifth-order CDM around an arbitrary operating point $x_0 \in \mathbb{R}^5$.
- `hasFDerivAt_cdmDrift`, `fderiv_cdmDrift`, `hasFDerivAt_cdmVd`, `hasFDerivAt_cdmVq`,
  `hasFDerivAt_cdmVt`, `hasFDerivAt_cdmOutput`, `fderiv_cdmOutput`,
  `cdmRhs_isLittleO_linearization`, `tendsto_cdmRhs_linearization_error`,
  `tendsto_cdmOutput_linearization_error`: Fréchet differentiability and small-signal deviation
  linearization bounds.
- `smibLinear_isControllable`, `smibLinear_isObservable`: symbolic PBH controllability and
  observability theorems for arbitrary `(c, x0)`.
- `smibRosenbrockMatrix`, `smibRosenbrockMatrix_det`, `smibRosenbrockMatrix_no_rhp_zeros`,
  `smibRosenbrockMatrix_det_eq_mul_mimoTransferFun`, `smibLinear_mimoTransferFun_isUnit_det`:
  exact symbolic Rosenbrock determinant
  $g_{11} g_{55} f_{42} f_{28} T_1 s$, absence of open right-half-plane invariant zeros, and
  invertibility of the MIMO transfer matrix away from $s = 0$ and eigenvalues of $A$.
- `opPoint1State`, `opPoint1Input`, `opPoint2State`, `cdmVt_opPoint1_ne_zero`,
  `smibLinearT1_opPoint1_ne_zero`, `smibLinear_opPoint1_isControllable`,
  `smibLinear_opPoint1_isObservable`, `smibLinear_opPoint1_no_rhp_zeros`,
  `smibLinear_opPoint1_mimoTransferFun_isUnit_det`, and Operating Point II counterparts:
  verified system-theoretic properties at the benchmark operating points.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`:
  - Section V, Step 1 (`\eqref{SMIB_linear}`, `\eqref{SMIB_linear1}`): deviation-variable
    linearization, Jacobian matrices `(A, B, C, D)`, partial derivatives, and $T_1, T_2$.
  - Section V, Steps 2–3: controllability, observability, and absence of right-half-plane zeros
    of the linearized MIMO SMIB model.
  - Section VI, Table II: benchmark Operating Points I and II (`opPoint1State`, `opPoint1Input`,
    `opPoint2State`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10889

open Filter Matrix Topology

/-! ### 1. Jacobian Linearization Matrices `(A, B, C, D)` -/

/-- Partial derivative $\partial f_1 / \partial x_3$ of the first CDM drift component with
respect to rotor angle $\delta = x_3$ evaluated at `x0`. -/
noncomputable def smibDf1Dx3 (c : CDMParams) (x0 : Fin 5 → ℝ) : ℝ :=
  -c.f12 * Real.sin (x0 2 - c.alpha) + c.f13 * Real.cos (x0 2 - c.alpha)

/-- Definitional equation for `smibDf1Dx3`. -/
theorem smibDf1Dx3_def (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibDf1Dx3 c x0 =
      -c.f12 * Real.sin (x0 2 - c.alpha) + c.f13 * Real.cos (x0 2 - c.alpha) := by rfl

@[simp, grind =]
theorem smibDf1Dx3_apply (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibDf1Dx3 c x0 =
      -c.f12 * Real.sin (x0 2 - c.alpha) + c.f13 * Real.cos (x0 2 - c.alpha) := by rfl

/-- Partial derivative $\partial f_2 / \partial x_1$ of the swing-equation drift component with
respect to transient voltage $E'_q = x_1$ evaluated at `x0`. -/
noncomputable def smibDf2Dx1 (c : CDMParams) (x0 : Fin 5 → ℝ) : ℝ :=
  2 * c.f21 * x0 0 + c.f22 * Real.cos (x0 2 - c.alpha) + c.f23 * Real.sin (x0 2 - c.alpha)

/-- Definitional equation for `smibDf2Dx1`. -/
theorem smibDf2Dx1_def (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibDf2Dx1 c x0 =
      2 * c.f21 * x0 0 + c.f22 * Real.cos (x0 2 - c.alpha) +
        c.f23 * Real.sin (x0 2 - c.alpha) := by rfl

@[simp, grind =]
theorem smibDf2Dx1_apply (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibDf2Dx1 c x0 =
      2 * c.f21 * x0 0 + c.f22 * Real.cos (x0 2 - c.alpha) +
        c.f23 * Real.sin (x0 2 - c.alpha) := by rfl

/-- Partial derivative $\partial f_2 / \partial x_3$ of the swing-equation drift component with
respect to rotor angle $\delta = x_3$ evaluated at `x0`. -/
noncomputable def smibDf2Dx3 (c : CDMParams) (x0 : Fin 5 → ℝ) : ℝ :=
  -c.f22 * x0 0 * Real.sin (x0 2 - c.alpha) + c.f23 * x0 0 * Real.cos (x0 2 - c.alpha) +
    c.f24 * (Real.cos (x0 2 - c.alpha) ^ 2 - Real.sin (x0 2 - c.alpha) ^ 2) +
    2 * (c.f26 - c.f25) * Real.sin (x0 2 - c.alpha) * Real.cos (x0 2 - c.alpha)

/-- Definitional equation for `smibDf2Dx3`. -/
theorem smibDf2Dx3_def (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibDf2Dx3 c x0 =
      -c.f22 * x0 0 * Real.sin (x0 2 - c.alpha) + c.f23 * x0 0 * Real.cos (x0 2 - c.alpha) +
        c.f24 * (Real.cos (x0 2 - c.alpha) ^ 2 - Real.sin (x0 2 - c.alpha) ^ 2) +
        2 * (c.f26 - c.f25) * Real.sin (x0 2 - c.alpha) * Real.cos (x0 2 - c.alpha) := by rfl

@[simp, grind =]
theorem smibDf2Dx3_apply (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibDf2Dx3 c x0 =
      -c.f22 * x0 0 * Real.sin (x0 2 - c.alpha) + c.f23 * x0 0 * Real.cos (x0 2 - c.alpha) +
        c.f24 * (Real.cos (x0 2 - c.alpha) ^ 2 - Real.sin (x0 2 - c.alpha) ^ 2) +
        2 * (c.f26 - c.f25) * Real.sin (x0 2 - c.alpha) * Real.cos (x0 2 - c.alpha) := by rfl

/-- Terminal-voltage sensitivity $T_1 = \partial V_t / \partial E'_q$ evaluated at `x0`. -/
noncomputable def smibLinearT1 (c : CDMParams) (x0 : Fin 5 → ℝ) : ℝ :=
  (cdmVd c x0 / cdmVt c x0) * c.Vd1 + (cdmVq c x0 / cdmVt c x0) * c.Vq1 +
    cdmVq c x0 / cdmVt c x0

/-- Definitional equation for `smibLinearT1`. -/
theorem smibLinearT1_def (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearT1 c x0 =
      (cdmVd c x0 / cdmVt c x0) * c.Vd1 + (cdmVq c x0 / cdmVt c x0) * c.Vq1 +
        cdmVq c x0 / cdmVt c x0 := by rfl

@[simp, grind =]
theorem smibLinearT1_apply (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearT1 c x0 =
      (cdmVd c x0 / cdmVt c x0) * c.Vd1 + (cdmVq c x0 / cdmVt c x0) * c.Vq1 +
        cdmVq c x0 / cdmVt c x0 := by rfl

/-- Cleared-denominator identity for `smibLinearT1` when `cdmVt c x0 ≠ 0`. -/
theorem smibLinearT1_mul_cdmVt (c : CDMParams) (x0 : Fin 5 → ℝ) (hVt : cdmVt c x0 ≠ 0) :
    smibLinearT1 c x0 * cdmVt c x0 = cdmVd c x0 * c.Vd1 + cdmVq c x0 * (c.Vq1 + 1) := by
  rw [smibLinearT1_def]
  field_simp
  ring

/-- Terminal-voltage sensitivity $T_2 = \partial V_t / \partial \delta$ evaluated at `x0`. -/
noncomputable def smibLinearT2 (c : CDMParams) (x0 : Fin 5 → ℝ) : ℝ :=
  -(cdmVd c x0 / cdmVt c x0) * c.Vd2 * Real.sin (x0 2 - c.alpha) +
    (cdmVd c x0 / cdmVt c x0) * c.Vd3 * Real.cos (x0 2 - c.alpha) -
    (cdmVq c x0 / cdmVt c x0) * c.Vq2 * Real.sin (x0 2 - c.alpha) +
    (cdmVq c x0 / cdmVt c x0) * c.Vq3 * Real.cos (x0 2 - c.alpha)

/-- Definitional equation for `smibLinearT2`. -/
theorem smibLinearT2_def (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearT2 c x0 =
      -(cdmVd c x0 / cdmVt c x0) * c.Vd2 * Real.sin (x0 2 - c.alpha) +
        (cdmVd c x0 / cdmVt c x0) * c.Vd3 * Real.cos (x0 2 - c.alpha) -
        (cdmVq c x0 / cdmVt c x0) * c.Vq2 * Real.sin (x0 2 - c.alpha) +
        (cdmVq c x0 / cdmVt c x0) * c.Vq3 * Real.cos (x0 2 - c.alpha) := by rfl

@[simp, grind =]
theorem smibLinearT2_apply (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearT2 c x0 =
      -(cdmVd c x0 / cdmVt c x0) * c.Vd2 * Real.sin (x0 2 - c.alpha) +
        (cdmVd c x0 / cdmVt c x0) * c.Vd3 * Real.cos (x0 2 - c.alpha) -
        (cdmVq c x0 / cdmVt c x0) * c.Vq2 * Real.sin (x0 2 - c.alpha) +
        (cdmVq c x0 / cdmVt c x0) * c.Vq3 * Real.cos (x0 2 - c.alpha) := by rfl

/-- Cleared-denominator identity for `smibLinearT2` when `cdmVt c x0 ≠ 0`. -/
theorem smibLinearT2_mul_cdmVt (c : CDMParams) (x0 : Fin 5 → ℝ) (hVt : cdmVt c x0 ≠ 0) :
    smibLinearT2 c x0 * cdmVt c x0 =
      cdmVd c x0 * (-c.Vd2 * Real.sin (x0 2 - c.alpha) + c.Vd3 * Real.cos (x0 2 - c.alpha)) +
        cdmVq c x0 * (-c.Vq2 * Real.sin (x0 2 - c.alpha) + c.Vq3 * Real.cos (x0 2 - c.alpha)) := by
  rw [smibLinearT2_def]
  field_simp
  ring

/-- Linearized $5 \times 5$ state matrix $A(x_0) = D f(x_0)$ of the fifth-order SMIB CDM. -/
noncomputable def smibLinearA (c : CDMParams) (x0 : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![c.f11, 0, smibDf1Dx3 c x0, 0, 0],
      ![smibDf2Dx1 c x0, c.f27, smibDf2Dx3 c x0, c.f28, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, c.f41, c.f42],
      ![0, c.f51, 0, 0, c.f52]]

/-- Definitional equation for `smibLinearA`. -/
theorem smibLinearA_def (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearA c x0 =
      Matrix.of
        ![![c.f11, 0, smibDf1Dx3 c x0, 0, 0],
          ![smibDf2Dx1 c x0, c.f27, smibDf2Dx3 c x0, c.f28, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 0, c.f41, c.f42],
          ![0, c.f51, 0, 0, c.f52]] := by rfl

@[simp, grind =]
theorem smibLinearA_apply (c : CDMParams) (x0 : Fin 5 → ℝ) (i j : Fin 5) :
    smibLinearA c x0 i j =
      ![![c.f11, 0, smibDf1Dx3 c x0, 0, 0],
        ![smibDf2Dx1 c x0, c.f27, smibDf2Dx3 c x0, c.f28, 0],
        ![0, 1, 0, 0, 0],
        ![0, 0, 0, c.f41, c.f42],
        ![0, c.f51, 0, 0, c.f52]] i j := by rfl

/-- Linearized $5 \times 2$ input matrix $B = g$ of the fifth-order SMIB CDM. -/
def smibLinearB (c : CDMParams) : Matrix (Fin 5) (Fin 2) ℝ :=
  cdmInput c

/-- Definitional equation for `smibLinearB`. -/
theorem smibLinearB_def (c : CDMParams) : smibLinearB c = cdmInput c := by rfl

@[simp, grind =]
theorem smibLinearB_apply (c : CDMParams) (i : Fin 5) (j : Fin 2) :
    smibLinearB c i j = cdmInput c i j := by rfl

/-- Linearized $2 \times 5$ output matrix $C(x_0) = D h(x_0)$ of the fifth-order SMIB CDM. -/
noncomputable def smibLinearC (c : CDMParams) (x0 : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of
    ![![smibLinearT1 c x0, 0, smibLinearT2 c x0, 0, 0],
      ![0, 1, 0, 0, 0]]

/-- Definitional equation for `smibLinearC`. -/
theorem smibLinearC_def (c : CDMParams) (x0 : Fin 5 → ℝ) :
    smibLinearC c x0 =
      Matrix.of
        ![![smibLinearT1 c x0, 0, smibLinearT2 c x0, 0, 0],
          ![0, 1, 0, 0, 0]] := by rfl

@[simp, grind =]
theorem smibLinearC_apply (c : CDMParams) (x0 : Fin 5 → ℝ) (i : Fin 2) (j : Fin 5) :
    smibLinearC c x0 i j =
      ![![smibLinearT1 c x0, 0, smibLinearT2 c x0, 0, 0],
        ![0, 1, 0, 0, 0]] i j := by rfl

/-- Linearized $2 \times 2$ direct feedthrough matrix $D = 0$ of the fifth-order SMIB CDM. -/
def smibLinearD : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Definitional equation for `smibLinearD`. -/
theorem smibLinearD_def : smibLinearD = 0 := by rfl

@[simp, grind =]
theorem smibLinearD_apply (i j : Fin 2) : smibLinearD i j = 0 := by rfl

/-! ### 2. Fréchet Derivatives and Small-Signal Linear Approximation -/

private lemma hasFDerivAt_coord (i : Fin 5) (x0 : Fin 5 → ℝ) :
    HasFDerivAt (fun x : Fin 5 → ℝ ↦ x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i) x0 :=
  hasFDerivAt_apply i x0

private lemma hasFDerivAt_cos_sub (alpha : ℝ) (x0 : Fin 5 → ℝ) :
    HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.cos (x 2 - alpha))
      ((-Real.sin (x0 2 - alpha)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) x0 :=
  ((hasFDerivAt_coord 2 x0).sub_const alpha).cos

private lemma hasFDerivAt_sin_sub (alpha : ℝ) (x0 : Fin 5 → ℝ) :
    HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (x 2 - alpha))
      ((Real.cos (x0 2 - alpha)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) x0 :=
  ((hasFDerivAt_coord 2 x0).sub_const alpha).sin

/-- Exact Fréchet derivative of `cdmDrift c` at any `x0 : Fin 5 → ℝ`, represented by
`smibLinearA c x0`. -/
theorem hasFDerivAt_cdmDrift (c : CDMParams) (x0 : Fin 5 → ℝ) :
    HasFDerivAt (cdmDrift c) (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap x0 := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · have hd :=
      (((hasFDerivAt_coord 0 x0).const_mul c.f11).add
        ((hasFDerivAt_cos_sub c.alpha x0).const_mul c.f12)).add
        ((hasFDerivAt_sin_sub c.alpha x0).const_mul c.f13)
    have heq :
        c.f11 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
          c.f12 • ((-Real.sin (x0 2 - c.alpha)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) +
          c.f13 • (Real.cos (x0 2 - c.alpha) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0).comp
            (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap := by
      ext v
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      ring
    have hfun :
        (fun x : Fin 5 → ℝ ↦ cdmDrift c x 0) =
          fun x : Fin 5 → ℝ ↦
            c.f11 * x 0 + c.f12 * Real.cos (x 2 - c.alpha) + c.f13 * Real.sin (x 2 - c.alpha) :=
      funext fun x ↦ cdmDrift_zero c x
    change HasFDerivAt (fun x : Fin 5 → ℝ ↦ cdmDrift c x 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0).comp
        (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap) x0
    rw [hfun, ← heq]
    exact hd
  · have h1 := ((hasFDerivAt_coord 0 x0).pow 2).const_mul c.f21
    have h2 := ((hasFDerivAt_coord 0 x0).const_mul c.f22).mul (hasFDerivAt_cos_sub c.alpha x0)
    have h3 := ((hasFDerivAt_coord 0 x0).const_mul c.f23).mul (hasFDerivAt_sin_sub c.alpha x0)
    have h4 :=
      ((hasFDerivAt_sin_sub c.alpha x0).const_mul c.f24).mul (hasFDerivAt_cos_sub c.alpha x0)
    have h5 := ((hasFDerivAt_cos_sub c.alpha x0).pow 2).const_mul c.f25
    have h6 := ((hasFDerivAt_sin_sub c.alpha x0).pow 2).const_mul c.f26
    have h7 := (hasFDerivAt_coord 1 x0).const_mul c.f27
    have h8 := (hasFDerivAt_coord 3 x0).const_mul c.f28
    have hd := ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8
    have hfun :
        (fun x : Fin 5 → ℝ ↦ cdmDrift c x 1) =
          fun x : Fin 5 → ℝ ↦
            c.f21 * x 0 ^ 2 + c.f22 * x 0 * Real.cos (x 2 - c.alpha) +
              c.f23 * x 0 * Real.sin (x 2 - c.alpha) +
              c.f24 * Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha) +
              c.f25 * Real.cos (x 2 - c.alpha) ^ 2 + c.f26 * Real.sin (x 2 - c.alpha) ^ 2 +
              c.f27 * x 1 + c.f28 * x 3 := by
      funext x
      exact cdmDrift_one c x
    change HasFDerivAt (fun x : Fin 5 → ℝ ↦ cdmDrift c x 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1).comp
        (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap) x0
    rw [hfun]
    refine hd.congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    ring
  · have hd := (hasFDerivAt_coord 1 x0).sub_const (1 : ℝ)
    have heq :
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2).comp
            (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap := by
      ext v
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hfun :
        (fun x : Fin 5 → ℝ ↦ cdmDrift c x 2) = fun x : Fin 5 → ℝ ↦ x 1 - 1 :=
      funext fun x ↦ cdmDrift_two c x
    change HasFDerivAt (fun x : Fin 5 → ℝ ↦ cdmDrift c x 2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2).comp
        (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap) x0
    rw [hfun, ← heq]
    exact hd
  · have hd :=
      ((hasFDerivAt_coord 3 x0).const_mul c.f41).add ((hasFDerivAt_coord 4 x0).const_mul c.f42)
    have heq :
        c.f41 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3 +
          c.f42 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3).comp
            (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap := by
      ext v
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hfun :
        (fun x : Fin 5 → ℝ ↦ cdmDrift c x 3) = fun x : Fin 5 → ℝ ↦ c.f41 * x 3 + c.f42 * x 4 :=
      funext fun x ↦ cdmDrift_three c x
    change HasFDerivAt (fun x : Fin 5 → ℝ ↦ cdmDrift c x 3)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3).comp
        (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap) x0
    rw [hfun, ← heq]
    exact hd
  · have hd :=
      ((hasFDerivAt_coord 1 x0).const_mul c.f51).add ((hasFDerivAt_coord 4 x0).const_mul c.f52)
    have heq :
        c.f51 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 +
          c.f52 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4).comp
            (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap := by
      ext v
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hfun :
        (fun x : Fin 5 → ℝ ↦ cdmDrift c x 4) = fun x : Fin 5 → ℝ ↦ c.f51 * x 1 + c.f52 * x 4 :=
      funext fun x ↦ cdmDrift_four c x
    change HasFDerivAt (fun x : Fin 5 → ℝ ↦ cdmDrift c x 4)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4).comp
        (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap) x0
    rw [hfun, ← heq]
    exact hd

/-- Exact `fderiv` of `cdmDrift c` at `x0 : Fin 5 → ℝ`. -/
theorem fderiv_cdmDrift (c : CDMParams) (x0 : Fin 5 → ℝ) :
    fderiv ℝ (cdmDrift c) x0 = (Matrix.toLin' (smibLinearA c x0)).toContinuousLinearMap :=
  (hasFDerivAt_cdmDrift c x0).fderiv

/-- Underlying linear map of `fderiv ℝ (cdmDrift c) x0` equals
`Matrix.toLin' (smibLinearA c x0)`. -/
theorem toLinearMap_fderiv_cdmDrift (c : CDMParams) (x0 : Fin 5 → ℝ) :
    (fderiv ℝ (cdmDrift c) x0 : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) =
      Matrix.toLin' (smibLinearA c x0) := by
  rw [fderiv_cdmDrift]
  rfl

/-- Exact Fréchet derivative of the $d$-axis terminal voltage `cdmVd c` at `x0`. -/
theorem hasFDerivAt_cdmVd (c : CDMParams) (x0 : Fin 5 → ℝ) :
    HasFDerivAt (cdmVd c)
      (c.Vd1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
        (-c.Vd2 * Real.sin (x0 2 - c.alpha) + c.Vd3 * Real.cos (x0 2 - c.alpha)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) x0 := by
  have hd :=
    (((hasFDerivAt_coord 0 x0).const_mul c.Vd1).add
      ((hasFDerivAt_cos_sub c.alpha x0).const_mul c.Vd2)).add
      ((hasFDerivAt_sin_sub c.alpha x0).const_mul c.Vd3)
  have heq :
      c.Vd1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
        c.Vd2 • ((-Real.sin (x0 2 - c.alpha)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) +
        c.Vd3 • (Real.cos (x0 2 - c.alpha) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) =
        c.Vd1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
          (-c.Vd2 * Real.sin (x0 2 - c.alpha) + c.Vd3 * Real.cos (x0 2 - c.alpha)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2 := by
    ext v
    simp
    ring
  have hfun : cdmVd c = fun x : Fin 5 → ℝ ↦
      c.Vd1 * x 0 + c.Vd2 * Real.cos (x 2 - c.alpha) + c.Vd3 * Real.sin (x 2 - c.alpha) := by
    funext x
    exact cdmVd_def c x
  rw [hfun, ← heq]
  exact hd

/-- Exact Fréchet derivative of the $q$-axis terminal voltage `cdmVq c` at `x0`. -/
theorem hasFDerivAt_cdmVq (c : CDMParams) (x0 : Fin 5 → ℝ) :
    HasFDerivAt (cdmVq c)
      ((c.Vq1 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
        (-c.Vq2 * Real.sin (x0 2 - c.alpha) + c.Vq3 * Real.cos (x0 2 - c.alpha)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) x0 := by
  have hd :=
    ((((hasFDerivAt_coord 0 x0).const_mul c.Vq1).add
      ((hasFDerivAt_cos_sub c.alpha x0).const_mul c.Vq2)).add
      ((hasFDerivAt_sin_sub c.alpha x0).const_mul c.Vq3)).add (hasFDerivAt_coord 0 x0)
  have heq :
      c.Vq1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
        c.Vq2 • ((-Real.sin (x0 2 - c.alpha)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) +
        c.Vq3 • (Real.cos (x0 2 - c.alpha) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 =
        (c.Vq1 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
          (-c.Vq2 * Real.sin (x0 2 - c.alpha) + c.Vq3 * Real.cos (x0 2 - c.alpha)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2 := by
    ext v
    simp
    ring
  have hfun : cdmVq c = fun x : Fin 5 → ℝ ↦
      c.Vq1 * x 0 + c.Vq2 * Real.cos (x 2 - c.alpha) + c.Vq3 * Real.sin (x 2 - c.alpha) +
        x 0 := by
    funext x
    exact cdmVq_def c x
  rw [hfun, ← heq]
  exact hd

/-- Exact Fréchet derivative of the terminal voltage magnitude `cdmVt c` at `x0` when
`cdmVt c x0 ≠ 0`. -/
theorem hasFDerivAt_cdmVt (c : CDMParams) (x0 : Fin 5 → ℝ) (hVt : cdmVt c x0 ≠ 0) :
    HasFDerivAt (cdmVt c)
      (smibLinearT1 c x0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
        smibLinearT2 c x0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) x0 := by
  have hsq : cdmVd c x0 ^ 2 + cdmVq c x0 ^ 2 ≠ 0 := by
    intro h0
    apply hVt
    rw [cdmVt_def, h0, Real.sqrt_zero]
  have hd := (((hasFDerivAt_cdmVd c x0).pow 2).add ((hasFDerivAt_cdmVq c x0).pow 2)).sqrt hsq
  have hfun : cdmVt c = fun x : Fin 5 → ℝ ↦
      Real.sqrt (((fun y ↦ cdmVd c y ^ 2) + fun y ↦ cdmVq c y ^ 2) x) :=
    funext fun x ↦ cdmVt_def c x
  rw [hfun]
  refine hd.congr_fderiv ?_
  have hVt' : Real.sqrt (cdmVd c x0 ^ 2 + cdmVq c x0 ^ 2) ≠ 0 := by rwa [← cdmVt_def]
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, smul_eq_mul,
    smibLinearT1_def, smibLinearT2_def, ← cdmVt_def]
  field_simp
  ring

/-- Exact Fréchet derivative of the regulated output map `cdmOutput c` at `x0` when
`cdmVt c x0 ≠ 0`, represented by `smibLinearC c x0`. -/
theorem hasFDerivAt_cdmOutput (c : CDMParams) (x0 : Fin 5 → ℝ) (hVt : cdmVt c x0 ≠ 0) :
    HasFDerivAt (cdmOutput c) (Matrix.toLin' (smibLinearC c x0)).toContinuousLinearMap x0 := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · have heq :
        smibLinearT1 c x0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
          smibLinearT2 c x0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2 =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
            (Matrix.toLin' (smibLinearC c x0)).toContinuousLinearMap := by
      ext v
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hfun : (fun x : Fin 5 → ℝ ↦ cdmOutput c x 0) = cdmVt c :=
      funext fun x ↦ cdmOutput_zero c x
    change HasFDerivAt (fun x : Fin 5 → ℝ ↦ cdmOutput c x 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (Matrix.toLin' (smibLinearC c x0)).toContinuousLinearMap) x0
    rw [hfun, ← heq]
    exact hasFDerivAt_cdmVt c x0 hVt
  · have heq :
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
            (Matrix.toLin' (smibLinearC c x0)).toContinuousLinearMap := by
      ext v
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hfun : (fun x : Fin 5 → ℝ ↦ cdmOutput c x 1) = fun x : Fin 5 → ℝ ↦ x 1 :=
      funext fun x ↦ cdmOutput_one c x
    change HasFDerivAt (fun x : Fin 5 → ℝ ↦ cdmOutput c x 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (Matrix.toLin' (smibLinearC c x0)).toContinuousLinearMap) x0
    rw [hfun, ← heq]
    exact hasFDerivAt_coord 1 x0

/-- Exact `fderiv` of `cdmOutput c` at `x0` when `cdmVt c x0 ≠ 0`. -/
theorem fderiv_cdmOutput (c : CDMParams) (x0 : Fin 5 → ℝ) (hVt : cdmVt c x0 ≠ 0) :
    fderiv ℝ (cdmOutput c) x0 = (Matrix.toLin' (smibLinearC c x0)).toContinuousLinearMap :=
  (hasFDerivAt_cdmOutput c x0 hVt).fderiv

/-- Underlying linear map of `fderiv ℝ (cdmOutput c) x0` equals
`Matrix.toLin' (smibLinearC c x0)` when `cdmVt c x0 ≠ 0`. -/
theorem toLinearMap_fderiv_cdmOutput (c : CDMParams) (x0 : Fin 5 → ℝ) (hVt : cdmVt c x0 ≠ 0) :
    (fderiv ℝ (cdmOutput c) x0 : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      Matrix.toLin' (smibLinearC c x0) := by
  rw [fderiv_cdmOutput c x0 hVt]
  rfl

/-- Deviation-variable little-o linearization bound for the full state dynamics `cdmRhs` around
any equilibrium `(x0, u0)` (`\eqref{SMIB_linear}`). -/
theorem cdmRhs_isLittleO_linearization (c : CDMParams) (x0 : Fin 5 → ℝ) (u0 : Fin 2 → ℝ)
    (heq : cdmIsEquilibrium c x0 u0) (du : Fin 2 → ℝ) :
    (fun dx : Fin 5 → ℝ ↦
      cdmRhs c (x0 + dx) (u0 + du) - (smibLinearA c x0 *ᵥ dx + smibLinearB c *ᵥ du)) =o[𝓝 0]
        fun dx : Fin 5 → ℝ ↦ dx := by
  have hdrift :
      (fun dx : Fin 5 → ℝ ↦ cdmDrift c (x0 + dx) - cdmDrift c x0 - smibLinearA c x0 *ᵥ dx)
        =o[𝓝 0] fun dx : Fin 5 → ℝ ↦ dx := by
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
      hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_cdmDrift c x0)
  have hfun :
      (fun dx : Fin 5 → ℝ ↦
        cdmRhs c (x0 + dx) (u0 + du) - (smibLinearA c x0 *ᵥ dx + smibLinearB c *ᵥ du)) =
        fun dx : Fin 5 → ℝ ↦ cdmDrift c (x0 + dx) - cdmDrift c x0 - smibLinearA c x0 *ᵥ dx := by
    funext dx
    have h0 : cdmDrift c x0 + cdmInput c *ᵥ u0 = 0 := by
      rwa [cdmIsEquilibrium_def, cdmRhs_def] at heq
    rw [cdmRhs_def, smibLinearB_def, Matrix.mulVec_add]
    calc
      cdmDrift c (x0 + dx) + (cdmInput c *ᵥ u0 + cdmInput c *ᵥ du) -
          (smibLinearA c x0 *ᵥ dx + cdmInput c *ᵥ du)
          = cdmDrift c (x0 + dx) - (cdmDrift c x0 + cdmInput c *ᵥ u0) +
              (cdmInput c *ᵥ u0 + cdmInput c *ᵥ du) -
              (smibLinearA c x0 *ᵥ dx + cdmInput c *ᵥ du) := by rw [h0, sub_zero]
      _ = cdmDrift c (x0 + dx) - cdmDrift c x0 - smibLinearA c x0 *ᵥ dx := by abel
  rw [hfun]
  exact hdrift

/-- Small-signal relative remainder convergence `‖err(dx)‖ / ‖dx‖ → 0` for the linearized SMIB
state dynamics `\eqref{SMIB_linear}` around an equilibrium `(x0, u0)`. -/
theorem tendsto_cdmRhs_linearization_error (c : CDMParams) (x0 : Fin 5 → ℝ) (u0 : Fin 2 → ℝ)
    (heq : cdmIsEquilibrium c x0 u0) (du : Fin 2 → ℝ) :
    Tendsto
      (fun dx : Fin 5 → ℝ ↦
        ‖cdmRhs c (x0 + dx) (u0 + du) - (smibLinearA c x0 *ᵥ dx + smibLinearB c *ᵥ du)‖ /
          ‖dx‖)
      (𝓝 0) (𝓝 0) :=
  (cdmRhs_isLittleO_linearization c x0 u0 heq du).norm_norm.tendsto_div_nhds_zero

/-- Small-signal relative remainder convergence for the linearized SMIB output map
`y = C Δx + D Δu` (`\eqref{SMIB_linear}`) at any state `x0` with `cdmVt c x0 ≠ 0`. -/
theorem tendsto_cdmOutput_linearization_error (c : CDMParams) (x0 : Fin 5 → ℝ)
    (hVt : cdmVt c x0 ≠ 0) (du : Fin 2 → ℝ) :
    Tendsto
      (fun dx : Fin 5 → ℝ ↦
        ‖cdmOutput c (x0 + dx) - cdmOutput c x0 -
          (smibLinearC c x0 *ᵥ dx + smibLinearD *ᵥ du)‖ / ‖dx‖)
      (𝓝 0) (𝓝 0) := by
  have hout :
      (fun dx : Fin 5 → ℝ ↦ cdmOutput c (x0 + dx) - cdmOutput c x0 - smibLinearC c x0 *ᵥ dx)
        =o[𝓝 0] fun dx : Fin 5 → ℝ ↦ dx := by
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
      hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_cdmOutput c x0 hVt)
  simpa only [smibLinearD_def, Matrix.zero_mulVec, add_zero] using
    hout.norm_norm.tendsto_div_nhds_zero

/-! ### 3. Symbolic PBH Controllability and Observability -/

/-- **Symbolic PBH controllability** of the linearized fifth-order SMIB CDM around any operating
point `x0 : Fin 5 → ℝ`, assuming nonzero gains `g11`, `g55`, `f42`, and `f28`. -/
theorem smibLinear_isControllable (c : CDMParams) (x0 : Fin 5 → ℝ)
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0) :
    Matrix.IsControllable (smibLinearA c x0) (smibLinearB c) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hb0 : ((smibLinearB c)ᵀ.map (algebraMap ℝ ℂ) *ᵥ v) 0 = 0 := congrFun hBv 0
  have hb1 : ((smibLinearB c)ᵀ.map (algebraMap ℝ ℂ) *ᵥ v) 1 = 0 := congrFun hBv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply,
    Matrix.transpose_apply, smibLinearB_apply, cdmInput_def, Matrix.of_apply,
    Complex.coe_algebraMap] at hb0 hb1
  have hv0 : v 0 = 0 := by
    have hmul : (c.g11 : ℂ) * v 0 = 0 := by simpa using hb0
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hg11)
  have hv4 : v 4 = 0 := by
    have hmul : (c.g55 : ℂ) * v 4 = 0 := by simpa using hb1
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hg55)
  have ha1 : ((smibLinearA c x0)ᵀ.map (algebraMap ℝ ℂ) *ᵥ v) 1 = lam * v 1 := congrFun hAv 1
  have ha3 : ((smibLinearA c x0)ᵀ.map (algebraMap ℝ ℂ) *ᵥ v) 3 = lam * v 3 := congrFun hAv 3
  have ha4 : ((smibLinearA c x0)ᵀ.map (algebraMap ℝ ℂ) *ᵥ v) 4 = lam * v 4 := congrFun hAv 4
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply,
    Matrix.transpose_apply, smibLinearA_apply, Complex.coe_algebraMap] at ha1 ha3 ha4
  have hv3 : v 3 = 0 := by
    have hmul : (c.f42 : ℂ) * v 3 = 0 := by
      simpa [hv4] using ha4
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hf42)
  have hv1 : v 1 = 0 := by
    have hmul : (c.f28 : ℂ) * v 1 = 0 := by
      simpa [hv3] using ha3
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hf28)
  have hv2 : v 2 = 0 := by
    simpa [hv1, hv4] using ha1
  apply hv
  ext i
  fin_cases i <;> assumption

/-- **Symbolic PBH observability** of the linearized fifth-order SMIB CDM around any operating
point `x0 : Fin 5 → ℝ`, assuming `f42 ≠ 0`, `f28 ≠ 0`, `T1 ≠ 0`, and
`f11 * T2 - (∂f1/∂x3) * T1 ≠ 0`. -/
theorem smibLinear_isObservable (c : CDMParams) (x0 : Fin 5 → ℝ)
    (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0) (hT1 : smibLinearT1 c x0 ≠ 0)
    (hdet : c.f11 * smibLinearT2 c x0 - smibDf1Dx3 c x0 * smibLinearT1 c x0 ≠ 0) :
    Matrix.IsObservable (smibLinearA c x0) (smibLinearC c x0) := by
  rw [Matrix.isObservable_real_iff_pbh]
  intro lam v hv hAv hCv
  have hc0 : ((smibLinearC c x0).map (algebraMap ℝ ℂ) *ᵥ v) 0 = 0 := congrFun hCv 0
  have hc1 : ((smibLinearC c x0).map (algebraMap ℝ ℂ) *ᵥ v) 1 = 0 := congrFun hCv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply,
    smibLinearC_apply, Complex.coe_algebraMap] at hc0 hc1
  have hv1 : v 1 = 0 := by simpa using hc1
  have hc0' : (smibLinearT1 c x0 : ℂ) * v 0 + (smibLinearT2 c x0 : ℂ) * v 2 = 0 := by
    simpa using hc0
  have ha0 : ((smibLinearA c x0).map (algebraMap ℝ ℂ) *ᵥ v) 0 = lam * v 0 := congrFun hAv 0
  have ha1 : ((smibLinearA c x0).map (algebraMap ℝ ℂ) *ᵥ v) 1 = lam * v 1 := congrFun hAv 1
  have ha2 : ((smibLinearA c x0).map (algebraMap ℝ ℂ) *ᵥ v) 2 = lam * v 2 := congrFun hAv 2
  have ha3 : ((smibLinearA c x0).map (algebraMap ℝ ℂ) *ᵥ v) 3 = lam * v 3 := congrFun hAv 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply,
    smibLinearA_apply, Complex.coe_algebraMap] at ha0 ha1 ha2 ha3
  have hv2 : v 2 = 0 := by
    by_cases hlam : lam = 0
    · have ha0' : (c.f11 : ℂ) * v 0 + (smibDf1Dx3 c x0 : ℂ) * v 2 = 0 := by
        simpa [hlam] using ha0
      have hcomb :
          ((c.f11 * smibLinearT2 c x0 - smibDf1Dx3 c x0 * smibLinearT1 c x0 : ℝ) : ℂ) * v 2 =
            0 := by
        push_cast
        linear_combination (c.f11 : ℂ) * hc0' - (smibLinearT1 c x0 : ℂ) * ha0'
      exact (mul_eq_zero.mp hcomb).resolve_left (Complex.ofReal_ne_zero.mpr hdet)
    · have hmul : lam * v 2 = 0 := by simpa [hv1] using ha2.symm
      exact (mul_eq_zero.mp hmul).resolve_left hlam
  have hv0 : v 0 = 0 := by
    have hmul : (smibLinearT1 c x0 : ℂ) * v 0 = 0 := by simpa [hv2] using hc0'
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hT1)
  have hv3 : v 3 = 0 := by
    have hmul : (c.f28 : ℂ) * v 3 = 0 := by simpa [hv0, hv1, hv2] using ha1
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hf28)
  have hv4 : v 4 = 0 := by
    have hmul : (c.f42 : ℂ) * v 4 = 0 := by simpa [hv3] using ha3
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hf42)
  apply hv
  ext i
  fin_cases i <;> assumption

/-! ### 4. Rosenbrock System Matrix, Non-RHP Invariant Zeros, and Transfer Invertibility -/

/-- Complex Rosenbrock system matrix
`P(s) = [[s • 1 - A, -B], [C, 0]] : Matrix (Fin 5 ⊕ Fin 2) (Fin 5 ⊕ Fin 2) ℂ`
of the linearized fifth-order SMIB CDM around `x0`. -/
noncomputable def smibRosenbrockMatrix (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ) :
    Matrix (Fin 5 ⊕ Fin 2) (Fin 5 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks
    (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ))
    (-(smibLinearB c).map (algebraMap ℝ ℂ))
    ((smibLinearC c x0).map (algebraMap ℝ ℂ))
    0

/-- Definitional equation for `smibRosenbrockMatrix`. -/
theorem smibRosenbrockMatrix_def (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ) :
    smibRosenbrockMatrix c x0 s =
      Matrix.fromBlocks
        (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ))
        (-(smibLinearB c).map (algebraMap ℝ ℂ))
        ((smibLinearC c x0).map (algebraMap ℝ ℂ))
        0 := by rfl

@[simp, grind =]
theorem smibRosenbrockMatrix_apply_inl_inl (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ)
    (i j : Fin 5) :
    smibRosenbrockMatrix c x0 s (Sum.inl i) (Sum.inl j) =
      (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
        (smibLinearA c x0).map (algebraMap ℝ ℂ)) i j := by rfl

@[simp, grind =]
theorem smibRosenbrockMatrix_apply_inl_inr (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ)
    (i : Fin 5) (j : Fin 2) :
    smibRosenbrockMatrix c x0 s (Sum.inl i) (Sum.inr j) =
      (-(smibLinearB c).map (algebraMap ℝ ℂ)) i j := by rfl

@[simp, grind =]
theorem smibRosenbrockMatrix_apply_inr_inl (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ)
    (i : Fin 2) (j : Fin 5) :
    smibRosenbrockMatrix c x0 s (Sum.inr i) (Sum.inl j) =
      ((smibLinearC c x0).map (algebraMap ℝ ℂ)) i j := by rfl

@[simp, grind =]
theorem smibRosenbrockMatrix_apply_inr_inr (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ)
    (i j : Fin 2) :
    smibRosenbrockMatrix c x0 s (Sum.inr i) (Sum.inr j) = 0 := by rfl

private def rosenbrockRowEquiv : Fin 4 ⊕ Fin 3 ≃ Fin 5 ⊕ Fin 2 where
  toFun
    | Sum.inl 0 => Sum.inl 4
    | Sum.inl 1 => Sum.inl 0
    | Sum.inl 2 => Sum.inl 3
    | Sum.inl 3 => Sum.inl 1
    | Sum.inr 0 => Sum.inr 0
    | Sum.inr 1 => Sum.inr 1
    | Sum.inr 2 => Sum.inl 2
  invFun
    | Sum.inl 0 => Sum.inl 1
    | Sum.inl 1 => Sum.inl 3
    | Sum.inl 2 => Sum.inr 2
    | Sum.inl 3 => Sum.inl 2
    | Sum.inl 4 => Sum.inl 0
    | Sum.inr 0 => Sum.inr 0
    | Sum.inr 1 => Sum.inr 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

private def rosenbrockColEquiv : Fin 4 ⊕ Fin 3 ≃ Fin 5 ⊕ Fin 2 where
  toFun
    | Sum.inl 0 => Sum.inr 1
    | Sum.inl 1 => Sum.inr 0
    | Sum.inl 2 => Sum.inl 4
    | Sum.inl 3 => Sum.inl 3
    | Sum.inr 0 => Sum.inl 0
    | Sum.inr 1 => Sum.inl 1
    | Sum.inr 2 => Sum.inl 2
  invFun
    | Sum.inl 0 => Sum.inr 0
    | Sum.inl 1 => Sum.inr 1
    | Sum.inl 2 => Sum.inr 2
    | Sum.inl 3 => Sum.inl 3
    | Sum.inl 4 => Sum.inl 2
    | Sum.inr 0 => Sum.inl 1
    | Sum.inr 1 => Sum.inl 0
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

/-- Exact symbolic determinant of the SMIB Rosenbrock system matrix:
`(smibRosenbrockMatrix c x0 s).det` equals
`((c.g11 * c.g55 * c.f42 * c.f28 * smibLinearT1 c x0 : ℝ) : ℂ) * s`. -/
theorem smibRosenbrockMatrix_det (c : CDMParams) (x0 : Fin 5 → ℝ) (s : ℂ) :
    (smibRosenbrockMatrix c x0 s).det =
      ((c.g11 * c.g55 * c.f42 * c.f28 * smibLinearT1 c x0 : ℝ) : ℂ) * s := by
  let P := smibRosenbrockMatrix c x0 s
  let σ : Equiv.Perm (Fin 4 ⊕ Fin 3) := rosenbrockColEquiv.trans rosenbrockRowEquiv.symm
  have hσ_eq :
      σ = Equiv.swap (Sum.inl 1) (Sum.inr 0) *
        (Equiv.swap (Sum.inl 0) (Sum.inl 2) *
          Equiv.swap (Sum.inl 0) (Sum.inl 3) *
          Equiv.swap (Sum.inl 0) (Sum.inr 1)) := by
    ext (i | i) <;> fin_cases i <;> rfl
  have hσ_sign : Equiv.Perm.sign σ = 1 := by
    rw [hσ_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    rfl
  let Q : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℂ :=
    P.submatrix rosenbrockRowEquiv rosenbrockColEquiv
  have hQ_det : Q.det = P.det := by
    have hsub : Q = (P.submatrix rosenbrockRowEquiv rosenbrockRowEquiv).submatrix id σ := by
      ext x y
      simp [Q, σ]
    rw [hsub, Matrix.det_permute', hσ_sign, Units.val_one, Int.cast_one, one_mul,
      Matrix.det_submatrix_equiv_self]
  have hQ_zero : Q.toBlocks₂₁ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, P, rosenbrockRowEquiv, rosenbrockColEquiv, Matrix.toBlocks₂₁,
        Matrix.submatrix_apply, smibRosenbrockMatrix_apply_inl_inl,
        smibRosenbrockMatrix_apply_inl_inr, smibRosenbrockMatrix_apply_inr_inl,
        smibRosenbrockMatrix_apply_inr_inr, smibLinearA_apply, smibLinearB_apply,
        smibLinearC_apply, cdmInput_def]
  have hQ_block : Q = Matrix.fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ 0 Q.toBlocks₂₂ := by
    rw [← hQ_zero, Matrix.fromBlocks_toBlocks]
  have hU_tri : Q.toBlocks₁₁.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [Q, P, rosenbrockRowEquiv, rosenbrockColEquiv, Matrix.toBlocks₁₁,
        Matrix.submatrix_apply, smibRosenbrockMatrix_apply_inl_inl,
        smibRosenbrockMatrix_apply_inl_inr, smibLinearA_apply, smibLinearB_apply, cdmInput_def]
  have hU_det : Q.toBlocks₁₁.det =
      ((c.g11 * c.g55 * c.f42 * c.f28 : ℝ) : ℂ) := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_four]
    simp [Q, P, rosenbrockRowEquiv, rosenbrockColEquiv, Matrix.toBlocks₁₁,
      Matrix.submatrix_apply, smibRosenbrockMatrix_apply_inl_inl,
      smibRosenbrockMatrix_apply_inl_inr, smibLinearA_apply, smibLinearB_apply, cdmInput_def,
      Complex.coe_algebraMap, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    ring
  have hL_det : Q.toBlocks₂₂.det = (smibLinearT1 c x0 : ℂ) * s := by
    rw [Matrix.det_fin_three]
    simp [Q, P, rosenbrockRowEquiv, rosenbrockColEquiv, Matrix.toBlocks₂₂,
      Matrix.submatrix_apply, smibRosenbrockMatrix_apply_inl_inl,
      smibRosenbrockMatrix_apply_inr_inl, smibLinearA_apply, smibLinearC_apply,
      Complex.coe_algebraMap, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  rw [← hQ_det, hQ_block, Matrix.det_fromBlocks_zero₂₁, hU_det, hL_det]
  push_cast
  ring

/-- Nonvanishing of the SMIB Rosenbrock determinant at every nonzero complex frequency `s ≠ 0`
under `g11, g55, f42, f28, T1 ≠ 0`. -/
theorem smibRosenbrockMatrix_det_ne_zero (c : CDMParams) (x0 : Fin 5 → ℝ) {s : ℂ}
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0)
    (hT1 : smibLinearT1 c x0 ≠ 0) (hs : s ≠ 0) :
    (smibRosenbrockMatrix c x0 s).det ≠ 0 := by
  rw [smibRosenbrockMatrix_det]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hg11 hg55) hf42) hf28) hT1

/-- Absence of open right-half-plane (`0 < s.re`) invariant zeros for the linearized fifth-order
SMIB CDM under `g11, g55, f42, f28, T1 ≠ 0`. -/
theorem smibRosenbrockMatrix_no_rhp_zeros (c : CDMParams) (x0 : Fin 5 → ℝ) {s : ℂ}
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0)
    (hT1 : smibLinearT1 c x0 ≠ 0) (hre : 0 < s.re) :
    (smibRosenbrockMatrix c x0 s).det ≠ 0 :=
  smibRosenbrockMatrix_det_ne_zero c x0 hg11 hg55 hf42 hf28 hT1 fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre

/-- Schur-complement factorization relating the Rosenbrock system-matrix determinant to the MIMO
transfer-matrix determinant away from eigenvalues of `smibLinearA c x0`. -/
theorem smibRosenbrockMatrix_det_eq_mul_mimoTransferFun (c : CDMParams) (x0 : Fin 5 → ℝ) {s : ℂ}
    (hdet :
      (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ)).det ≠ 0) :
    (smibRosenbrockMatrix c x0 s).det =
      (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ)).det *
        (Matrix.mimoTransferFun ((smibLinearA c x0).map (algebraMap ℝ ℂ))
          ((smibLinearB c).map (algebraMap ℝ ℂ))
          ((smibLinearC c x0).map (algebraMap ℝ ℂ)) s).det := by
  let Aℂ := (smibLinearA c x0).map (algebraMap ℝ ℂ)
  let Bℂ := (smibLinearB c).map (algebraMap ℝ ℂ)
  let Cℂ := (smibLinearC c x0).map (algebraMap ℝ ℂ)
  let S := s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - Aℂ
  let _instInv : Invertible S := Matrix.invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr hdet)
  rw [smibRosenbrockMatrix_def, Matrix.det_fromBlocks₁₁ S (-Bℂ) Cℂ 0, Matrix.mimoTransferFun_def]
  congr 2
  rw [invOf_eq_nonsing_inv, Matrix.mul_neg, zero_sub, neg_neg]

/-- Invertibility of the $2 \times 2$ MIMO transfer matrix `Matrix.mimoTransferFun` of the
linearized fifth-order SMIB CDM at every `s ≠ 0` away from eigenvalues of `smibLinearA c x0`. -/
theorem smibLinear_mimoTransferFun_isUnit_det (c : CDMParams) (x0 : Fin 5 → ℝ) {s : ℂ}
    (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0) (hf42 : c.f42 ≠ 0) (hf28 : c.f28 ≠ 0)
    (hT1 : smibLinearT1 c x0 ≠ 0) (hs : s ≠ 0)
    (hdet :
      (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (smibLinearA c x0).map (algebraMap ℝ ℂ)).det ≠ 0) :
    IsUnit (Matrix.mimoTransferFun ((smibLinearA c x0).map (algebraMap ℝ ℂ))
      ((smibLinearB c).map (algebraMap ℝ ℂ))
      ((smibLinearC c x0).map (algebraMap ℝ ℂ)) s).det := by
  refine isUnit_iff_ne_zero.mpr ?_
  intro hG0
  apply smibRosenbrockMatrix_det_ne_zero c x0 hg11 hg55 hf42 hf28 hT1 hs
  rw [smibRosenbrockMatrix_det_eq_mul_mimoTransferFun c x0 hdet, hG0, mul_zero]

/-! ### 5. Benchmark Operating Points I & II (Table II) -/

/-- Nominal Operating Point I state vector
$[E'_{q0}, \omega_0, \delta_0, T_{m0}, G_{V0}]^{\mathrm{T}}$ from Table II. -/
def opPoint1State : Fin 5 → ℝ := ![1.1925, 1.0, 1.0, 1.0012, 1.0012]

/-- Definitional equation for `opPoint1State`. -/
theorem opPoint1State_def : opPoint1State = ![1.1925, 1.0, 1.0, 1.0012, 1.0012] := by rfl

@[simp, grind =]
theorem opPoint1State_apply (i : Fin 5) :
    opPoint1State i = ![1.1925, 1.0, 1.0, 1.0012, 1.0012] i := by rfl

/-- Nominal Operating Point I steady-state input vector $[E_{FD0}, u_{T0}]^{\mathrm{T}}$. -/
def opPoint1Input : Fin 2 → ℝ := ![2.529, 1.0512]

/-- Definitional equation for `opPoint1Input`. -/
theorem opPoint1Input_def : opPoint1Input = ![2.529, 1.0512] := by rfl

@[simp, grind =]
theorem opPoint1Input_apply (i : Fin 2) :
    opPoint1Input i = ![2.529, 1.0512] i := by rfl

/-- Loaded Operating Point II state vector
$[E'_{q0}, \omega_0, \delta_0, T_{m0}, G_{V0}]^{\mathrm{T}}$ from Table II. -/
def opPoint2State : Fin 5 → ℝ := ![1.6078, 1.0, 0.88676, 1.34899, 1.34899]

/-- Definitional equation for `opPoint2State`. -/
theorem opPoint2State_def : opPoint2State = ![1.6078, 1.0, 0.88676, 1.34899, 1.34899] := by rfl

@[simp, grind =]
theorem opPoint2State_apply (i : Fin 5) :
    opPoint2State i = ![1.6078, 1.0, 0.88676, 1.34899, 1.34899] i := by rfl

private lemma trig_bounds_of_Icc {theta : ℝ} (h0 : 0.8 ≤ theta) (h1 : theta ≤ 0.95) :
    0 ≤ Real.cos theta ∧ Real.cos theta ≤ 1 ∧ 0.65 ≤ Real.sin theta ∧ Real.sin theta ≤ 1 := by
  have hpi : theta ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos0 : 0 ≤ Real.cos theta :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], hpi⟩
  have hsin_gt : theta - theta ^ 3 / 6 < Real.sin theta := Real.sin_gt_sub_cube (by linarith)
  have hcube : theta ^ 3 ≤ 0.95 ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
  refine ⟨hcos0, Real.cos_le_one theta, ?_, Real.sin_le_one theta⟩
  linarith [show (0.95 : ℝ) ^ 3 / 6 < 0.145 by norm_num]

private lemma benchmark_f11 : benchmarkCDMParams.f11 = -0.5517 := by rw [benchmarkCDMParams_def]
private lemma benchmark_f12 : benchmarkCDMParams.f12 = 0.3822 := by rw [benchmarkCDMParams_def]
private lemma benchmark_f13 : benchmarkCDMParams.f13 = 0.0037 := by rw [benchmarkCDMParams_def]
private lemma benchmark_Vd1 : benchmarkCDMParams.Vd1 = -0.0249 := by rw [benchmarkCDMParams_def]
private lemma benchmark_Vd2 : benchmarkCDMParams.Vd2 = 0.0249 := by rw [benchmarkCDMParams_def]
private lemma benchmark_Vd3 : benchmarkCDMParams.Vd3 = -0.8037 := by rw [benchmarkCDMParams_def]
private lemma benchmark_Vq1 : benchmarkCDMParams.Vq1 = -0.3797 := by rw [benchmarkCDMParams_def]
private lemma benchmark_Vq2 : benchmarkCDMParams.Vq2 = 0.3797 := by rw [benchmarkCDMParams_def]
private lemma benchmark_Vq3 : benchmarkCDMParams.Vq3 = 0.0037 := by rw [benchmarkCDMParams_def]

private lemma benchmark_nondeg_of_bounds (x0 : Fin 5 → ℝ) (hEq : 1.19 ≤ x0 0)
    (hθ0 : 0.8 ≤ x0 2 - benchmarkCDMParams.alpha)
    (hθ1 : x0 2 - benchmarkCDMParams.alpha ≤ 0.95) :
    cdmVt benchmarkCDMParams x0 ≠ 0 ∧
      smibLinearT1 benchmarkCDMParams x0 ≠ 0 ∧
      benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams x0 -
        smibDf1Dx3 benchmarkCDMParams x0 * smibLinearT1 benchmarkCDMParams x0 ≠ 0 := by
  obtain ⟨hc0, hc1, hs0, hs1⟩ := trig_bounds_of_Icc hθ0 hθ1
  set c := Real.cos (x0 2 - benchmarkCDMParams.alpha)
  set s := Real.sin (x0 2 - benchmarkCDMParams.alpha)
  have hVd_neg : cdmVd benchmarkCDMParams x0 < 0 := by
    rw [cdmVd_def, benchmark_Vd1, benchmark_Vd2, benchmark_Vd3]
    change -0.0249 * x0 0 + 0.0249 * c + -0.8037 * s < 0
    nlinarith
  have hVq_pos : 0 < cdmVq benchmarkCDMParams x0 := by
    rw [cdmVq_def, benchmark_Vq1, benchmark_Vq2, benchmark_Vq3]
    change 0 < -0.3797 * x0 0 + 0.3797 * c + 0.0037 * s + x0 0
    nlinarith
  have hVt_pos : 0 < cdmVt benchmarkCDMParams x0 := by
    rw [cdmVt_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hVt_ne : cdmVt benchmarkCDMParams x0 ≠ 0 := hVt_pos.ne'
  have hT1_mul : 0 < smibLinearT1 benchmarkCDMParams x0 * cdmVt benchmarkCDMParams x0 := by
    rw [smibLinearT1_mul_cdmVt _ _ hVt_ne, benchmark_Vd1, benchmark_Vq1]
    nlinarith
  have hT1_ne : smibLinearT1 benchmarkCDMParams x0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hT1_mul
    exact lt_irrefl 0 hT1_mul
  have hobs_mul :
      0 < (benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams x0 -
        smibDf1Dx3 benchmarkCDMParams x0 * smibLinearT1 benchmarkCDMParams x0) *
          cdmVt benchmarkCDMParams x0 := by
    have hexpand :
        (benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams x0 -
          smibDf1Dx3 benchmarkCDMParams x0 * smibLinearT1 benchmarkCDMParams x0) *
            cdmVt benchmarkCDMParams x0 =
          benchmarkCDMParams.f11 *
              (smibLinearT2 benchmarkCDMParams x0 * cdmVt benchmarkCDMParams x0) -
            smibDf1Dx3 benchmarkCDMParams x0 *
              (smibLinearT1 benchmarkCDMParams x0 * cdmVt benchmarkCDMParams x0) := by ring
    rw [hexpand, smibLinearT2_mul_cdmVt _ _ hVt_ne, smibLinearT1_mul_cdmVt _ _ hVt_ne,
      cdmVd_def, cdmVq_def, smibDf1Dx3_def, benchmark_f11, benchmark_f12, benchmark_f13,
      benchmark_Vd1, benchmark_Vd2, benchmark_Vd3, benchmark_Vq1, benchmark_Vq2, benchmark_Vq3]
    have hc_def : Real.cos (x0 2 - benchmarkCDMParams.alpha) = c := rfl
    have hs_def : Real.sin (x0 2 - benchmarkCDMParams.alpha) = s := rfl
    rw [hc_def, hs_def]
    have hcs_le : c * s ≤ 1 := by nlinarith
    have hss_le : s * s ≤ 1 := by nlinarith
    have hEq_c : -0.0138 * x0 0 * c ≥ -0.0138 * x0 0 := by nlinarith
    have hEq_s : 0.276 * x0 0 * s ≥ 0.276 * x0 0 * 0.65 := by nlinarith
    nlinarith [sq_nonneg c]
  have hobs_ne :
      benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams x0 -
        smibDf1Dx3 benchmarkCDMParams x0 * smibLinearT1 benchmarkCDMParams x0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hobs_mul
    exact lt_irrefl 0 hobs_mul
  exact ⟨hVt_ne, hT1_ne, hobs_ne⟩

private lemma opPoint1_nondeg :
    cdmVt benchmarkCDMParams opPoint1State ≠ 0 ∧
      smibLinearT1 benchmarkCDMParams opPoint1State ≠ 0 ∧
      benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams opPoint1State -
        smibDf1Dx3 benchmarkCDMParams opPoint1State *
          smibLinearT1 benchmarkCDMParams opPoint1State ≠ 0 :=
  benchmark_nondeg_of_bounds opPoint1State (by simp [opPoint1State_def]; norm_num)
    (by simp [opPoint1State_def, benchmarkCDMParams_def]; linarith [Real.pi_lt_four])
    (by simp [opPoint1State_def, benchmarkCDMParams_def]; linarith [Real.pi_gt_three])

private lemma opPoint2_nondeg :
    cdmVt benchmarkCDMParams opPoint2State ≠ 0 ∧
      smibLinearT1 benchmarkCDMParams opPoint2State ≠ 0 ∧
      benchmarkCDMParams.f11 * smibLinearT2 benchmarkCDMParams opPoint2State -
        smibDf1Dx3 benchmarkCDMParams opPoint2State *
          smibLinearT1 benchmarkCDMParams opPoint2State ≠ 0 :=
  benchmark_nondeg_of_bounds opPoint2State (by simp [opPoint2State_def]; norm_num)
    (by simp [opPoint2State_def, benchmarkCDMParams_def]; linarith [Real.pi_lt_four])
    (by simp [opPoint2State_def, benchmarkCDMParams_def]; linarith [Real.pi_gt_three])

/-- Nonvanishing terminal voltage at Operating Point I (`cdmVt ≠ 0`). -/
theorem cdmVt_opPoint1_ne_zero : cdmVt benchmarkCDMParams opPoint1State ≠ 0 :=
  opPoint1_nondeg.1

/-- Nonvanishing voltage sensitivity `T1 ≠ 0` at Operating Point I. -/
theorem smibLinearT1_opPoint1_ne_zero : smibLinearT1 benchmarkCDMParams opPoint1State ≠ 0 :=
  opPoint1_nondeg.2.1

/-- Controllability of the linearized SMIB CDM at Operating Point I. -/
theorem smibLinear_opPoint1_isControllable :
    Matrix.IsControllable (smibLinearA benchmarkCDMParams opPoint1State)
      (smibLinearB benchmarkCDMParams) :=
  smibLinear_isControllable benchmarkCDMParams opPoint1State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])

/-- Observability of the linearized SMIB CDM at Operating Point I. -/
theorem smibLinear_opPoint1_isObservable :
    Matrix.IsObservable (smibLinearA benchmarkCDMParams opPoint1State)
      (smibLinearC benchmarkCDMParams opPoint1State) :=
  smibLinear_isObservable benchmarkCDMParams opPoint1State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    opPoint1_nondeg.2.1 opPoint1_nondeg.2.2

/-- Absence of open right-half-plane invariant zeros at Operating Point I. -/
theorem smibLinear_opPoint1_no_rhp_zeros {s : ℂ} (hre : 0 < s.re) :
    (smibRosenbrockMatrix benchmarkCDMParams opPoint1State s).det ≠ 0 :=
  smibRosenbrockMatrix_no_rhp_zeros benchmarkCDMParams opPoint1State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    opPoint1_nondeg.2.1 hre

/-- Invertibility of the MIMO transfer matrix at Operating Point I for `s ≠ 0` away from poles. -/
theorem smibLinear_opPoint1_mimoTransferFun_isUnit_det {s : ℂ} (hs : s ≠ 0)
    (hdet :
      (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
        (smibLinearA benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ)).det ≠ 0) :
    IsUnit (Matrix.mimoTransferFun
      ((smibLinearA benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ))
      ((smibLinearB benchmarkCDMParams).map (algebraMap ℝ ℂ))
      ((smibLinearC benchmarkCDMParams opPoint1State).map (algebraMap ℝ ℂ)) s).det :=
  smibLinear_mimoTransferFun_isUnit_det benchmarkCDMParams opPoint1State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    opPoint1_nondeg.2.1 hs hdet

/-- Nonvanishing terminal voltage at Operating Point II (`cdmVt ≠ 0`). -/
theorem cdmVt_opPoint2_ne_zero : cdmVt benchmarkCDMParams opPoint2State ≠ 0 :=
  opPoint2_nondeg.1

/-- Nonvanishing voltage sensitivity `T1 ≠ 0` at Operating Point II. -/
theorem smibLinearT1_opPoint2_ne_zero : smibLinearT1 benchmarkCDMParams opPoint2State ≠ 0 :=
  opPoint2_nondeg.2.1

/-- Controllability of the linearized SMIB CDM at Operating Point II. -/
theorem smibLinear_opPoint2_isControllable :
    Matrix.IsControllable (smibLinearA benchmarkCDMParams opPoint2State)
      (smibLinearB benchmarkCDMParams) :=
  smibLinear_isControllable benchmarkCDMParams opPoint2State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])

/-- Observability of the linearized SMIB CDM at Operating Point II. -/
theorem smibLinear_opPoint2_isObservable :
    Matrix.IsObservable (smibLinearA benchmarkCDMParams opPoint2State)
      (smibLinearC benchmarkCDMParams opPoint2State) :=
  smibLinear_isObservable benchmarkCDMParams opPoint2State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    opPoint2_nondeg.2.1 opPoint2_nondeg.2.2

/-- Absence of open right-half-plane invariant zeros at Operating Point II. -/
theorem smibLinear_opPoint2_no_rhp_zeros {s : ℂ} (hre : 0 < s.re) :
    (smibRosenbrockMatrix benchmarkCDMParams opPoint2State s).det ≠ 0 :=
  smibRosenbrockMatrix_no_rhp_zeros benchmarkCDMParams opPoint2State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    opPoint2_nondeg.2.1 hre

/-- Invertibility of the MIMO transfer matrix at Operating Point II for `s ≠ 0` away from poles. -/
theorem smibLinear_opPoint2_mimoTransferFun_isUnit_det {s : ℂ} (hs : s ≠ 0)
    (hdet :
      (s • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
        (smibLinearA benchmarkCDMParams opPoint2State).map (algebraMap ℝ ℂ)).det ≠ 0) :
    IsUnit (Matrix.mimoTransferFun
      ((smibLinearA benchmarkCDMParams opPoint2State).map (algebraMap ℝ ℂ))
      ((smibLinearB benchmarkCDMParams).map (algebraMap ℝ ℂ))
      ((smibLinearC benchmarkCDMParams opPoint2State).map (algebraMap ℝ ℂ)) s).det :=
  smibLinear_mimoTransferFun_isUnit_det benchmarkCDMParams opPoint2State
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    (by norm_num [benchmarkCDMParams_def]) (by norm_num [benchmarkCDMParams_def])
    opPoint2_nondeg.2.1 hs hdet

end Papers.arxiv_2502_10889

end
