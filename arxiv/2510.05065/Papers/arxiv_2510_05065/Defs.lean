module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $\mathcal{PT}$-Symmetry and Quasi-Integrability

Defines the Pauli and $\mathcal{PT}$-symmetry operators on scalar and
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$-valued fields, the zero-curvature tensor, the KdV Lax
pair and Miura–Gardner density recursion, quasi-KdV, quasi-NLS, and quasi-nonlocal NLS residuals
and charge densities, soliton profiles, and the $\mathfrak{sl}(2)$ loop-algebra Abelianization
gauge transformation.

## Main declarations

- `sigmaX`, `sigmaY`, `sigmaZ`, `sigmaPlus`, `sigmaMinus`: Pauli and ladder matrices built from
  `TauCeti.pauli`.
- `ptMat`, `ptScalar`, `ptReal`, `ptField`: parity and time-reversal ($\mathcal{PT}$) operators.
- `zeroCurvature`, `ptZeroCurvature`: direct and $\mathcal{PT}$-transformed zero-curvature forms.
- `kdvLaxA`, `kdvLaxB`, `kdvRecV`, `kdvRecDensity`: KdV Lax pair and Miura–Gardner recursion.
- `quasiKdVResidual`, `quasiKdVOneSoliton`, `quasiKdVTwoSoliton`: quasi-KdV equation and solitons.
- `quasiNLSResidual`, `nlsRecDensity`, `quasiNonlocalNLSResidual`, `nonlocalABKdVMultiSoliton`:
  quasi-NLS, Gutkin density recursion, quasi-nonlocal NLS, and nonlocal multi-solitons.
- `loopF`, `loopFPlus`, `loopFMinus`, `abelianizationGen`, `abelianizationGauge`,
  `gaugeTransformLax`: $\mathfrak{sl}(2)$ loop algebra and Abelianization gauge rotation.

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Sections 1–2
  (`Eq3`–`E65`, `NEq1`–`NEq6`).

## Formalization notes

None in definitions; statement discrepancies in `E53A`, `E80`, `Eq9`, and `E75` are documented in
`README.md#formalization-notes` and proved in the downstream modules.
-/

namespace Papers.arxiv_2510_05065

open Complex Matrix

@[expose] public section

/-- Alias for $2 \times 2$ complex matrices used in the $\mathfrak{su}(2)/\mathfrak{sl}(2)$ Lax
formalism. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- First Pauli matrix $\sigma_x = \sigma_1$ constructed via `TauCeti.pauli`. -/
noncomputable def sigmaX : Mat2 := TauCeti.pauli ![1, 0, 0]

/-- Second Pauli matrix $\sigma_y = \sigma_2$ constructed via `TauCeti.pauli`. -/
noncomputable def sigmaY : Mat2 := TauCeti.pauli ![0, 1, 0]

/-- Third Pauli matrix $\sigma_z = \sigma_3$ constructed via `TauCeti.pauli`. -/
noncomputable def sigmaZ : Mat2 := TauCeti.pauli ![0, 0, 1]

/-- Raising ladder matrix $\sigma_+ = \frac{1}{2}(\sigma_x + i \sigma_y)$. -/
noncomputable def sigmaPlus : Mat2 := ((1 / 2 : ℂ)) • (sigmaX + I • sigmaY)

/-- Lowering ladder matrix $\sigma_- = \frac{1}{2}(\sigma_x - i \sigma_y)$. -/
noncomputable def sigmaMinus : Mat2 := ((1 / 2 : ℂ)) • (sigmaX - I • sigmaY)

lemma sigmaX_def : sigmaX = TauCeti.pauli ![1, 0, 0] := rfl
lemma sigmaY_def : sigmaY = TauCeti.pauli ![0, 1, 0] := rfl
lemma sigmaZ_def : sigmaZ = TauCeti.pauli ![0, 0, 1] := rfl
lemma sigmaPlus_def : sigmaPlus = ((1 / 2 : ℂ)) • (sigmaX + I • sigmaY) := rfl
lemma sigmaMinus_def : sigmaMinus = ((1 / 2 : ℂ)) • (sigmaX - I • sigmaY) := rfl

@[simp]
lemma sigmaX_eq_of : sigmaX = !![(0 : ℂ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_def, TauCeti.pauli_apply]

@[simp]
lemma sigmaY_eq_of : sigmaY = !![(0 : ℂ), -I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaY_def, TauCeti.pauli_apply]

@[simp]
lemma sigmaZ_eq_of : sigmaZ = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZ_def, TauCeti.pauli_apply]

@[simp]
lemma sigmaPlus_eq_of : sigmaPlus = !![(0 : ℂ), 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaPlus_def]
  ring

@[simp]
lemma sigmaMinus_eq_of : sigmaMinus = !![(0 : ℂ), 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaMinus_def]
  ring

/-- Entrywise complex conjugation of a $2 \times 2$ complex matrix. -/
noncomputable def matConj (M : Mat2) : Mat2 := M.map star

lemma matConj_def (M : Mat2) : matConj M = M.map star := rfl

@[simp]
lemma matConj_apply (M : Mat2) (i j : Fin 2) : matConj M i j = star (M i j) := rfl

/-- Internal $\mathcal{PT}$-conjugation on $\mathrm{Mat}_{2 \times 2}(\mathbb{C})$ induced by
$\mathcal{P} = \sigma_x$ and $\mathcal{T} = \sigma_y K$, where $\sigma_x \sigma_y = i \sigma_3$. -/
noncomputable def ptMat (M : Mat2) : Mat2 := sigmaZ * matConj M * sigmaZ

lemma ptMat_def (M : Mat2) : ptMat M = sigmaZ * matConj M * sigmaZ := rfl

/-- Space-time $\mathcal{PT}$-transformation $u^{\mathcal{PT}}(x, t) = u^*(-x, -t)$ on a
complex-valued field. -/
noncomputable def ptScalar (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := star (u (-x) (-t))

lemma ptScalar_def (u : ℝ → ℝ → ℂ) : ptScalar u = fun x t ↦ star (u (-x) (-t)) := rfl

@[simp]
lemma ptScalar_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) : ptScalar u x t = star (u (-x) (-t)) := rfl

/-- Space-time $\mathcal{PT}$-transformation $u^{\mathcal{PT}}(x, t) = u(-x, -t)$ on a real-valued
field. -/
def ptReal (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := u (-x) (-t)

lemma ptReal_def (u : ℝ → ℝ → ℝ) : ptReal u = fun x t ↦ u (-x) (-t) := rfl

@[simp]
lemma ptReal_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : ptReal u x t = u (-x) (-t) := rfl

/-- Space-time $\mathcal{PT}$-transformation $M^{\mathcal{PT}}(x, t) = \mathcal{PT}(M(-x, -t))$ on
a matrix-valued field. -/
noncomputable def ptField (M : ℝ → ℝ → Mat2) (x t : ℝ) : Mat2 := ptMat (M (-x) (-t))

lemma ptField_def (M : ℝ → ℝ → Mat2) : ptField M = fun x t ↦ ptMat (M (-x) (-t)) := rfl

@[simp]
lemma ptField_apply (M : ℝ → ℝ → Mat2) (x t : ℝ) : ptField M x t = ptMat (M (-x) (-t)) := rfl

/-- A complex-valued field is $\mathcal{PT}$-even when $u^{\mathcal{PT}} = u$. -/
def IsPTEvenScalar (u : ℝ → ℝ → ℂ) : Prop := ∀ x t : ℝ, ptScalar u x t = u x t

/-- A complex-valued field is $\mathcal{PT}$-odd when $u^{\mathcal{PT}} = -u$. -/
def IsPTOddScalar (u : ℝ → ℝ → ℂ) : Prop := ∀ x t : ℝ, ptScalar u x t = -u x t

/-- A real-valued field is $\mathcal{PT}$-even when $u(-x, -t) = u(x, t)$. -/
def IsPTEvenReal (u : ℝ → ℝ → ℝ) : Prop := ∀ x t : ℝ, ptReal u x t = u x t

/-- A real-valued field is $\mathcal{PT}$-odd when $u(-x, -t) = -u(x, t)$. -/
def IsPTOddReal (u : ℝ → ℝ → ℝ) : Prop := ∀ x t : ℝ, ptReal u x t = -u x t

/-- A matrix-valued field is $\mathcal{PT}$-even when $M^{\mathcal{PT}} = M$. -/
def IsPTEvenField (M : ℝ → ℝ → Mat2) : Prop := ∀ x t : ℝ, ptField M x t = M x t

/-- A matrix-valued field is $\mathcal{PT}$-odd when $M^{\mathcal{PT}} = -M$. -/
def IsPTOddField (M : ℝ → ℝ → Mat2) : Prop := ∀ x t : ℝ, ptField M x t = -M x t

lemma isPTEvenScalar_iff {u : ℝ → ℝ → ℂ} :
    IsPTEvenScalar u ↔ ∀ x t : ℝ, star (u (-x) (-t)) = u x t := Iff.rfl

lemma isPTOddScalar_iff {u : ℝ → ℝ → ℂ} :
    IsPTOddScalar u ↔ ∀ x t : ℝ, star (u (-x) (-t)) = -u x t := Iff.rfl

lemma isPTEvenReal_iff {u : ℝ → ℝ → ℝ} :
    IsPTEvenReal u ↔ ∀ x t : ℝ, u (-x) (-t) = u x t := Iff.rfl

lemma isPTOddReal_iff {u : ℝ → ℝ → ℝ} :
    IsPTOddReal u ↔ ∀ x t : ℝ, u (-x) (-t) = -u x t := Iff.rfl

lemma isPTEvenField_iff {M : ℝ → ℝ → Mat2} :
    IsPTEvenField M ↔ ∀ x t : ℝ, ptMat (M (-x) (-t)) = M x t := Iff.rfl

lemma isPTOddField_iff {M : ℝ → ℝ → Mat2} :
    IsPTOddField M ↔ ∀ x t : ℝ, ptMat (M (-x) (-t)) = -M x t := Iff.rfl

/-- Lie bracket $[A, B] = AB - BA$ on $\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
def lieBracket (A B : Mat2) : Mat2 := A * B - B * A

lemma lieBracket_def (A B : Mat2) : lieBracket A B = A * B - B * A := rfl

/-- Entrywise spatial derivative $\partial_x M(x, t)$ of a matrix field. -/
noncomputable def fieldDerivX (M : ℝ → ℝ → Mat2) (x t : ℝ) : Mat2 :=
  Matrix.of fun i j ↦ deriv (fun y ↦ M y t i j) x

/-- Entrywise temporal derivative $\partial_t M(x, t)$ of a matrix field. -/
noncomputable def fieldDerivT (M : ℝ → ℝ → Mat2) (x t : ℝ) : Mat2 :=
  Matrix.of fun i j ↦ deriv (fun s ↦ M x s i j) t

lemma fieldDerivX_apply (M : ℝ → ℝ → Mat2) (x t : ℝ) (i j : Fin 2) :
    fieldDerivX M x t i j = deriv (fun y ↦ M y t i j) x := rfl

lemma fieldDerivT_apply (M : ℝ → ℝ → Mat2) (x t : ℝ) (i j : Fin 2) :
    fieldDerivT M x t i j = deriv (fun s ↦ M x s i j) t := rfl

/-- Zero-curvature tensor $F_{tx} = \partial_t A - \partial_x B + [A, B]$ (`NEq8`). -/
noncomputable def zeroCurvature (A B : ℝ → ℝ → Mat2) (x t : ℝ) : Mat2 :=
  fieldDerivT A x t - fieldDerivX B x t + lieBracket (A x t) (B x t)

lemma zeroCurvature_def (A B : ℝ → ℝ → Mat2) (x t : ℝ) :
    zeroCurvature A B x t = fieldDerivT A x t - fieldDerivX B x t + lieBracket (A x t) (B x t) :=
  rfl

/-- $\mathcal{PT}$-transformed zero-curvature tensor
$F^{\mathcal{PT}}_{tx} = -\partial_t A^{\mathcal{PT}} + \partial_x B^{\mathcal{PT}} +
[A^{\mathcal{PT}}, B^{\mathcal{PT}}]$ (`Eq3`). -/
noncomputable def ptZeroCurvature (A B : ℝ → ℝ → Mat2) (x t : ℝ) : Mat2 :=
  -fieldDerivT (ptField A) x t + fieldDerivX (ptField B) x t +
    lieBracket (ptField A x t) (ptField B x t)

lemma ptZeroCurvature_def (A B : ℝ → ℝ → Mat2) (x t : ℝ) :
    ptZeroCurvature A B x t =
      -fieldDerivT (ptField A) x t + fieldDerivX (ptField B) x t +
        lieBracket (ptField A x t) (ptField B x t) :=
  rfl

/-- Spatial KdV Lax component $A = \sigma_+ - \frac{u}{6}\sigma_-$ (`Eq6a`). -/
noncomputable def kdvLaxA (u : ℝ → ℝ → ℂ) (x t : ℝ) : Mat2 :=
  sigmaPlus - (u x t / 6) • sigmaMinus

/-- Temporal KdV Lax component
$B = \frac{1}{6}\left(u_x \sigma_3 - 2 u \sigma_+ + (u_{xx} + \frac{u^2}{3})\sigma_-\right)$
(`Eq6a`). -/
noncomputable def kdvLaxB (u : ℝ → ℝ → ℂ) (x t : ℝ) : Mat2 :=
  (1 / 6 : ℂ) •
    (deriv (fun y ↦ u y t) x • sigmaZ - (2 * u x t) • sigmaPlus +
      (iteratedDeriv 2 (fun y ↦ u y t) x + u x t ^ 2 / 3) • sigmaMinus)

lemma kdvLaxA_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    kdvLaxA u x t = sigmaPlus - (u x t / 6) • sigmaMinus := rfl

lemma kdvLaxB_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    kdvLaxB u x t =
      (1 / 6 : ℂ) •
        (deriv (fun y ↦ u y t) x • sigmaZ - (2 * u x t) • sigmaPlus +
          (iteratedDeriv 2 (fun y ↦ u y t) x + u x t ^ 2 / 3) • sigmaMinus) :=
  rfl

/-- KdV equation residual $u_t - u u_x - u_{xxx}$ (`E25`). -/
noncomputable def kdvResidual (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ u x s) t - u x t * deriv (fun y ↦ u y t) x -
    iteratedDeriv 3 (fun y ↦ u y t) x

lemma kdvResidual_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    kdvResidual u x t =
      deriv (fun s ↦ u x s) t - u x t * deriv (fun y ↦ u y t) x -
        iteratedDeriv 3 (fun y ↦ u y t) x :=
  rfl

/-- Miura–Gardner density recursion $v_0 = u$,
$v_n = -i \partial_x v_{n-1} - \frac{1}{6}\sum_{m=0}^{n-2} v_{n-2-m} v_m$ (`E45`). -/
noncomputable def kdvRecV (u : ℝ → ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0 => u
  | n + 1 => fun x t ↦
      -I * deriv (fun y ↦ kdvRecV u n y t) x -
        (1 / 6 : ℂ) * ∑ m ∈ Finset.range n,
          if _h : m < n then kdvRecV u (n - 1 - m) x t * kdvRecV u m x t else 0
termination_by n => n

@[simp]
lemma kdvRecV_zero (u : ℝ → ℝ → ℂ) : kdvRecV u 0 = u := by
  simp [kdvRecV]

lemma kdvRecV_succ (u : ℝ → ℝ → ℂ) (n : ℕ) (x t : ℝ) :
    kdvRecV u (n + 1) x t =
      -I * deriv (fun y ↦ kdvRecV u n y t) x -
        (1 / 6 : ℂ) * ∑ m ∈ Finset.range n, kdvRecV u (n - 1 - m) x t * kdvRecV u m x t := by
  rw [kdvRecV]
  dsimp only
  have hsum :
      (∑ m ∈ Finset.range n,
        if _h : m < n then kdvRecV u (n - 1 - m) x t * kdvRecV u m x t else 0) =
      ∑ m ∈ Finset.range n, kdvRecV u (n - 1 - m) x t * kdvRecV u m x t :=
    Finset.sum_congr rfl fun m hm ↦ by
      have := Finset.mem_range.mp hm
      split_ifs
      rfl
  rw [hsum]

/-- KdV conserved charge density $\rho^{n+1} = 3 (-1)^n v_{2n}$ (`E51`). -/
noncomputable def kdvRecDensity (u : ℝ → ℝ → ℂ) (n : ℕ) (x t : ℝ) : ℂ :=
  3 * (-1 : ℂ) ^ n * kdvRecV u (2 * n) x t

lemma kdvRecDensity_def (u : ℝ → ℝ → ℂ) (n : ℕ) (x t : ℝ) :
    kdvRecDensity u n x t = 3 * (-1 : ℂ) ^ n * kdvRecV u (2 * n) x t := rfl

/-- Quasi-KdV equation residual $u_{d,t} - u_d u_{d,x} - u_{d,xxx} - \mathcal{Y}$ (`E33`). -/
noncomputable def quasiKdVResidual (u Y : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ u x s) t - u x t * deriv (fun y ↦ u y t) x -
    iteratedDeriv 3 (fun y ↦ u y t) x - Y x t

lemma quasiKdVResidual_def (u Y : ℝ → ℝ → ℂ) (x t : ℝ) :
    quasiKdVResidual u Y x t =
      deriv (fun s ↦ u x s) t - u x t * deriv (fun y ↦ u y t) x -
        iteratedDeriv 3 (fun y ↦ u y t) x - Y x t :=
  rfl

/-- Quasi-KdV 1-soliton profile (`NEq1`). -/
noncomputable def quasiKdVOneSoliton (eps1 eps2 k omega delta x t : ℝ) : ℝ :=
  (k ^ 2 / ((2 + eps2) * (1 - eps1 * k ^ 2))) *
    (Real.cosh ((k * x - omega * t + delta) / 2))⁻¹ ^ 2

lemma quasiKdVOneSoliton_def (eps1 eps2 k omega delta x t : ℝ) :
    quasiKdVOneSoliton eps1 eps2 k omega delta x t =
      (k ^ 2 / ((2 + eps2) * (1 - eps1 * k ^ 2))) *
        (Real.cosh ((k * x - omega * t + delta) / 2))⁻¹ ^ 2 :=
  rfl

/-- Auxiliary $\tau$-function for the quasi-KdV 2-soliton solution (`NEq2`). -/
noncomputable def quasiKdVTwoSolitonTau (k1 k2 omega1 omega2 delta1 delta2 bigDelta x t : ℝ) : ℝ :=
  let eta1 := k1 * x - omega1 * t + delta1 - bigDelta / 2
  let eta2 := k2 * x - omega2 * t + delta2 - bigDelta / 2
  Real.exp (bigDelta / 4) * Real.cosh ((eta1 + eta2) / 2) +
    Real.exp (-bigDelta / 4) * Real.cosh ((eta1 - eta2) / 2)

lemma quasiKdVTwoSolitonTau_def (k1 k2 omega1 omega2 delta1 delta2 bigDelta x t : ℝ) :
    quasiKdVTwoSolitonTau k1 k2 omega1 omega2 delta1 delta2 bigDelta x t =
      Real.exp (bigDelta / 4) *
          Real.cosh (((k1 * x - omega1 * t + delta1 - bigDelta / 2) +
            (k2 * x - omega2 * t + delta2 - bigDelta / 2)) / 2) +
        Real.exp (-bigDelta / 4) *
          Real.cosh (((k1 * x - omega1 * t + delta1 - bigDelta / 2) -
            (k2 * x - omega2 * t + delta2 - bigDelta / 2)) / 2) :=
  rfl

/-- Quasi-KdV 2-soliton profile $u_d^{\text{2-Sol}} = -\partial_x \partial_t \log \tau$
(`NEq2`). -/
noncomputable def quasiKdVTwoSoliton (k1 k2 omega1 omega2 delta1 delta2 bigDelta x t : ℝ) : ℝ :=
  -deriv (fun y ↦ deriv (fun s ↦
    Real.log (quasiKdVTwoSolitonTau k1 k2 omega1 omega2 delta1 delta2 bigDelta y s)) t) x

lemma quasiKdVTwoSoliton_def (k1 k2 omega1 omega2 delta1 delta2 bigDelta x t : ℝ) :
    quasiKdVTwoSoliton k1 k2 omega1 omega2 delta1 delta2 bigDelta x t =
      -deriv (fun y ↦ deriv (fun s ↦
        Real.log (quasiKdVTwoSolitonTau k1 k2 omega1 omega2 delta1 delta2 bigDelta y s)) t) x :=
  rfl

/-- Quasi-NLS residual $i q_{d,t} + \frac{1}{2} q_{d,xx} - \kappa |q_d|^2 q_d - \mathcal{Y}$
(`E66`). -/
noncomputable def quasiNLSResidual (kappa : ℝ) (q Y : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  I * deriv (fun s ↦ q x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ q y t) x -
    (kappa : ℂ) * (Complex.normSq (q x t) : ℂ) * q x t - Y x t

lemma quasiNLSResidual_def (kappa : ℝ) (q Y : ℝ → ℝ → ℂ) (x t : ℝ) :
    quasiNLSResidual kappa q Y x t =
      I * deriv (fun s ↦ q x s) t + (1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ q y t) x -
        (kappa : ℂ) * (Complex.normSq (q x t) : ℂ) * q x t - Y x t :=
  rfl

/-- Gutkin density recursion for the NLS hierarchy (`E68` recursion). -/
noncomputable def nlsRecDensity (kappa : ℝ) (q : ℝ → ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0 => fun x t ↦ (Complex.normSq (q x t) : ℂ)
  | n + 1 => fun x t ↦
      (1 / 2 : ℂ) *
          (star (q x t) * deriv (fun y ↦ nlsRecDensity kappa q n y t / star (q y t)) x -
            star (deriv (fun y ↦ q y t) x) * (nlsRecDensity kappa q n x t / star (q x t))) -
        if n = 0 then 0 else
          (kappa : ℂ) * ∑ p ∈ Finset.antidiagonal (n - 1),
            if _h : p.1 + p.2 = n - 1 then
              nlsRecDensity kappa q p.1 x t * nlsRecDensity kappa q p.2 x t
            else 0
termination_by n => n

@[simp]
lemma nlsRecDensity_zero (kappa : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsRecDensity kappa q 0 x t = (Complex.normSq (q x t) : ℂ) := by
  simp [nlsRecDensity]

lemma nlsRecDensity_one (kappa : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsRecDensity kappa q 1 x t =
      (1 / 2 : ℂ) *
        (star (q x t) * deriv (fun y ↦ (Complex.normSq (q y t) : ℂ) / star (q y t)) x -
          star (deriv (fun y ↦ q y t) x) * ((Complex.normSq (q x t) : ℂ) / star (q x t))) := by
  rw [nlsRecDensity]
  simp

lemma nlsRecDensity_succ_succ (kappa : ℝ) (q : ℝ → ℝ → ℂ) (m : ℕ) (x t : ℝ) :
    nlsRecDensity kappa q (m + 2) x t =
      (1 / 2 : ℂ) *
          (star (q x t) * deriv (fun y ↦ nlsRecDensity kappa q (m + 1) y t / star (q y t)) x -
            star (deriv (fun y ↦ q y t) x) *
              (nlsRecDensity kappa q (m + 1) x t / star (q x t))) -
        (kappa : ℂ) * ∑ p ∈ Finset.antidiagonal m,
          nlsRecDensity kappa q p.1 x t * nlsRecDensity kappa q p.2 x t := by
  rw [nlsRecDensity]
  dsimp only
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hsum :
      (∑ p ∈ Finset.antidiagonal m,
        if _h : p.1 + p.2 = m then
          nlsRecDensity kappa q p.1 x t * nlsRecDensity kappa q p.2 x t
        else 0) =
      ∑ p ∈ Finset.antidiagonal m,
        nlsRecDensity kappa q p.1 x t * nlsRecDensity kappa q p.2 x t :=
    Finset.sum_congr rfl fun p hp ↦ by
      have := Finset.mem_antidiagonal.mp hp
      split_ifs
      rfl
  rw [hsum]

/-- Quasi-nonlocal NLS residual
$i q_{d,t}(x, t) - q_{d,xx}(x, t) - \sigma q_d(x, t) q_d^*(-x, t) q_d(x, t) - \mathcal{Y}(x, t)$
(`E73`). -/
noncomputable def quasiNonlocalNLSResidual (sigma : ℝ) (q Y : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  I * deriv (fun s ↦ q x s) t - iteratedDeriv 2 (fun y ↦ q y t) x -
    (sigma : ℂ) * q x t * star (q (-x) t) * q x t - Y x t

lemma quasiNonlocalNLSResidual_def (sigma : ℝ) (q Y : ℝ → ℝ → ℂ) (x t : ℝ) :
    quasiNonlocalNLSResidual sigma q Y x t =
      I * deriv (fun s ↦ q x s) t - iteratedDeriv 2 (fun y ↦ q y t) x -
        (sigma : ℂ) * q x t * star (q (-x) t) * q x t - Y x t :=
  rfl

/-- One-soliton solution of the nonlocal NLS equation (`NEq4`). -/
noncomputable def nonlocalNLSOneSoliton (eta1 eta2 theta1 theta2 x t : ℝ) : ℂ :=
  (-2 * ((eta1 + eta2 : ℝ) : ℂ)) *
    (Complex.exp (I * ((theta1 - 4 * eta2 ^ 2 * t : ℝ) : ℂ) - ((eta2 * x : ℝ) : ℂ)) /
      (1 + Complex.exp (I * ((theta1 + theta2 + 4 * (eta1 ^ 2 - eta2 ^ 2) * t : ℝ) : ℂ) -
        ((2 * (eta1 + eta2) * x : ℝ) : ℂ))))

lemma nonlocalNLSOneSoliton_def (eta1 eta2 theta1 theta2 x t : ℝ) :
    nonlocalNLSOneSoliton eta1 eta2 theta1 theta2 x t =
      (-2 * ((eta1 + eta2 : ℝ) : ℂ)) *
        (Complex.exp (I * ((theta1 - 4 * eta2 ^ 2 * t : ℝ) : ℂ) - ((eta2 * x : ℝ) : ℂ)) /
          (1 + Complex.exp (I * ((theta1 + theta2 + 4 * (eta1 ^ 2 - eta2 ^ 2) * t : ℝ) : ℂ) -
            ((2 * (eta1 + eta2) * x : ℝ) : ℂ)))) :=
  rfl

/-- Multi-soliton solution of the nonlocal AB-KdV system (`NEq5`). -/
noncomputable def nonlocalABKdVMultiSoliton {N : ℕ} (K : (Fin N → Bool) → ℝ)
    (k : Fin N → ℝ) (x t : ℝ) : ℝ :=
  2 * iteratedDeriv 2 (fun y ↦ Real.log (∑ nu : Fin N → Bool,
    K nu * Real.cosh ((1 / 2 : ℝ) * ∑ j : Fin N,
      (if nu j then (1 : ℝ) else -1) * (k j * y - k j ^ 3 * t)))) x

lemma nonlocalABKdVMultiSoliton_def {N : ℕ} (K : (Fin N → Bool) → ℝ)
    (k : Fin N → ℝ) (x t : ℝ) :
    nonlocalABKdVMultiSoliton K k x t =
      2 * iteratedDeriv 2 (fun y ↦ Real.log (∑ nu : Fin N → Bool,
        K nu * Real.cosh ((1 / 2 : ℝ) * ∑ j : Fin N,
          (if nu j then (1 : ℝ) else -1) * (k j * y - k j ^ 3 * t)))) x :=
  rfl

/-- Diagonal $\mathfrak{sl}(2)$ loop-algebra generator $F^n = \lambda^n \sigma_3$ (`E57`). -/
noncomputable def loopF (lam : ℝ) (n : ℤ) : Mat2 := ((lam : ℂ) ^ n) • sigmaZ

/-- Off-diagonal $\mathfrak{sl}(2)$ loop-algebra generator
$F_+^n = \frac{\lambda^n}{\sqrt{2}}(\sigma_+ + \lambda \sigma_-)$ (`E57`). -/
noncomputable def loopFPlus (lam : ℝ) (n : ℤ) : Mat2 :=
  (((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ)) • (sigmaPlus + (lam : ℂ) • sigmaMinus)

/-- Off-diagonal $\mathfrak{sl}(2)$ loop-algebra generator
$F_-^n = \frac{\lambda^n}{\sqrt{2}}(\sigma_+ - \lambda \sigma_-)$ (`E57`). -/
noncomputable def loopFMinus (lam : ℝ) (n : ℤ) : Mat2 :=
  (((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ)) • (sigmaPlus - (lam : ℂ) • sigmaMinus)

lemma loopF_def (lam : ℝ) (n : ℤ) : loopF lam n = ((lam : ℂ) ^ n) • sigmaZ := rfl

lemma loopFPlus_def (lam : ℝ) (n : ℤ) :
    loopFPlus lam n =
      (((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ)) • (sigmaPlus + (lam : ℂ) • sigmaMinus) :=
  rfl

lemma loopFMinus_def (lam : ℝ) (n : ℤ) :
    loopFMinus lam n =
      (((lam : ℂ) ^ n) / (Real.sqrt 2 : ℂ)) • (sigmaPlus - (lam : ℂ) • sigmaMinus) :=
  rfl

/-- Truncated negative-grade loop-algebra generator
$G = \sum_{n=1}^{N} (\alpha_{-n} F_-^{-n} + \beta_{-n} F^{-n})$ in the Abelianization process
(`63`). -/
noncomputable def abelianizationGen (N : ℕ) (alpha beta : ℤ → ℝ → ℝ → ℂ) (lam x t : ℝ) : Mat2 :=
  ∑ n ∈ Finset.Icc 1 N,
    (alpha (-(n : ℤ)) x t • loopFMinus lam (-(n : ℤ)) +
      beta (-(n : ℤ)) x t • loopF lam (-(n : ℤ)))

lemma abelianizationGen_def (N : ℕ) (alpha beta : ℤ → ℝ → ℝ → ℂ) (lam x t : ℝ) :
    abelianizationGen N alpha beta lam x t =
      ∑ n ∈ Finset.Icc 1 N,
        (alpha (-(n : ℤ)) x t • loopFMinus lam (-(n : ℤ)) +
          beta (-(n : ℤ)) x t • loopF lam (-(n : ℤ))) :=
  rfl

/-- Abelianization gauge group element $g = \exp(G)$ (`63`). -/
noncomputable def abelianizationGauge (G : ℝ → ℝ → Mat2) (x t : ℝ) : Mat2 :=
  NormedSpace.exp (G x t)

lemma abelianizationGauge_def (G : ℝ → ℝ → Mat2) (x t : ℝ) :
    abelianizationGauge G x t = NormedSpace.exp (G x t) := rfl

/-- Gauge-rotated Lax connection component
$\tilde{L}_\mu^d = g L_\mu^d g^{-1} + (\partial_\mu g) g^{-1}$ (`63`). -/
noncomputable def gaugeTransformLax (g dL dG : Mat2) : Mat2 :=
  g * dL * g⁻¹ + dG * g⁻¹

lemma gaugeTransformLax_def (g dL dG : Mat2) :
    gaugeTransformLax g dL dG = g * dL * g⁻¹ + dG * g⁻¹ := rfl

/-- Line integral $\oint_\Gamma (A\,dx + B\,dt)$ around the oriented rectangle
$\{(-L, -\tau), (L, -\tau), (L, \tau), (-L, \tau)\}$ (`E77`). -/
noncomputable def squareLoopIntegral (A B : ℝ → ℝ → Mat2) (L tau : ℝ) : Mat2 :=
  Matrix.of fun i j ↦
    (∫ x in (-L)..L, A x (-tau) i j) + (∫ t in (-tau)..tau, B L t i j) -
      (∫ x in (-L)..L, A x tau i j) - (∫ t in (-tau)..tau, B (-L) t i j)

lemma squareLoopIntegral_def (A B : ℝ → ℝ → Mat2) (L tau : ℝ) :
    squareLoopIntegral A B L tau =
      Matrix.of fun i j ↦
        (∫ x in (-L)..L, A x (-tau) i j) + (∫ t in (-tau)..tau, B L t i j) -
          (∫ x in (-L)..L, A x tau i j) - (∫ t in (-tau)..tau, B (-L) t i j) :=
  rfl

@[simp]
lemma squareLoopIntegral_apply (A B : ℝ → ℝ → Mat2) (L tau : ℝ) (i j : Fin 2) :
    squareLoopIntegral A B L tau i j =
      (∫ x in (-L)..L, A x (-tau) i j) + (∫ t in (-tau)..tau, B L t i j) -
        (∫ x in (-L)..L, A x tau i j) - (∫ t in (-tau)..tau, B (-L) t i j) :=
  rfl

end

end Papers.arxiv_2510_05065
