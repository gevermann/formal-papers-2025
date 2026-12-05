module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wiener Plant Dynamics and Atracurium Pharmacokinetic-Pharmacodynamic Model

This module formalizes the continuous-time third-order Wiener compartmental plant, impulsive
state-jump smoothness relations, and the minimally parametrized pharmacokinetic-pharmacodynamic
(PKPD) model of the neuromuscular blockade (NMB) agent *atracurium* from Section II and
Subsection II-A of Medvedev, Proskurnikov, and Zhusubaliyev (`arXiv:2502.19878v1`).

## Main declarations

- **Continuous Wiener linear block**:
  - `Papers.«arxiv-2502.19878».wienerMatrix`, `Papers.«arxiv-2502.19878».inputVec`,
    `Papers.«arxiv-2502.19878».inputMatrix`, `Papers.«arxiv-2502.19878».outputRow`,
    `Papers.«arxiv-2502.19878».outputMatrix`, `Papers.«arxiv-2502.19878».linearOutput`.
  - Markov parameters and relative degree three:
    `Papers.«arxiv-2502.19878».outputRow_dotProduct_inputVec`,
    `Papers.«arxiv-2502.19878».outputMatrix_mul_inputMatrix`,
    `Papers.«arxiv-2502.19878».outputRow_dotProduct_wienerMatrix_mulVec_inputVec`,
    `Papers.«arxiv-2502.19878».outputMatrix_mul_wienerMatrix_mul_inputMatrix`,
    `Papers.«arxiv-2502.19878».outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec`,
    `Papers.«arxiv-2502.19878».outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_apply`,
    `outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec_ne_zero_iff`,
    `outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_ne_zero_iff`,
    `Papers.«arxiv-2502.19878».outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec_pos`,
    `Papers.«arxiv-2502.19878».outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_ne_zero`.
  - Metzler structure, Hurwitz characteristic polynomial, ODE trajectory, and jump smoothness:
    `Papers.«arxiv-2502.19878».isLowerTriangular_wienerMatrix`,
    `Papers.«arxiv-2502.19878».isMetzler_wienerMatrix`,
    `Papers.«arxiv-2502.19878».isMetzler_wienerMatrix_iff`,
    `Papers.«arxiv-2502.19878».isEntrywiseNonneg_exp_smul_wienerMatrix`,
    `Papers.«arxiv-2502.19878».trace_wienerMatrix`,
    `Papers.«arxiv-2502.19878».det_wienerMatrix`,
    `Papers.«arxiv-2502.19878».det_wienerMatrix_neg`,
    `Papers.«arxiv-2502.19878».isUnit_wienerMatrix`,
    `Papers.«arxiv-2502.19878».charpoly_wienerMatrix`,
    `Papers.«arxiv-2502.19878».isRoot_charpoly_wienerMatrix_iff`,
    `Papers.«arxiv-2502.19878».neg_of_isRoot_charpoly_wienerMatrix`,
    `Papers.«arxiv-2502.19878».wienerTrajectory`,
    `Papers.«arxiv-2502.19878».hasDerivAt_wienerTrajectory`,
    `Papers.«arxiv-2502.19878».wienerTrajectory_nonneg`,
    `Papers.«arxiv-2502.19878».hasDerivAt_comp_linearOutput_wienerTrajectory`,
    `Papers.«arxiv-2502.19878».linearOutput_add_smul_inputVec`,
    `Papers.«arxiv-2502.19878».linearOutput_wienerMatrix_mulVec_add_smul_inputVec`,
    `Papers.«arxiv-2502.19878».linearOutput_wienerMatrix_sq_mulVec_add_smul_inputVec`,
    `Papers.«arxiv-2502.19878».comp_linearOutput_add_smul_inputVec`,
    `Papers.«arxiv-2502.19878».deriv_comp_linearOutput_wienerMatrix_add_smul_inputVec`.
- **Atracurium PKPD model**:
  - Clinical constants `Papers.«arxiv-2502.19878».nmbV1`,
    `Papers.«arxiv-2502.19878».nmbV2`, `Papers.«arxiv-2502.19878».nmbV3`,
    `Papers.«arxiv-2502.19878».nmbC50`, `Papers.«arxiv-2502.19878».alphaMin`,
    `Papers.«arxiv-2502.19878».alphaMax`, `Papers.«arxiv-2502.19878».gammaMin`,
    `Papers.«arxiv-2502.19878».gammaMax`, `Papers.«arxiv-2502.19878».alphaBar`,
    `Papers.«arxiv-2502.19878».gammaBar`, together with
    `Papers.«arxiv-2502.19878».alphaBar_mem_Icc` and
    `Papers.«arxiv-2502.19878».gammaBar_mem_Icc`.
  - Pharmacokinetic matrix `Papers.«arxiv-2502.19878».nmbMatrix`,
    `Papers.«arxiv-2502.19878».nmb_decay_rates_strict_chain`,
    `Papers.«arxiv-2502.19878».nmb_gains_pos`,
    `Papers.«arxiv-2502.19878».isMetzler_nmbMatrix`, and population-mean evaluations
    `Papers.«arxiv-2502.19878».nmbMatrix_alphaBar_entries` and
    `Papers.«arxiv-2502.19878».abs_nmbMatrix_alphaBar_two_one_sub_lt`.
  - Pharmacodynamic Hill nonlinearity `Papers.«arxiv-2502.19878».hillOutput` and
    `Papers.«arxiv-2502.19878».nmbHillOutput`, with `hillOutput_zero`, `hillOutput_self`,
    `hillOutput_pos`, `hillOutput_le_hundred`, `hillOutput_lt_hundred`,
    `strictAntiOn_hillOutput`, `continuousOn_hillOutput`, `tendsto_hillOutput_atTop`,
    `hasDerivAt_hillOutput`, `deriv_hillOutput`, and `deriv_hillOutput_neg`.

## Source correspondence

- `EMBC25.tex`, Section `\label{sec:nonlin}` (with inter-firing
  solution formula `\label{eq:1d}` in Section III, lines 188--190):
  - `\label{eq:1_wiener}`, `\label{eq:1a}`, `\label{eq:1d}`: `wienerMatrix`, `outputRow`,
    `outputMatrix`, `linearOutput`, `wienerTrajectory`, `hasDerivAt_wienerTrajectory`.
  - `\label{eq:nonlin}`: `hasDerivAt_comp_linearOutput_wienerTrajectory`.
  - `\label{eq:2}`, `\label{CBLB}`: `inputVec`, `inputMatrix`, `outputRow_dotProduct_inputVec`,
    `outputMatrix_mul_inputMatrix`, `outputRow_dotProduct_wienerMatrix_mulVec_inputVec`,
    `outputMatrix_mul_wienerMatrix_mul_inputMatrix`,
    `outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec`,
    `outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_apply`,
    `linearOutput_add_smul_inputVec`, `linearOutput_wienerMatrix_mulVec_add_smul_inputVec`,
    `linearOutput_wienerMatrix_sq_mulVec_add_smul_inputVec`,
    `comp_linearOutput_add_smul_inputVec`,
    `deriv_comp_linearOutput_wienerMatrix_add_smul_inputVec`.
- `EMBC25.tex`, Subsection `\label{sec:PKPD}`:
  - `\label{eq:A_NMB}` and clinical parameter intervals (lines 146--168): `nmbV1`, `nmbV2`,
    `nmbV3`, `alphaMin`, `alphaMax`, `gammaMin`, `gammaMax`, `alphaBar`, `gammaBar`,
    `nmbMatrix`, `nmbMatrix_alphaBar_entries`, `abs_nmbMatrix_alphaBar_two_one_sub_lt`.
  - `\label{eq:nonlin_NMB}` and derivative formula (lines 150--153, 319): `nmbC50`,
    `hillOutput`, `nmbHillOutput`, `hillOutput_zero`, `hillOutput_self`,
    `strictAntiOn_hillOutput`, `continuousOn_hillOutput`, `tendsto_hillOutput_atTop`,
    `hasDerivAt_hillOutput`, `deriv_hillOutput_neg`.
-/

@[expose] public section

open Filter Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2502_19878

/-! ### 1. Continuous Wiener linear block and Markov parameters -/

/-- The `3 × 3` lower-bidiagonal compartmental state matrix
`[[-a₁, 0, 0], [g₁, -a₂, 0], [0, g₂, -a₃]]` of the continuous Wiener linear block. -/
def wienerMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-a₁, 0, 0], ![g₁, -a₂, 0], ![0, g₂, -a₃]]

/-- Definitional expansion of `wienerMatrix`. -/
theorem wienerMatrix_def (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ =
      Matrix.of ![![-a₁, 0, 0], ![g₁, -a₂, 0], ![0, g₂, -a₃]] :=
  rfl

@[simp, grind =]
theorem wienerMatrix_zero_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 0 0 = -a₁ :=
  rfl

@[simp, grind =]
theorem wienerMatrix_zero_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 0 1 = 0 :=
  rfl

@[simp, grind =]
theorem wienerMatrix_zero_two (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 0 2 = 0 :=
  rfl

@[simp, grind =]
theorem wienerMatrix_one_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 1 0 = g₁ :=
  rfl

@[simp, grind =]
theorem wienerMatrix_one_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 1 1 = -a₂ :=
  rfl

@[simp, grind =]
theorem wienerMatrix_one_two (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 1 2 = 0 :=
  rfl

@[simp, grind =]
theorem wienerMatrix_two_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 2 0 = 0 :=
  rfl

@[simp, grind =]
theorem wienerMatrix_two_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 2 1 = g₂ :=
  rfl

@[simp, grind =]
theorem wienerMatrix_two_two (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerMatrix a₁ a₂ a₃ g₁ g₂ 2 2 = -a₃ :=
  rfl

/-- Coordinate action `(wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) 0 = -a₁ * x 0`. -/
@[simp, grind =]
theorem wienerMatrix_mulVec_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) (x : Fin 3 → ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) 0 = -a₁ * x 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate action `(wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) 1 = g₁ * x 0 - a₂ * x 1`. -/
@[simp, grind =]
theorem wienerMatrix_mulVec_one (a₁ a₂ a₃ g₁ g₂ : ℝ) (x : Fin 3 → ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) 1 = g₁ * x 0 - a₂ * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Coordinate action `(wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) 2 = g₂ * x 1 - a₃ * x 2`. -/
@[simp, grind =]
theorem wienerMatrix_mulVec_two (a₁ a₂ a₃ g₁ g₂ : ℝ) (x : Fin 3 → ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) 2 = g₂ * x 1 - a₃ * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The impulsive bolus input vector `B = ![1, 0, 0]` entering the first compartment. -/
def inputVec : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Definitional expansion of `inputVec`. -/
theorem inputVec_def : inputVec = ![1, 0, 0] :=
  rfl

@[simp, grind =]
theorem inputVec_zero : inputVec 0 = 1 :=
  rfl

@[simp, grind =]
theorem inputVec_one : inputVec 1 = 0 :=
  rfl

@[simp, grind =]
theorem inputVec_two : inputVec 2 = 0 :=
  rfl

/-- The `3 × 1` input column matrix corresponding to `inputVec`. -/
def inputMatrix : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) inputVec

/-- Definitional expansion of `inputMatrix`. -/
theorem inputMatrix_def : inputMatrix = Matrix.replicateCol (Fin 1) inputVec :=
  rfl

@[simp, grind =]
theorem inputMatrix_apply (i : Fin 3) (j : Fin 1) : inputMatrix i j = inputVec i :=
  rfl

/-- The linear output row vector `C = ![0, 0, 1]` reading the effect-site third compartment. -/
def outputRow : Fin 3 → ℝ :=
  ![0, 0, 1]

/-- Definitional expansion of `outputRow`. -/
theorem outputRow_def : outputRow = ![0, 0, 1] :=
  rfl

@[simp, grind =]
theorem outputRow_zero : outputRow 0 = 0 :=
  rfl

@[simp, grind =]
theorem outputRow_one : outputRow 1 = 0 :=
  rfl

@[simp, grind =]
theorem outputRow_two : outputRow 2 = 1 :=
  rfl

/-- The `1 × 3` output row matrix corresponding to `outputRow`. -/
def outputMatrix : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.replicateRow (Fin 1) outputRow

/-- Definitional expansion of `outputMatrix`. -/
theorem outputMatrix_def : outputMatrix = Matrix.replicateRow (Fin 1) outputRow :=
  rfl

@[simp, grind =]
theorem outputMatrix_apply (i : Fin 1) (j : Fin 3) : outputMatrix i j = outputRow j :=
  rfl

/-- Linear block scalar output `ȳ = C x = outputRow ⬝ᵥ x`. -/
def linearOutput (x : Fin 3 → ℝ) : ℝ :=
  outputRow ⬝ᵥ x

/-- Definitional expansion of `linearOutput`. -/
theorem linearOutput_def (x : Fin 3 → ℝ) : linearOutput x = outputRow ⬝ᵥ x :=
  rfl

/-- Evaluating `linearOutput x` extracts the third state coordinate `x 2`. -/
@[simp, grind =]
theorem linearOutput_apply (x : Fin 3 → ℝ) : linearOutput x = x 2 := by
  simp [linearOutput, dotProduct, Fin.sum_univ_three]

/-- Matrix-vector evaluation `(outputMatrix *ᵥ x) 0` agrees with `linearOutput x`. -/
theorem outputMatrix_mulVec_zero (x : Fin 3 → ℝ) :
    (outputMatrix *ᵥ x) 0 = linearOutput x := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- First Markov parameter in vector form: `C B = 0`. -/
@[simp, grind =]
theorem outputRow_dotProduct_inputVec : outputRow ⬝ᵥ inputVec = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- First Markov parameter in matrix form: `C B = 0`. -/
@[simp, grind =]
theorem outputMatrix_mul_inputMatrix : outputMatrix * inputMatrix = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Second Markov parameter in vector form: `C A B = 0`. -/
@[simp, grind =]
theorem outputRow_dotProduct_wienerMatrix_mulVec_inputVec (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    outputRow ⬝ᵥ (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ inputVec) = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Second Markov parameter in matrix form: `C A B = 0`. -/
@[simp, grind =]
theorem outputMatrix_mul_wienerMatrix_mul_inputMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    outputMatrix * wienerMatrix a₁ a₂ a₃ g₁ g₂ * inputMatrix = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Third Markov parameter in vector form: `C A² B = g₁ * g₂`. -/
@[simp, grind =]
theorem outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    outputRow ⬝ᵥ ((wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) *ᵥ inputVec) = g₁ * g₂ := by
  simp [sq, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Third Markov parameter in matrix form: `(C A² B) 0 0 = g₁ * g₂`. -/
@[simp, grind =]
theorem outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_apply (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (outputMatrix * (wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) * inputMatrix : Matrix (Fin 1) (Fin 1) ℝ)
        0 0 = g₁ * g₂ := by
  rw [sq]
  simp [Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- The third Markov parameter `outputRow ⬝ᵥ (A² *ᵥ inputVec)` is nonzero if and only if both
compartmental gains `g₁` and `g₂` are nonzero. -/
theorem outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec_ne_zero_iff
    (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    outputRow ⬝ᵥ ((wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) *ᵥ inputVec) ≠ 0 ↔
      g₁ ≠ 0 ∧ g₂ ≠ 0 := by
  rw [outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec, mul_ne_zero_iff]

/-- The `1 × 1` matrix Markov parameter `C A² B` is nonzero if and only if `g₁ ≠ 0` and
`g₂ ≠ 0`. -/
theorem outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_ne_zero_iff
    (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    outputMatrix * (wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) * inputMatrix ≠ 0 ↔
      g₁ ≠ 0 ∧ g₂ ≠ 0 := by
  constructor
  · intro h
    rw [← mul_ne_zero_iff, ← outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_apply a₁ a₂ a₃ g₁ g₂]
    intro h0
    apply h
    ext i j
    fin_cases i
    fin_cases j
    exact h0
  · rintro ⟨hg₁, hg₂⟩ h0
    have hentry :
        (outputMatrix * (wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) * inputMatrix :
            Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := by
      rw [h0]; rfl
    rw [outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_apply] at hentry
    exact mul_ne_zero hg₁ hg₂ hentry

/-- For positive compartmental gains `0 < g₁` and `0 < g₂`, the third Markov parameter `C A² B` is
strictly positive. -/
theorem outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec_pos
    (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    0 < outputRow ⬝ᵥ ((wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) *ᵥ inputVec) := by
  rw [outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec]
  exact mul_pos hg₁ hg₂

/-- For positive compartmental gains `0 < g₁` and `0 < g₂`, the matrix product `C A² B` is
nonzero, witnessing relative degree three. -/
theorem outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_ne_zero
    (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    outputMatrix * (wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) * inputMatrix ≠ 0 :=
  (outputMatrix_mul_wienerMatrix_sq_mul_inputMatrix_ne_zero_iff a₁ a₂ a₃ g₁ g₂).mpr
    ⟨hg₁.ne', hg₂.ne'⟩

/-! ### 2. Metzler structure, Hurwitz spectrum, ODE flow, and jump smoothness -/

/-- Every Wiener compartmental matrix is lower triangular. -/
theorem isLowerTriangular_wienerMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The matrix exponential `exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)` is lower triangular for all
`t : ℝ`. -/
theorem isLowerTriangular_exp_smul_wienerMatrix (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    (NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)).IsLowerTriangular := by
  have hsmul : (t • wienerMatrix a₁ a₂ a₃ g₁ g₂).IsLowerTriangular := by
    intro i j hij
    simp [isLowerTriangular_wienerMatrix a₁ a₂ a₃ g₁ g₂ hij]
  exact Matrix.BlockTriangular.exp hsmul

/-- `wienerMatrix a₁ a₂ a₃ g₁ g₂` is Metzler whenever the gains `g₁` and `g₂` are nonnegative. -/
theorem isMetzler_wienerMatrix (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `wienerMatrix a₁ a₂ a₃ g₁ g₂` is Metzler if and only if `0 ≤ g₁` and `0 ≤ g₂`. -/
theorem isMetzler_wienerMatrix_iff (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).IsMetzler ↔ 0 ≤ g₁ ∧ 0 ≤ g₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hg₁, hg₂⟩ ↦ isMetzler_wienerMatrix a₁ a₂ a₃ hg₁ hg₂⟩
  · simpa using h.offDiag (by decide : (1 : Fin 3) ≠ 0)
  · simpa using h.offDiag (by decide : (2 : Fin 3) ≠ 1)

/-- For nonnegative gains `0 ≤ g₁`, `0 ≤ g₂` and nonnegative elapsed time `0 ≤ t`, the transition
matrix `exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_exp_smul_wienerMatrix (a₁ a₂ a₃ : ℝ) {g₁ g₂ t : ℝ}
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (ht : 0 ≤ t) :
    (NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)).IsEntrywiseNonneg :=
  (Matrix.isMetzler_iff_forall_exp_nonneg _).mp (isMetzler_wienerMatrix a₁ a₂ a₃ hg₁ hg₂) t ht

/-- Trace of `wienerMatrix a₁ a₂ a₃ g₁ g₂`. -/
theorem trace_wienerMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).trace = -(a₁ + a₂ + a₃) := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

/-- Determinant of the lower-triangular matrix `wienerMatrix a₁ a₂ a₃ g₁ g₂`. -/
theorem det_wienerMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).det = -(a₁ * a₂ * a₃) := by
  rw [Matrix.det_fin_three]
  simp

/-- When all three compartmental decay rates `a₁, a₂, a₃` are strictly positive, the determinant of
`wienerMatrix a₁ a₂ a₃ g₁ g₂` is strictly negative. -/
theorem det_wienerMatrix_neg {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (g₁ g₂ : ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).det < 0 := by
  rw [det_wienerMatrix]
  linarith [mul_pos (mul_pos ha₁ ha₂) ha₃]

/-- When `0 < a₁`, `0 < a₂`, and `0 < a₃`, `wienerMatrix a₁ a₂ a₃ g₁ g₂` is invertible. -/
theorem isUnit_wienerMatrix {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (g₁ g₂ : ℝ) :
    IsUnit (wienerMatrix a₁ a₂ a₃ g₁ g₂) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_wienerMatrix_neg ha₁ ha₂ ha₃ g₁ g₂).ne.isUnit

/-- Characteristic polynomial of `wienerMatrix a₁ a₂ a₃ g₁ g₂`, factoring into the three linear
compartmental factors `(X + C a₁) * (X + C a₂) * (X + C a₃)`. -/
theorem charpoly_wienerMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).charpoly =
      (X + C a₁) * (X + C a₂) * (X + C a₃) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Matrix.diagonal]

/-- The real roots of `(wienerMatrix a₁ a₂ a₃ g₁ g₂).charpoly` are precisely `-a₁`, `-a₂`, and
`-a₃`. -/
theorem isRoot_charpoly_wienerMatrix_iff (a₁ a₂ a₃ g₁ g₂ s : ℝ) :
    (wienerMatrix a₁ a₂ a₃ g₁ g₂).charpoly.IsRoot s ↔
      s = -a₁ ∨ s = -a₂ ∨ s = -a₃ := by
  rw [Polynomial.IsRoot.def, charpoly_wienerMatrix]
  simp only [eval_mul, eval_add, eval_X, eval_C, mul_eq_zero]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> simp

/-- Every real root of `(wienerMatrix a₁ a₂ a₃ g₁ g₂).charpoly` is strictly negative (Hurwitz)
when `0 < a₁`, `0 < a₂`, and `0 < a₃`. -/
theorem neg_of_isRoot_charpoly_wienerMatrix {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (g₁ g₂ : ℝ) {s : ℝ}
    (hs : (wienerMatrix a₁ a₂ a₃ g₁ g₂).charpoly.IsRoot s) :
    s < 0 := by
  rcases (isRoot_charpoly_wienerMatrix_iff a₁ a₂ a₃ g₁ g₂ s).mp hs with rfl | rfl | rfl <;>
    linarith

/-- Continuous-time state trajectory `t ↦ exp ((t - t₀) • A) *ᵥ v` of the linear autonomous system
`ẋ(t) = A x(t)` with post-firing state `v` at instant `t₀`. -/
noncomputable def wienerTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ)
    (v : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  NormedSpace.exp ((t - t₀) • A) *ᵥ v

/-- Definitional expansion of `wienerTrajectory`. -/
theorem wienerTrajectory_def (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ)
    (v : Fin 3 → ℝ) (t : ℝ) :
    wienerTrajectory A t₀ v t = NormedSpace.exp ((t - t₀) • A) *ᵥ v :=
  rfl

/-- At `t = t₀`, `wienerTrajectory A t₀ v t₀` evaluates to the initial vector `v`. -/
@[simp, grind =]
theorem wienerTrajectory_self (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ) (v : Fin 3 → ℝ) :
    wienerTrajectory A t₀ v t₀ = v := by
  simp [wienerTrajectory, NormedSpace.exp_zero]

/-- `wienerTrajectory A t₀ v` solves the linear vector ODE `ẋ(t) = A *ᵥ x(t)` for all `t : ℝ`. -/
theorem hasDerivAt_wienerTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ)
    (v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (wienerTrajectory A t₀ v) (A *ᵥ wienerTrajectory A t₀ v t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hshift : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 t :=
    (hasDerivAt_id t).sub_const t₀
  have hentry : ∀ j : Fin 3,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - t₀) • A) i j * v j)
        (((NormedSpace.exp ((t - t₀) • A) * A) i j) * v j) t := by
    intro j
    have hexp := (Matrix.hasDerivAt_exp_smul_const_apply A (t - t₀) i j).comp t hshift
    simpa [mul_one] using hexp.mul_const (v j)
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ j : Fin 3, NormedSpace.exp ((u - t₀) • A) i j * v j)
      (∑ j : Fin 3, (NormedSpace.exp ((t - t₀) • A) * A) i j * v j) t := by
    simp_rw [Fin.sum_univ_three]
    exact ((hentry 0).add (hentry 1)).add (hentry 2)
  have hcomm : NormedSpace.exp ((t - t₀) • A) * A = A * NormedSpace.exp ((t - t₀) • A) :=
    ((Commute.refl A).smul_left (t - t₀)).exp_left.eq
  have hval : (∑ j : Fin 3, (NormedSpace.exp ((t - t₀) • A) * A) i j * v j) =
      (A *ᵥ wienerTrajectory A t₀ v t) i := by
    change ((NormedSpace.exp ((t - t₀) • A) * A) *ᵥ v) i =
      (A *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ v)) i
    rw [hcomm, Matrix.mulVec_mulVec]
  simpa only [wienerTrajectory, Matrix.mulVec, dotProduct, hval] using hsum

/-- Forward-time nonnegativity of `wienerTrajectory` for Metzler compartmental gains and a
nonnegative initial state `v`. -/
theorem wienerTrajectory_nonneg (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    {t₀ t : ℝ} (ht : t₀ ≤ t) {v : Fin 3 → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin 3) :
    0 ≤ wienerTrajectory (wienerMatrix a₁ a₂ a₃ g₁ g₂) t₀ v t i :=
  (isEntrywiseNonneg_exp_smul_wienerMatrix a₁ a₂ a₃ hg₁ hg₂ (sub_nonneg.mpr ht)).mulVec_nonneg hv i

/-- Chain-rule time derivative of the measured output `t ↦ φ (linearOutput (wienerTrajectory ...))`
along any continuous-time linear trajectory. -/
theorem hasDerivAt_comp_linearOutput_wienerTrajectory {φ : ℝ → ℝ}
    (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ) (v : Fin 3 → ℝ) (t : ℝ)
    (hφ : DifferentiableAt ℝ φ (linearOutput (wienerTrajectory A t₀ v t))) :
    HasDerivAt (fun u : ℝ ↦ φ (linearOutput (wienerTrajectory A t₀ v u)))
      (deriv φ (linearOutput (wienerTrajectory A t₀ v t)) *
        linearOutput (A *ᵥ wienerTrajectory A t₀ v t)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ linearOutput (wienerTrajectory A t₀ v u))
      (linearOutput (A *ᵥ wienerTrajectory A t₀ v t)) t := by
    simpa only [linearOutput_apply] using
      (hasDerivAt_pi.mp (hasDerivAt_wienerTrajectory A t₀ v t)) 2
  exact hφ.hasDerivAt.comp t hlin

/-- Linear output `ȳ = C x` is continuous (invariant) across an impulsive bolus state jump
`x ↦ x + lam • inputVec`. -/
theorem linearOutput_add_smul_inputVec (x : Fin 3 → ℝ) (lam : ℝ) :
    linearOutput (x + lam • inputVec) = linearOutput x := by
  simp

/-- The first linear time derivative `C A x` is invariant across an impulsive bolus state jump
`x ↦ x + lam • inputVec`. -/
theorem linearOutput_wienerMatrix_mulVec_add_smul_inputVec (a₁ a₂ a₃ g₁ g₂ : ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) :
    linearOutput (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ (x + lam • inputVec)) =
      linearOutput (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) := by
  simp

/-- The second linear time derivative `C A² x` jumps by `lam * g₁ * g₂` across an impulsive bolus
state jump `x ↦ x + lam • inputVec`. -/
theorem linearOutput_wienerMatrix_sq_mulVec_add_smul_inputVec (a₁ a₂ a₃ g₁ g₂ : ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) :
    linearOutput ((wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) *ᵥ (x + lam • inputVec)) =
      linearOutput ((wienerMatrix a₁ a₂ a₃ g₁ g₂ ^ 2) *ᵥ x) + lam * g₁ * g₂ := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [linearOutput_def, dotProduct_add, dotProduct_smul, smul_eq_mul,
    outputRow_dotProduct_wienerMatrix_sq_mulVec_inputVec]
  ring

/-- For any readout function `φ`, the measured output `φ (linearOutput x)` is invariant across an
impulsive bolus state jump `x ↦ x + lam • inputVec`. -/
theorem comp_linearOutput_add_smul_inputVec (φ : ℝ → ℝ) (x : Fin 3 → ℝ) (lam : ℝ) :
    φ (linearOutput (x + lam • inputVec)) = φ (linearOutput x) := by
  rw [linearOutput_add_smul_inputVec]

/-- For any readout function `φ`, the chain-rule first time derivative
`deriv φ (linearOutput x) * linearOutput (A *ᵥ x)` of `y(t) = φ(C x(t))` is invariant across an
impulsive bolus state jump `x ↦ x + lam • inputVec`. -/
theorem deriv_comp_linearOutput_wienerMatrix_add_smul_inputVec (φ : ℝ → ℝ)
    (a₁ a₂ a₃ g₁ g₂ : ℝ) (x : Fin 3 → ℝ) (lam : ℝ) :
    deriv φ (linearOutput (x + lam • inputVec)) *
        linearOutput (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ (x + lam • inputVec)) =
      deriv φ (linearOutput x) * linearOutput (wienerMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ x) := by
  rw [linearOutput_add_smul_inputVec, linearOutput_wienerMatrix_mulVec_add_smul_inputVec]

/-! ### 3. Atracurium PKPD model: clinical parameters and PK state matrix -/

/-- First fixed pharmacokinetic rate coefficient `v₁ = 1` for atracurium. -/
def nmbV1 : ℝ := 1

/-- Second fixed pharmacokinetic rate coefficient `v₂ = 4` for atracurium. -/
def nmbV2 : ℝ := 4

/-- Third fixed pharmacokinetic rate coefficient `v₃ = 10` for atracurium. -/
def nmbV3 : ℝ := 10

/-- Half-maximal effect concentration `C₅₀ = 3.2425` (`μg ml⁻¹`) for atracurium. -/
noncomputable def nmbC50 : ℝ := 32425 / 10000

/-- Clinical lower bound `α_min = 0.0270` across the 48-patient cohort. -/
noncomputable def alphaMin : ℝ := 270 / 10000

/-- Clinical upper bound `α_max = 0.0524` across the 48-patient cohort. -/
noncomputable def alphaMax : ℝ := 524 / 10000

/-- Clinical lower bound `γ_min = 1.4030` across the 48-patient cohort. -/
noncomputable def gammaMin : ℝ := 14030 / 10000

/-- Clinical upper bound `γ_max = 5.5619` across the 48-patient cohort. -/
noncomputable def gammaMax : ℝ := 55619 / 10000

/-- Population mean pharmacokinetic parameter `ᾱ = 0.0374`. -/
noncomputable def alphaBar : ℝ := 374 / 10000

/-- Population mean pharmacodynamic Hill exponent `γ̄ = 2.6677`. -/
noncomputable def gammaBar : ℝ := 26677 / 10000

theorem nmbV1_def : nmbV1 = 1 := rfl
theorem nmbV2_def : nmbV2 = 4 := rfl
theorem nmbV3_def : nmbV3 = 10 := rfl
theorem nmbC50_def : nmbC50 = 32425 / 10000 := rfl
theorem alphaMin_def : alphaMin = 270 / 10000 := rfl
theorem alphaMax_def : alphaMax = 524 / 10000 := rfl
theorem gammaMin_def : gammaMin = 14030 / 10000 := rfl
theorem gammaMax_def : gammaMax = 55619 / 10000 := rfl
theorem alphaBar_def : alphaBar = 374 / 10000 := rfl
theorem gammaBar_def : gammaBar = 26677 / 10000 := rfl

/-- `nmbC50` is strictly positive (`C₅₀ = 3.2425 > 0`). -/
theorem nmbC50_pos : 0 < nmbC50 := by
  norm_num [nmbC50]

/-- `alphaBar` is strictly positive (`ᾱ = 0.0374 > 0`). -/
theorem alphaBar_pos : 0 < alphaBar := by
  norm_num [alphaBar]

/-- `gammaBar` is strictly positive (`γ̄ = 2.6677 > 0`). -/
theorem gammaBar_pos : 0 < gammaBar := by
  norm_num [gammaBar]

/-- The population mean `alphaBar` lies inside the clinical interval `[alphaMin, alphaMax]`. -/
theorem alphaBar_mem_Icc : alphaBar ∈ Set.Icc alphaMin alphaMax := by
  norm_num [alphaBar, alphaMin, alphaMax]

/-- The population mean `gammaBar` lies inside the clinical interval `[gammaMin, gammaMax]`. -/
theorem gammaBar_mem_Icc : gammaBar ∈ Set.Icc gammaMin gammaMax := by
  norm_num [gammaBar, gammaMin, gammaMax]

/-- Minimally parametrized atracurium pharmacokinetic matrix `nmbMatrix α` with decay rates
`v₁ α`, `v₂ α`, `v₃ α` and compartmental gains `g₁ = v₁ α`, `g₂ = v₂ v₃ α²`. -/
def nmbMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  wienerMatrix (nmbV1 * α) (nmbV2 * α) (nmbV3 * α) (nmbV1 * α) (nmbV2 * nmbV3 * α ^ 2)

/-- Definitional expansion of `nmbMatrix`. -/
theorem nmbMatrix_def (α : ℝ) :
    nmbMatrix α =
      wienerMatrix (nmbV1 * α) (nmbV2 * α) (nmbV3 * α) (nmbV1 * α) (nmbV2 * nmbV3 * α ^ 2) :=
  rfl

/-- For `0 < α`, the three pharmacokinetic decay rates `v₁ α < v₂ α < v₃ α` are strictly positive
and pairwise distinct. -/
theorem nmb_decay_rates_strict_chain {α : ℝ} (hα : 0 < α) :
    0 < nmbV1 * α ∧ nmbV1 * α < nmbV2 * α ∧ nmbV2 * α < nmbV3 * α := by
  norm_num [nmbV1, nmbV2, nmbV3]
  exact ⟨hα, by linarith, by linarith⟩

/-- For `0 < α`, both compartmental gains `g₁ = v₁ α` and `g₂ = v₂ v₃ α²` of `nmbMatrix α` are
strictly positive. -/
theorem nmb_gains_pos {α : ℝ} (hα : 0 < α) :
    0 < nmbV1 * α ∧ 0 < nmbV2 * nmbV3 * α ^ 2 := by
  norm_num [nmbV1, nmbV2, nmbV3]
  exact ⟨hα, by positivity⟩

/-- `nmbMatrix α` is Metzler for every nonnegative `α ≥ 0`. -/
theorem isMetzler_nmbMatrix {α : ℝ} (hα : 0 ≤ α) : (nmbMatrix α).IsMetzler := by
  refine isMetzler_wienerMatrix _ _ _ ?_ ?_
  · norm_num [nmbV1]; exact hα
  · norm_num [nmbV2, nmbV3]; positivity

/-- Exact entries of the population-mean pharmacokinetic matrix `nmbMatrix alphaBar`, including
`(nmbMatrix alphaBar) 2 1 = 40 * (374 / 10000) ^ 2 = 34969 / 625000` (`0.0559504`). -/
theorem nmbMatrix_alphaBar_entries :
    nmbMatrix alphaBar 0 0 = -374 / 10000 ∧
      nmbMatrix alphaBar 0 1 = 0 ∧
      nmbMatrix alphaBar 0 2 = 0 ∧
      nmbMatrix alphaBar 1 0 = 374 / 10000 ∧
      nmbMatrix alphaBar 1 1 = -1496 / 10000 ∧
      nmbMatrix alphaBar 1 2 = 0 ∧
      nmbMatrix alphaBar 2 0 = 0 ∧
      nmbMatrix alphaBar 2 1 = 40 * (374 / 10000) ^ 2 ∧
      nmbMatrix alphaBar 2 2 = -3740 / 10000 := by
  norm_num [nmbMatrix, alphaBar, nmbV1, nmbV2, nmbV3]

/-- The exact `(3, 2)` entry `40 * 0.0374² = 0.0559504` of `nmbMatrix alphaBar` differs from the
four-decimal rounded value `0.0560` displayed in Subsection II-A by strictly less than
`5 × 10⁻⁵`. -/
theorem abs_nmbMatrix_alphaBar_two_one_sub_lt :
    |nmbMatrix alphaBar 2 1 - 560 / 10000| < 5 / 100000 := by
  norm_num [nmbMatrix, alphaBar, nmbV2, nmbV3]

/-! ### 4. Pharmacodynamic Hill output function -/

/-- Pharmacodynamic Hill function `φ(ȳ) = 100 * c50^γ / (c50^γ + ȳ^γ)` expressing neuromuscular
response `[%]` as a function of effect-site drug concentration `ȳ`. -/
noncomputable def hillOutput (c50 γ yBar : ℝ) : ℝ :=
  100 * c50 ^ γ / (c50 ^ γ + yBar ^ γ)

/-- Definitional expansion of `hillOutput`. -/
theorem hillOutput_def (c50 γ yBar : ℝ) :
    hillOutput c50 γ yBar = 100 * c50 ^ γ / (c50 ^ γ + yBar ^ γ) :=
  rfl

/-- Atracurium Hill readout specialized to the clinical half-maximal concentration `nmbC50`. -/
noncomputable def nmbHillOutput (γ yBar : ℝ) : ℝ :=
  hillOutput nmbC50 γ yBar

/-- Definitional expansion of `nmbHillOutput`. -/
theorem nmbHillOutput_def (γ yBar : ℝ) :
    nmbHillOutput γ yBar = hillOutput nmbC50 γ yBar :=
  rfl

private lemma hillDenom_pos {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 < c50 ^ γ + z ^ γ :=
  add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hc50 γ) (Real.rpow_nonneg hz γ)

/-- At zero drug concentration (`ȳ = 0`), the Hill output equals `100` (`100%` baseline response)
for `0 < c50` and `0 < γ`. -/
theorem hillOutput_zero {c50 γ : ℝ} (hc50 : 0 < c50) (hγ : 0 < γ) :
    hillOutput c50 γ 0 = 100 := by
  have hc : 0 < c50 ^ γ := Real.rpow_pos_of_pos hc50 γ
  rw [hillOutput, Real.zero_rpow hγ.ne', add_zero, mul_div_cancel_right₀ _ hc.ne']

/-- At the half-maximal concentration `ȳ = c50`, the Hill output equals `50` (`50%` effect). -/
theorem hillOutput_self {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) :
    hillOutput c50 γ c50 = 50 := by
  have hc : c50 ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc50 γ).ne'
  rw [hillOutput, ← two_mul, mul_div_mul_right 100 2 hc]
  norm_num

/-- On `[0, ∞)`, `hillOutput c50 γ z` is strictly positive whenever `0 < c50`. -/
theorem hillOutput_pos {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 < hillOutput c50 γ z :=
  div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hc50 γ)) (hillDenom_pos hc50 γ hz)

/-- On `[0, ∞)`, `hillOutput c50 γ z ≤ 100` whenever `0 < c50`. -/
theorem hillOutput_le_hundred {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    hillOutput c50 γ z ≤ 100 := by
  rw [hillOutput, div_le_iff₀ (hillDenom_pos hc50 γ hz)]
  have hzγ : 0 ≤ z ^ γ := Real.rpow_nonneg hz γ
  linarith

/-- For strictly positive drug concentration `0 < z` and `0 < c50`, `hillOutput c50 γ z < 100`. -/
theorem hillOutput_lt_hundred {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) {z : ℝ} (hz : 0 < z) :
    hillOutput c50 γ z < 100 := by
  rw [hillOutput, div_lt_iff₀ (hillDenom_pos hc50 γ hz.le)]
  have hzγ : 0 < z ^ γ := Real.rpow_pos_of_pos hz γ
  linarith

/-- For `0 < c50` and `0 < γ`, `hillOutput c50 γ` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_hillOutput {c50 γ : ℝ} (hc50 : 0 < c50) (hγ : 0 < γ) :
    StrictAntiOn (hillOutput c50 γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hpow : x ^ γ < y ^ γ := Real.rpow_lt_rpow hx0 hxy hγ
  have hnum : 0 < 100 * c50 ^ γ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hc50 γ)
  exact div_lt_div_of_pos_left hnum (hillDenom_pos hc50 γ hx0) (by linarith)

/-- For `0 < c50` and `0 < γ`, `hillOutput c50 γ` is continuous on `[0, ∞)`. -/
theorem continuousOn_hillOutput {c50 γ : ℝ} (hc50 : 0 < c50) (hγ : 0 < γ) :
    ContinuousOn (hillOutput c50 γ) (Set.Ici 0) := by
  have hpow : ContinuousOn (fun z : ℝ ↦ z ^ γ) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ.le
  exact continuousOn_const.div (continuousOn_const.add hpow) fun z hz ↦
    (hillDenom_pos hc50 γ hz).ne'

/-- As `z → ∞`, the Hill output `hillOutput c50 γ z` decays to `0` for `0 < γ`. -/
theorem tendsto_hillOutput_atTop (c50 : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (hillOutput c50 γ) atTop (𝓝 0) := by
  have hdenom : Tendsto (fun z : ℝ ↦ c50 ^ γ + z ^ γ) atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ (c50 ^ γ) (tendsto_rpow_atTop hγ)
  exact tendsto_const_nhds.div_atTop hdenom

/-- Exact derivative of `hillOutput c50 γ` at any strictly positive concentration `0 < z`:
`φ'(z) = -(γ * 100 * c50^γ * z^(γ - 1)) / (c50^γ + z^γ)²`. -/
theorem hasDerivAt_hillOutput {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (hillOutput c50 γ)
      (-(γ * 100 * c50 ^ γ * z ^ (γ - 1)) / (c50 ^ γ + z ^ γ) ^ 2) z := by
  have hdenom_ne : c50 ^ γ + z ^ γ ≠ 0 := (hillDenom_pos hc50 γ hz.le).ne'
  have hpow : HasDerivAt (fun u : ℝ ↦ c50 ^ γ + u ^ γ) (γ * z ^ (γ - 1)) z := by
    simpa using (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hz.ne')).const_add (c50 ^ γ)
  have hquot : HasDerivAt (fun u : ℝ ↦ 100 * c50 ^ γ / (c50 ^ γ + u ^ γ))
      ((0 * (c50 ^ γ + z ^ γ) - 100 * c50 ^ γ * (γ * z ^ (γ - 1))) /
        (c50 ^ γ + z ^ γ) ^ 2) z :=
    (hasDerivAt_const z (100 * c50 ^ γ)).div hpow hdenom_ne
  have hval : (0 * (c50 ^ γ + z ^ γ) - 100 * c50 ^ γ * (γ * z ^ (γ - 1))) /
      (c50 ^ γ + z ^ γ) ^ 2 =
      -(γ * 100 * c50 ^ γ * z ^ (γ - 1)) / (c50 ^ γ + z ^ γ) ^ 2 := by
    ring
  rw [hval] at hquot
  exact hquot

/-- `hillOutput c50 γ` is differentiable at every `z > 0` when `0 < c50`. -/
theorem differentiableAt_hillOutput {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (hillOutput c50 γ) z :=
  (hasDerivAt_hillOutput hc50 γ hz).differentiableAt

/-- Closed-form `deriv` evaluation for `hillOutput c50 γ` at `z > 0`. -/
theorem deriv_hillOutput {c50 : ℝ} (hc50 : 0 < c50) (γ : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (hillOutput c50 γ) z =
      -(γ * 100 * c50 ^ γ * z ^ (γ - 1)) / (c50 ^ γ + z ^ γ) ^ 2 :=
  (hasDerivAt_hillOutput hc50 γ hz).deriv

/-- For `0 < c50`, `0 < γ`, and `0 < z`, the derivative `deriv (hillOutput c50 γ) z` is strictly
negative. -/
theorem deriv_hillOutput_neg {c50 γ : ℝ} (hc50 : 0 < c50) (hγ : 0 < γ) {z : ℝ} (hz : 0 < z) :
    deriv (hillOutput c50 γ) z < 0 := by
  rw [deriv_hillOutput hc50 γ hz]
  have hnum : 0 < γ * 100 * c50 ^ γ * z ^ (γ - 1) :=
    mul_pos (mul_pos (mul_pos hγ (by norm_num)) (Real.rpow_pos_of_pos hc50 γ))
      (Real.rpow_pos_of_pos hz (γ - 1))
  have hden : 0 < (c50 ^ γ + z ^ γ) ^ 2 := sq_pos_of_pos (hillDenom_pos hc50 γ hz.le)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

end Papers.arxiv_2502_19878
