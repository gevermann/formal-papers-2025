

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fasma Diele, Andrew L. Krause, Deborah
   Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda, "Transient Instability
   and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics", arXiv:2501.08757,
   https://arxiv.org/abs/2501.08757, DOI: https://doi.org/10.1007/s11538-025-01543-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Linear Stability and Chemotaxis-Driven Turing Instability

This module formalizes the general two-species reaction–diffusion–chemotaxis PDE model, its
linearization about a spatially homogeneous equilibrium, Fourier plane-wave reduction,
dispersion polynomial, and Turing instability criterion on canonical `Mathlib` and `TauCeti`
carriers.

## Main declarations

- `Papers.arxiv_2501_08757.Space2D`, `Papers.arxiv_2501_08757.ChemotaxisPDE`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.HasPosDiff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.HasPosParams`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.IsEquilibrium`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.reactJacobian`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.diffMat`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.chemotaxisMat`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.diffChemotaxisMat`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.modeJacobian`.
- `Papers.arxiv_2501_08757.chemotaxisDiv`, `Papers.arxiv_2501_08757.chemotaxisFlux`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.pdeRhsU`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.pdeRhsV`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhsU`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhsV`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hasDerivAt_pdeRhsU_perturb`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.hasDerivAt_pdeRhsV_perturb`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhs_eq_diffChemotaxisMat_add_reactJacobian`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhs_planeWave_eq`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.IsHomogStable`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionA`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionPoly`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionDisc`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionVertex`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.turingLowerSq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.turingUpperSq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.modeJacobian_charpoly_eq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.modeJacobian_spectralAbscissa_pos_iff_dispersionPoly_neg`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.turingLowerSq_pos_and_lt_upperSq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionPoly_lt_zero_iff_mem_Ioo`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_unstable_mode_iff_turingCond`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_not_isHurwitzStable_mode_iff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.no_diffusion_turing_of_diag_nonpos`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionPoly_eq_vertex_add`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionPoly_max_zero_vertex_le`.

## Source correspondence

- `main_arxiv.tex`, Section `\label{Sec_app_chem_insta}`:
  - `\label{eq:general_hu}`: `Papers.arxiv_2501_08757.chemotaxisDiv`,
    `Papers.arxiv_2501_08757.chemotaxisFlux`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.pdeRhsU`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.pdeRhsV`.
  - `\label{eq:jacobian}` & `\label{eq:conditions_lin}`:
    `Papers.arxiv_2501_08757.ChemotaxisPDE.reactJacobian`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.IsHomogStable`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.isHomogStable_iff`.
  - `\label{eq:general_full_lin}`: `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhsU`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhsV`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.hasDerivAt_pdeRhsU_perturb`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.hasDerivAt_pdeRhsV_perturb`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhs_eq_diffChemotaxisMat_add_reactJacobian`.
  - `\label{eq:j_matrix}` & `\label{eq:general_linear}`:
    `Papers.arxiv_2501_08757.ChemotaxisPDE.modeJacobian`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.linRhs_planeWave_eq`.
  - `\label{eq:charpol}`, `\label{eq:h}`, `\label{eq:hmin}`, `\label{eq:k2minimo}`,
    `\label{eq_range_wave}`, `\label{eq:suff_conditions_cd}`:
    `Papers.arxiv_2501_08757.ChemotaxisPDE.modeJacobian_charpoly_eq`,
    `ChemotaxisPDE.modeJacobian_spectralAbscissa_pos_iff_dispersionPoly_neg`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionPoly`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionDisc`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.turingLowerSq_pos_and_lt_upperSq`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.dispersionPoly_lt_zero_iff_mem_Ioo`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_unstable_mode_iff_turingCond`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.exists_not_isHurwitzStable_mode_iff`,
    `Papers.arxiv_2501_08757.ChemotaxisPDE.no_diffusion_turing_of_diag_nonpos`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial InnerProductSpace Laplacian Gradient Filter Set
open scoped InnerProductSpace Topology Gradient

namespace Papers.arxiv_2501_08757

/-! ### 1. General Reaction–Diffusion–Chemotaxis PDE Carrier and Jacobians -/

/-- Two-dimensional Euclidean spatial domain carrier `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Space2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Parameters and nonlinearities of a two-species reaction–diffusion–chemotaxis system
`∂_t u = D_u Δ u - β ∇ · (ℓ(u) ∇ v) + f(u, v)`, `∂_t v = D_v Δ v + g(u, v)`. -/
@[ext]
structure ChemotaxisPDE where
  /-- Diffusion coefficient `D_u` of the chemotactic species `u`. -/
  Du : ℝ
  /-- Diffusion coefficient `D_v` of the chemoattractant species `v`. -/
  Dv : ℝ
  /-- Chemotactic sensitivity coefficient `β`. -/
  beta : ℝ
  /-- Reaction kinetics `f(u, v)` for species `u`. -/
  f : ℝ → ℝ → ℝ
  /-- Reaction kinetics `g(u, v)` for species `v`. -/
  g : ℝ → ℝ → ℝ
  /-- Density-dependent chemotactic response `ℓ(u)`. -/
  ell : ℝ → ℝ

namespace ChemotaxisPDE

/-- Positive diffusion coefficients predicate `0 < P.Du ∧ 0 < P.Dv`. -/
def HasPosDiff (P : ChemotaxisPDE) : Prop :=
  0 < P.Du ∧ 0 < P.Dv

theorem hasPosDiff_def (P : ChemotaxisPDE) : P.HasPosDiff = (0 < P.Du ∧ 0 < P.Dv) := by rfl

@[simp, grind =]
theorem hasPosDiff_iff {P : ChemotaxisPDE} : P.HasPosDiff ↔ 0 < P.Du ∧ 0 < P.Dv := by rfl

/-- Strictly positive transport parameters `0 < P.Du ∧ 0 < P.Dv ∧ 0 < P.beta`. -/
def HasPosParams (P : ChemotaxisPDE) : Prop :=
  0 < P.Du ∧ 0 < P.Dv ∧ 0 < P.beta

theorem hasPosParams_def (P : ChemotaxisPDE) :
    P.HasPosParams = (0 < P.Du ∧ 0 < P.Dv ∧ 0 < P.beta) := by rfl

@[simp, grind =]
theorem hasPosParams_iff {P : ChemotaxisPDE} :
    P.HasPosParams ↔ 0 < P.Du ∧ 0 < P.Dv ∧ 0 < P.beta := by rfl

theorem HasPosParams.hasPosDiff {P : ChemotaxisPDE} (h : P.HasPosParams) : P.HasPosDiff :=
  ⟨h.1, h.2.1⟩

/-- Spatially homogeneous equilibrium predicate `P.f u₀ v₀ = 0 ∧ P.g u₀ v₀ = 0`. -/
def IsEquilibrium (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : Prop :=
  P.f u₀ v₀ = 0 ∧ P.g u₀ v₀ = 0

theorem isEquilibrium_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.IsEquilibrium u₀ v₀ = (P.f u₀ v₀ = 0 ∧ P.g u₀ v₀ = 0) := by rfl

@[simp, grind =]
theorem isEquilibrium_iff {P : ChemotaxisPDE} {u₀ v₀ : ℝ} :
    P.IsEquilibrium u₀ v₀ ↔ P.f u₀ v₀ = 0 ∧ P.g u₀ v₀ = 0 := by rfl

/-- Reaction Jacobian `J₀ = [[f_u, f_v], [g_u, g_v]]` at `(u₀, v₀)`, computed via slice
derivatives of `P.f` and `P.g`. -/
def reactJacobian (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => deriv (fun s ↦ P.f s v₀) u₀
    | 0, 1 => deriv (fun t ↦ P.f u₀ t) v₀
    | 1, 0 => deriv (fun s ↦ P.g s v₀) u₀
    | 1, 1 => deriv (fun t ↦ P.g u₀ t) v₀

theorem reactJacobian_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.reactJacobian u₀ v₀ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => deriv (fun s ↦ P.f s v₀) u₀
        | 0, 1 => deriv (fun t ↦ P.f u₀ t) v₀
        | 1, 0 => deriv (fun s ↦ P.g s v₀) u₀
        | 1, 1 => deriv (fun t ↦ P.g u₀ t) v₀ := by rfl

@[simp, grind =]
theorem reactJacobian_zero_zero (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.reactJacobian u₀ v₀ 0 0 = deriv (fun s ↦ P.f s v₀) u₀ := by rfl

@[simp, grind =]
theorem reactJacobian_zero_one (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.reactJacobian u₀ v₀ 0 1 = deriv (fun t ↦ P.f u₀ t) v₀ := by rfl

@[simp, grind =]
theorem reactJacobian_one_zero (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.reactJacobian u₀ v₀ 1 0 = deriv (fun s ↦ P.g s v₀) u₀ := by rfl

@[simp, grind =]
theorem reactJacobian_one_one (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.reactJacobian u₀ v₀ 1 1 = deriv (fun t ↦ P.g u₀ t) v₀ := by rfl

/-- Guarded evaluation of `reactJacobian` when all four partial derivatives exist via
`HasDerivAt`, ensuring `deriv` never uses its non-differentiable junk default. -/
theorem reactJacobian_eq_of_hasDerivAt {P : ChemotaxisPDE} {u₀ v₀ fu fv gu gv : ℝ}
    (hfu : HasDerivAt (fun s ↦ P.f s v₀) fu u₀)
    (hfv : HasDerivAt (fun t ↦ P.f u₀ t) fv v₀)
    (hgu : HasDerivAt (fun s ↦ P.g s v₀) gu u₀)
    (hgv : HasDerivAt (fun t ↦ P.g u₀ t) gv v₀) :
    P.reactJacobian u₀ v₀ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => fu
        | 0, 1 => fv
        | 1, 0 => gu
        | 1, 1 => gv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hfu.deriv, hfv.deriv, hgu.deriv, hgv.deriv]

/-- Diagonal diffusion matrix `D = diag(D_u, D_v)`. -/
def diffMat (P : ChemotaxisPDE) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => P.Du | 1, 1 => P.Dv | _, _ => 0

theorem diffMat_def (P : ChemotaxisPDE) :
    P.diffMat = Matrix.of fun i j ↦ match i, j with | 0, 0 => P.Du | 1, 1 => P.Dv | _, _ => 0 :=
  rfl

@[simp, grind =] theorem diffMat_zero_zero (P : ChemotaxisPDE) : P.diffMat 0 0 = P.Du := by rfl
@[simp, grind =] theorem diffMat_zero_one (P : ChemotaxisPDE) : P.diffMat 0 1 = 0 := by rfl
@[simp, grind =] theorem diffMat_one_zero (P : ChemotaxisPDE) : P.diffMat 1 0 = 0 := by rfl
@[simp, grind =] theorem diffMat_one_one (P : ChemotaxisPDE) : P.diffMat 1 1 = P.Dv := by rfl

/-- Rank-one chemotaxis transport matrix `C = [[0, -β ℓ(u₀)], [0, 0]]`. -/
def chemotaxisMat (P : ChemotaxisPDE) (u₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -(P.beta * P.ell u₀) | _, _ => 0

theorem chemotaxisMat_def (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.chemotaxisMat u₀ =
      Matrix.of fun i j ↦ match i, j with | 0, 1 => -(P.beta * P.ell u₀) | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem chemotaxisMat_zero_zero (P : ChemotaxisPDE) (u₀ : ℝ) : P.chemotaxisMat u₀ 0 0 = 0 := by rfl

@[simp, grind =]
theorem chemotaxisMat_zero_one (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.chemotaxisMat u₀ 0 1 = -(P.beta * P.ell u₀) := by rfl

@[simp, grind =]
theorem chemotaxisMat_one_zero (P : ChemotaxisPDE) (u₀ : ℝ) : P.chemotaxisMat u₀ 1 0 = 0 := by rfl

@[simp, grind =]
theorem chemotaxisMat_one_one (P : ChemotaxisPDE) (u₀ : ℝ) : P.chemotaxisMat u₀ 1 1 = 0 := by rfl

/-- Linearized transport matrix `L = [[D_u, -β ℓ(u₀)], [0, D_v]] = D + C`. -/
def diffChemotaxisMat (P : ChemotaxisPDE) (u₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => P.Du
    | 0, 1 => -(P.beta * P.ell u₀)
    | 1, 0 => 0
    | 1, 1 => P.Dv

theorem diffChemotaxisMat_def (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.diffChemotaxisMat u₀ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => P.Du
        | 0, 1 => -(P.beta * P.ell u₀)
        | 1, 0 => 0
        | 1, 1 => P.Dv := by rfl

@[simp, grind =]
theorem diffChemotaxisMat_zero_zero (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.diffChemotaxisMat u₀ 0 0 = P.Du := by rfl

@[simp, grind =]
theorem diffChemotaxisMat_zero_one (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.diffChemotaxisMat u₀ 0 1 = -(P.beta * P.ell u₀) := by rfl

@[simp, grind =]
theorem diffChemotaxisMat_one_zero (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.diffChemotaxisMat u₀ 1 0 = 0 := by rfl

@[simp, grind =]
theorem diffChemotaxisMat_one_one (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.diffChemotaxisMat u₀ 1 1 = P.Dv := by rfl

theorem diffChemotaxisMat_eq_add (P : ChemotaxisPDE) (u₀ : ℝ) :
    P.diffChemotaxisMat u₀ = P.diffMat + P.chemotaxisMat u₀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Fourier mode Jacobian `J_k = J₀ - k² L = J₀ - k² D - k² C` indexed by squared wavenumber
`k2 = k²`. -/
def modeJacobian (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  P.reactJacobian u₀ v₀ - k2 • P.diffChemotaxisMat u₀

theorem modeJacobian_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeJacobian u₀ v₀ k2 = P.reactJacobian u₀ v₀ - k2 • P.diffChemotaxisMat u₀ := by rfl

@[simp, grind =]
theorem modeJacobian_zero_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeJacobian u₀ v₀ k2 0 0 = P.reactJacobian u₀ v₀ 0 0 - k2 * P.Du := by rfl

@[simp, grind =]
theorem modeJacobian_zero_one (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeJacobian u₀ v₀ k2 0 1 = P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀) := by
  simp only [modeJacobian_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diffChemotaxisMat_zero_one, mul_neg, sub_neg_eq_add]

@[simp, grind =]
theorem modeJacobian_one_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeJacobian u₀ v₀ k2 1 0 = P.reactJacobian u₀ v₀ 1 0 := by
  simp only [modeJacobian_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    diffChemotaxisMat_one_zero, mul_zero, sub_zero]

@[simp, grind =]
theorem modeJacobian_one_one (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeJacobian u₀ v₀ k2 1 1 = P.reactJacobian u₀ v₀ 1 1 - k2 * P.Dv := by rfl

theorem modeJacobian_eq_sub_sub (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeJacobian u₀ v₀ k2 =
      P.reactJacobian u₀ v₀ - k2 • P.diffMat - k2 • P.chemotaxisMat u₀ := by
  rw [modeJacobian_def, diffChemotaxisMat_eq_add, smul_add, sub_add_eq_sub_sub]

@[simp]
theorem modeJacobian_zero (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.modeJacobian u₀ v₀ 0 = P.reactJacobian u₀ v₀ := by
  simp [modeJacobian_def]

@[simp]
theorem modeJacobian_trace (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).trace =
      P.reactJacobian u₀ v₀ 0 0 + P.reactJacobian u₀ v₀ 1 1 - k2 * (P.Du + P.Dv) := by
  rw [Matrix.trace_fin_two]
  simp only [modeJacobian_zero_zero, modeJacobian_one_one]
  ring

end ChemotaxisPDE

/-! ### 2. Spatial Differential Operators, Linearization, and Plane-Wave Reduction -/

section SpatialOperators

/-- Divergence `∇ · F(x) = tr(DF(x))` of a vector field `F : Space2D → Space2D`. -/
def chemotaxisDiv (F : Space2D → Space2D) (x : Space2D) : ℝ :=
  LinearMap.trace ℝ Space2D (fderiv ℝ F x : Space2D →ₗ[ℝ] Space2D)

theorem chemotaxisDiv_def (F : Space2D → Space2D) (x : Space2D) :
    chemotaxisDiv F x = LinearMap.trace ℝ Space2D (fderiv ℝ F x : Space2D →ₗ[ℝ] Space2D) := by rfl

/-- Product rule for the spatial divergence: `∇ · (a F) = a (∇ · F) + ⟪∇ a, F⟫`. -/
theorem chemotaxisDiv_smul_eq {a : Space2D → ℝ} {F : Space2D → Space2D} {x : Space2D}
    (ha : DifferentiableAt ℝ a x) (hF : DifferentiableAt ℝ F x) :
    chemotaxisDiv (fun y ↦ a y • F y) x = a x * chemotaxisDiv F x + ⟪∇ a x, F x⟫_ℝ := by
  rw [chemotaxisDiv_def, TauCeti.trace_fderiv_smul ha hF, chemotaxisDiv_def, ← toDual_gradient]
  rfl

/-- The divergence of the gradient of a scalar field equals its Laplacian `Δ u x`
unconditionally via `TauCeti.laplacian_eq_trace_iteratedGradientChain_one`. -/
theorem chemotaxisDiv_grad_eq_laplacian (u : Space2D → ℝ) (x : Space2D) :
    chemotaxisDiv (∇ u) x = Δ u x := by
  rw [chemotaxisDiv_def, TauCeti.laplacian_eq_trace_iteratedGradientChain_one u x]
  rw [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

@[simp]
theorem chemotaxisDiv_zero (x : Space2D) :
    chemotaxisDiv (fun _ : Space2D ↦ (0 : Space2D)) x = 0 := by
  simp [chemotaxisDiv_def]

@[simp]
theorem chemotaxisDiv_const_smul (c : ℝ) (F : Space2D → Space2D) (x : Space2D) :
    chemotaxisDiv (fun y ↦ c • F y) x = c * chemotaxisDiv F x := by
  change LinearMap.trace ℝ Space2D (fderiv ℝ (c • F) x : Space2D →ₗ[ℝ] Space2D) = _
  rw [fderiv_const_smul_field]
  simp [chemotaxisDiv_def]

/-- Chemotactic flux vector field `ℓ(u) ∇ v` on `Space2D`. -/
def chemotaxisFlux (ell : ℝ → ℝ) (u v : Space2D → ℝ) (x : Space2D) : Space2D :=
  ell (u x) • ∇ v x

theorem chemotaxisFlux_def (ell : ℝ → ℝ) (u v : Space2D → ℝ) (x : Space2D) :
    chemotaxisFlux ell u v x = ell (u x) • ∇ v x := by rfl

namespace ChemotaxisPDE

/-- Right-hand side of the `u`-equation `D_u Δ u - β ∇ · (ℓ(u) ∇ v) + f(u, v)`. -/
def pdeRhsU (P : ChemotaxisPDE) (u v : Space2D → ℝ) (x : Space2D) : ℝ :=
  P.Du * Δ u x - P.beta * chemotaxisDiv (chemotaxisFlux P.ell u v) x + P.f (u x) (v x)

theorem pdeRhsU_def (P : ChemotaxisPDE) (u v : Space2D → ℝ) (x : Space2D) :
    P.pdeRhsU u v x =
      P.Du * Δ u x - P.beta * chemotaxisDiv (chemotaxisFlux P.ell u v) x + P.f (u x) (v x) := by
  rfl

/-- Right-hand side of the `v`-equation `D_v Δ v + g(u, v)`. -/
def pdeRhsV (P : ChemotaxisPDE) (u v : Space2D → ℝ) (x : Space2D) : ℝ :=
  P.Dv * Δ v x + P.g (u x) (v x)

theorem pdeRhsV_def (P : ChemotaxisPDE) (u v : Space2D → ℝ) (x : Space2D) :
    P.pdeRhsV u v x = P.Dv * Δ v x + P.g (u x) (v x) := by rfl

/-- Linearized `u`-operator `(L Δ w + J₀ w)₀` about `(u₀, v₀)`. -/
def linRhsU (P : ChemotaxisPDE) (u₀ v₀ : ℝ) (w₁ w₂ : Space2D → ℝ) (x : Space2D) : ℝ :=
  P.Du * Δ w₁ x - P.beta * P.ell u₀ * Δ w₂ x +
    P.reactJacobian u₀ v₀ 0 0 * w₁ x + P.reactJacobian u₀ v₀ 0 1 * w₂ x

theorem linRhsU_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) (w₁ w₂ : Space2D → ℝ) (x : Space2D) :
    P.linRhsU u₀ v₀ w₁ w₂ x =
      P.Du * Δ w₁ x - P.beta * P.ell u₀ * Δ w₂ x +
        P.reactJacobian u₀ v₀ 0 0 * w₁ x + P.reactJacobian u₀ v₀ 0 1 * w₂ x := by rfl

/-- Linearized `v`-operator `(L Δ w + J₀ w)₁` about `(u₀, v₀)`. -/
def linRhsV (P : ChemotaxisPDE) (u₀ v₀ : ℝ) (w₁ w₂ : Space2D → ℝ) (x : Space2D) : ℝ :=
  P.Dv * Δ w₂ x + P.reactJacobian u₀ v₀ 1 0 * w₁ x + P.reactJacobian u₀ v₀ 1 1 * w₂ x

theorem linRhsV_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) (w₁ w₂ : Space2D → ℝ) (x : Space2D) :
    P.linRhsV u₀ v₀ w₁ w₂ x =
      P.Dv * Δ w₂ x + P.reactJacobian u₀ v₀ 1 0 * w₁ x + P.reactJacobian u₀ v₀ 1 1 * w₂ x := by
  rfl

/-- Constant equilibrium profiles `(x ↦ u₀, x ↦ v₀)` solve `pdeRhsU = 0` and `pdeRhsV = 0`. -/
theorem pdeRhs_const_eq_zero {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (heq : P.IsEquilibrium u₀ v₀) (x : Space2D) :
    P.pdeRhsU (fun _ ↦ u₀) (fun _ ↦ v₀) x = 0 ∧
      P.pdeRhsV (fun _ ↦ u₀) (fun _ ↦ v₀) x = 0 := by
  have hgrad0 : ∇ (fun _ : Space2D ↦ v₀) = 0 := by
    ext y i; simp
  have hflux0 : chemotaxisFlux P.ell (fun _ ↦ u₀) (fun _ ↦ v₀) = fun _ ↦ 0 := by
    ext y i; simp [chemotaxisFlux_def, hgrad0]
  rw [isEquilibrium_iff] at heq
  refine ⟨?_, ?_⟩
  · rw [pdeRhsU_def, hflux0, chemotaxisDiv_zero, laplacian_const]
    simp [heq.1]
  · rw [pdeRhsV_def, laplacian_const]
    simp [heq.2]

/-- Matrix form of the linearized system:
`[linRhsU, linRhsV] = L *ᵥ [Δ w₁, Δ w₂] + J₀ *ᵥ [w₁, w₂]`. -/
theorem linRhs_eq_diffChemotaxisMat_add_reactJacobian (P : ChemotaxisPDE) (u₀ v₀ : ℝ)
    (w₁ w₂ : Space2D → ℝ) (x : Space2D) :
    ![P.linRhsU u₀ v₀ w₁ w₂ x, P.linRhsV u₀ v₀ w₁ w₂ x] =
      P.diffChemotaxisMat u₀ *ᵥ ![Δ w₁ x, Δ w₂ x] +
        P.reactJacobian u₀ v₀ *ᵥ ![w₁ x, w₂ x] := by
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply, Matrix.cons_val_zero, linRhsU_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, diffChemotaxisMat_zero_zero, diffChemotaxisMat_zero_one]
    ring
  · rw [Pi.add_apply, Matrix.cons_val_one, linRhsV_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, diffChemotaxisMat_one_zero, diffChemotaxisMat_one_one]
    ring

end ChemotaxisPDE

private lemma hasDerivAt_zero_mul_of_continuousAt {ψ : ℝ → ℝ} (hψ : ContinuousAt ψ 0) :
    HasDerivAt (fun ε : ℝ ↦ ε * ψ ε) (ψ 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun ε : ℝ ↦ ψ ε) (𝓝[≠] 0) (𝓝 (ψ 0)) :=
    hψ.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [slope_def_field, sub_zero, zero_mul, sub_zero, mul_div_cancel_left₀ _ hε]

private lemma laplacian_const_add_smul {w : Space2D → ℝ} {x : Space2D}
    (hw : ContDiffAt ℝ 2 w x) (c ε : ℝ) :
    Δ (fun y ↦ c + ε * w y) x = ε * Δ w x := by
  have hc : ContDiffAt ℝ 2 (fun _ : Space2D ↦ c) x := contDiffAt_const
  have hew : ContDiffAt ℝ 2 (fun y : Space2D ↦ ε * w y) x :=
    contDiffAt_const.mul hw
  have heq : (fun y : Space2D ↦ c + ε * w y) = (fun _ ↦ c) + (fun y ↦ ε * w y) := rfl
  rw [heq, hc.laplacian_add hew, laplacian_const]
  have hsmul : (fun y : Space2D ↦ ε * w y) = ε • w := rfl
  rw [hsmul, laplacian_smul ε hw]
  simp

private lemma gradient_const_add_smul {w : Space2D → ℝ} (c ε : ℝ) :
    ∇ (fun y : Space2D ↦ c + ε * w y) = fun y ↦ ε • ∇ w y := by
  ext y i
  have h1 : (fun z : Space2D ↦ c + ε * w z) = (fun z ↦ (ε • w) z + c) := by
    ext z; simp [add_comm]
  have hdiff : fderiv ℝ (fun z : Space2D ↦ (ε • w) z + c) y = fderiv ℝ (ε • w) y :=
    fderiv_add_const c
  change ((toDual ℝ Space2D).symm (fderiv ℝ (fun z : Space2D ↦ c + ε * w z) y)).ofLp i = _
  rw [h1, hdiff, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  rfl

private lemma hasDerivAt_reaction_perturb (F : ℝ → ℝ → ℝ) {u₀ v₀ a b : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (u₀, v₀)) :
    HasDerivAt (fun ε : ℝ ↦ F (u₀ + ε * a) (v₀ + ε * b))
      (deriv (fun s ↦ F s v₀) u₀ * a + deriv (fun t ↦ F u₀ t) v₀ * b) 0 := by
  let G : ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2
  have hdG := hF.hasFDerivAt
  have hlin : fderiv ℝ G (u₀, v₀) =
      deriv (fun s ↦ F s v₀) u₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun t ↦ F u₀ t) v₀ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun ⟨p₁, p₂⟩ ↦ ?_
    have heq_p : (p₁, p₂) = p₁ • (1, (0 : ℝ)) + p₂ • ((0 : ℝ), 1) := by ext <;> simp
    conv_lhs => rw [heq_p]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hs₁ : HasDerivAt (fun s ↦ F s v₀) (fderiv ℝ G (u₀, v₀) (1, (0 : ℝ))) u₀ := by
      have hp : HasDerivAt (fun s ↦ (s, v₀)) (1, (0 : ℝ)) u₀ :=
        (hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ v₀)
      exact hdG.comp_hasDerivAt u₀ hp
    have hs₂ : HasDerivAt (fun t ↦ F u₀ t) (fderiv ℝ G (u₀, v₀) ((0 : ℝ), 1)) v₀ := by
      have hp : HasDerivAt (fun t ↦ (u₀, t)) ((0 : ℝ), 1) v₀ :=
        (hasDerivAt_const v₀ u₀).prodMk (hasDerivAt_id v₀)
      exact hdG.comp_hasDerivAt v₀ hp
    rw [← hs₁.deriv, ← hs₂.deriv]
    simp [smul_eq_mul, mul_comm]
  have hFd : HasFDerivAt G
      (deriv (fun s ↦ F s v₀) u₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun t ↦ F u₀ t) v₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    hlin ▸ hdG
  have hp : HasDerivAt (fun ε : ℝ ↦ (u₀ + ε * a, v₀ + ε * b)) (a, b) (0 : ℝ) := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ u₀ + ε * a) a (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u₀
    have h2 : HasDerivAt (fun ε : ℝ ↦ v₀ + ε * b) b (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add v₀
    exact h1.prodMk h2
  have heq_pt : (u₀ + (0 : ℝ) * a, v₀ + (0 : ℝ) * b) = (u₀, v₀) := by simp
  have hcomp := (heq_pt ▸ hFd).comp_hasDerivAt (0 : ℝ) hp
  refine hcomp.congr_deriv ?_
  simp [smul_eq_mul]

namespace ChemotaxisPDE

/-- **Linearization of the `u`-PDE** via Gateaux differentiation of
`ε ↦ P.pdeRhsU (u₀ + ε w₁) (v₀ + ε w₂) x` at `ε = 0`. -/
theorem hasDerivAt_pdeRhsU_perturb {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    {w₁ w₂ : Space2D → ℝ} {x : Space2D}
    (hw₁ : ContDiffAt ℝ 2 w₁ x) (hw₂ : ContDiffAt ℝ 2 w₂ x)
    (hell : ContDiffAt ℝ 1 P.ell u₀)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ P.f p.1 p.2) (u₀, v₀)) :
    HasDerivAt
      (fun ε : ℝ ↦ P.pdeRhsU (fun y ↦ u₀ + ε * w₁ y) (fun y ↦ v₀ + ε * w₂ y) x)
      (P.linRhsU u₀ v₀ w₁ w₂ x) 0 := by
  have hdiff_u : ∀ ε : ℝ, DifferentiableAt ℝ (fun y ↦ u₀ + ε * w₁ y) x := fun ε ↦
    (differentiableAt_const u₀).add ((hw₁.differentiableAt (by norm_num)).const_mul ε)
  have hdiff_grad₂ : DifferentiableAt ℝ (∇ w₂) x :=
    (hw₂.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ψ : ℝ → ℝ := fun ε ↦
    chemotaxisDiv (fun y ↦ P.ell (u₀ + ε * w₁ y) • ∇ w₂ y) x
  have hdiv_eq : ∀ ε : ℝ,
      chemotaxisDiv (chemotaxisFlux P.ell (fun y ↦ u₀ + ε * w₁ y) (fun y ↦ v₀ + ε * w₂ y)) x =
        ε * ψ ε := fun ε ↦ by
    have hflux :
        chemotaxisFlux P.ell (fun y ↦ u₀ + ε * w₁ y) (fun y ↦ v₀ + ε * w₂ y) =
          fun y ↦ ε • (P.ell (u₀ + ε * w₁ y) • ∇ w₂ y) := by
      ext y i
      rw [chemotaxisFlux_def, gradient_const_add_smul, smul_comm]
    rw [hflux, chemotaxisDiv_const_smul]
  have hca_arg : ContinuousAt (fun ε : ℝ ↦ u₀ + ε * w₁ x) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hcont_arg : Tendsto (fun ε : ℝ ↦ u₀ + ε * w₁ x) (𝓝 (0 : ℝ)) (𝓝 u₀) := by
    simpa using hca_arg.tendsto
  have hψ_ev : ψ =ᶠ[𝓝 (0 : ℝ)] fun ε ↦
      P.ell (u₀ + ε * w₁ x) * Δ w₂ x +
        ⟪deriv P.ell (u₀ + ε * w₁ x) • (ε • ∇ w₁ x), ∇ w₂ x⟫_ℝ := by
    have hC1_near : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 1 P.ell u := hell.eventually (by simp)
    have hev_ε : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 P.ell (u₀ + ε * w₁ x) :=
      hcont_arg.eventually hC1_near
    filter_upwards [hev_ε] with ε hC1
    have hdiff_ell_y : DifferentiableAt ℝ (fun y ↦ P.ell (u₀ + ε * w₁ y)) x :=
      (hC1.differentiableAt one_ne_zero).comp x (hdiff_u ε)
    have hgrad_comp : ∇ (fun y ↦ P.ell (u₀ + ε * w₁ y)) x =
        deriv P.ell (u₀ + ε * w₁ x) • (ε • ∇ w₁ x) := by
      have hg : HasGradientAt (fun y ↦ u₀ + ε * w₁ y) (ε • ∇ w₁ x) x := by
        have h := (hdiff_u ε).hasGradientAt
        rwa [congrFun (gradient_const_add_smul u₀ ε) x] at h
      have hd : HasDerivAt P.ell (deriv P.ell (u₀ + ε * w₁ x)) (u₀ + ε * w₁ x) :=
        (hC1.differentiableAt one_ne_zero).hasDerivAt
      exact (HasDerivAt.comp_hasGradientAt (g := fun y ↦ u₀ + ε * w₁ y) hd hg).gradient
    dsimp only [ψ]
    rw [chemotaxisDiv_smul_eq hdiff_ell_y hdiff_grad₂, chemotaxisDiv_grad_eq_laplacian, hgrad_comp]
  have hψ0 : ψ 0 = P.ell u₀ * Δ w₂ x := by
    dsimp only [ψ]
    have hconst_flux : (fun y : Space2D ↦ P.ell (u₀ + (0 : ℝ) * w₁ y) • ∇ w₂ y) =
        fun y ↦ P.ell u₀ • ∇ w₂ y := by
      ext y; simp
    rw [hconst_flux, chemotaxisDiv_const_smul, chemotaxisDiv_grad_eq_laplacian]
  have hψ_cont : ContinuousAt ψ 0 := by
    refine ContinuousAt.congr ?_ hψ_ev.symm
    have h1 : ContinuousAt (fun ε : ℝ ↦ P.ell (u₀ + ε * w₁ x)) 0 :=
      ContinuousAt.comp_of_eq hell.continuousAt hca_arg (by simp)
    have h2 : ContinuousAt (fun ε : ℝ ↦ deriv P.ell (u₀ + ε * w₁ x)) 0 := by
      have hd : ContinuousAt (deriv P.ell) u₀ := by
        have hf' : ContinuousAt (fun s ↦ fderiv ℝ P.ell s 1) u₀ :=
          (hell.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
        have hC1_near : ∀ᶠ s in 𝓝 u₀, ContDiffAt ℝ 1 P.ell s := hell.eventually (by simp)
        refine ContinuousAt.congr hf' ?_
        filter_upwards [hC1_near] with s hs
        have hdiff_s := hs.differentiableAt one_ne_zero
        exact (hdiff_s.hasFDerivAt.hasDerivAt.deriv).symm
      exact ContinuousAt.comp_of_eq hd hca_arg (by simp)
    have h3 : ContinuousAt (fun ε : ℝ ↦ deriv P.ell (u₀ + ε * w₁ x) • (ε • ∇ w₁ x)) 0 :=
      h2.smul (continuousAt_id.smul continuousAt_const)
    exact (h1.mul continuousAt_const).add (h3.inner continuousAt_const)
  have hdiv_deriv :
      HasDerivAt
        (fun ε : ℝ ↦
          chemotaxisDiv (chemotaxisFlux P.ell (fun y ↦ u₀ + ε * w₁ y)
            (fun y ↦ v₀ + ε * w₂ y)) x)
        (P.ell u₀ * Δ w₂ x) 0 := by
    simp_rw [hdiv_eq]
    simpa [hψ0] using hasDerivAt_zero_mul_of_continuousAt hψ_cont
  have hlap_deriv :
      HasDerivAt (fun ε : ℝ ↦ P.Du * Δ (fun y ↦ u₀ + ε * w₁ y) x) (P.Du * Δ w₁ x) 0 := by
    simp_rw [laplacian_const_add_smul hw₁]
    have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (Δ w₁ x)).const_mul P.Du
    simpa using h0
  have hf_deriv :
      HasDerivAt (fun ε : ℝ ↦ P.f (u₀ + ε * w₁ x) (v₀ + ε * w₂ x))
        (P.reactJacobian u₀ v₀ 0 0 * w₁ x + P.reactJacobian u₀ v₀ 0 1 * w₂ x) 0 := by
    simpa [reactJacobian_zero_zero, reactJacobian_zero_one] using
      hasDerivAt_reaction_perturb P.f (a := w₁ x) (b := w₂ x) hf
  have htotal := (hlap_deriv.sub (hdiv_deriv.const_mul P.beta)).add hf_deriv
  refine htotal.congr_deriv ?_
  rw [linRhsU_def]
  ring

/-- **Linearization of the `v`-PDE** via Gateaux differentiation of
`ε ↦ P.pdeRhsV (u₀ + ε w₁) (v₀ + ε w₂) x` at `ε = 0`. -/
theorem hasDerivAt_pdeRhsV_perturb {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    {w₁ w₂ : Space2D → ℝ} {x : Space2D}
    (hw₂ : ContDiffAt ℝ 2 w₂ x)
    (hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ P.g p.1 p.2) (u₀, v₀)) :
    HasDerivAt
      (fun ε : ℝ ↦ P.pdeRhsV (fun y ↦ u₀ + ε * w₁ y) (fun y ↦ v₀ + ε * w₂ y) x)
      (P.linRhsV u₀ v₀ w₁ w₂ x) 0 := by
  have hlap_deriv :
      HasDerivAt (fun ε : ℝ ↦ P.Dv * Δ (fun y ↦ v₀ + ε * w₂ y) x) (P.Dv * Δ w₂ x) 0 := by
    simp_rw [laplacian_const_add_smul hw₂]
    have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (Δ w₂ x)).const_mul P.Dv
    simpa using h0
  have hg_deriv :
      HasDerivAt (fun ε : ℝ ↦ P.g (u₀ + ε * w₁ x) (v₀ + ε * w₂ x))
        (P.reactJacobian u₀ v₀ 1 0 * w₁ x + P.reactJacobian u₀ v₀ 1 1 * w₂ x) 0 := by
    simpa [reactJacobian_one_zero, reactJacobian_one_one] using
      hasDerivAt_reaction_perturb P.g (a := w₁ x) (b := w₂ x) hg
  have htotal := hlap_deriv.add hg_deriv
  refine htotal.congr_deriv ?_
  rw [linRhsV_def]
  ring

end ChemotaxisPDE

/-- Laplacian of a real plane wave `x ↦ a * cos ⟪ω, x⟫_ℝ` on `Space2D` equals
`-‖ω‖² * (a * cos ⟪ω, x⟫_ℝ)`. -/
theorem laplacian_planeWave_cos (ω : Space2D) (a : ℝ) (x : Space2D) :
    Δ (fun y : Space2D ↦ a * Real.cos ⟪ω, y⟫_ℝ) x = -(‖ω‖ ^ 2 * (a * Real.cos ⟪ω, x⟫_ℝ)) := by
  let L : Space2D →L[ℝ] ℝ := innerSL ℝ ω
  have hderiv1 : fderiv ℝ (fun y : Space2D ↦ a * Real.cos ⟪ω, y⟫_ℝ) =
      fun y : Space2D ↦ (-(a * Real.sin ⟪ω, y⟫_ℝ)) • L := by
    ext y v
    have hc : HasDerivAt (fun t : ℝ ↦ a * Real.cos t) (-(a * Real.sin ⟪ω, y⟫_ℝ)) ⟪ω, y⟫_ℝ := by
      simpa [mul_neg] using (Real.hasDerivAt_cos ⟪ω, y⟫_ℝ).const_mul a
    have hcomp : HasFDerivAt (fun z : Space2D ↦ a * Real.cos (L z))
        ((-(a * Real.sin (L y))) • L) y := hc.comp_hasFDerivAt y L.hasFDerivAt
    change fderiv ℝ (fun z ↦ a * Real.cos (L z)) y v = _
    rw [hcomp.fderiv]
    simp [L, smul_apply, smul_eq_mul]
  have hterm : ∀ v : Space2D,
      fderiv ℝ (fun y : Space2D ↦ fderiv ℝ (fun z ↦ a * Real.cos ⟪ω, z⟫_ℝ) y v) x v =
        -(a * Real.cos ⟪ω, x⟫_ℝ) * (L v) ^ 2 := fun v ↦ by
    have heq : (fun y : Space2D ↦ fderiv ℝ (fun z ↦ a * Real.cos ⟪ω, z⟫_ℝ) y v) =
        fun y : Space2D ↦ -(a * Real.sin (L y)) * L v := by
      ext y; rw [hderiv1]; simp [L, smul_eq_mul]
    rw [heq]
    have hs : HasDerivAt (fun t : ℝ ↦ -(a * Real.sin t) * L v)
        (-(a * Real.cos (L x)) * L v) (L x) := by
      simpa [L, neg_mul] using
        (((Real.hasDerivAt_sin (L x)).const_mul a).neg).mul_const (L v)
    have hcomp : HasFDerivAt (fun y : Space2D ↦ -(a * Real.sin (L y)) * L v)
        ((-(a * Real.cos (L x)) * L v) • L) x := hs.comp_hasFDerivAt x L.hasFDerivAt
    rw [hcomp.fderiv]
    simp only [smul_apply, L, innerSL_apply_apply, smul_eq_mul]
    ring
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ (fun z : Space2D ↦ a * Real.cos ⟪ω, z⟫_ℝ)) x := by
    have hcd : ContDiff ℝ 2 (fun z : Space2D ↦ a * Real.cos ⟪ω, z⟫_ℝ) :=
      contDiff_const.mul (Real.contDiff_cos.comp L.contDiff)
    exact (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  set b := stdOrthonormalBasis ℝ Space2D
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_diff]
  simp_rw [hterm, ← Finset.mul_sum]
  have hnorm : ∑ i : Fin (Module.finrank ℝ Space2D), L (b i) ^ 2 = ‖ω‖ ^ 2 := by
    have hsum := b.sum_sq_inner_left ω
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
    simp [L]
  rw [hnorm]
  ring

namespace ChemotaxisPDE

/-- **Plane-wave reduction**: on cosine modes
`w₁(x) = a₁ cos ⟪ω, x⟫` and `w₂(x) = a₂ cos ⟪ω, x⟫`, the linearized spatial operator
`(linRhsU, linRhsV)` acts by matrix multiplication `J_k *ᵥ [w₁(x), w₂(x)]` with `k² = ‖ω‖²`. -/
theorem linRhs_planeWave_eq (P : ChemotaxisPDE) (u₀ v₀ a₁ a₂ : ℝ) (ω x : Space2D) :
    let w₁ : Space2D → ℝ := fun y ↦ a₁ * Real.cos ⟪ω, y⟫_ℝ
    let w₂ : Space2D → ℝ := fun y ↦ a₂ * Real.cos ⟪ω, y⟫_ℝ
    ![P.linRhsU u₀ v₀ w₁ w₂ x, P.linRhsV u₀ v₀ w₁ w₂ x] =
      P.modeJacobian u₀ v₀ (‖ω‖ ^ 2) *ᵥ ![w₁ x, w₂ x] := by
  intro w₁ w₂
  have h1 : Δ w₁ x = -(‖ω‖ ^ 2 * w₁ x) := laplacian_planeWave_cos ω a₁ x
  have h2 : Δ w₂ x = -(‖ω‖ ^ 2 * w₂ x) := laplacian_planeWave_cos ω a₂ x
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [Matrix.cons_val_zero, linRhsU_def, h1, h2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, modeJacobian_zero_zero, modeJacobian_zero_one]
    ring
  · rw [Matrix.cons_val_one, linRhsV_def, h2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, modeJacobian_one_zero, modeJacobian_one_one]
    ring

end ChemotaxisPDE

end SpatialOperators

/-! ### 3. Dispersion Relation and Chemotaxis-Driven Turing Instability -/

section TuringInstability

namespace ChemotaxisPDE

/-- Homogeneous asymptotic stability predicate: `J₀` at `(u₀, v₀)` is Hurwitz stable. -/
def IsHomogStable (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : Prop :=
  (P.reactJacobian u₀ v₀).IsHurwitzStable

theorem isHomogStable_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.IsHomogStable u₀ v₀ = (P.reactJacobian u₀ v₀).IsHurwitzStable := by rfl

/-- Planar Routh–Hurwitz characterization:
`J₀` is Hurwitz stable iff `f_u + g_v < 0` and `0 < f_u g_v - f_v g_u`. -/
@[simp, grind =]
theorem isHomogStable_iff {P : ChemotaxisPDE} {u₀ v₀ : ℝ} :
    P.IsHomogStable u₀ v₀ ↔
      P.reactJacobian u₀ v₀ 0 0 + P.reactJacobian u₀ v₀ 1 1 < 0 ∧
        0 < P.reactJacobian u₀ v₀ 0 0 * P.reactJacobian u₀ v₀ 1 1 -
          P.reactJacobian u₀ v₀ 0 1 * P.reactJacobian u₀ v₀ 1 0 := by
  rw [isHomogStable_def, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two,
    Matrix.det_fin_two]

/-- Diffusion-weighted reaction diagonal sum `A = D_u g_v + D_v f_u`. -/
def dispersionA (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  P.Du * P.reactJacobian u₀ v₀ 1 1 + P.Dv * P.reactJacobian u₀ v₀ 0 0

theorem dispersionA_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.dispersionA u₀ v₀ =
      P.Du * P.reactJacobian u₀ v₀ 1 1 + P.Dv * P.reactJacobian u₀ v₀ 0 0 := by rfl

/-- Dispersion polynomial `h(k²) = det(J_k)` as a function of `k2 = k²`. -/
def dispersionPoly (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  P.Du * P.Dv * k2 ^ 2 -
    (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀) * k2 +
    (P.reactJacobian u₀ v₀).det

theorem dispersionPoly_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.dispersionPoly u₀ v₀ k2 =
      P.Du * P.Dv * k2 ^ 2 -
        (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀) * k2 +
        (P.reactJacobian u₀ v₀).det := by rfl

/-- Discriminant `Δ` of the quadratic dispersion polynomial `h(k²)`. -/
def dispersionDisc (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀) ^ 2 -
    4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det

theorem dispersionDisc_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.dispersionDisc u₀ v₀ =
      (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀) ^ 2 -
        4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det := by rfl

/-- Vertex `k_min = (A + β g_u ℓ(u₀)) / (2 D_u D_v)` of the parabola `h(k²)`. -/
def dispersionVertex (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀) / (2 * P.Du * P.Dv)

theorem dispersionVertex_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.dispersionVertex u₀ v₀ =
      (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀) /
        (2 * P.Du * P.Dv) := by rfl

/-- Lower unstable squared-wavenumber endpoint `k₁²`. -/
def turingLowerSq (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀ -
    Real.sqrt (P.dispersionDisc u₀ v₀)) / (2 * P.Du * P.Dv)

theorem turingLowerSq_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.turingLowerSq u₀ v₀ =
      (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀ -
        Real.sqrt (P.dispersionDisc u₀ v₀)) / (2 * P.Du * P.Dv) := by rfl

/-- Upper unstable squared-wavenumber endpoint `k₂²`. -/
def turingUpperSq (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : ℝ :=
  (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀ +
    Real.sqrt (P.dispersionDisc u₀ v₀)) / (2 * P.Du * P.Dv)

theorem turingUpperSq_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.turingUpperSq u₀ v₀ =
      (P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀ +
        Real.sqrt (P.dispersionDisc u₀ v₀)) / (2 * P.Du * P.Dv) := by rfl

/-- Determinant identity `det(J_k) = h(k²)`. -/
@[simp]
theorem modeJacobian_det_eq_dispersionPoly (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).det = P.dispersionPoly u₀ v₀ k2 := by
  rw [Matrix.det_fin_two, dispersionPoly_def, dispersionA_def, Matrix.det_fin_two]
  simp only [modeJacobian_zero_zero, modeJacobian_zero_one, modeJacobian_one_zero,
    modeJacobian_one_one]
  ring

/-- Characteristic polynomial of `J_k`. -/
theorem modeJacobian_charpoly_eq (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).charpoly =
      X ^ 2 +
        C (k2 * (P.Du + P.Dv) - (P.reactJacobian u₀ v₀ 0 0 + P.reactJacobian u₀ v₀ 1 1)) * X +
        C (P.dispersionPoly u₀ v₀ k2) := by
  rw [Matrix.charpoly_fin_two, modeJacobian_trace, modeJacobian_det_eq_dispersionPoly]
  simp only [map_sub, map_add, map_mul]
  ring

/-- Under `IsHomogStable` and nonnegative `D_u, D_v, k2`, `J_k` has strictly negative trace
for every mode `k2 ≥ 0`. -/
theorem modeJacobian_trace_neg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hstab : P.IsHomogStable u₀ v₀) (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv) (hk : 0 ≤ k2) :
    (P.modeJacobian u₀ v₀ k2).trace < 0 := by
  rw [isHomogStable_iff] at hstab
  rw [modeJacobian_trace]
  nlinarith [mul_nonneg hk (add_nonneg hDu hDv)]

/-- Under homogeneous stability and nonnegative diffusion, mode `k2 ≥ 0` is Hurwitz-stable iff
`h(k²) > 0`. -/
theorem modeJacobian_isHurwitzStable_iff {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hstab : P.IsHomogStable u₀ v₀) (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv) (hk : 0 ≤ k2) :
    (P.modeJacobian u₀ v₀ k2).IsHurwitzStable ↔ 0 < P.dispersionPoly u₀ v₀ k2 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, modeJacobian_det_eq_dispersionPoly]
  exact ⟨fun ⟨_, hdet⟩ ↦ hdet, fun hdet ↦ ⟨modeJacobian_trace_neg hstab hDu hDv hk, hdet⟩⟩

/-- **Descartes spectral characterization**: under `IsHomogStable` and
nonnegative `D_u, D_v, k2`, `J_k` admits an eigenvalue with strictly positive real part
(`0 < α(J_k)`) if and only if `h(k²) < 0`. -/
theorem modeJacobian_spectralAbscissa_pos_iff_dispersionPoly_neg {P : ChemotaxisPDE}
    {u₀ v₀ k2 : ℝ} (hstab : P.IsHomogStable u₀ v₀) (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv)
    (hk : 0 ≤ k2) :
    0 < (P.modeJacobian u₀ v₀ k2).spectralAbscissa ↔ P.dispersionPoly u₀ v₀ k2 < 0 := by
  set M := P.modeJacobian u₀ v₀ k2
  set T := M.trace
  set D := P.dispersionPoly u₀ v₀ k2
  have hT_neg : T < 0 := modeJacobian_trace_neg hstab hDu hDv hk
  have hM_det : M.det = D := P.modeJacobian_det_eq_dispersionPoly u₀ v₀ k2
  constructor
  · intro hpos
    obtain ⟨z, hz_mem, hz_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa M
    have hz_eval : Polynomial.aeval z M.charpoly = 0 :=
      (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M z).mp hz_mem
    rw [Matrix.charpoly_fin_two, hM_det] at hz_eval
    simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_X_pow] at hz_eval
    have hzeq : z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0 := by
      simpa [T, D] using hz_eval
    have hzre_pos : 0 < z.re := hz_re.symm ▸ hpos
    have him : (2 * z.re - T) * z.im = 0 := by
      have h := congrArg Complex.im hzeq
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, sq, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h
      linarith
    have h2zT : 0 < 2 * z.re - T := by linarith
    have hzim : z.im = 0 := (mul_eq_zero.mp him).resolve_left h2zT.ne'
    have hre : z.re ^ 2 - T * z.re + D = 0 := by
      have h := congrArg Complex.re hzeq
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, Complex.zero_re, hzim, mul_zero] at h
      linarith
    nlinarith [sq_pos_of_pos hzre_pos, mul_neg_of_pos_of_neg hzre_pos hT_neg]
  · intro hD_neg
    set S := Real.sqrt (T ^ 2 - 4 * D)
    have hdisc_pos : 0 < T ^ 2 - 4 * D := by nlinarith [sq_nonneg T]
    have hS_sq : S ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc_pos.le
    have hT_lt_S : -T < S := by
      have hsq : (-T) ^ 2 < S ^ 2 := by rw [hS_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    set r : ℝ := (T + S) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hre_eq : r ^ 2 - T * r + D = 0 := by
      dsimp only [r]
      linear_combination (1 / 4 : ℝ) * hS_sq
    have hr_eval : Polynomial.aeval (r : ℂ) M.charpoly = 0 := by
      rw [Matrix.charpoly_fin_two, hM_det]
      simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_X_pow]
      have hc : (r : ℂ) ^ 2 - (T : ℂ) * (r : ℂ) + (D : ℂ) = 0 := by
        exact_mod_cast hre_eq
      simpa [T, D] using hc
    have hr_mem : (r : ℂ) ∈ spectrum ℂ M.toComplex :=
      (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero M (r : ℂ)).mpr hr_eval
    have hr_le := Matrix.re_le_spectralAbscissa hr_mem
    simp only [Complex.ofReal_re] at hr_le
    exact hr_pos.trans_le hr_le

/-- Turing instability condition:
`A + β g_u ℓ(u₀) > 2 √(D_u D_v det(J₀))`. -/
def HasTuringCond (P : ChemotaxisPDE) (u₀ v₀ : ℝ) : Prop :=
  2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det) <
    P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀

theorem hasTuringCond_def (P : ChemotaxisPDE) (u₀ v₀ : ℝ) :
    P.HasTuringCond u₀ v₀ =
      (2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det) <
        P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀) := by rfl

@[simp, grind =]
theorem hasTuringCond_iff {P : ChemotaxisPDE} {u₀ v₀ : ℝ} :
    P.HasTuringCond u₀ v₀ ↔
      2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det) <
        P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀ := by rfl

/-- Equivalence of `HasTuringCond` with positive linear coefficient
`0 < A + β g_u ℓ(u₀)` and positive dispersion discriminant `0 < Δ`. -/
theorem hasTuringCond_iff_pos_and_disc_pos {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (hdet : 0 ≤ (P.reactJacobian u₀ v₀).det) :
    P.HasTuringCond u₀ v₀ ↔
      0 < P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀ ∧
        0 < P.dispersionDisc u₀ v₀ := by
  set B := P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  rw [hasTuringCond_def, dispersionDisc_def]
  change 2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det) < B ↔
    0 < B ∧ 0 < B ^ 2 - 4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det
  have hprod : 0 ≤ P.Du * P.Dv * (P.reactJacobian u₀ v₀).det :=
    mul_nonneg (mul_pos hDu hDv).le hdet
  constructor
  · intro hlt
    have hBpos : 0 < B := lt_of_le_of_lt (by positivity) hlt
    have hsq : (2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det)) ^ 2 < B ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt hprod] at hsq
    exact ⟨hBpos, by linarith⟩
  · rintro ⟨hBpos, hdisc⟩
    have hsq : (2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det)) ^ 2 < B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hBpos.le hsq

/-- Positivity and strict ordering `0 < k₁² < k₂²` of the unstable wavenumber endpoints
under `HasPosDiff`, `0 < det(J₀)`, and `HasTuringCond`. -/
theorem turingLowerSq_pos_and_lt_upperSq {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (hdet : 0 < (P.reactJacobian u₀ v₀).det)
    (htur : P.HasTuringCond u₀ v₀) :
    0 < P.turingLowerSq u₀ v₀ ∧ P.turingLowerSq u₀ v₀ < P.turingUpperSq u₀ v₀ := by
  obtain ⟨hBpos, hdisc⟩ := (hasTuringCond_iff_pos_and_disc_pos hdiff hdet.le).mp htur
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  set B := P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀
  set D := P.dispersionDisc u₀ v₀
  have ha : 0 < P.Du * P.Dv := mul_pos hDu hDv
  have hden : 0 < 2 * P.Du * P.Dv := by nlinarith
  have hsD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hdisc
  have hsD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc.le
  have hsD_lt_B : Real.sqrt D < B := by
    have hD_lt : D < B ^ 2 := by
      dsimp only [D]
      rw [dispersionDisc_def]
      have hpos : 0 < 4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det := by
        nlinarith [ha, hdet]
      change B ^ 2 - 4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det < B ^ 2
      linarith
    have hsq : Real.sqrt D ^ 2 < B ^ 2 := hsD_sq.symm ▸ hD_lt
    exact lt_of_pow_lt_pow_left₀ 2 hBpos.le hsq
  refine ⟨?_, ?_⟩
  · rw [turingLowerSq_def]
    exact div_pos (sub_pos.mpr hsD_lt_B) hden
  · rw [turingLowerSq_def, turingUpperSq_def]
    exact div_lt_div_of_pos_right (by linarith) hden

/-- Exact unstable wavenumber band: under `HasPosDiff` and
`HasTuringCond` with `0 < det(J₀)`, `h(k²) < 0 ↔ k² ∈ Ioo k₁² k₂²`. -/
theorem dispersionPoly_lt_zero_iff_mem_Ioo {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdiff : P.HasPosDiff) (hdet : 0 < (P.reactJacobian u₀ v₀).det)
    (htur : P.HasTuringCond u₀ v₀) :
    P.dispersionPoly u₀ v₀ k2 < 0 ↔
      k2 ∈ Set.Ioo (P.turingLowerSq u₀ v₀) (P.turingUpperSq u₀ v₀) := by
  obtain ⟨_, hdisc⟩ := (hasTuringCond_iff_pos_and_disc_pos hdiff hdet.le).mp htur
  obtain ⟨_, hk1_lt_k2⟩ := turingLowerSq_pos_and_lt_upperSq hdiff hdet htur
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  set B := P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀
  set D := P.dispersionDisc u₀ v₀
  set a := P.Du * P.Dv
  have ha : 0 < a := mul_pos hDu hDv
  have hsD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc.le
  have hfac : P.dispersionPoly u₀ v₀ k2 =
      a * (k2 - P.turingLowerSq u₀ v₀) * (k2 - P.turingUpperSq u₀ v₀) := by
    rw [dispersionPoly_def, turingLowerSq_def, turingUpperSq_def]
    have hD_def : Real.sqrt D ^ 2 = B ^ 2 - 4 * a * (P.reactJacobian u₀ v₀).det := by
      rw [hsD_sq]; dsimp only [D, B, a]; rw [dispersionDisc_def]; ring
    change a * k2 ^ 2 - B * k2 + (P.reactJacobian u₀ v₀).det =
      a * (k2 - (B - Real.sqrt D) / (2 * P.Du * P.Dv)) *
        (k2 - (B + Real.sqrt D) / (2 * P.Du * P.Dv))
    calc a * k2 ^ 2 - B * k2 + (P.reactJacobian u₀ v₀).det
      _ = ((2 * a * k2 - B) ^ 2 - (B ^ 2 - 4 * a * (P.reactJacobian u₀ v₀).det)) / (4 * a) := by
          field_simp [ha.ne']; ring
      _ = ((2 * a * k2 - B) ^ 2 - Real.sqrt D ^ 2) / (4 * a) := by rw [hD_def]
      _ = a * (k2 - (B - Real.sqrt D) / (2 * P.Du * P.Dv)) *
            (k2 - (B + Real.sqrt D) / (2 * P.Du * P.Dv)) := by
          dsimp only [a]; field_simp [hDu.ne', hDv.ne']; ring
  rw [hfac, Set.mem_Ioo]
  constructor
  · intro hlt
    have hmul : (k2 - P.turingLowerSq u₀ v₀) * (k2 - P.turingUpperSq u₀ v₀) < 0 := by
      nlinarith [ha]
    rcases mul_neg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact absurd (by linarith : P.turingUpperSq u₀ v₀ < P.turingLowerSq u₀ v₀) hk1_lt_k2.not_gt
  · rintro ⟨h1, h2⟩
    have hmul : (k2 - P.turingLowerSq u₀ v₀) * (k2 - P.turingUpperSq u₀ v₀) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
    nlinarith [ha]

private theorem hasTuringCond_of_exists_dispersionPoly_neg {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (hdet_pos : 0 < (P.reactJacobian u₀ v₀).det)
    (hex : ∃ k : ℝ, 0 < k ∧ P.dispersionPoly u₀ v₀ (k ^ 2) < 0) :
    P.HasTuringCond u₀ v₀ := by
  rcases hex with ⟨k, _, hpoly⟩
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  set B := P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀
  have hBpos : 0 < B := by
    rw [dispersionPoly_def] at hpoly
    change P.Du * P.Dv * (k ^ 2) ^ 2 - B * (k ^ 2) + (P.reactJacobian u₀ v₀).det < 0 at hpoly
    have h0 : 0 < P.Du * P.Dv * (k ^ 2) ^ 2 + (P.reactJacobian u₀ v₀).det := by positivity
    by_contra hBle
    push Not at hBle
    nlinarith [sq_nonneg k]
  have hdisc : 0 < P.dispersionDisc u₀ v₀ := by
    rw [dispersionPoly_def] at hpoly
    rw [dispersionDisc_def]
    change P.Du * P.Dv * (k ^ 2) ^ 2 - B * (k ^ 2) + (P.reactJacobian u₀ v₀).det < 0 at hpoly
    change 0 < B ^ 2 - 4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det
    have hid : B ^ 2 - 4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det =
        (2 * P.Du * P.Dv * k ^ 2 - B) ^ 2 -
          4 * P.Du * P.Dv *
            (P.Du * P.Dv * (k ^ 2) ^ 2 - B * (k ^ 2) + (P.reactJacobian u₀ v₀).det) := by ring
    rw [hid]
    have hneg : 4 * P.Du * P.Dv *
        (P.Du * P.Dv * (k ^ 2) ^ 2 - B * (k ^ 2) + (P.reactJacobian u₀ v₀).det) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hpoly
    linarith [sq_nonneg (2 * P.Du * P.Dv * k ^ 2 - B)]
  rw [hasTuringCond_iff_pos_and_disc_pos hdiff hdet_pos.le]
  exact ⟨hBpos, hdisc⟩

/-- **Chemotaxis–diffusion Turing instability**:
under homogeneous stability (`IsHomogStable`) and positive diffusion (`HasPosDiff`),
there exists `k > 0` with an unstable mode (`0 < (P.modeJacobian u₀ v₀ (k ^ 2)).spectralAbscissa`)
if and only if `P.HasTuringCond u₀ v₀` (`A + β g_u ℓ(u₀) > 2 √(D_u D_v det(J₀))`). -/
theorem exists_unstable_mode_iff_turingCond {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (hstab : P.IsHomogStable u₀ v₀) :
    (∃ k : ℝ, 0 < k ∧ 0 < (P.modeJacobian u₀ v₀ (k ^ 2)).spectralAbscissa) ↔
      P.HasTuringCond u₀ v₀ := by
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  have hdet_pos : 0 < (P.reactJacobian u₀ v₀).det := by
    rw [Matrix.det_fin_two]; exact ((isHomogStable_iff).mp hstab).2
  constructor
  · rintro ⟨k, hk, hpos⟩
    rw [modeJacobian_spectralAbscissa_pos_iff_dispersionPoly_neg hstab hDu.le hDv.le
      (sq_nonneg k)] at hpos
    exact hasTuringCond_of_exists_dispersionPoly_neg hdiff hdet_pos ⟨k, hk, hpos⟩
  · intro htur
    obtain ⟨hk1_pos, hk1_lt_k2⟩ := turingLowerSq_pos_and_lt_upperSq hdiff hdet_pos htur
    set km2 : ℝ := (P.turingLowerSq u₀ v₀ + P.turingUpperSq u₀ v₀) / 2
    have hkm2_pos : 0 < km2 := by dsimp only [km2]; linarith
    have hkm2_mem : km2 ∈ Set.Ioo (P.turingLowerSq u₀ v₀) (P.turingUpperSq u₀ v₀) :=
      ⟨by dsimp only [km2]; linarith, by dsimp only [km2]; linarith⟩
    refine ⟨Real.sqrt km2, Real.sqrt_pos.mpr hkm2_pos, ?_⟩
    rw [Real.sq_sqrt hkm2_pos.le,
      modeJacobian_spectralAbscissa_pos_iff_dispersionPoly_neg hstab hDu.le hDv.le hkm2_pos.le]
    exact (dispersionPoly_lt_zero_iff_mem_Ioo hdiff hdet_pos htur).mpr hkm2_mem

/-- Hurwitz-stability counterpart of `exists_unstable_mode_iff_turingCond`:
under `HasPosDiff` and `IsHomogStable`, some mode `k > 0` fails to be Hurwitz-stable
if and only if `2 * √(D_u D_v det(J₀)) ≤ A + β g_u ℓ(u₀)` (which includes the critical
bifurcation boundary `h(k_{\min}) = 0` where a mode becomes neutrally stable). -/
theorem exists_not_isHurwitzStable_mode_iff {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (hstab : P.IsHomogStable u₀ v₀) :
    (∃ k : ℝ, 0 < k ∧ ¬ (P.modeJacobian u₀ v₀ (k ^ 2)).IsHurwitzStable) ↔
      2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det) ≤
        P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀ := by
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  have hdet_pos : 0 < (P.reactJacobian u₀ v₀).det := by
    rw [Matrix.det_fin_two]; exact ((isHomogStable_iff).mp hstab).2
  set B := P.dispersionA u₀ v₀ + P.beta * P.reactJacobian u₀ v₀ 1 0 * P.ell u₀
  have hprod : 0 < P.Du * P.Dv * (P.reactJacobian u₀ v₀).det := by positivity
  constructor
  · rintro ⟨k, hk, hnot⟩
    rw [modeJacobian_isHurwitzStable_iff hstab hDu.le hDv.le (sq_nonneg k), not_lt,
      dispersionPoly_def] at hnot
    change P.Du * P.Dv * (k ^ 2) ^ 2 - B * (k ^ 2) + (P.reactJacobian u₀ v₀).det ≤ 0 at hnot
    have hBpos : 0 < B := by
      have h0 : 0 < P.Du * P.Dv * (k ^ 2) ^ 2 + (P.reactJacobian u₀ v₀).det := by positivity
      by_contra hBle
      push Not at hBle
      nlinarith [sq_nonneg k]
    have hid : B ^ 2 - 4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det =
        (2 * P.Du * P.Dv * k ^ 2 - B) ^ 2 -
          4 * P.Du * P.Dv *
            (P.Du * P.Dv * (k ^ 2) ^ 2 - B * (k ^ 2) + (P.reactJacobian u₀ v₀).det) := by ring
    have hdisc_nn : 0 ≤ B ^ 2 - 4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det := by
      rw [hid]
      have hnonpos : 4 * P.Du * P.Dv *
          (P.Du * P.Dv * (k ^ 2) ^ 2 - B * (k ^ 2) + (P.reactJacobian u₀ v₀).det) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hnot
      linarith [sq_nonneg (2 * P.Du * P.Dv * k ^ 2 - B)]
    have hsq : (2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det)) ^ 2 ≤ B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod.le]; linarith
    exact (sq_le_sq₀ (by positivity) hBpos.le).mp hsq
  · intro hle
    have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hle
    have hsq : (2 * Real.sqrt (P.Du * P.Dv * (P.reactJacobian u₀ v₀).det)) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, Real.sq_sqrt hprod.le] at hsq
    set k2 : ℝ := P.dispersionVertex u₀ v₀
    have hk2_pos : 0 < k2 := by
      dsimp only [k2]
      rw [dispersionVertex_def]
      exact div_pos hBpos (by positivity)
    refine ⟨Real.sqrt k2, Real.sqrt_pos.mpr hk2_pos, ?_⟩
    rw [Real.sq_sqrt hk2_pos.le,
      modeJacobian_isHurwitzStable_iff hstab hDu.le hDv.le hk2_pos.le, not_lt,
      dispersionPoly_def]
    have heq : P.Du * P.Dv * k2 ^ 2 - B * k2 + (P.reactJacobian u₀ v₀).det =
        (4 * P.Du * P.Dv * (P.reactJacobian u₀ v₀).det - B ^ 2) / (4 * P.Du * P.Dv) := by
      dsimp only [k2]; rw [dispersionVertex_def]; field_simp [hDu.ne', hDv.ne']; ring
    change P.Du * P.Dv * k2 ^ 2 - B * k2 + (P.reactJacobian u₀ v₀).det ≤ 0
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Classical Turing impossibility in the absence of chemotaxis (`β = 0`): if `f_u ≤ 0` and
`g_v ≤ 0` at a stable equilibrium with `β = 0`, then no diffusion coefficients `D_u, D_v ≥ 0` can
induce Turing instability (`J_k` remains Hurwitz stable for every `k² ≥ 0`). -/
theorem no_diffusion_turing_of_diag_nonpos {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv) (hstab : P.IsHomogStable u₀ v₀) (hbeta : P.beta = 0)
    (hfu : P.reactJacobian u₀ v₀ 0 0 ≤ 0) (hgv : P.reactJacobian u₀ v₀ 1 1 ≤ 0)
    {k2 : ℝ} (hk : 0 ≤ k2) :
    (P.modeJacobian u₀ v₀ k2).IsHurwitzStable := by
  rw [modeJacobian_isHurwitzStable_iff hstab hDu hDv hk]
  rw [dispersionPoly_def, dispersionA_def, hbeta, zero_mul, zero_mul, add_zero]
  have hA_nonpos : P.Du * P.reactJacobian u₀ v₀ 1 1 + P.Dv * P.reactJacobian u₀ v₀ 0 0 ≤ 0 := by
    nlinarith
  have hdet_pos : 0 < (P.reactJacobian u₀ v₀).det := by
    rw [Matrix.det_fin_two]; exact ((isHomogStable_iff).mp hstab).2
  nlinarith [mul_nonneg (mul_nonneg hDu hDv) (sq_nonneg k2)]

/-- Completing-the-square vertex expansion of `dispersionPoly` around `dispersionVertex`. -/
theorem dispersionPoly_eq_vertex_add {P : ChemotaxisPDE} {u₀ v₀ : ℝ} (hdiff : P.HasPosDiff)
    (k2 : ℝ) :
    P.dispersionPoly u₀ v₀ k2 =
      P.Du * P.Dv * (k2 - P.dispersionVertex u₀ v₀) ^ 2 +
        P.dispersionPoly u₀ v₀ (P.dispersionVertex u₀ v₀) := by
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  rw [dispersionPoly_def, dispersionPoly_def, dispersionVertex_def]
  field_simp [hDu.ne', hDv.ne']
  ring

/-- Global parabola minimization at `dispersionVertex` under `HasPosDiff`. -/
theorem dispersionPoly_vertex_le {P : ChemotaxisPDE} {u₀ v₀ : ℝ} (hdiff : P.HasPosDiff)
    (k2 : ℝ) :
    P.dispersionPoly u₀ v₀ (P.dispersionVertex u₀ v₀) ≤ P.dispersionPoly u₀ v₀ k2 := by
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  rw [dispersionPoly_eq_vertex_add hdiff k2]
  have hsq : 0 ≤ P.Du * P.Dv * (k2 - P.dispersionVertex u₀ v₀) ^ 2 := by positivity
  linarith

/-- Reflection symmetry of `dispersionPoly` about its vertex `k_{min}`. -/
theorem dispersionPoly_reflect {P : ChemotaxisPDE} {u₀ v₀ : ℝ} (hdiff : P.HasPosDiff) (k2 : ℝ) :
    P.dispersionPoly u₀ v₀ (2 * P.dispersionVertex u₀ v₀ - k2) = P.dispersionPoly u₀ v₀ k2 := by
  rw [dispersionPoly_eq_vertex_add hdiff (2 * P.dispersionVertex u₀ v₀ - k2),
    dispersionPoly_eq_vertex_add hdiff k2]
  congr 1
  ring

/-- Strictly increasing monotonicity of `dispersionPoly` on `[dispersionVertex, ∞)`. -/
theorem dispersionPoly_strictMonoOn_Ici {P : ChemotaxisPDE} {u₀ v₀ : ℝ} (hdiff : P.HasPosDiff) :
    StrictMonoOn (fun k2 ↦ P.dispersionPoly u₀ v₀ k2) (Set.Ici (P.dispersionVertex u₀ v₀)) := by
  intro x hx y hy hxy
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  dsimp only
  rw [dispersionPoly_eq_vertex_add hdiff x, dispersionPoly_eq_vertex_add hdiff y]
  have hsq : (x - P.dispersionVertex u₀ v₀) ^ 2 < (y - P.dispersionVertex u₀ v₀) ^ 2 :=
    pow_lt_pow_left₀ (sub_lt_sub_right hxy _) (sub_nonneg.mpr hx) (by norm_num)
  nlinarith [mul_pos hDu hDv]

/-- Strictly decreasing monotonicity of `dispersionPoly` on `(-∞, dispersionVertex]`. -/
theorem dispersionPoly_strictAntiOn_Iic {P : ChemotaxisPDE} {u₀ v₀ : ℝ} (hdiff : P.HasPosDiff) :
    StrictAntiOn (fun k2 ↦ P.dispersionPoly u₀ v₀ k2) (Set.Iic (P.dispersionVertex u₀ v₀)) := by
  intro x hx y hy hxy
  obtain ⟨hDu, hDv⟩ := (hasPosDiff_iff).mp hdiff
  dsimp only
  rw [dispersionPoly_eq_vertex_add hdiff x, dispersionPoly_eq_vertex_add hdiff y]
  have hsq : (P.dispersionVertex u₀ v₀ - y) ^ 2 < (P.dispersionVertex u₀ v₀ - x) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hy) (by norm_num)
  have hsq' : (y - P.dispersionVertex u₀ v₀) ^ 2 < (x - P.dispersionVertex u₀ v₀) ^ 2 := by
    nlinarith
  nlinarith [mul_pos hDu hDv]

/-- On `[0, ∞)`, `dispersionPoly` attains its minimum at `max 0 (P.dispersionVertex u₀ v₀)`. -/
theorem dispersionPoly_max_zero_vertex_le {P : ChemotaxisPDE} {u₀ v₀ : ℝ} (hdiff : P.HasPosDiff)
    {k2 : ℝ} (hk : 0 ≤ k2) :
    P.dispersionPoly u₀ v₀ (max 0 (P.dispersionVertex u₀ v₀)) ≤ P.dispersionPoly u₀ v₀ k2 := by
  rcases le_total 0 (P.dispersionVertex u₀ v₀) with hv | hv
  · rw [max_eq_right hv]
    exact dispersionPoly_vertex_le hdiff k2
  · rw [max_eq_left hv]
    rcases eq_or_lt_of_le hk with rfl | hkpos
    · exact le_rfl
    · exact (dispersionPoly_strictMonoOn_Ici hdiff hv (hv.trans hk) hkpos).le

end ChemotaxisPDE

end TuringInstability

end Papers.arxiv_2501_08757

end
