module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Finite-Difference Discretization and Semi-Implicit Euler Scheme for Radial HMHF

This module formalizes Section 2 (grid, finite-difference matrices, semi-implicit Euler scheme,
and inhomogeneous boundary extension) together with the Section 3 matrix structure properties of
Nam Anh Nguyen and Arnold Reusken, *Discretization error analysis for a radially symmetric
harmonic map heat flow problem* (`arXiv:2503.03525`,
`HMHFdiscreteRevision.tex`):

1. **Uniform spatial and temporal grids**:
   0-based interior grid indexing `i : Fin N` corresponding to 1-based node `(i : ℕ) + 1`,
   `meshStep`, `gridPoint`, `extGridPoint`, `timeStep`, `timeNode`, and `gridRestrict`.
2. **Finite-difference matrices, nonlinear factor, and semi-implicit Euler scheme**:
   `secondDiffMatrix` ($A$), `centralDiffMatrix` ($B$), `gridDiagMatrix` ($D$), `gridDiagPow`
   ($D^p$), and `radialLinearMatrix` ($C = A - D^{-1} B$) with $Z$-matrix, diagonal-dominance,
   symmetry, and positive-definiteness of $D C$; nonlinear factor `hmhfNonlinFactor` and
   `nonlinDiagMatrix` ($G(\mathbf{u})$); `hmhfStepMatrix`, `IsDiscreteHMHFStep`,
   `IsDiscreteHMHFSolution`, `discreteHMHFSeq`, inhomogeneous boundary forcing
   `inhomogBoundaryRhs`, `IsInhomogeneousDiscreteHMHFStep`, and
   `IsInhomogeneousDiscreteHMHFSolution`.

## Main declarations

* `Papers.arxiv_2503_03525.meshStep`, `Papers.arxiv_2503_03525.gridPoint`,
  `Papers.arxiv_2503_03525.extGridPoint`,
  `Papers.arxiv_2503_03525.timeStep`, `Papers.arxiv_2503_03525.timeNode`,
  `Papers.arxiv_2503_03525.gridRestrict`
* `Papers.arxiv_2503_03525.secondDiffMatrix`, `Papers.arxiv_2503_03525.centralDiffMatrix`,
  `Papers.arxiv_2503_03525.gridDiagMatrix`, `Papers.arxiv_2503_03525.gridDiagPow`,
  `Papers.arxiv_2503_03525.radialLinearMatrix`,
  `Papers.arxiv_2503_03525.posDef_gridDiagMatrix_mul_radialLinearMatrix`
* `Papers.arxiv_2503_03525.hmhfNonlinFactor`, `Papers.arxiv_2503_03525.nonlinDiagMatrix`,
  `Papers.arxiv_2503_03525.hmhfStepMatrix`, `Papers.arxiv_2503_03525.IsDiscreteHMHFStep`,
  `Papers.arxiv_2503_03525.IsDiscreteHMHFSolution`, `Papers.arxiv_2503_03525.discreteHMHFSeq`,
  `Papers.arxiv_2503_03525.inhomogBoundaryRhs`,
  `Papers.arxiv_2503_03525.IsInhomogeneousDiscreteHMHFStep`,
  `Papers.arxiv_2503_03525.IsInhomogeneousDiscreteHMHFSolution`

## Source correspondence

`HMHFdiscreteRevision.tex`:
* Section 2 (`\label{sectdiscrete}`, Remark 2.1):
  `meshStep`, `gridPoint`, `extGridPoint`, `timeStep`, `timeNode`, `gridRestrict`,
  `secondDiffMatrix`, `centralDiffMatrix`, `gridDiagMatrix`, `gridDiagPow`, `radialLinearMatrix`,
  `hmhfNonlinFactor`, `nonlinDiagMatrix`, `hmhfStepMatrix`, `IsDiscreteHMHFStep`,
  `IsDiscreteHMHFSolution`, `discreteHMHFSeq`, `inhomogBoundaryRhs`,
  `IsInhomogeneousDiscreteHMHFStep`, `IsInhomogeneousDiscreteHMHFSolution`.
* Section 3 (`\label{sec:Stability}`, lines 246–250):
  `neg_radialLinearMatrix_apply`, `isZMatrix_radialLinearMatrix`,
  `isRowDiagDominant_radialLinearMatrix`, `isSymm_gridDiagMatrix_mul_radialLinearMatrix`,
  `posDef_gridDiagMatrix_mul_radialLinearMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_03525

/-! ### 1. Uniform Spatial and Temporal Grids -/

/-- Uniform spatial mesh size `h = 1 / (N + 1)` for `N` interior grid points in `(0, 1)`. -/
noncomputable def meshStep (N : ℕ) : ℝ :=
  1 / ((N : ℝ) + 1)

/-- Definitional unfolding of `meshStep`. -/
theorem meshStep_def (N : ℕ) : meshStep N = 1 / ((N : ℝ) + 1) := rfl

/-- Positivity `0 < meshStep N` for every `N : ℕ`. -/
@[simp]
theorem meshStep_pos (N : ℕ) : 0 < meshStep N := by
  rw [meshStep_def]
  positivity

theorem meshStep_ne_zero (N : ℕ) : meshStep N ≠ 0 := (meshStep_pos N).ne'

/-- Mesh normalization `(N + 1) * meshStep N = 1`. -/
@[simp]
theorem nat_add_one_mul_meshStep (N : ℕ) : ((N : ℝ) + 1) * meshStep N = 1 := by
  rw [meshStep_def]
  field_simp

/-- Interior spatial grid node `x_i = ((i : ℕ) + 1) * h`, where 0-based `i : Fin N` corresponds
to the 1-based interior node `i + 1 ∈ {1, ..., N}` of `[0, 1]`. -/
noncomputable def gridPoint (N : ℕ) (i : Fin N) : ℝ :=
  ((i : ℕ) + 1 : ℝ) * meshStep N

/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def (N : ℕ) (i : Fin N) :
    gridPoint N i = ((i : ℕ) + 1 : ℝ) * meshStep N := rfl

/-- Positivity `0 < gridPoint N i` for every interior index `i : Fin N`. -/
theorem gridPoint_pos (N : ℕ) (i : Fin N) : 0 < gridPoint N i := by
  rw [gridPoint_def]
  exact mul_pos (by positivity) (meshStep_pos N)

theorem gridPoint_ne_zero (N : ℕ) (i : Fin N) : gridPoint N i ≠ 0 :=
  (gridPoint_pos N i).ne'

/-- Lower bound `meshStep N ≤ gridPoint N i` for every interior index `i : Fin N`. -/
theorem meshStep_le_gridPoint (N : ℕ) (i : Fin N) : meshStep N ≤ gridPoint N i := by
  rw [gridPoint_def]
  have h1 : (1 : ℝ) ≤ (i : ℕ) + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) (i : ℕ))]
  simp [h1]

/-- Strict upper bound `gridPoint N i < 1` for every interior index `i : Fin N`. -/
theorem gridPoint_lt_one (N : ℕ) (i : Fin N) : gridPoint N i < 1 := by
  rw [gridPoint_def]
  have hi : ((i : ℕ) + 1 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right i.isLt 1
  calc
    ((i : ℕ) + 1 : ℝ) * meshStep N < ((N : ℝ) + 1) * meshStep N :=
      mul_lt_mul_of_pos_right hi (meshStep_pos N)
    _ = 1 := nat_add_one_mul_meshStep N

/-- Non-strict upper bound `gridPoint N i ≤ 1` for every interior index `i : Fin N`. -/
theorem gridPoint_le_one (N : ℕ) (i : Fin N) : gridPoint N i ≤ 1 :=
  (gridPoint_lt_one N i).le

/-- Extended spatial grid point `x_k = k * h` for `k : ℕ`, covering boundary nodes `k = 0` and
`k = N + 1` in addition to the interior nodes `k = (i : ℕ) + 1`. -/
noncomputable def extGridPoint (N : ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) * meshStep N

/-- Definitional unfolding of `extGridPoint`. -/
theorem extGridPoint_def (N k : ℕ) : extGridPoint N k = (k : ℝ) * meshStep N := rfl

@[simp, grind =]
theorem extGridPoint_zero (N : ℕ) : extGridPoint N 0 = 0 := by
  simp [extGridPoint_def]

@[simp, grind =]
theorem extGridPoint_last (N : ℕ) : extGridPoint N (N + 1) = 1 := by
  rw [extGridPoint_def, Nat.cast_add, Nat.cast_one, nat_add_one_mul_meshStep]

@[simp, grind =]
theorem extGridPoint_succ_coe (N : ℕ) (i : Fin N) :
    extGridPoint N ((i : ℕ) + 1) = gridPoint N i := by
  simp [extGridPoint_def, gridPoint_def]

/-- Uniform temporal step size `Δt = T / M`. -/
noncomputable def timeStep (T : ℝ) (M : ℕ) : ℝ :=
  T / (M : ℝ)

/-- Definitional unfolding of `timeStep`. -/
theorem timeStep_def (T : ℝ) (M : ℕ) : timeStep T M = T / (M : ℝ) := rfl

/-- Positivity `0 < timeStep T M` when `0 < T` and `0 < M`. -/
theorem timeStep_pos {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) : 0 < timeStep T M := by
  rw [timeStep_def]
  exact div_pos hT (Nat.cast_pos.mpr hM)

/-- Multiplicative normalization `M * timeStep T M = T` when `M ≠ 0`. -/
theorem mul_timeStep (T : ℝ) {M : ℕ} (hM : M ≠ 0) : (M : ℝ) * timeStep T M = T := by
  rw [timeStep_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  field_simp [hM']

/-- Discrete time node `t_n = n * Δt` for `n : ℕ`. -/
noncomputable def timeNode (T : ℝ) (M n : ℕ) : ℝ :=
  (n : ℝ) * timeStep T M

/-- Definitional unfolding of `timeNode`. -/
theorem timeNode_def (T : ℝ) (M n : ℕ) : timeNode T M n = (n : ℝ) * timeStep T M := rfl

@[simp, grind =]
theorem timeNode_zero (T : ℝ) (M : ℕ) : timeNode T M 0 = 0 := by
  simp [timeNode_def]

@[simp]
theorem timeNode_last (T : ℝ) {M : ℕ} (hM : M ≠ 0) : timeNode T M M = T := by
  rw [timeNode_def, mul_timeStep T hM]

theorem timeNode_succ (T : ℝ) (M n : ℕ) :
    timeNode T M (n + 1) = timeNode T M n + timeStep T M := by
  rw [timeNode_def, timeNode_def, Nat.cast_add, Nat.cast_one]
  ring

theorem timeNode_mem_Icc {T : ℝ} (hT : 0 ≤ T) {M n : ℕ} (hM : 0 < M) (hn : n ≤ M) :
    timeNode T M n ∈ Set.Icc 0 T := by
  rw [timeNode_def, timeStep_def]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨mul_nonneg (Nat.cast_nonneg n) (div_nonneg hT hMpos.le), ?_⟩
  have hn_real : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
  calc
    (n : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hn_real (div_nonneg hT hMpos.le)
    _ = T := by field_simp [hMpos.ne']

/-- Grid restriction of a spatial profile `f : ℝ → ℝ` onto the interior nodes `i : Fin N`
(corresponding to 1-based nodes `(i : ℕ) + 1`). -/
noncomputable def gridRestrict (N : ℕ) (f : ℝ → ℝ) : Fin N → ℝ :=
  fun i ↦ f (gridPoint N i)

/-- Definitional unfolding of `gridRestrict`. -/
theorem gridRestrict_def (N : ℕ) (f : ℝ → ℝ) :
    gridRestrict N f = fun i ↦ f (gridPoint N i) := rfl

@[simp, grind =]
theorem gridRestrict_apply (N : ℕ) (f : ℝ → ℝ) (i : Fin N) :
    gridRestrict N f i = f (gridPoint N i) := rfl

/-! ### 2. Finite-Difference Matrices, Nonlinear Factor, and Discrete Scheme -/

/-- Second-order centered finite-difference matrix `A = h⁻² tridiag(-1, 2, -1)` on interior nodes
`Fin N` (0-based index `i` represents 1-based node `(i : ℕ) + 1`). -/
noncomputable def secondDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if i = j then 2 / meshStep N ^ 2
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 / meshStep N ^ 2
    else 0

/-- Definitional unfolding of `secondDiffMatrix`. -/
theorem secondDiffMatrix_def (N : ℕ) :
    secondDiffMatrix N =
      Matrix.of fun (i j : Fin N) ↦
        if i = j then 2 / meshStep N ^ 2
        else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 / meshStep N ^ 2
        else 0 := rfl

@[simp, grind =]
theorem secondDiffMatrix_apply (N : ℕ) (i j : Fin N) :
    secondDiffMatrix N i j =
      if i = j then 2 / meshStep N ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 / meshStep N ^ 2
      else 0 := rfl

theorem isSymm_secondDiffMatrix (N : ℕ) : (secondDiffMatrix N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, secondDiffMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, ↓reduceIte, hji, or_comm]

/-- Central first-order finite-difference matrix `B = (2h)⁻¹ tridiag(-1, 0, 1)` on interior nodes
`Fin N` (0-based index `i` represents 1-based node `(i : ℕ) + 1`). -/
noncomputable def centralDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) + 1 = (j : ℕ) then 1 / (2 * meshStep N)
    else if (j : ℕ) + 1 = (i : ℕ) then -1 / (2 * meshStep N)
    else 0

/-- Definitional unfolding of `centralDiffMatrix`. -/
theorem centralDiffMatrix_def (N : ℕ) :
    centralDiffMatrix N =
      Matrix.of fun (i j : Fin N) ↦
        if (i : ℕ) + 1 = (j : ℕ) then 1 / (2 * meshStep N)
        else if (j : ℕ) + 1 = (i : ℕ) then -1 / (2 * meshStep N)
        else 0 := rfl

@[simp, grind =]
theorem centralDiffMatrix_apply (N : ℕ) (i j : Fin N) :
    centralDiffMatrix N i j =
      if (i : ℕ) + 1 = (j : ℕ) then 1 / (2 * meshStep N)
      else if (j : ℕ) + 1 = (i : ℕ) then -1 / (2 * meshStep N)
      else 0 := rfl

/-- Diagonal matrix `D = diag(x_1, ..., x_N)` of interior spatial grid nodes (0-based `i : Fin N`
corresponds to 1-based node `x_{i + 1}`). -/
noncomputable def gridDiagMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (gridPoint N)

/-- Definitional unfolding of `gridDiagMatrix`. -/
theorem gridDiagMatrix_def (N : ℕ) :
    gridDiagMatrix N = Matrix.diagonal (gridPoint N) := rfl

@[simp, grind =]
theorem gridDiagMatrix_apply_self (N : ℕ) (i : Fin N) :
    gridDiagMatrix N i i = gridPoint N i := by
  simp [gridDiagMatrix_def]

@[simp, grind =]
theorem gridDiagMatrix_apply_ne (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    gridDiagMatrix N i j = 0 := by
  simp [gridDiagMatrix_def, hij]

/-- Real power diagonal matrix `D^p = diag(x_1 ^ p, ..., x_N ^ p)` on interior nodes `Fin N`. -/
noncomputable def gridDiagPow (N : ℕ) (p : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ (gridPoint N i) ^ p)

/-- Definitional unfolding of `gridDiagPow`. -/
theorem gridDiagPow_def (N : ℕ) (p : ℝ) :
    gridDiagPow N p = Matrix.diagonal (fun i ↦ (gridPoint N i) ^ p) := rfl

@[simp, grind =]
theorem gridDiagPow_apply_self (N : ℕ) (p : ℝ) (i : Fin N) :
    gridDiagPow N p i i = (gridPoint N i) ^ p := by
  simp [gridDiagPow_def]

@[simp, grind =]
theorem gridDiagPow_apply_ne (N : ℕ) (p : ℝ) {i j : Fin N} (hij : i ≠ j) :
    gridDiagPow N p i j = 0 := by
  simp [gridDiagPow_def, hij]

@[simp]
theorem gridDiagPow_zero (N : ℕ) : gridDiagPow N 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp]
theorem gridDiagPow_one (N : ℕ) : gridDiagPow N 1 = gridDiagMatrix N := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp]
theorem gridDiagPow_mul_gridDiagPow (N : ℕ) (p q : ℝ) :
    gridDiagPow N p * gridDiagPow N q = gridDiagPow N (p + q) := by
  rw [gridDiagPow_def, gridDiagPow_def, Matrix.diagonal_mul_diagonal, gridDiagPow_def]
  congr 1
  ext i
  exact (Real.rpow_add (gridPoint_pos N i) p q).symm

@[simp]
theorem inv_gridDiagPow (N : ℕ) (p : ℝ) : (gridDiagPow N p)⁻¹ = gridDiagPow N (-p) := by
  have hmul : gridDiagPow N p * gridDiagPow N (-p) = 1 := by simp
  exact Matrix.inv_eq_right_inv hmul

@[simp]
theorem gridDiagPow_neg_one (N : ℕ) : gridDiagPow N (-1) = (gridDiagMatrix N)⁻¹ := by
  rw [← gridDiagPow_one, inv_gridDiagPow]

theorem isSymm_gridDiagPow (N : ℕ) (p : ℝ) : (gridDiagPow N p).IsSymm := by
  rw [gridDiagPow_def, Matrix.IsSymm, Matrix.diagonal_transpose]

theorem isUnit_gridDiagPow (N : ℕ) (p : ℝ) : IsUnit (gridDiagPow N p) := by
  rw [gridDiagPow_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos (gridPoint_pos N i) p).ne'

@[simp, grind =]
theorem gridDiagPow_mulVec_apply (N : ℕ) (p : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (gridDiagPow N p *ᵥ v) i = (gridPoint N i) ^ p * v i := by
  rw [gridDiagPow_def, Matrix.mulVec_diagonal]

/-- Radial discrete spatial linear operator `C = A - D⁻¹ B` on interior grid vectors `Fin N`. -/
noncomputable def radialLinearMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  secondDiffMatrix N - (gridDiagMatrix N)⁻¹ * centralDiffMatrix N

/-- Definitional unfolding of `radialLinearMatrix`. -/
theorem radialLinearMatrix_def (N : ℕ) :
    radialLinearMatrix N = secondDiffMatrix N - (gridDiagMatrix N)⁻¹ * centralDiffMatrix N := rfl

private lemma radialLinearMatrix_inv_mul_centralDiff_apply (N : ℕ) (i j : Fin N) :
    ((gridDiagMatrix N)⁻¹ * centralDiffMatrix N) i j =
      (gridPoint N i)⁻¹ * centralDiffMatrix N i j := by
  rw [← gridDiagPow_neg_one, gridDiagPow_def, Matrix.diagonal_mul]
  simp [Real.rpow_neg_one]

/-- Exact tridiagonal entries of `-radialLinearMatrix N`, matching lines 246–250 of the paper:
diagonal `δ_i = -2 / h^2`, subdiagonal `γ_i = (1 / h^2) * (1 - 1 / (2 * (i + 1)))`, superdiagonal
`β_i = (1 / h^2) * (1 + 1 / (2 * (i + 1)))`, and zero elsewhere. -/
theorem neg_radialLinearMatrix_apply (N : ℕ) (i j : Fin N) :
    (-radialLinearMatrix N) i j =
      if i = j then -2 / meshStep N ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) then
        (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)))
      else if (j : ℕ) + 1 = (i : ℕ) then
        (1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ)))
      else 0 := by
  have hi1 : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  have hh : meshStep N ≠ 0 := meshStep_ne_zero N
  rw [Matrix.neg_apply, radialLinearMatrix_def, Matrix.sub_apply,
    radialLinearMatrix_inv_mul_centralDiff_apply, secondDiffMatrix_apply, centralDiffMatrix_apply,
    gridPoint_def]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · have hsub : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      simp only [hij, ↓reduceIte, hsup, true_or, hsub]
      field_simp [hi1, hh]
      ring
    · by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
      · simp only [hij, ↓reduceIte, hsup, hsub, or_true]
        field_simp [hi1, hh]
        ring
      · simp [hij, hsup, hsub]

/-- Entrywise characterization of `radialLinearMatrix N`. -/
theorem radialLinearMatrix_apply (N : ℕ) (i j : Fin N) :
    radialLinearMatrix N i j =
      if i = j then 2 / meshStep N ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) then
        -(1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)))
      else if (j : ℕ) + 1 = (i : ℕ) then
        -(1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ)))
      else 0 := by
  have h := congrArg Neg.neg (neg_radialLinearMatrix_apply N i j)
  rw [Matrix.neg_apply, neg_neg] at h
  rw [h]
  split_ifs <;> ring

/-- `radialLinearMatrix N` is a Z-matrix (every off-diagonal entry is nonpositive). -/
theorem isZMatrix_radialLinearMatrix (N : ℕ) : (radialLinearMatrix N).IsZMatrix := by
  rw [Matrix.isZMatrix_def]
  intro i j hij
  rw [radialLinearMatrix_apply]
  have hi1 : (1 : ℝ) ≤ (i : ℕ) + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) (i : ℕ))]
  have hh2 : 0 ≤ 1 / meshStep N ^ 2 := by positivity
  split_ifs with h1 h2 h3
  · exact (hij h1).elim
  · have hpos : 0 ≤ 1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)) := by positivity
    nlinarith
  · have hnonneg : 0 ≤ 1 - 1 / (2 * ((i : ℕ) + 1 : ℝ)) := by
      have hdiv : 1 / (2 * ((i : ℕ) + 1 : ℝ)) ≤ 1 / 2 := by
        gcongr
        linarith
      linarith
    nlinarith
  · exact le_rfl

/-- Every diagonal entry of `radialLinearMatrix N` is strictly positive. -/
theorem radialLinearMatrix_diag_pos (N : ℕ) (i : Fin N) : 0 < radialLinearMatrix N i i := by
  rw [radialLinearMatrix_apply]
  simp only [↓reduceIte]
  have hms : 0 < meshStep N := meshStep_pos N
  positivity

/-- Every diagonal entry of `radialLinearMatrix N` is nonnegative. -/
theorem radialLinearMatrix_diag_nonneg (N : ℕ) (i : Fin N) : 0 ≤ radialLinearMatrix N i i :=
  (radialLinearMatrix_diag_pos N i).le

/-- `radialLinearMatrix N` is weakly row diagonally dominant. -/
theorem isRowDiagDominant_radialLinearMatrix (N : ℕ) :
    (radialLinearMatrix N).IsRowDiagDominant := by
  intro i
  rw [Matrix.offDiagRowSum_def]
  have hi1 : (1 : ℝ) ≤ (i : ℕ) + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) (i : ℕ))]
  have hms : 0 < meshStep N := meshStep_pos N
  have hdiag : ‖radialLinearMatrix N i i‖ = 2 / meshStep N ^ 2 := by
    rw [radialLinearMatrix_apply]
    simp only [↓reduceIte]
    exact Real.norm_of_nonneg (by positivity)
  rw [hdiag]
  have hsub_nn : 0 ≤ 1 - 1 / (2 * ((i : ℕ) + 1 : ℝ)) := by
    have : 1 / (2 * ((i : ℕ) + 1 : ℝ)) ≤ 1 / 2 := by gcongr; linarith
    linarith
  have hsup_nn : 0 ≤ 1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)) := by positivity
  have hle : ∀ j ∈ Finset.univ.erase i, ‖radialLinearMatrix N i j‖ ≤
      (if (i : ℕ) + 1 = (j : ℕ) then (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)))
        else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then (1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ)))
        else 0) := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [radialLinearMatrix_apply]
    simp only [hij, ↓reduceIte]
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · have h2 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      simp only [h1, ↓reduceIte, h2, add_zero]
      have hle0 : -(1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) ≤ 0 := by
        nlinarith [div_pos one_pos (sq_pos_of_pos hms)]
      rw [Real.norm_eq_abs, abs_of_nonpos hle0]
      linarith
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · simp only [h1, ↓reduceIte, h2, zero_add]
        have hle0 : -(1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ))) ≤ 0 := by
          nlinarith [div_pos one_pos (sq_pos_of_pos hms)]
        rw [Real.norm_eq_abs, abs_of_nonpos hle0]
        linarith
      · simp [h1, h2]
  calc
    ∑ j ∈ Finset.univ.erase i, ‖radialLinearMatrix N i j‖
      ≤ ∑ j ∈ Finset.univ.erase i,
          ((if (i : ℕ) + 1 = (j : ℕ) then
              (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) else 0) +
           (if (j : ℕ) + 1 = (i : ℕ) then
              (1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ))) else 0)) :=
        Finset.sum_le_sum hle
    _ ≤ ∑ j : Fin N,
          ((if (i : ℕ) + 1 = (j : ℕ) then
              (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) else 0) +
           (if (j : ℕ) + 1 = (i : ℕ) then
              (1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ))) else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦ by
          split_ifs <;> positivity
    _ = (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then
            (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) else 0) +
        (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then
            (1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ))) else 0) :=
        Finset.sum_add_distrib
    _ ≤ (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) +
        (1 / meshStep N ^ 2) * (1 - 1 / (2 * ((i : ℕ) + 1 : ℝ))) := by
        gcongr
        · by_cases hlt : (i : ℕ) + 1 < N
          · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
            · simp
            · intro b _ hb
              have hne : (i : ℕ) + 1 ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
              simp [hne]
            · intro habs; exact (habs (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_zero]
            · positivity
            · intro b _
              have hne : (i : ℕ) + 1 ≠ (b : ℕ) := by omega
              simp [hne]
        · by_cases hpos : 0 < (i : ℕ)
          · let prev : Fin N := ⟨(i : ℕ) - 1, by omega⟩
            rw [Finset.sum_eq_single prev]
            · have heq : (prev : ℕ) + 1 = (i : ℕ) := by simp [prev]; omega
              simp [heq]
            · intro b _ hb
              have hne : (b : ℕ) + 1 ≠ (i : ℕ) := by
                intro h
                apply hb
                ext
                simp [prev]
                omega
              simp [hne]
            · intro habs; exact (habs (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_zero]
            · positivity
            · intro b _
              have hne : (b : ℕ) + 1 ≠ (i : ℕ) := by omega
              simp [hne]
    _ = 2 / meshStep N ^ 2 := by ring

private lemma gridDiagMatrix_mul_radialLinearMatrix_apply (N : ℕ) (i j : Fin N) :
    (gridDiagMatrix N * radialLinearMatrix N) i j =
      gridPoint N i * radialLinearMatrix N i j := by
  rw [gridDiagMatrix_def, Matrix.diagonal_mul]

/-- Symmetry of the `D`-weighted stiffness matrix `D * C`. -/
theorem isSymm_gridDiagMatrix_mul_radialLinearMatrix (N : ℕ) :
    (gridDiagMatrix N * radialLinearMatrix N).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gridDiagMatrix_mul_radialLinearMatrix_apply,
    gridDiagMatrix_mul_radialLinearMatrix_apply, radialLinearMatrix_apply,
    radialLinearMatrix_apply, gridPoint_def, gridPoint_def]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    have hh : meshStep N ≠ 0 := meshStep_ne_zero N
    have hi1 : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    have hj1 : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · have hsub : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      simp only [hij, ↓reduceIte, hji, hsup, hsub]
      have hij_real : ((j : ℕ) + 1 : ℝ) = ((i : ℕ) + 1 : ℝ) + 1 := by
        exact_mod_cast (show (j : ℕ) + 1 = ((i : ℕ) + 1) + 1 by omega)
      rw [hij_real]
      field_simp [hi1, hh]
      ring
    · by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
      · simp only [hij, ↓reduceIte, hji, hsup, hsub]
        have hji_real : ((i : ℕ) + 1 : ℝ) = ((j : ℕ) + 1 : ℝ) + 1 := by
          exact_mod_cast (show (i : ℕ) + 1 = ((j : ℕ) + 1) + 1 by omega)
        rw [hji_real]
        field_simp [hj1, hh]
        ring
      · simp [hij, hji, hsup, hsub]

/-- `D * C` is a Z-matrix. -/
theorem isZMatrix_gridDiagMatrix_mul_radialLinearMatrix (N : ℕ) :
    (gridDiagMatrix N * radialLinearMatrix N).IsZMatrix := by
  rw [Matrix.isZMatrix_def]
  intro i j hij
  rw [gridDiagMatrix_mul_radialLinearMatrix_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (gridPoint_pos N i).le
    ((Matrix.isZMatrix_def _).mp (isZMatrix_radialLinearMatrix N) hij)

/-- `D * C` is weakly row diagonally dominant. -/
theorem isRowDiagDominant_gridDiagMatrix_mul_radialLinearMatrix (N : ℕ) :
    (gridDiagMatrix N * radialLinearMatrix N).IsRowDiagDominant := by
  rw [gridDiagMatrix_def]
  exact (isRowDiagDominant_radialLinearMatrix N).diagonal_mul (gridPoint N)

/-- `D * C` is positive definite for every `N : ℕ`. -/
theorem posDef_gridDiagMatrix_mul_radialLinearMatrix (N : ℕ) :
    (gridDiagMatrix N * radialLinearMatrix N).PosDef := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_gridDiagMatrix_mul_radialLinearMatrix 0), ?_⟩
    intro x hx
    exact (hx (funext fun i ↦ Fin.elim0 i)).elim
  · have hHerm : (gridDiagMatrix N * radialLinearMatrix N).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_gridDiagMatrix_mul_radialLinearMatrix N)
    have hdiag : ∀ i : Fin N, 0 ≤ RCLike.re ((gridDiagMatrix N * radialLinearMatrix N) i i) :=
      fun i ↦ by
        rw [RCLike.re_to_real, gridDiagMatrix_mul_radialLinearMatrix_apply]
        exact mul_nonneg (gridPoint_pos N i).le (radialLinearMatrix_diag_nonneg N i)
    have hdom := isRowDiagDominant_gridDiagMatrix_mul_radialLinearMatrix N
    have hms : 0 < meshStep N := meshStep_pos N
    have hstrict0 : (gridDiagMatrix N * radialLinearMatrix N).offDiagRowSum ⟨0, hN⟩ <
        ‖(gridDiagMatrix N * radialLinearMatrix N) ⟨0, hN⟩ ⟨0, hN⟩‖ := by
      rw [gridDiagMatrix_def, Matrix.offDiagRowSum_diagonal_mul, Matrix.diagonal_mul]
      have hg0 : gridPoint N ⟨0, hN⟩ = meshStep N := by simp [gridPoint_def]
      rw [hg0, Real.norm_of_nonneg hms.le,
        Real.norm_of_nonneg (mul_nonneg hms.le (radialLinearMatrix_diag_nonneg N ⟨0, hN⟩)),
        radialLinearMatrix_apply]
      simp only [↓reduceIte]
      have hoff0 : (radialLinearMatrix N).offDiagRowSum ⟨0, hN⟩ ≤ 3 / (2 * meshStep N ^ 2) := by
        rw [Matrix.offDiagRowSum_def]
        by_cases h1lt : (1 : ℕ) < N
        · rw [Finset.sum_eq_single ⟨1, h1lt⟩]
          · have hne : (⟨0, hN⟩ : Fin N) ≠ ⟨1, h1lt⟩ := by simp [Fin.ext_iff]
            have h1 : ((⟨0, hN⟩ : Fin N) : ℕ) + 1 = (⟨1, h1lt⟩ : Fin N) := rfl
            rw [radialLinearMatrix_apply]
            simp only [hne, ↓reduceIte, h1, zero_add, Nat.cast_zero, mul_one, Real.norm_eq_abs]
            have hle0 : -(1 / meshStep N ^ 2) * (1 + 1 / (2 * (1 : ℝ))) ≤ 0 := by
              nlinarith [div_pos one_pos (sq_pos_of_pos hms)]
            rw [abs_of_nonpos (by simpa using hle0)]
            linarith [show -(1 / meshStep N ^ 2) * (1 + 1 / 2) = -(3 / (2 * meshStep N ^ 2))
              by ring]
          · intro b _ hb
            have hne0 : (⟨0, hN⟩ : Fin N) ≠ b := fun h ↦ by
              apply hb
              ext
              have := congrArg Fin.val h
              simp_all
            have hne1 : ¬ ((0 : ℕ) + 1 = (b : ℕ)) := fun h ↦ hb (Fin.ext h.symm)
            have hne2 : ¬ ((b : ℕ) + 1 = (0 : ℕ)) := by omega
            simp [radialLinearMatrix_apply, hne0, hne1]
          · intro habs
            exfalso
            apply habs
            exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
        · rw [Finset.sum_eq_zero]
          · positivity
          · intro b hb
            have hne0 : (⟨0, hN⟩ : Fin N) ≠ b := (Finset.mem_erase.mp hb).1.symm
            have hne1 : ¬ ((0 : ℕ) + 1 = (b : ℕ)) := by omega
            simp [radialLinearMatrix_apply, hne0, hne1]
      have hlt : 3 / (2 * meshStep N ^ 2) < 2 / meshStep N ^ 2 := by
        have hp : 0 < 1 / meshStep N ^ 2 := by positivity
        calc
          3 / (2 * meshStep N ^ 2) = (3 / 2) * (1 / meshStep N ^ 2) := by ring
          _ < 2 * (1 / meshStep N ^ 2) := by linarith
          _ = 2 / meshStep N ^ 2 := by ring
      calc
        meshStep N * (radialLinearMatrix N).offDiagRowSum ⟨0, hN⟩
          ≤ meshStep N * (3 / (2 * meshStep N ^ 2)) :=
            mul_le_mul_of_nonneg_left hoff0 hms.le
        _ < meshStep N * (2 / meshStep N ^ 2) :=
            mul_lt_mul_of_pos_left hlt hms
    refine hHerm.posDef_of_isRowDiagDominant_of_reachable hdiag hdom fun i ↦
      ⟨⟨0, hN⟩, ?_, hstrict0⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (i : ℕ) = m := ⟨i, rfl⟩
    induction m generalizing i with
    | zero =>
        have hi0 : i = ⟨0, hN⟩ := Fin.ext hm
        rw [hi0]
    | succ m ih =>
        let prev : Fin N := ⟨m, by omega⟩
        have hadj : (gridDiagMatrix N * radialLinearMatrix N).OffDiagAdj i prev := by
          refine ⟨fun h ↦ by simp [prev, Fin.ext_iff] at h; omega, ?_⟩
          rw [gridDiagMatrix_mul_radialLinearMatrix_apply, radialLinearMatrix_apply]
          have hne1 : i ≠ prev := fun h ↦ by simp [prev, Fin.ext_iff] at h; omega
          have hne2 : ¬ ((i : ℕ) + 1 = (prev : ℕ)) := by simp [prev]; omega
          have heq3 : (prev : ℕ) + 1 = (i : ℕ) := by simp [prev, hm]
          simp only [hne1, ↓reduceIte, hne2, heq3]
          have hh2 : (1 : ℝ) / meshStep N ^ 2 ≠ 0 := by positivity
          have hm1 : (1 : ℝ) - 1 / (2 * ((i : ℕ) + 1 : ℝ)) ≠ 0 := by
            have : 1 / (2 * ((i : ℕ) + 1 : ℝ)) ≤ 1 / 4 := by
              have hi2 : (2 : ℝ) ≤ (i : ℕ) + 1 := by
                exact_mod_cast (show 2 ≤ (i : ℕ) + 1 by omega)
              have h4 : (4 : ℝ) ≤ 2 * ((i : ℕ) + 1 : ℝ) := by linarith
              exact one_div_le_one_div_of_le (by norm_num) h4
            linarith
          exact mul_ne_zero (gridPoint_ne_zero N i) (mul_ne_zero (neg_ne_zero.mpr hh2) hm1)
        exact Relation.ReflTransGen.head hadj (ih prev rfl)

/-- Nonlinear diagonal factor `g(y) = sinc (2 * y) = sin (2 * y) / (2 * y)` (with `g 0 = 1`). -/
noncomputable def hmhfNonlinFactor (y : ℝ) : ℝ :=
  Real.sinc (2 * y)

/-- Definitional unfolding of `hmhfNonlinFactor`. -/
theorem hmhfNonlinFactor_def (y : ℝ) : hmhfNonlinFactor y = Real.sinc (2 * y) := rfl

@[simp, grind =]
theorem hmhfNonlinFactor_zero : hmhfNonlinFactor 0 = 1 := by
  simp [hmhfNonlinFactor_def]

@[simp]
theorem hmhfNonlinFactor_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    hmhfNonlinFactor y = Real.sin (2 * y) / (2 * y) := by
  rw [hmhfNonlinFactor_def, Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hy)]

@[simp, grind =]
theorem hmhfNonlinFactor_even (y : ℝ) : hmhfNonlinFactor (-y) = hmhfNonlinFactor y := by
  rw [hmhfNonlinFactor_def, hmhfNonlinFactor_def, mul_neg, Real.sinc_neg]

@[simp]
theorem hmhfNonlinFactor_mul (y : ℝ) : hmhfNonlinFactor y * y = Real.sin (2 * y) / 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [hmhfNonlinFactor_of_ne_zero hy]
    field_simp [hy]

theorem abs_hmhfNonlinFactor_le_one (y : ℝ) : |hmhfNonlinFactor y| ≤ 1 := by
  rw [hmhfNonlinFactor_def]
  exact Real.abs_sinc_le_one (2 * y)

theorem hmhfNonlinFactor_nonneg_of_abs_le_pi_div_two {y : ℝ} (hy : |y| ≤ Real.pi / 2) :
    0 ≤ hmhfNonlinFactor y := by
  rw [hmhfNonlinFactor_def]
  apply Real.sinc_nonneg_of_abs_le_pi
  rw [abs_mul, abs_of_pos two_pos]
  linarith

/-- Nonlinear diagonal matrix `G(u) = diag(g(u_1), ..., g(u_N))`. -/
noncomputable def nonlinDiagMatrix {N : ℕ} (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ hmhfNonlinFactor (u i))

/-- Definitional unfolding of `nonlinDiagMatrix`. -/
theorem nonlinDiagMatrix_def {N : ℕ} (u : Fin N → ℝ) :
    nonlinDiagMatrix u = Matrix.diagonal (fun i ↦ hmhfNonlinFactor (u i)) := rfl

@[simp, grind =]
theorem nonlinDiagMatrix_apply_self {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    nonlinDiagMatrix u i i = hmhfNonlinFactor (u i) := by
  simp [nonlinDiagMatrix_def]

@[simp, grind =]
theorem nonlinDiagMatrix_apply_ne {N : ℕ} (u : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    nonlinDiagMatrix u i j = 0 := by
  simp [nonlinDiagMatrix_def, hij]

/-- Semi-implicit Euler step system matrix `I + Δt * (C + G(u) * D⁻²)`. -/
noncomputable def hmhfStepMatrix (N : ℕ) (dt : ℝ) (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + dt • (radialLinearMatrix N + nonlinDiagMatrix u * gridDiagPow N (-2))

/-- Definitional unfolding of `hmhfStepMatrix`. -/
theorem hmhfStepMatrix_def (N : ℕ) (dt : ℝ) (u : Fin N → ℝ) :
    hmhfStepMatrix N dt u =
      1 + dt • (radialLinearMatrix N + nonlinDiagMatrix u * gridDiagPow N (-2)) := rfl

/-- Single time step relation for the homogeneous semi-implicit Euler scheme `\eqref{discrete}`:
`(uNext - uCurr) / Δt = -C uNext - G(uCurr) D⁻² uNext`. -/
def IsDiscreteHMHFStep (N : ℕ) (dt : ℝ) (uCurr uNext : Fin N → ℝ) : Prop :=
  (1 / dt) • (uNext - uCurr) =
    -(radialLinearMatrix N *ᵥ uNext) - (nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext

/-- Definitional unfolding of `IsDiscreteHMHFStep`. -/
theorem isDiscreteHMHFStep_def (N : ℕ) (dt : ℝ) (uCurr uNext : Fin N → ℝ) :
    IsDiscreteHMHFStep N dt uCurr uNext ↔
      (1 / dt) • (uNext - uCurr) =
        -(radialLinearMatrix N *ᵥ uNext) - (nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext :=
  Iff.rfl

/-- Linear system equivalence of `IsDiscreteHMHFStep` with
`hmhfStepMatrix N dt uCurr *ᵥ uNext = uCurr` for nonzero step size `dt ≠ 0`. -/
theorem isDiscreteHMHFStep_iff_hmhfStepMatrix {N : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    {uCurr uNext : Fin N → ℝ} :
    IsDiscreteHMHFStep N dt uCurr uNext ↔ hmhfStepMatrix N dt uCurr *ᵥ uNext = uCurr := by
  rw [isDiscreteHMHFStep_def, hmhfStepMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.add_mulVec]
  constructor
  · intro h
    have hdt' := congrArg (dt • ·) h
    rw [smul_smul, mul_one_div_cancel hdt, one_smul] at hdt'
    ext i
    have hi := congrFun hdt' i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
    linarith
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    have hsub : uNext i - uCurr i =
        -dt * ((radialLinearMatrix N *ᵥ uNext) i +
          ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) i) := by
      linarith
    calc
      1 / dt * (uNext i - uCurr i)
        = 1 / dt * (-dt * ((radialLinearMatrix N *ᵥ uNext) i +
            ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) i)) := by rw [hsub]
      _ = -(radialLinearMatrix N *ᵥ uNext) i -
            ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) i := by
          field_simp [hdt]
          ring

/-- Discrete solution predicate for the homogeneous semi-implicit Euler scheme `\eqref{discrete}`
over `M` time steps with initial datum `u₀`. -/
def IsDiscreteHMHFSolution (N M : ℕ) (T : ℝ) (u₀ : ℝ → ℝ) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  uSeq 0 = gridRestrict N u₀ ∧
    ∀ n < M, IsDiscreteHMHFStep N (timeStep T M) (uSeq n) (uSeq (n + 1))

/-- Definitional unfolding of `IsDiscreteHMHFSolution`. -/
theorem isDiscreteHMHFSolution_def (N M : ℕ) (T : ℝ) (u₀ : ℝ → ℝ) (uSeq : ℕ → Fin N → ℝ) :
    IsDiscreteHMHFSolution N M T u₀ uSeq ↔
      uSeq 0 = gridRestrict N u₀ ∧
        ∀ n < M, IsDiscreteHMHFStep N (timeStep T M) (uSeq n) (uSeq (n + 1)) := Iff.rfl

/-- Canonical recursive sequence defined by inverting `hmhfStepMatrix N dt` at each time step. -/
noncomputable def discreteHMHFSeq (N : ℕ) (dt : ℝ) (uInit : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => uInit
  | n + 1 =>
      (hmhfStepMatrix N dt (discreteHMHFSeq N dt uInit n))⁻¹ *ᵥ discreteHMHFSeq N dt uInit n

@[simp, grind =]
theorem discreteHMHFSeq_zero (N : ℕ) (dt : ℝ) (uInit : Fin N → ℝ) :
    discreteHMHFSeq N dt uInit 0 = uInit := rfl

@[simp, grind =]
theorem discreteHMHFSeq_succ (N : ℕ) (dt : ℝ) (uInit : Fin N → ℝ) (n : ℕ) :
    discreteHMHFSeq N dt uInit (n + 1) =
      (hmhfStepMatrix N dt (discreteHMHFSeq N dt uInit n))⁻¹ *ᵥ discreteHMHFSeq N dt uInit n :=
  rfl

/-- Inhomogeneous boundary forcing vector at `x_N` for outer Dirichlet datum `u(1, t) = b`
(Remark 2.1 of the paper): `((1 / h^2) * (1 + 1 / (2 * N))) * b` at the last interior index `N - 1`
and `0` elsewhere. -/
noncomputable def inhomogBoundaryRhs (N : ℕ) (b : ℝ) : Fin N → ℝ :=
  fun i : Fin N ↦
    if (i : ℕ) + 1 = N then (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) * b
    else 0

/-- Definitional unfolding of `inhomogBoundaryRhs`. -/
theorem inhomogBoundaryRhs_def (N : ℕ) (b : ℝ) :
    inhomogBoundaryRhs N b =
      fun i : Fin N ↦
        if (i : ℕ) + 1 = N then (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) * b
        else 0 := rfl

@[simp, grind =]
theorem inhomogBoundaryRhs_zero (N : ℕ) : inhomogBoundaryRhs N 0 = 0 := by
  ext i
  simp [inhomogBoundaryRhs]

/-- Single time step relation for the inhomogeneous semi-implicit Euler discretization
(Remark 2.1). -/
def IsInhomogeneousDiscreteHMHFStep (N : ℕ) (dt b : ℝ) (uCurr uNext : Fin N → ℝ) : Prop :=
  (1 / dt) • (uNext - uCurr) =
    -(radialLinearMatrix N *ᵥ uNext) - (nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext +
      inhomogBoundaryRhs N b

/-- Definitional unfolding of `IsInhomogeneousDiscreteHMHFStep`. -/
theorem isInhomogeneousDiscreteHMHFStep_def (N : ℕ) (dt b : ℝ) (uCurr uNext : Fin N → ℝ) :
    IsInhomogeneousDiscreteHMHFStep N dt b uCurr uNext ↔
      (1 / dt) • (uNext - uCurr) =
        -(radialLinearMatrix N *ᵥ uNext) -
          (nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext + inhomogBoundaryRhs N b :=
  Iff.rfl

@[simp]
theorem isInhomogeneousDiscreteHMHFStep_zero_iff (N : ℕ) (dt : ℝ) (uCurr uNext : Fin N → ℝ) :
    IsInhomogeneousDiscreteHMHFStep N dt 0 uCurr uNext ↔ IsDiscreteHMHFStep N dt uCurr uNext := by
  simp [isInhomogeneousDiscreteHMHFStep_def, isDiscreteHMHFStep_def]

/-- Discrete solution predicate for the inhomogeneous semi-implicit Euler scheme (Remark 2.1). -/
def IsInhomogeneousDiscreteHMHFSolution (N M : ℕ) (T b : ℝ) (u₀ : ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) : Prop :=
  uSeq 0 = gridRestrict N u₀ ∧
    ∀ n < M, IsInhomogeneousDiscreteHMHFStep N (timeStep T M) b (uSeq n) (uSeq (n + 1))

/-- Definitional unfolding of `IsInhomogeneousDiscreteHMHFSolution`. -/
theorem isInhomogeneousDiscreteHMHFSolution_def (N M : ℕ) (T b : ℝ) (u₀ : ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) :
    IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq ↔
      uSeq 0 = gridRestrict N u₀ ∧
        ∀ n < M, IsInhomogeneousDiscreteHMHFStep N (timeStep T M) b (uSeq n) (uSeq (n + 1)) :=
  Iff.rfl

@[simp]
theorem isInhomogeneousDiscreteHMHFSolution_zero_iff (N M : ℕ) (T : ℝ) (u₀ : ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) :
    IsInhomogeneousDiscreteHMHFSolution N M T 0 u₀ uSeq ↔
      IsDiscreteHMHFSolution N M T u₀ uSeq := by
  simp [isInhomogeneousDiscreteHMHFSolution_def, isDiscreteHMHFSolution_def]

end Papers.arxiv_2503_03525
