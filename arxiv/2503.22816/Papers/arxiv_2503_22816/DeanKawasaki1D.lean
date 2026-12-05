/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving the
   Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical
   Tensor", arXiv:2503.22816, https://arxiv.org/abs/2503.22816, DOI:
   https://doi.org/10.1137/25m1746318. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian

import Mathlib.Algebra.Order.Star.Real

/-!
# One-Dimensional Discretized Dean–Kawasaki Model

This module formalizes the one-dimensional finite-volume spatial discretization, semi-implicit
Euler–Maruyama temporal discretization, simplex cell-mass scaling, and one-dimensional experiment
potentials of the periodic Dean–Kawasaki model from Tang and Ying,
*Solving the Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical
Tensor* (`main.tex`, Sections 1, 2.1, and 4.2):

1. **1D periodic finite-volume grid geometry on `[0, 1]`**:
   mesh width `meshSize1D m = m⁻¹`, cell centers `cellCenter1D`,
   boundaries `cellLeft1D`, `cellRight1D`, and intervals
   `cell1D` on `ZMod m` (`[NeZero m]`).
2. **Smoothed Heaviside ramp and Gaussian noise clamping**:
   `rampHeaviside` and `clamp5`, with piecewise equivalence, continuity,
   monotonicity, range characterizations, and oddness.
3. **1D Roe potential flux**:
   `potentialCellFlux1D`, `roeSpeed1D`, and
   `potentialInterfaceFlux1D`, vanishing under zero potentials, and exact discrete
   periodic divergence conservation.
4. **Modified arithmetic mean and stochastic flux amplitude**:
   `modArithMean1D` parameterized by `α : ℝ` (covering `α = meshSize1D m` and
   `α = meshSize1D m * N`), unconditional nonnegativity and exact zero/positivity
   characterizations (`0 < α`), `stochFluxCoeff1D`, and `stochFlux1D`.
5. **Semi-discrete 1D SDE drift, diffusion matrix, and Fokker–Planck diffusion tensor**:
   `dkDrift1D`, `dkDiffusionMatrix1D`, and
   `dkDiffusionTensor1D` built directly on `Matrix.periodicLaplacian` and
   `Matrix.periodicDiffMatrix`, with exact total-mass conservation, positive semidefiniteness,
   constant-vector annihilation, and the zero-potential boundary-inward property.
6. **Semi-implicit Euler–Maruyama 1D time-stepping and simplex scaling**:
   `implicitDiffMatrix1D`, positive definiteness, invertibility, row/column sum unity,
   discrete maximum principle (inverse positivity), `eulerMaruyamaStep1D`,
   `eulerMaruyamaTraj1D`, unique linear-system characterization, exact mass
   conservation, and `cellMass1D` membership in `Convexity.openSimplex (ZMod m)`.
7. **1D experiment potentials**:
   `externalPotential1D`, `periodicDist1D`, and
   `pairwisePotential1D`, with exact derivatives, periodicity, symmetry, and bounds.
8. **Concrete nontrivial witnesses** on `ZMod 4`.

## Main declarations

- `meshSize1D`, `cellCenter1D`, `cellLeft1D`,
  `cellRight1D`, `cell1D`, `cellCenter1D_mem_Ioo`.
- `rampHeaviside`, `rampHeaviside_eq_piecewise`,
  `continuous_rampHeaviside`, `monotone_rampHeaviside`,
  `rampHeaviside_mem_Icc`, `rampHeaviside_eq_zero_iff`,
  `rampHeaviside_eq_one_iff`, `rampHeaviside_pos_iff`.
- `clamp5`, `clamp5_mem_Icc`, `abs_clamp5_le`,
  `clamp5_eq_self_iff`, `continuous_clamp5`,
  `monotone_clamp5`, `clamp5_neg`.
- `potentialCellFlux1D`, `roeSpeed1D`,
  `potentialInterfaceFlux1D`, `sum_periodicDiv1D`.
- `modArithMean1D`, `modArithMean1D_nonneg`,
  `modArithMean1D_eq_zero_iff`, `stochFluxCoeff1D`,
  `stochFlux1D`.
- `dkDrift1D`, `dkDrift1D_eq_stencil`,
  `sum_dkDrift1D`, `dkDiffusionMatrix1D`,
  `dkDiffusionMatrix1D_mulVec`, `sum_dkDiffusionMatrix1D_mulVec`,
  `dkDiffusionTensor1D`, `isSymm_dkDiffusionTensor1D`,
  `posSemidef_dkDiffusionTensor1D`, `dkDiffusionTensor1D_mulVec_const`,
  `dkDrift1D_zero_potential_nonneg_of_eq_zero`,
  `dkDiffusionMatrix1D_mulVec_eq_zero_of_eq_zero`.
- `implicitDiffMatrix1D`, `posDef_implicitDiffMatrix1D`,
  `isUnit_implicitDiffMatrix1D`,
  `implicitDiffMatrix1D_nonneg_of_mulVec_nonneg`,
  `implicitDiffMatrix1D_pos_of_mulVec_pos`, `eulerMaruyamaStepRaw1D`,
  `eulerMaruyamaStep1D`, `eulerMaruyamaTraj1D`,
  `implicitDiffMatrix1D_mulVec_eulerMaruyamaStepRaw1D`,
  `sum_eulerMaruyamaStep1D`, `sum_eulerMaruyamaTraj1D`,
  `cellMass1D`, `cellMass1D_mem_openSimplex`.
- `externalPotential1D`, `hasDerivAt_externalPotential1D`,
  `externalPotential1D_add_one`, `externalPotential1D_ge`,
  `periodicDist1D`, `periodicDist1D_symm`,
  `periodicDist1D_nonneg`, `periodicDist1D_le_half`,
  `pairwisePotential1D`, `hasDerivAt_pairwisePotential1D`,
  `pairwisePotential1D_neg`, `pairwisePotential1D_ge`,
  `pairwisePotential1D_lt_zero`.

## Source correspondence

Read against `main.tex`:

- `\label{sec:intro}`, `\label{eqn: Fokker-Planck}`:
  `dkDrift1D`, `dkDiffusionMatrix1D`,
  `dkDiffusionTensor1D`, `cellMass1D`.
- `\label{sec: 1D discretization}`, `\label{eqn: Dean discrete 1D}`:
  `meshSize1D`, `cellCenter1D`, `cellLeft1D`,
  `cellRight1D`, `cell1D`, `potentialCellFlux1D`,
  `roeSpeed1D`, `potentialInterfaceFlux1D`, `rampHeaviside`,
  `modArithMean1D`, `stochFluxCoeff1D`, `stochFlux1D`,
  `dkDrift1D`, `dkDiffusionMatrix1D`.
- `\label{eqn: Euler-Maruyama 1D}`:
  `clamp5`, `implicitDiffMatrix1D`, `eulerMaruyamaStepRaw1D`,
  `eulerMaruyamaStep1D`, `eulerMaruyamaTraj1D`.
- `\label{sec: 1D numerical experiment}`:
  `externalPotential1D`, `periodicDist1D`,
  `pairwisePotential1D`.

## Formalization Notes

See `README.md#formalization-notes` for the paper-wide discrepancy record (`arXiv:2503.22816`).
In Section 2.1, the modified arithmetic mean is written with argument `h ρ_j` in the semi-discrete
SDE (line 179) and `h N ρ_j` in the Euler–Maruyama scheme (line 236); `modArithMean1D` is
parameterized by a general scale `α : ℝ` so both formulas arise as exact specializations
(`α = meshSize1D m` and `α = meshSize1D m * N`).
-/

public section

namespace Papers.arxiv_2503_22816

open scoped BigOperators Matrix

/-! ### 1. Periodic 1D Finite-Volume Grid Geometry on `[0, 1]` -/

section Grid1D

/-- The uniform 1D mesh width `h = 1 / m` for a periodic grid of `m` cells on `[0, 1]`. -/
noncomputable def meshSize1D (m : ℕ) : ℝ := (m : ℝ)⁻¹

lemma meshSize1D_def (m : ℕ) : meshSize1D m = (m : ℝ)⁻¹ := by rfl

lemma meshSize1D_eq_one_div (m : ℕ) : meshSize1D m = 1 / (m : ℝ) := by
  rw [meshSize1D_def, one_div]

/-- Positivity of `meshSize1D m` for `[NeZero m]`. -/
theorem meshSize1D_pos (m : ℕ) [NeZero m] : 0 < meshSize1D m :=
  inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))

/-- Non-vanishing of `meshSize1D m` for `[NeZero m]`. -/
theorem meshSize1D_ne_zero (m : ℕ) [NeZero m] : meshSize1D m ≠ 0 := (meshSize1D_pos m).ne'

/-- Multiplying the cell count `m` by `meshSize1D m` equals `1`. -/
@[simp]
theorem natCast_mul_meshSize1D (m : ℕ) [NeZero m] : (m : ℝ) * meshSize1D m = 1 :=
  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))

/-- Left boundary point `x_{j - 1/2} = j.val / m` of the `j`-th periodic grid cell on `[0, 1]`. -/
noncomputable def cellLeft1D (m : ℕ) (j : ZMod m) : ℝ := (j.val : ℝ) / (m : ℝ)

lemma cellLeft1D_def (m : ℕ) (j : ZMod m) : cellLeft1D m j = (j.val : ℝ) / (m : ℝ) := by rfl

/-- Right boundary point `x_{j + 1/2} = (j.val + 1) / m` of the `j`-th cell on `[0, 1]`. -/
noncomputable def cellRight1D (m : ℕ) (j : ZMod m) : ℝ := ((j.val : ℝ) + 1) / (m : ℝ)

lemma cellRight1D_def (m : ℕ) (j : ZMod m) :
    cellRight1D m j = ((j.val : ℝ) + 1) / (m : ℝ) := by rfl

/-- Cell center `x_j = (j.val + 1 / 2) / m` of the `j`-th periodic grid cell on `[0, 1]`
(zero-indexed `ZMod m` counterpart of `(j - 1/2) h` for `j = 1, ..., m`). -/
noncomputable def cellCenter1D (m : ℕ) (j : ZMod m) : ℝ := ((j.val : ℝ) + 1 / 2) / (m : ℝ)

lemma cellCenter1D_def (m : ℕ) (j : ZMod m) :
    cellCenter1D m j = ((j.val : ℝ) + 1 / 2) / (m : ℝ) := by rfl

/-- The `j`-th closed finite-volume cell `C_j = [cellLeft1D m j, cellRight1D m j]`. -/
noncomputable def cell1D (m : ℕ) (j : ZMod m) : Set ℝ :=
  Set.Icc (cellLeft1D m j) (cellRight1D m j)

lemma cell1D_def (m : ℕ) (j : ZMod m) :
    cell1D m j = Set.Icc (cellLeft1D m j) (cellRight1D m j) := by rfl

@[simp, grind =]
lemma mem_cell1D_iff (m : ℕ) (j : ZMod m) (x : ℝ) :
    x ∈ cell1D m j ↔ cellLeft1D m j ≤ x ∧ x ≤ cellRight1D m j := by
  rw [cell1D_def, Set.mem_Icc]

/-- Every finite-volume cell has width equal to `meshSize1D m`. -/
theorem cellRight1D_sub_cellLeft1D (m : ℕ) [NeZero m] (j : ZMod m) :
    cellRight1D m j - cellLeft1D m j = meshSize1D m := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [cellRight1D_def, cellLeft1D_def, meshSize1D_def]
  field_simp [hm]
  ring

/-- Each cell center is the midpoint of its left and right boundaries. -/
theorem cellCenter1D_eq_midpoint (m : ℕ) [NeZero m] (j : ZMod m) :
    cellCenter1D m j = (cellLeft1D m j + cellRight1D m j) / 2 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [cellCenter1D_def, cellLeft1D_def, cellRight1D_def]
  field_simp [hm]
  ring

/-- Each left cell boundary lies in `[0, 1)`. -/
theorem cellLeft1D_mem_Ico (m : ℕ) [NeZero m] (j : ZMod m) :
    cellLeft1D m j ∈ Set.Ico (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le,
    (div_lt_one hm).mpr (by exact_mod_cast ZMod.val_lt j)⟩

/-- Each right cell boundary lies in `(0, 1]`. -/
theorem cellRight1D_mem_Ioc (m : ℕ) [NeZero m] (j : ZMod m) :
    cellRight1D m j ∈ Set.Ioc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact ⟨div_pos (by positivity) hm,
    (div_le_one hm).mpr (by exact_mod_cast (ZMod.val_lt j : j.val + 1 ≤ m))⟩

/-- Each cell center belongs to its closed cell `cell1D m j`. -/
theorem cellCenter1D_mem_cell1D (m : ℕ) [NeZero m] (j : ZMod m) :
    cellCenter1D m j ∈ cell1D m j := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [mem_cell1D_iff, cellLeft1D_def, cellCenter1D_def, cellRight1D_def]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hm.le,
    div_le_div_of_nonneg_right (by linarith) hm.le⟩

/-- Each cell center lies strictly in the open unit interval `(0, 1)`. -/
theorem cellCenter1D_mem_Ioo (m : ℕ) [NeZero m] (j : ZMod m) :
    cellCenter1D m j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hle : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast ZMod.val_lt j
  exact ⟨div_pos (by positivity) hm, (div_lt_one hm).mpr (by linarith)⟩

/-- Each closed cell `cell1D m j` is contained in `[0, 1]`. -/
theorem cell1D_subset_Icc (m : ℕ) [NeZero m] (j : ZMod m) :
    cell1D m j ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨(cellLeft1D_mem_Ico m j).1.trans (mem_cell1D_iff m j _ |>.mp hx).1,
    (mem_cell1D_iff m j _ |>.mp hx).2.trans (cellRight1D_mem_Ioc m j).2⟩

end Grid1D

/-! ### 2. Smoothed Heaviside Ramp and Gaussian Noise Clamping -/

section RampAndClamp

/-- Continuous piecewise-linear Heaviside ramp `H(x) = max 0 (min x 1)` used to regularize
the stochastic flux mobility near zero density. -/
def rampHeaviside (x : ℝ) : ℝ := max 0 (min x 1)

lemma rampHeaviside_def (x : ℝ) : rampHeaviside x = max 0 (min x 1) := by rfl

/-- Exact equivalence between `rampHeaviside` and the 3-branch piecewise formula. -/
theorem rampHeaviside_eq_piecewise (x : ℝ) :
    rampHeaviside x = if x ≤ 0 then 0 else if x ≤ 1 then x else 1 := by
  rw [rampHeaviside_def]
  split_ifs with h0 h1
  · rw [min_eq_left (by linarith), max_eq_left h0]
  · rw [min_eq_left h1, max_eq_right (le_of_not_ge h0)]
  · rw [min_eq_right (le_of_not_ge h1), max_eq_right zero_le_one]

/-- `rampHeaviside` is continuous on `ℝ`. -/
theorem continuous_rampHeaviside : Continuous rampHeaviside :=
  continuous_const.max (continuous_id.min continuous_const)

/-- `rampHeaviside` is monotone on `ℝ`. -/
theorem monotone_rampHeaviside : Monotone rampHeaviside := fun _ _ hxy ↦
  max_le_max_left 0 (min_le_min_right 1 hxy)

/-- Every value of `rampHeaviside` lies in `[0, 1]`. -/
theorem rampHeaviside_mem_Icc (x : ℝ) : rampHeaviside x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Nonnegativity of `rampHeaviside`. -/
theorem rampHeaviside_nonneg (x : ℝ) : 0 ≤ rampHeaviside x := (rampHeaviside_mem_Icc x).1

/-- Upper bound `rampHeaviside x ≤ 1`. -/
theorem rampHeaviside_le_one (x : ℝ) : rampHeaviside x ≤ 1 := (rampHeaviside_mem_Icc x).2

/-- `rampHeaviside x = 0` if and only if `x ≤ 0`. -/
@[simp, grind =]
theorem rampHeaviside_eq_zero_iff (x : ℝ) : rampHeaviside x = 0 ↔ x ≤ 0 := by
  rw [rampHeaviside_eq_piecewise]
  split_ifs with h0 h1
  · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
  · exact ⟨fun hx ↦ by linarith, fun hx ↦ (h0 hx).elim⟩
  · exact ⟨fun h ↦ by norm_num at h, fun hx ↦ (h0 hx).elim⟩

/-- `rampHeaviside x = 1` if and only if `1 ≤ x`. -/
@[simp, grind =]
theorem rampHeaviside_eq_one_iff (x : ℝ) : rampHeaviside x = 1 ↔ 1 ≤ x := by
  rw [rampHeaviside_eq_piecewise]
  split_ifs with h0 h1
  · exact ⟨fun h ↦ by norm_num at h, fun hx ↦ by linarith⟩
  · exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
  · exact ⟨fun _ ↦ le_of_not_ge h1, fun _ ↦ rfl⟩

/-- `0 < rampHeaviside x` if and only if `0 < x`. -/
@[simp, grind =]
theorem rampHeaviside_pos_iff (x : ℝ) : 0 < rampHeaviside x ↔ 0 < x := by
  rw [lt_iff_le_and_ne, and_iff_right (rampHeaviside_nonneg x), ne_comm,
    ne_eq, rampHeaviside_eq_zero_iff, not_le]

/-- Clamping map `w ↦ max (-5) (min w 5)` applied to standard normal draws in Euler–Maruyama
simulations to prevent blowup from extreme Gaussian samples. -/
def clamp5 (w : ℝ) : ℝ := max (-5) (min w 5)

lemma clamp5_def (w : ℝ) : clamp5 w = max (-5) (min w 5) := by rfl

/-- Every value of `clamp5` lies in `[-5, 5]`. -/
theorem clamp5_mem_Icc (w : ℝ) : clamp5 w ∈ Set.Icc (-5 : ℝ) 5 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- Uniform bound `|clamp5 w| ≤ 5`. -/
theorem abs_clamp5_le (w : ℝ) : |clamp5 w| ≤ 5 := abs_le.mpr (clamp5_mem_Icc w)

/-- `clamp5 w = w` if and only if `w ∈ [-5, 5]`. -/
@[simp]
theorem clamp5_eq_self_iff (w : ℝ) : clamp5 w = w ↔ w ∈ Set.Icc (-5 : ℝ) 5 := by
  rw [clamp5_def, Set.mem_Icc]
  refine ⟨fun hw ↦ ?_, fun ⟨hlo, hhi⟩ ↦ by rw [min_eq_left hhi, max_eq_right hlo]⟩
  have hmem := clamp5_mem_Icc w
  rwa [clamp5_def, hw] at hmem

/-- `clamp5` is continuous on `ℝ`. -/
theorem continuous_clamp5 : Continuous clamp5 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- `clamp5` is monotone on `ℝ`. -/
theorem monotone_clamp5 : Monotone clamp5 := fun _ _ hxy ↦
  max_le_max_left (-5) (min_le_min_right 5 hxy)

/-- `clamp5` is odd: `clamp5 (-w) = -clamp5 w`. -/
@[simp]
theorem clamp5_neg (w : ℝ) : clamp5 (-w) = -clamp5 w := by
  rw [clamp5_def, clamp5_def]
  rcases le_total w (-5) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_right (by norm_num),
      min_eq_left (by linarith), max_eq_left h1]; norm_num
  · rcases le_total w 5 with h2 | h2
    · rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left h2, max_eq_right h1]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith),
        min_eq_right h2, max_eq_right (by norm_num)]

end RampAndClamp

/-! ### 3. 1D Roe Potential Flux and Periodic Discrete Divergence -/

section RoeFlux1D

/-- Cell-centered potential flux `F_{V, j}` induced by external potential derivative `V₁'` and
pairwise interaction derivative `V₂'` on the 1D periodic grid `ZMod m`. -/
noncomputable def potentialCellFlux1D (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  ρ j * V₁' (cellCenter1D m j) +
    (1 / (m : ℝ)) * (∑ i : ZMod m, V₂' (cellCenter1D m j - cellCenter1D m i) * ρ i) * ρ j

lemma potentialCellFlux1D_def (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) (ρ : ZMod m → ℝ) :
    potentialCellFlux1D m V₁' V₂' ρ = fun j ↦ ρ j * V₁' (cellCenter1D m j) +
      (1 / (m : ℝ)) * (∑ i : ZMod m, V₂' (cellCenter1D m j - cellCenter1D m i) * ρ i) * ρ j := by
  rfl

@[simp, grind =]
lemma potentialCellFlux1D_apply (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : potentialCellFlux1D m V₁' V₂' ρ j =
      ρ j * V₁' (cellCenter1D m j) +
        (1 / (m : ℝ)) * (∑ i : ZMod m, V₂' (cellCenter1D m j - cellCenter1D m i) * ρ i) * ρ j := by
  rfl

/-- Equivalent form of `potentialCellFlux1D` factoring out `meshSize1D m * ρ j`. -/
theorem potentialCellFlux1D_eq_meshSize (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) :
    potentialCellFlux1D m V₁' V₂' ρ j =
      ρ j * V₁' (cellCenter1D m j) +
        meshSize1D m * ρ j * ∑ i : ZMod m, V₂' (cellCenter1D m j - cellCenter1D m i) * ρ i := by
  rw [potentialCellFlux1D_apply, meshSize1D_eq_one_div]; ring

/-- Vanishing of `potentialCellFlux1D` at any empty cell (`ρ j = 0`). -/
theorem potentialCellFlux1D_eq_zero_of_eq_zero (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    {ρ : ZMod m → ℝ} {j : ZMod m} (hj : ρ j = 0) :
    potentialCellFlux1D m V₁' V₂' ρ j = 0 := by
  simp [potentialCellFlux1D_apply, hj]

/-- Roe characteristic wave speed `A_{V, j + 1/2} = (F_{V, j + 1} - F_{V, j}) / (ρ_{j + 1} - ρ_j)`
at the right interface of cell `j`. -/
noncomputable def roeSpeed1D (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  (potentialCellFlux1D m V₁' V₂' ρ (j + 1) - potentialCellFlux1D m V₁' V₂' ρ j) /
    (ρ (j + 1) - ρ j)

lemma roeSpeed1D_def (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) (ρ : ZMod m → ℝ) :
    roeSpeed1D m V₁' V₂' ρ = fun j ↦
      (potentialCellFlux1D m V₁' V₂' ρ (j + 1) - potentialCellFlux1D m V₁' V₂' ρ j) /
        (ρ (j + 1) - ρ j) := by rfl

@[simp, grind =]
lemma roeSpeed1D_apply (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) (ρ : ZMod m → ℝ) (j : ZMod m) :
    roeSpeed1D m V₁' V₂' ρ j =
      (potentialCellFlux1D m V₁' V₂' ρ (j + 1) - potentialCellFlux1D m V₁' V₂' ρ j) /
        (ρ (j + 1) - ρ j) := by rfl

/-- Rankine–Hugoniot identity for `roeSpeed1D` across non-flat interfaces
(`ρ (j + 1) ≠ ρ j`). -/
theorem roeSpeed1D_mul_sub (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) {ρ : ZMod m → ℝ} {j : ZMod m}
    (hne : ρ (j + 1) ≠ ρ j) : roeSpeed1D m V₁' V₂' ρ j * (ρ (j + 1) - ρ j) =
      potentialCellFlux1D m V₁' V₂' ρ (j + 1) - potentialCellFlux1D m V₁' V₂' ρ j :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hne)

/-- Across a non-flat interface (`ρ (j + 1) ≠ ρ j`), `roeSpeed1D` vanishes if and only if the
adjacent cell fluxes coincide. -/
theorem roeSpeed1D_eq_zero_iff_of_ne (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) {ρ : ZMod m → ℝ}
    {j : ZMod m} (hne : ρ (j + 1) ≠ ρ j) :
    roeSpeed1D m V₁' V₂' ρ j = 0 ↔
      potentialCellFlux1D m V₁' V₂' ρ (j + 1) = potentialCellFlux1D m V₁' V₂' ρ j := by
  rw [roeSpeed1D_apply, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hne), sub_eq_zero]

/-- Sign characterization of `roeSpeed1D` across a non-flat interface (`ρ (j + 1) ≠ ρ j`):
negative Roe speed is equivalent to opposite signs of the flux jump and density jump. -/
theorem roeSpeed1D_lt_zero_iff (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) {ρ : ZMod m → ℝ}
    {j : ZMod m} (hne : ρ (j + 1) ≠ ρ j) :
    roeSpeed1D m V₁' V₂' ρ j < 0 ↔
      (potentialCellFlux1D m V₁' V₂' ρ (j + 1) - potentialCellFlux1D m V₁' V₂' ρ j) *
        (ρ (j + 1) - ρ j) < 0 := by
  have hne' : ρ (j + 1) - ρ j ≠ 0 := sub_ne_zero.mpr hne
  have hsq : 0 < (ρ (j + 1) - ρ j) ^ 2 := sq_pos_of_ne_zero hne'
  rw [roeSpeed1D_apply, ← mul_lt_mul_iff_left₀ hsq, zero_mul, sq, ← mul_assoc,
    div_mul_cancel₀ _ hne']

/-- Roe upwind numerical potential flux `F_{V, j + 1/2}` across the right face of cell `j`. -/
noncomputable def potentialInterfaceFlux1D (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  if roeSpeed1D m V₁' V₂' ρ j < 0 then
    potentialCellFlux1D m V₁' V₂' ρ j
  else
    potentialCellFlux1D m V₁' V₂' ρ (j + 1)

lemma potentialInterfaceFlux1D_def (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) (ρ : ZMod m → ℝ) :
    potentialInterfaceFlux1D m V₁' V₂' ρ = fun j ↦
      if roeSpeed1D m V₁' V₂' ρ j < 0 then potentialCellFlux1D m V₁' V₂' ρ j
      else potentialCellFlux1D m V₁' V₂' ρ (j + 1) := by rfl

@[simp, grind =]
lemma potentialInterfaceFlux1D_apply (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : potentialInterfaceFlux1D m V₁' V₂' ρ j =
      if roeSpeed1D m V₁' V₂' ρ j < 0 then potentialCellFlux1D m V₁' V₂' ρ j
      else potentialCellFlux1D m V₁' V₂' ρ (j + 1) := by rfl

/-- Left-upwind selection when the flux jump and density jump have opposite signs (which
automatically implies `ρ (j + 1) ≠ ρ j`). -/
theorem potentialInterfaceFlux1D_eq_left_of_neg (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    {ρ : ZMod m → ℝ} {j : ZMod m}
    (hneg : (potentialCellFlux1D m V₁' V₂' ρ (j + 1) - potentialCellFlux1D m V₁' V₂' ρ j) *
      (ρ (j + 1) - ρ j) < 0) :
    potentialInterfaceFlux1D m V₁' V₂' ρ j = potentialCellFlux1D m V₁' V₂' ρ j := by
  have hne : ρ (j + 1) ≠ ρ j := fun h ↦ by simp [h] at hneg
  simp only [potentialInterfaceFlux1D_apply, (roeSpeed1D_lt_zero_iff m V₁' V₂' hne).mpr hneg,
    ↓reduceIte]

/-- Right-upwind selection across a non-flat interface (`ρ (j + 1) ≠ ρ j`) when the flux jump and
density jump have nonnegative product. -/
theorem potentialInterfaceFlux1D_eq_right_of_nonneg (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ)
    {ρ : ZMod m → ℝ} {j : ZMod m} (hne : ρ (j + 1) ≠ ρ j)
    (hnn : 0 ≤ (potentialCellFlux1D m V₁' V₂' ρ (j + 1) - potentialCellFlux1D m V₁' V₂' ρ j) *
      (ρ (j + 1) - ρ j)) :
    potentialInterfaceFlux1D m V₁' V₂' ρ j = potentialCellFlux1D m V₁' V₂' ρ (j + 1) := by
  have hnot : ¬ roeSpeed1D m V₁' V₂' ρ j < 0 := by
    rw [roeSpeed1D_lt_zero_iff m V₁' V₂' hne]
    exact not_lt_of_ge hnn
  simp only [potentialInterfaceFlux1D_apply, hnot, ↓reduceIte]

/-- When both external and pairwise potential derivatives vanish, `potentialCellFlux1D` is `0`. -/
@[simp]
theorem potentialCellFlux1D_zero (m : ℕ) [NeZero m] (ρ : ZMod m → ℝ) :
    potentialCellFlux1D m 0 0 ρ = 0 := by ext j; simp [potentialCellFlux1D_apply]

/-- When both potential derivatives vanish, `roeSpeed1D` is `0`. -/
@[simp]
theorem roeSpeed1D_zero (m : ℕ) [NeZero m] (ρ : ZMod m → ℝ) :
    roeSpeed1D m 0 0 ρ = 0 := by ext j; simp [roeSpeed1D_apply]

/-- When both potential derivatives vanish, `potentialInterfaceFlux1D` is `0`. -/
@[simp]
theorem potentialInterfaceFlux1D_zero (m : ℕ) [NeZero m] (ρ : ZMod m → ℝ) :
    potentialInterfaceFlux1D m 0 0 ρ = 0 := by ext j; simp [potentialInterfaceFlux1D_apply]

/-- Exact periodic discrete divergence conservation: for any periodic interface flux
`F : ZMod m → ℝ`, `∑ j, (F j - F (j - 1)) = 0`. -/
theorem sum_periodicDiv1D (m : ℕ) [NeZero m] (F : ZMod m → ℝ) :
    ∑ j : ZMod m, (F j - F (j - 1)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ j : ZMod m, F (j - 1) = ∑ j : ZMod m, F j :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod m)) F
  rw [hshift, sub_self]

/-- Exact conservation of the 1D Roe potential flux divergence on `ZMod m`. -/
theorem sum_potentialInterfaceFlux1D_div (m : ℕ) [NeZero m] (V₁' V₂' : ℝ → ℝ) (ρ : ZMod m → ℝ) :
    ∑ j : ZMod m,
      (potentialInterfaceFlux1D m V₁' V₂' ρ j -
        potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) = 0 :=
  sum_periodicDiv1D m (potentialInterfaceFlux1D m V₁' V₂' ρ)

end RoeFlux1D

/-! ### 4. Modified Arithmetic Mean and Stochastic Flux Amplitude -/

section StochFlux1D

/-- Modified arithmetic mean `ρ̃_{j + 1/2} = ((ρ_j + ρ_{j + 1}) / 2) * H(α ρ_j) * H(α ρ_{j + 1})`
parameterized by a scale `α : ℝ` (`α = meshSize1D m` for the semi-discrete SDE and
`α = meshSize1D m * N` for the Euler–Maruyama discretization). -/
noncomputable def modArithMean1D {m : ℕ} (α : ℝ) (ρ : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  ((ρ j + ρ (j + 1)) / 2) * rampHeaviside (α * ρ j) * rampHeaviside (α * ρ (j + 1))

lemma modArithMean1D_def {m : ℕ} (α : ℝ) (ρ : ZMod m → ℝ) :
    modArithMean1D α ρ = fun j ↦
      ((ρ j + ρ (j + 1)) / 2) * rampHeaviside (α * ρ j) * rampHeaviside (α * ρ (j + 1)) := by rfl

@[simp, grind =]
lemma modArithMean1D_apply {m : ℕ} (α : ℝ) (ρ : ZMod m → ℝ) (j : ZMod m) :
    modArithMean1D α ρ j =
      ((ρ j + ρ (j + 1)) / 2) * rampHeaviside (α * ρ j) * rampHeaviside (α * ρ (j + 1)) := by rfl

/-- Unconditional nonnegativity of `modArithMean1D`: for every `α > 0` and every
real vector `ρ : ZMod m → ℝ` (without assuming nonnegativity of `ρ`), `0 ≤ modArithMean1D α ρ j`. -/
theorem modArithMean1D_nonneg {m : ℕ} {α : ℝ} (hα : 0 < α)
    (ρ : ZMod m → ℝ) (j : ZMod m) : 0 ≤ modArithMean1D α ρ j := by
  rw [modArithMean1D_apply]
  by_cases h1 : ρ j ≤ 0
  · rw [(rampHeaviside_eq_zero_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hα.le h1),
      mul_zero, zero_mul]
  · by_cases h2 : ρ (j + 1) ≤ 0
    · rw [(rampHeaviside_eq_zero_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hα.le h2), mul_zero]
    · push Not at h1 h2
      exact mul_nonneg (mul_nonneg (by linarith) (rampHeaviside_nonneg _))
        (rampHeaviside_nonneg _)

/-- Exact vanishing characterization of `modArithMean1D` for `0 < α`:
`modArithMean1D α ρ j = 0 ↔ ρ j ≤ 0 ∨ ρ (j + 1) ≤ 0`. -/
theorem modArithMean1D_eq_zero_iff {m : ℕ} {α : ℝ} (hα : 0 < α)
    (ρ : ZMod m → ℝ) (j : ZMod m) :
    modArithMean1D α ρ j = 0 ↔ ρ j ≤ 0 ∨ ρ (j + 1) ≤ 0 := by
  rw [modArithMean1D_apply]
  constructor
  · intro h0
    by_contra h
    push Not at h
    have hpos : 0 < ((ρ j + ρ (j + 1)) / 2) * rampHeaviside (α * ρ j) *
        rampHeaviside (α * ρ (j + 1)) :=
      mul_pos (mul_pos (by linarith [h.1, h.2]) ((rampHeaviside_pos_iff _).mpr (mul_pos hα h.1)))
        ((rampHeaviside_pos_iff _).mpr (mul_pos hα h.2))
    exact hpos.ne' h0
  · rintro (h1 | h2)
    · rw [(rampHeaviside_eq_zero_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hα.le h1),
        mul_zero, zero_mul]
    · rw [(rampHeaviside_eq_zero_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hα.le h2), mul_zero]

/-- Strict positivity characterization of `modArithMean1D` for `0 < α`:
`0 < modArithMean1D α ρ j ↔ 0 < ρ j ∧ 0 < ρ (j + 1)`. -/
theorem modArithMean1D_pos_iff {m : ℕ} {α : ℝ} (hα : 0 < α)
    (ρ : ZMod m → ℝ) (j : ZMod m) :
    0 < modArithMean1D α ρ j ↔ 0 < ρ j ∧ 0 < ρ (j + 1) := by
  rw [lt_iff_le_and_ne, and_iff_right (modArithMean1D_nonneg hα ρ j), ne_comm, ne_eq,
    modArithMean1D_eq_zero_iff hα ρ j, not_or, not_le, not_le]

/-- Stochastic flux amplitude `√(2 * ρ̃_{j + 1/2} / (h * β * N))` on face `j + 1/2`. -/
noncomputable def stochFluxCoeff1D (m : ℕ) (β N α : ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  Real.sqrt (2 * modArithMean1D α ρ j / (meshSize1D m * β * N))

lemma stochFluxCoeff1D_def (m : ℕ) (β N α : ℝ) (ρ : ZMod m → ℝ) :
    stochFluxCoeff1D m β N α ρ =
      fun j ↦ Real.sqrt (2 * modArithMean1D α ρ j / (meshSize1D m * β * N)) := by rfl

@[simp, grind =]
lemma stochFluxCoeff1D_apply (m : ℕ) (β N α : ℝ) (ρ : ZMod m → ℝ) (j : ZMod m) :
    stochFluxCoeff1D m β N α ρ j =
      Real.sqrt (2 * modArithMean1D α ρ j / (meshSize1D m * β * N)) := by rfl

/-- Nonnegativity of `stochFluxCoeff1D`. -/
theorem stochFluxCoeff1D_nonneg (m : ℕ) (β N α : ℝ) (ρ : ZMod m → ℝ) (j : ZMod m) :
    0 ≤ stochFluxCoeff1D m β N α ρ j := Real.sqrt_nonneg _

/-- Squared stochastic flux amplitude for positive parameters (`0 < β`, `0 < N`, `0 < α`). -/
theorem stochFluxCoeff1D_sq (m : ℕ) [NeZero m] {β N α : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (hα : 0 < α) (ρ : ZMod m → ℝ) (j : ZMod m) :
    stochFluxCoeff1D m β N α ρ j ^ 2 = 2 * modArithMean1D α ρ j / (meshSize1D m * β * N) := by
  have hden : 0 < meshSize1D m * β * N := mul_pos (mul_pos (meshSize1D_pos m) hβ) hN
  rw [stochFluxCoeff1D_apply]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le (modArithMean1D_nonneg hα ρ j)) hden.le)

/-- Vanishing of `stochFluxCoeff1D` whenever either adjacent cell is nonpositive. -/
theorem stochFluxCoeff1D_eq_zero_of_nonpos (m : ℕ) {β N α : ℝ} (hα : 0 < α)
    (ρ : ZMod m → ℝ) (j : ZMod m) (h : ρ j ≤ 0 ∨ ρ (j + 1) ≤ 0) :
    stochFluxCoeff1D m β N α ρ j = 0 := by
  rw [stochFluxCoeff1D_apply, (modArithMean1D_eq_zero_iff hα ρ j).mpr h, mul_zero, zero_div,
    Real.sqrt_zero]

/-- Strict positivity characterization of `stochFluxCoeff1D` for `0 < β`, `0 < N`,
and `0 < α`. -/
theorem stochFluxCoeff1D_pos_iff (m : ℕ) [NeZero m] {β N α : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (hα : 0 < α) (ρ : ZMod m → ℝ) (j : ZMod m) :
    0 < stochFluxCoeff1D m β N α ρ j ↔ 0 < ρ j ∧ 0 < ρ (j + 1) := by
  have hden : 0 < meshSize1D m * β * N := mul_pos (mul_pos (meshSize1D_pos m) hβ) hN
  rw [stochFluxCoeff1D_apply, Real.sqrt_pos, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_left two_pos, modArithMean1D_pos_iff hα ρ j]

/-- Discrete stochastic interface flux `F_{s, j + 1/2} = stochFluxCoeff1D ... j * W j`. -/
noncomputable def stochFlux1D (m : ℕ) (β N α : ℝ)
    (ρ W : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  stochFluxCoeff1D m β N α ρ j * W j

lemma stochFlux1D_def (m : ℕ) (β N α : ℝ) (ρ W : ZMod m → ℝ) :
    stochFlux1D m β N α ρ W = fun j ↦ stochFluxCoeff1D m β N α ρ j * W j := by rfl

@[simp, grind =]
lemma stochFlux1D_apply (m : ℕ) (β N α : ℝ) (ρ W : ZMod m → ℝ) (j : ZMod m) :
    stochFlux1D m β N α ρ W j = stochFluxCoeff1D m β N α ρ j * W j := by rfl

end StochFlux1D

/-! ### 5. Semi-Discrete 1D SDE Drift, Diffusion Matrix, and Fokker–Planck Tensor -/

section SemiDiscrete1D

private lemma periodicDiffMatrix_transpose_mulVec_eq (m : ℕ) [NeZero m] (v : ZMod m → ℝ)
    (j : ZMod m) : ((Matrix.periodicDiffMatrix m)ᵀ *ᵥ v) j = v (j - 1) - v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.periodicDiffMatrix_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have h1 : (∑ x : ZMod m, if j = x + 1 then v x else 0) = v (j - 1) := by
    have hiff : ∀ x : ZMod m, (j = x + 1) ↔ (x = j - 1) := fun x ↦
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    simp_rw [hiff]; simp
  simp [h1]

/-- Deterministic drift vector `μ(ρ)` of the semi-discrete 1D Dean–Kawasaki SDE on `ZMod m`,
written in terms of `Matrix.periodicLaplacian m` and the Roe flux `potentialInterfaceFlux1D`. -/
noncomputable def dkDrift1D (m : ℕ) [NeZero m] (β : ℝ) (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  -(1 / (β * (meshSize1D m) ^ 2)) * (Matrix.periodicLaplacian m *ᵥ ρ) j +
    (1 / meshSize1D m) *
      (potentialInterfaceFlux1D m V₁' V₂' ρ j - potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1))

lemma dkDrift1D_def (m : ℕ) [NeZero m] (β : ℝ) (V₁' V₂' : ℝ → ℝ) (ρ : ZMod m → ℝ) :
    dkDrift1D m β V₁' V₂' ρ = fun j ↦
      -(1 / (β * (meshSize1D m) ^ 2)) * (Matrix.periodicLaplacian m *ᵥ ρ) j +
        (1 / meshSize1D m) *
          (potentialInterfaceFlux1D m V₁' V₂' ρ j -
            potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) := by rfl

@[simp, grind =]
lemma dkDrift1D_apply (m : ℕ) [NeZero m] (β : ℝ) (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) : dkDrift1D m β V₁' V₂' ρ j =
      -(1 / (β * (meshSize1D m) ^ 2)) * (Matrix.periodicLaplacian m *ᵥ ρ) j +
        (1 / meshSize1D m) *
          (potentialInterfaceFlux1D m V₁' V₂' ρ j -
            potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) := by rfl

/-- Explicit 3-point finite-volume stencil for `dkDrift1D`, matching the drift term
of the semi-discrete 1D Dean–Kawasaki SDE. -/
theorem dkDrift1D_eq_stencil (m : ℕ) [NeZero m] (β : ℝ) (V₁' V₂' : ℝ → ℝ)
    (ρ : ZMod m → ℝ) (j : ZMod m) :
    dkDrift1D m β V₁' V₂' ρ j =
      (1 / (β * (meshSize1D m) ^ 2)) * (ρ (j + 1) + ρ (j - 1) - 2 * ρ j) +
        (1 / meshSize1D m) *
          (potentialInterfaceFlux1D m V₁' V₂' ρ j -
            potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) := by
  rw [dkDrift1D_apply, Matrix.periodicLaplacian_mulVec]; ring

/-- Exact total-mass conservation of the semi-discrete 1D Dean–Kawasaki drift:
`∑ j, dkDrift1D m β V₁' V₂' ρ j = 0`. -/
theorem sum_dkDrift1D (m : ℕ) [NeZero m] (β : ℝ) (V₁' V₂' : ℝ → ℝ) (ρ : ZMod m → ℝ) :
    ∑ j : ZMod m, dkDrift1D m β V₁' V₂' ρ j = 0 := by
  simp_rw [dkDrift1D_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Matrix.sum_periodicLaplacian_mulVec, sum_potentialInterfaceFlux1D_div, mul_zero, add_zero]

/-- Vanishing of `dkDrift1D` at spatially constant profiles under zero potentials. -/
theorem dkDrift1D_zero_potential_const (m : ℕ) [NeZero m] (β c : ℝ) :
    dkDrift1D m β 0 0 (fun _ ↦ c) = 0 := by
  ext j
  simp [dkDrift1D_apply, Matrix.periodicLaplacian_mulVec_const]

/-- Diffusion matrix `σ(ρ)` of the semi-discrete 1D Dean–Kawasaki SDE, defined via
`Matrix.periodicDiffMatrix m` so that `(σ(ρ) *ᵥ w)_j = h⁻¹ (F_{s, j + 1/2} - F_{s, j - 1/2})`. -/
noncomputable def dkDiffusionMatrix1D (m : ℕ) [NeZero m] (β N α : ℝ)
    (ρ : ZMod m → ℝ) : Matrix (ZMod m) (ZMod m) ℝ :=
  -(1 / meshSize1D m) •
    ((Matrix.periodicDiffMatrix m)ᵀ * Matrix.diagonal (stochFluxCoeff1D m β N α ρ))

lemma dkDiffusionMatrix1D_def (m : ℕ) [NeZero m] (β N α : ℝ) (ρ : ZMod m → ℝ) :
    dkDiffusionMatrix1D m β N α ρ = -(1 / meshSize1D m) •
      ((Matrix.periodicDiffMatrix m)ᵀ * Matrix.diagonal (stochFluxCoeff1D m β N α ρ)) := by rfl

/-- Exact matrix-vector action of `dkDiffusionMatrix1D`:
`(σ(ρ) *ᵥ w)_j = (1 / h) * (stochFlux1D ... ρ w j - stochFlux1D ... ρ w (j - 1))`. -/
theorem dkDiffusionMatrix1D_mulVec (m : ℕ) [NeZero m] (β N α : ℝ)
    (ρ w : ZMod m → ℝ) (j : ZMod m) : (dkDiffusionMatrix1D m β N α ρ *ᵥ w) j =
      (1 / meshSize1D m) * (stochFlux1D m β N α ρ w j - stochFlux1D m β N α ρ w (j - 1)) := by
  rw [dkDiffusionMatrix1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    ← Matrix.mulVec_mulVec, periodicDiffMatrix_transpose_mulVec_eq,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  simp only [stochFlux1D_apply]; ring

/-- Exact total-mass conservation of the semi-discrete 1D stochastic flux divergence:
`∑ j, (dkDiffusionMatrix1D m β N α ρ *ᵥ w) j = 0`. -/
theorem sum_dkDiffusionMatrix1D_mulVec (m : ℕ) [NeZero m] (β N α : ℝ) (ρ w : ZMod m → ℝ) :
    ∑ j : ZMod m, (dkDiffusionMatrix1D m β N α ρ *ᵥ w) j = 0 := by
  simp_rw [dkDiffusionMatrix1D_mulVec, ← Finset.mul_sum, sum_periodicDiv1D, mul_zero]

/-- Fokker–Planck diffusion tensor `Σ(ρ) = σ(ρ) σ(ρ)ᵀ` associated with the semi-discrete 1D
Dean–Kawasaki SDE. -/
noncomputable def dkDiffusionTensor1D (m : ℕ) [NeZero m] (β N α : ℝ)
    (ρ : ZMod m → ℝ) : Matrix (ZMod m) (ZMod m) ℝ :=
  dkDiffusionMatrix1D m β N α ρ * (dkDiffusionMatrix1D m β N α ρ)ᵀ

lemma dkDiffusionTensor1D_def (m : ℕ) [NeZero m] (β N α : ℝ) (ρ : ZMod m → ℝ) :
    dkDiffusionTensor1D m β N α ρ =
      dkDiffusionMatrix1D m β N α ρ * (dkDiffusionMatrix1D m β N α ρ)ᵀ := by rfl

/-- Symmetry of the 1D Fokker–Planck diffusion tensor `Σ(ρ) = σ(ρ) σ(ρ)ᵀ`. -/
theorem isSymm_dkDiffusionTensor1D (m : ℕ) [NeZero m] (β N α : ℝ) (ρ : ZMod m → ℝ) :
    (dkDiffusionTensor1D m β N α ρ).IsSymm := by
  rw [Matrix.IsSymm, dkDiffusionTensor1D_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of the 1D Fokker–Planck diffusion tensor `Σ(ρ) = σ(ρ) σ(ρ)ᵀ`. -/
theorem posSemidef_dkDiffusionTensor1D (m : ℕ) [NeZero m] (β N α : ℝ) (ρ : ZMod m → ℝ) :
    (dkDiffusionTensor1D m β N α ρ).PosSemidef := by
  rw [dkDiffusionTensor1D_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (dkDiffusionMatrix1D m β N α ρ)

/-- Every constant vector lies in the kernel of `(dkDiffusionMatrix1D m β N α ρ)ᵀ`. -/
theorem dkDiffusionMatrix1D_transpose_mulVec_const (m : ℕ) [NeZero m] (β N α : ℝ)
    (ρ : ZMod m → ℝ) (c : ℝ) : (dkDiffusionMatrix1D m β N α ρ)ᵀ *ᵥ (fun _ ↦ c) = 0 := by
  ext j
  rw [dkDiffusionMatrix1D_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.periodicDiffMatrix_mulVec]
  simp

/-- The 1D Fokker–Planck diffusion tensor annihilates every constant vector (`Σ(ρ) *ᵥ c = 0`),
reflecting total-mass invariance of the Fokker–Planck evolution on the simplex. -/
theorem dkDiffusionTensor1D_mulVec_const (m : ℕ) [NeZero m] (β N α : ℝ)
    (ρ : ZMod m → ℝ) (c : ℝ) : dkDiffusionTensor1D m β N α ρ *ᵥ (fun _ ↦ c) = 0 := by
  rw [dkDiffusionTensor1D_def, ← Matrix.mulVec_mulVec,
    dkDiffusionMatrix1D_transpose_mulVec_const, Matrix.mulVec_zero]

/-- Zero-potential boundary-inward drift property: when `V₁' = 0`, `V₂' = 0`, `0 < β`,
`∀ i, 0 ≤ ρ i`, and `ρ j = 0`, the semi-discrete drift points inward (`0 ≤ dkDrift1D ... j`). -/
theorem dkDrift1D_zero_potential_nonneg_of_eq_zero (m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 < β)
    {ρ : ZMod m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {j : ZMod m} (hj : ρ j = 0) :
    0 ≤ dkDrift1D m β 0 0 ρ j := by
  rw [dkDrift1D_eq_stencil, hj]
  simp only [potentialInterfaceFlux1D_zero, Pi.zero_apply, sub_self, mul_zero, add_zero]
  have hden : 0 < β * (meshSize1D m) ^ 2 := mul_pos hβ (sq_pos_of_pos (meshSize1D_pos m))
  exact mul_nonneg (one_div_nonneg.mpr hden.le) (by linarith [hρ (j + 1), hρ (j - 1)])

/-- Boundary noise-vanishing property: when `0 < α` and `ρ j = 0`, the `j`-th stochastic flux
divergence `(dkDiffusionMatrix1D m β N α ρ *ᵥ w) j` vanishes for every noise vector `w`. -/
theorem dkDiffusionMatrix1D_mulVec_eq_zero_of_eq_zero (m : ℕ) [NeZero m] {β N α : ℝ} (hα : 0 < α)
    {ρ : ZMod m → ℝ} {j : ZMod m} (hj : ρ j = 0) (w : ZMod m → ℝ) :
    (dkDiffusionMatrix1D m β N α ρ *ᵥ w) j = 0 := by
  rw [dkDiffusionMatrix1D_mulVec, stochFlux1D_apply, stochFlux1D_apply]
  have hc1 := stochFluxCoeff1D_eq_zero_of_nonpos m (β := β) (N := N) hα ρ j (Or.inl hj.le)
  have hj' : ρ ((j - 1) + 1) = 0 := by simpa only [sub_add_cancel] using hj
  have hc2 := stochFluxCoeff1D_eq_zero_of_nonpos m (β := β) (N := N) hα ρ (j - 1) (Or.inr hj'.le)
  rw [hc1, hc2]; ring

end SemiDiscrete1D

/-! ### 6. Semi-Implicit Euler–Maruyama 1D Scheme and Simplex Cell-Mass Scaling -/

section EulerMaruyama1D

/-- Semi-implicit 1D diffusion operator `A = I + (δt / (β h²)) • L_m` arising from the implicit
treatment of the discrete Laplacian in the Euler–Maruyama scheme. -/
noncomputable def implicitDiffMatrix1D (m : ℕ) [NeZero m] (β δt : ℝ) :
    Matrix (ZMod m) (ZMod m) ℝ :=
  1 + (δt / (β * (meshSize1D m) ^ 2)) • Matrix.periodicLaplacian m

lemma implicitDiffMatrix1D_def (m : ℕ) [NeZero m] (β δt : ℝ) :
    implicitDiffMatrix1D m β δt =
      1 + (δt / (β * (meshSize1D m) ^ 2)) • Matrix.periodicLaplacian m := by rfl

/-- Explicit matrix-vector stencil for `implicitDiffMatrix1D`. -/
theorem implicitDiffMatrix1D_mulVec (m : ℕ) [NeZero m] (β δt : ℝ)
    (u : ZMod m → ℝ) (j : ZMod m) : (implicitDiffMatrix1D m β δt *ᵥ u) j =
      u j - (δt / (β * (meshSize1D m) ^ 2)) * (u (j + 1) + u (j - 1) - 2 * u j) := by
  rw [implicitDiffMatrix1D_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.periodicLaplacian_mulVec]
  ring

/-- Symmetry of `implicitDiffMatrix1D`. -/
theorem isSymm_implicitDiffMatrix1D (m : ℕ) [NeZero m] (β δt : ℝ) :
    (implicitDiffMatrix1D m β δt).IsSymm := by
  rw [Matrix.IsSymm, implicitDiffMatrix1D_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, (Matrix.isSymm_periodicLaplacian m).eq]

/-- Positive definiteness of `implicitDiffMatrix1D` for `0 < β` and `0 ≤ δt`. -/
theorem posDef_implicitDiffMatrix1D (m : ℕ) [NeZero m] {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    (implicitDiffMatrix1D m β δt).PosDef := by
  have hcoeff : 0 ≤ δt / (β * (meshSize1D m) ^ 2) :=
    div_nonneg hδt (mul_pos hβ (sq_pos_of_pos (meshSize1D_pos m))).le
  rw [implicitDiffMatrix1D_def]
  exact Matrix.PosDef.one.add_posSemidef ((Matrix.posSemidef_periodicLaplacian m).smul hcoeff)

/-- Invertibility of `implicitDiffMatrix1D` for `0 < β` and `0 ≤ δt`. -/
theorem isUnit_implicitDiffMatrix1D (m : ℕ) [NeZero m] {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    IsUnit (implicitDiffMatrix1D m β δt) :=
  (posDef_implicitDiffMatrix1D m hβ hδt).isUnit

/-- Every row of `implicitDiffMatrix1D` sums to `1`. -/
theorem sum_row_implicitDiffMatrix1D (m : ℕ) [NeZero m] (β δt : ℝ) (i : ZMod m) :
    ∑ j : ZMod m, implicitDiffMatrix1D m β δt i j = 1 := by
  have h : (implicitDiffMatrix1D m β δt *ᵥ (fun _ ↦ (1 : ℝ))) i = 1 := by
    rw [implicitDiffMatrix1D_mulVec]; ring
  simpa only [Matrix.mulVec, dotProduct, mul_one] using h

/-- Every column of `implicitDiffMatrix1D` sums to `1`. -/
theorem sum_col_implicitDiffMatrix1D (m : ℕ) [NeZero m] (β δt : ℝ) (j : ZMod m) :
    ∑ i : ZMod m, implicitDiffMatrix1D m β δt i j = 1 := by
  have hsymm : ∀ i : ZMod m, implicitDiffMatrix1D m β δt i j = implicitDiffMatrix1D m β δt j i :=
    fun i ↦ congrFun (congrFun (isSymm_implicitDiffMatrix1D m β δt).eq j) i
  simp_rw [hsymm]; exact sum_row_implicitDiffMatrix1D m β δt j

/-- `implicitDiffMatrix1D` preserves the sum of coordinates. -/
theorem sum_implicitDiffMatrix1D_mulVec (m : ℕ) [NeZero m] (β δt : ℝ) (u : ZMod m → ℝ) :
    ∑ j : ZMod m, (implicitDiffMatrix1D m β δt *ᵥ u) j = ∑ j : ZMod m, u j := by
  rw [implicitDiffMatrix1D_def]
  simp_rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.sum_periodicLaplacian_mulVec,
    mul_zero, add_zero]

private lemma implicitDiffMatrix1D_mul_inv_mulVec (m : ℕ) [NeZero m] {β δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) (b : ZMod m → ℝ) :
    implicitDiffMatrix1D m β δt *ᵥ ((implicitDiffMatrix1D m β δt)⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_implicitDiffMatrix1D m hβ hδt)), Matrix.one_mulVec]

/-- `(implicitDiffMatrix1D m β δt)⁻¹` preserves the sum of coordinates for `0 < β` and `0 ≤ δt`. -/
theorem sum_implicitDiffMatrix1D_inv_mulVec (m : ℕ) [NeZero m] {β δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) (b : ZMod m → ℝ) :
    ∑ j : ZMod m, ((implicitDiffMatrix1D m β δt)⁻¹ *ᵥ b) j = ∑ j : ZMod m, b j := by
  rw [← sum_implicitDiffMatrix1D_mulVec m β δt ((implicitDiffMatrix1D m β δt)⁻¹ *ᵥ b),
    implicitDiffMatrix1D_mul_inv_mulVec m hβ hδt b]

/-- **Discrete minimum principle (weak inverse positivity)** for
`implicitDiffMatrix1D`: when `0 < β` and `0 ≤ δt`, if `(A *ᵥ u) j ≥ 0` for all `j`,
then `u j ≥ 0` for all `j`. -/
theorem implicitDiffMatrix1D_nonneg_of_mulVec_nonneg (m : ℕ) [NeZero m] {β δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) {u : ZMod m → ℝ}
    (hu : ∀ j : ZMod m, 0 ≤ (implicitDiffMatrix1D m β δt *ᵥ u) j) : ∀ j : ZMod m, 0 ≤ u j := by
  have hcoeff : 0 ≤ δt / (β * (meshSize1D m) ^ 2) :=
    div_nonneg hδt (mul_pos hβ (sq_pos_of_pos (meshSize1D_pos m))).le
  obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  have hge := hu j₀
  rw [implicitDiffMatrix1D_mulVec] at hge
  have hdiff : 0 ≤ u (j₀ + 1) + u (j₀ - 1) - 2 * u j₀ := by
    linarith [hmin (j₀ + 1) (Finset.mem_univ _), hmin (j₀ - 1) (Finset.mem_univ _)]
  have hj0 : 0 ≤ u j₀ := by nlinarith [mul_nonneg hcoeff hdiff]
  exact fun j ↦ hj0.trans (hmin j (Finset.mem_univ j))

/-- **Strict discrete minimum principle (strict inverse positivity)** for
`implicitDiffMatrix1D`: when `0 < β` and `0 ≤ δt`, if `(A *ᵥ u) j > 0` for all `j`,
then `u j > 0` for all `j`. -/
theorem implicitDiffMatrix1D_pos_of_mulVec_pos (m : ℕ) [NeZero m] {β δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) {u : ZMod m → ℝ}
    (hu : ∀ j : ZMod m, 0 < (implicitDiffMatrix1D m β δt *ᵥ u) j) : ∀ j : ZMod m, 0 < u j := by
  have hcoeff : 0 ≤ δt / (β * (meshSize1D m) ^ 2) :=
    div_nonneg hδt (mul_pos hβ (sq_pos_of_pos (meshSize1D_pos m))).le
  obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  have hgt := hu j₀
  rw [implicitDiffMatrix1D_mulVec] at hgt
  have hdiff : 0 ≤ u (j₀ + 1) + u (j₀ - 1) - 2 * u j₀ := by
    linarith [hmin (j₀ + 1) (Finset.mem_univ _), hmin (j₀ - 1) (Finset.mem_univ _)]
  have hj0 : 0 < u j₀ := by nlinarith [mul_nonneg hcoeff hdiff]
  exact fun j ↦ hj0.trans_le (hmin j (Finset.mem_univ j))

/-- Nonnegativity preservation under `(implicitDiffMatrix1D m β δt)⁻¹`: if `b ≥ 0`, then
`A⁻¹ *ᵥ b ≥ 0` whenever `0 < β` and `0 ≤ δt`. -/
theorem implicitDiffMatrix1D_inv_mulVec_nonneg (m : ℕ) [NeZero m] {β δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) {b : ZMod m → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∀ j : ZMod m, 0 ≤ ((implicitDiffMatrix1D m β δt)⁻¹ *ᵥ b) j :=
  implicitDiffMatrix1D_nonneg_of_mulVec_nonneg m hβ hδt
    (fun j ↦ by rw [implicitDiffMatrix1D_mul_inv_mulVec m hβ hδt b]; exact hb j)

/-- Strict positivity preservation under `(implicitDiffMatrix1D m β δt)⁻¹`: if `b > 0`, then
`A⁻¹ *ᵥ b > 0` whenever `0 < β` and `0 ≤ δt`. -/
theorem implicitDiffMatrix1D_inv_mulVec_pos (m : ℕ) [NeZero m] {β δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) {b : ZMod m → ℝ} (hb : ∀ j, 0 < b j) :
    ∀ j : ZMod m, 0 < ((implicitDiffMatrix1D m β δt)⁻¹ *ᵥ b) j :=
  implicitDiffMatrix1D_pos_of_mulVec_pos m hβ hδt
    (fun j ↦ by rw [implicitDiffMatrix1D_mul_inv_mulVec m hβ hδt b]; exact hb j)

/-- Explicit right-hand side of one semi-implicit Euler–Maruyama 1D step before inverting
`implicitDiffMatrix1D`, given raw noise increments `W : ZMod m → ℝ`. -/
noncomputable def eulerMaruyamaRhs1D (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) (j : ZMod m) : ℝ :=
  ρ j +
    (δt / meshSize1D m) *
      (potentialInterfaceFlux1D m V₁' V₂' ρ j - potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) +
    (Real.sqrt δt / meshSize1D m) *
      (stochFlux1D m β N α ρ W j - stochFlux1D m β N α ρ W (j - 1))

lemma eulerMaruyamaRhs1D_def (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) : eulerMaruyamaRhs1D m β N α δt V₁' V₂' ρ W = fun j ↦
      ρ j + (δt / meshSize1D m) * (potentialInterfaceFlux1D m V₁' V₂' ρ j -
        potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) +
        (Real.sqrt δt / meshSize1D m) *
          (stochFlux1D m β N α ρ W j - stochFlux1D m β N α ρ W (j - 1)) := by rfl

@[simp, grind =]
lemma eulerMaruyamaRhs1D_apply (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) (j : ZMod m) :
    eulerMaruyamaRhs1D m β N α δt V₁' V₂' ρ W j =
      ρ j + (δt / meshSize1D m) * (potentialInterfaceFlux1D m V₁' V₂' ρ j -
        potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) +
        (Real.sqrt δt / meshSize1D m) *
          (stochFlux1D m β N α ρ W j - stochFlux1D m β N α ρ W (j - 1)) := by rfl

/-- Exact coordinate-sum preservation of `eulerMaruyamaRhs1D`. -/
theorem sum_eulerMaruyamaRhs1D (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) :
    ∑ j : ZMod m, eulerMaruyamaRhs1D m β N α δt V₁' V₂' ρ W j = ∑ j : ZMod m, ρ j := by
  simp_rw [eulerMaruyamaRhs1D_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_potentialInterfaceFlux1D_div, sum_periodicDiv1D, mul_zero, add_zero]

/-- One semi-implicit Euler–Maruyama 1D time step with arbitrary noise vector `W` (unclamped):
`ρ^{k+1} = (implicitDiffMatrix1D m β δt)⁻¹ *ᵥ eulerMaruyamaRhs1D ... ρ W`. -/
noncomputable def eulerMaruyamaStepRaw1D (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) : ZMod m → ℝ :=
  (implicitDiffMatrix1D m β δt)⁻¹ *ᵥ eulerMaruyamaRhs1D m β N α δt V₁' V₂' ρ W

lemma eulerMaruyamaStepRaw1D_def (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) : eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ W =
      (implicitDiffMatrix1D m β δt)⁻¹ *ᵥ eulerMaruyamaRhs1D m β N α δt V₁' V₂' ρ W := by rfl

/-- One semi-implicit Euler–Maruyama 1D time step with `[-5, 5]`-clamped Gaussian noise
`clamp5 ∘ W`, using the paper's discrete-time mobility scale when `α = meshSize1D m * N`. -/
noncomputable def eulerMaruyamaStep1D (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) : ZMod m → ℝ :=
  eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ (clamp5 ∘ W)

lemma eulerMaruyamaStep1D_def (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) : eulerMaruyamaStep1D m β N α δt V₁' V₂' ρ W =
      eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ (clamp5 ∘ W) := by rfl

/-- `eulerMaruyamaStepRaw1D` satisfies the semi-implicit Euler–Maruyama linear
system `A *ᵥ ρ^{k+1} = rhs` whenever `0 < β` and `0 ≤ δt`. -/
theorem implicitDiffMatrix1D_mulVec_eulerMaruyamaStepRaw1D (m : ℕ) [NeZero m]
    {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) (N α : ℝ) (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) :
    implicitDiffMatrix1D m β δt *ᵥ eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ W =
      eulerMaruyamaRhs1D m β N α δt V₁' V₂' ρ W :=
  implicitDiffMatrix1D_mul_inv_mulVec m hβ hδt _

/-- Uniqueness characterization of the semi-implicit Euler–Maruyama 1D step: for `0 < β` and
`0 ≤ δt`, a state `ρ'` satisfies the semi-implicit update equation coordinatewise if and only if
`ρ' = eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ W`. -/
theorem eq_eulerMaruyamaStepRaw1D_iff (m : ℕ) [NeZero m] {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    (N α : ℝ) (V₁' V₂' : ℝ → ℝ) (ρ W ρ' : ZMod m → ℝ) :
    (∀ j : ZMod m,
      ρ' j = ρ j +
        (δt / (β * (meshSize1D m) ^ 2)) * (ρ' (j + 1) + ρ' (j - 1) - 2 * ρ' j) +
        (δt / meshSize1D m) *
          (potentialInterfaceFlux1D m V₁' V₂' ρ j -
            potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) +
        (Real.sqrt δt / meshSize1D m) *
          (stochFlux1D m β N α ρ W j - stochFlux1D m β N α ρ W (j - 1))) ↔
      ρ' = eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ W := by
  have hdet : IsUnit (implicitDiffMatrix1D m β δt).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_implicitDiffMatrix1D m hβ hδt)
  have hlin :
      (∀ j : ZMod m,
        ρ' j = ρ j +
          (δt / (β * (meshSize1D m) ^ 2)) * (ρ' (j + 1) + ρ' (j - 1) - 2 * ρ' j) +
          (δt / meshSize1D m) *
            (potentialInterfaceFlux1D m V₁' V₂' ρ j -
              potentialInterfaceFlux1D m V₁' V₂' ρ (j - 1)) +
          (Real.sqrt δt / meshSize1D m) *
            (stochFlux1D m β N α ρ W j - stochFlux1D m β N α ρ W (j - 1))) ↔
        implicitDiffMatrix1D m β δt *ᵥ ρ' = eulerMaruyamaRhs1D m β N α δt V₁' V₂' ρ W := by
    refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
    · ext j; rw [implicitDiffMatrix1D_mulVec, eulerMaruyamaRhs1D_apply]; linarith [h j]
    · have hj := congrFun h j
      rw [implicitDiffMatrix1D_mulVec, eulerMaruyamaRhs1D_apply] at hj; linarith
  rw [hlin]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸
    implicitDiffMatrix1D_mulVec_eulerMaruyamaStepRaw1D m hβ hδt N α V₁' V₂' ρ W⟩
  calc ρ' = (1 : Matrix (ZMod m) (ZMod m) ℝ) *ᵥ ρ' := (Matrix.one_mulVec ρ').symm
    _ = ((implicitDiffMatrix1D m β δt)⁻¹ * implicitDiffMatrix1D m β δt) *ᵥ ρ' := by
          rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (implicitDiffMatrix1D m β δt)⁻¹ *ᵥ (implicitDiffMatrix1D m β δt *ᵥ ρ') := by
          rw [Matrix.mulVec_mulVec]
    _ = eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ W := by
          rw [h, eulerMaruyamaStepRaw1D_def]

/-- Exact discrete mass conservation for an unclamped Euler–Maruyama 1D step (`0 < β`, `0 ≤ δt`). -/
theorem sum_eulerMaruyamaStepRaw1D (m : ℕ) [NeZero m] {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    (N α : ℝ) (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) :
    ∑ j : ZMod m, eulerMaruyamaStepRaw1D m β N α δt V₁' V₂' ρ W j = ∑ j : ZMod m, ρ j := by
  rw [eulerMaruyamaStepRaw1D_def, sum_implicitDiffMatrix1D_inv_mulVec m hβ hδt,
    sum_eulerMaruyamaRhs1D]

/-- Exact discrete mass conservation for one clamped Euler–Maruyama 1D step (`0 < β`, `0 ≤ δt`). -/
theorem sum_eulerMaruyamaStep1D (m : ℕ) [NeZero m] {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    (N α : ℝ) (V₁' V₂' : ℝ → ℝ) (ρ W : ZMod m → ℝ) :
    ∑ j : ZMod m, eulerMaruyamaStep1D m β N α δt V₁' V₂' ρ W j = ∑ j : ZMod m, ρ j :=
  sum_eulerMaruyamaStepRaw1D m hβ hδt N α V₁' V₂' ρ (clamp5 ∘ W)

/-- Multi-step semi-implicit Euler–Maruyama 1D trajectory driven by a sequence of noise fields
`W : ℕ → ZMod m → ℝ`. -/
noncomputable def eulerMaruyamaTraj1D (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ₀ : ZMod m → ℝ) (W : ℕ → ZMod m → ℝ) : ℕ → ZMod m → ℝ
  | 0 => ρ₀
  | k + 1 => eulerMaruyamaStep1D m β N α δt V₁' V₂'
      (eulerMaruyamaTraj1D m β N α δt V₁' V₂' ρ₀ W k) (W k)

@[simp, grind =]
lemma eulerMaruyamaTraj1D_zero (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ₀ : ZMod m → ℝ) (W : ℕ → ZMod m → ℝ) :
    eulerMaruyamaTraj1D m β N α δt V₁' V₂' ρ₀ W 0 = ρ₀ := by rfl

@[simp, grind =]
lemma eulerMaruyamaTraj1D_succ (m : ℕ) [NeZero m] (β N α δt : ℝ)
    (V₁' V₂' : ℝ → ℝ) (ρ₀ : ZMod m → ℝ) (W : ℕ → ZMod m → ℝ) (k : ℕ) :
    eulerMaruyamaTraj1D m β N α δt V₁' V₂' ρ₀ W (k + 1) = eulerMaruyamaStep1D m β N α δt V₁' V₂'
      (eulerMaruyamaTraj1D m β N α δt V₁' V₂' ρ₀ W k) (W k) := by rfl

/-- Exact multi-step discrete mass conservation along `eulerMaruyamaTraj1D`. -/
theorem sum_eulerMaruyamaTraj1D (m : ℕ) [NeZero m] {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    (N α : ℝ) (V₁' V₂' : ℝ → ℝ) (ρ₀ : ZMod m → ℝ) (W : ℕ → ZMod m → ℝ) (k : ℕ) :
    ∑ j : ZMod m, eulerMaruyamaTraj1D m β N α δt V₁' V₂' ρ₀ W k j = ∑ j : ZMod m, ρ₀ j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eulerMaruyamaTraj1D_succ, sum_eulerMaruyamaStep1D m hβ hδt, ih]

/-- Positivity preservation of one noiseless, zero-potential semi-implicit diffusion step. -/
theorem eulerMaruyamaStep1D_zero_potential_zero_noise_pos (m : ℕ) [NeZero m]
    {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) (N α : ℝ) {ρ : ZMod m → ℝ} (hρ : ∀ j, 0 < ρ j) :
    ∀ j : ZMod m, 0 < eulerMaruyamaStep1D m β N α δt 0 0 ρ 0 j := by
  refine implicitDiffMatrix1D_pos_of_mulVec_pos m hβ hδt fun j ↦ ?_
  rw [eulerMaruyamaStep1D_def, implicitDiffMatrix1D_mulVec_eulerMaruyamaStepRaw1D m hβ hδt,
    eulerMaruyamaRhs1D_apply]
  have hcl : clamp5 0 = 0 := (clamp5_eq_self_iff 0).mpr ⟨by norm_num, by norm_num⟩
  simp only [potentialInterfaceFlux1D_zero, stochFlux1D_apply, Function.comp_apply, Pi.zero_apply,
    hcl, mul_zero, sub_self, add_zero]
  exact hρ j

/-- Cell-mass vector `π = h • ρ` associating a probability simplex vector to a cell-average
density profile `ρ : ZMod m → ℝ`. -/
noncomputable def cellMass1D (m : ℕ) (ρ : ZMod m → ℝ) : ZMod m → ℝ := meshSize1D m • ρ

lemma cellMass1D_def (m : ℕ) (ρ : ZMod m → ℝ) : cellMass1D m ρ = meshSize1D m • ρ := by rfl

@[simp, grind =]
lemma cellMass1D_apply (m : ℕ) (ρ : ZMod m → ℝ) (j : ZMod m) :
    cellMass1D m ρ j = meshSize1D m * ρ j := by rfl

/-- Total cell mass equals `1` if and only if the cell averages sum to `m`. -/
theorem sum_cellMass1D_eq_one_iff (m : ℕ) [NeZero m] (ρ : ZMod m → ℝ) :
    ∑ j : ZMod m, cellMass1D m ρ j = 1 ↔ ∑ j : ZMod m, ρ j = (m : ℝ) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp_rw [cellMass1D_apply, ← Finset.mul_sum, meshSize1D_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_mul_cancel₀ hm]⟩
  calc ∑ j : ZMod m, ρ j = (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j : ZMod m, ρ j) :=
        (mul_inv_cancel_left₀ hm _).symm
    _ = (m : ℝ) := by rw [h, mul_one]

/-- Strictly positive cell-average profiles summing to `m` map into
`Convexity.openSimplex (ZMod m)` under `cellMass1D`. -/
theorem cellMass1D_mem_openSimplex (m : ℕ) [NeZero m] {ρ : ZMod m → ℝ}
    (hpos : ∀ j : ZMod m, 0 < ρ j) (hsum : ∑ j : ZMod m, ρ j = (m : ℝ)) :
    cellMass1D m ρ ∈ Convexity.openSimplex (ZMod m) :=
  Convexity.mem_openSimplex_iff.mpr
    ⟨fun j ↦ mul_pos (meshSize1D_pos m) (hpos j), (sum_cellMass1D_eq_one_iff m ρ).mpr hsum⟩

/-- Nonnegative cell-average profiles summing to `m` map into the closed standard simplex
`Set.range (fun s : Convexity.StdSimplex ℝ (ZMod m) ↦ ⇑s.weights)` under
`cellMass1D`. -/
theorem cellMass1D_mem_stdSimplex (m : ℕ) [NeZero m] {ρ : ZMod m → ℝ}
    (hnonneg : ∀ j : ZMod m, 0 ≤ ρ j) (hsum : ∑ j : ZMod m, ρ j = (m : ℝ)) :
    cellMass1D m ρ ∈ Set.range (fun s : Convexity.StdSimplex ℝ (ZMod m) ↦ ⇑s.weights) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun j ↦ mul_nonneg (meshSize1D_pos m).le (hnonneg j),
      (sum_cellMass1D_eq_one_iff m ρ).mpr hsum⟩

/-- Total cell-mass conservation along `eulerMaruyamaTraj1D`: if the initial
cell-average profile sums to `m`, then `cellMass1D m (eulerMaruyamaTraj1D ... k)` sums to `1`
at every step `k`. -/
theorem sum_cellMass1D_eulerMaruyamaTraj1D (m : ℕ) [NeZero m] {β δt : ℝ} (hβ : 0 < β)
    (hδt : 0 ≤ δt) (N α : ℝ) (V₁' V₂' : ℝ → ℝ) {ρ₀ : ZMod m → ℝ}
    (hsum : ∑ j : ZMod m, ρ₀ j = (m : ℝ)) (W : ℕ → ZMod m → ℝ) (k : ℕ) :
    ∑ j : ZMod m, cellMass1D m (eulerMaruyamaTraj1D m β N α δt V₁' V₂' ρ₀ W k) j = 1 :=
  (sum_cellMass1D_eq_one_iff m _).mpr
    ((sum_eulerMaruyamaTraj1D m hβ hδt N α V₁' V₂' ρ₀ W k).trans hsum)

end EulerMaruyama1D

/-! ### 7. 1D Experiment Potentials (Section 4.2) -/

section Potentials1D

/-- 1D external confining potential `V₁(x) = -15 cos(2 π (x - 1/2))`, confining mass around
`x = 1/2`. -/
noncomputable def externalPotential1D (x : ℝ) : ℝ :=
  -15 * Real.cos (2 * Real.pi * (x - 1 / 2))

lemma externalPotential1D_def (x : ℝ) :
    externalPotential1D x = -15 * Real.cos (2 * Real.pi * (x - 1 / 2)) := by rfl

/-- Exact derivative of `externalPotential1D`:
`V₁'(x) = 30 π sin(2 π (x - 1/2))`. -/
theorem hasDerivAt_externalPotential1D (x : ℝ) :
    HasDerivAt externalPotential1D (30 * Real.pi * Real.sin (2 * Real.pi * (x - 1 / 2))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (y - 1 / 2)) (2 * Real.pi * 1) x :=
    ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * (y - 1 / 2)))
      (-Real.sin (2 * Real.pi * (x - 1 / 2)) * (2 * Real.pi * 1)) x :=
    (Real.hasDerivAt_cos _).comp x hlin
  rw [show externalPotential1D = fun y : ℝ ↦ -15 * Real.cos (2 * Real.pi * (y - 1 / 2)) from
    funext externalPotential1D_def]
  have hval : (-15 : ℝ) * (-Real.sin (2 * Real.pi * (x - 1 / 2)) * (2 * Real.pi * 1)) =
      30 * Real.pi * Real.sin (2 * Real.pi * (x - 1 / 2)) := by ring
  rw [← hval]
  exact hcos.const_mul (-15 : ℝ)

/-- `1`-periodicity of `externalPotential1D`. -/
theorem externalPotential1D_add_one (x : ℝ) :
    externalPotential1D (x + 1) = externalPotential1D x := by
  rw [externalPotential1D_def, externalPotential1D_def,
    show 2 * Real.pi * (x + 1 - 1 / 2) = 2 * Real.pi * (x - 1 / 2) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- Global lower bound `-15 ≤ externalPotential1D x`. -/
theorem externalPotential1D_ge (x : ℝ) : -15 ≤ externalPotential1D x := by
  rw [externalPotential1D_def]; linarith [Real.cos_le_one (2 * Real.pi * (x - 1 / 2))]

/-- Minimum value of `externalPotential1D` attained at `x = 1/2`: `V₁(1/2) = -15`. -/
@[simp]
theorem externalPotential1D_half : externalPotential1D (2⁻¹) = -15 := by
  rw [externalPotential1D_def]; simp

/-- Periodic 1D geodesic distance `min |z - z'| (1 - |z - z'|)` on `[0, 1]`. -/
def periodicDist1D (z z' : ℝ) : ℝ := min |z - z'| (1 - |z - z'|)

lemma periodicDist1D_def (z z' : ℝ) : periodicDist1D z z' = min |z - z'| (1 - |z - z'|) := by rfl

/-- Zero self-distance for `periodicDist1D`. -/
@[simp]
theorem periodicDist1D_self (z : ℝ) : periodicDist1D z z = 0 := by
  rw [periodicDist1D_def, sub_self, abs_zero, sub_zero, min_eq_left zero_le_one]

/-- Symmetry of `periodicDist1D`. -/
theorem periodicDist1D_symm (z z' : ℝ) : periodicDist1D z z' = periodicDist1D z' z := by
  rw [periodicDist1D_def, periodicDist1D_def, abs_sub_comm]

/-- Nonnegativity of `periodicDist1D` on `[0, 1] × [0, 1]`. -/
theorem periodicDist1D_nonneg {z z' : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hz' : z' ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ periodicDist1D z z' := by
  rw [periodicDist1D_def]
  have habs : |z - z'| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1, hz'.2], by linarith [hz.2, hz'.1]⟩
  exact le_min (abs_nonneg _) (by linarith)

/-- Sharp upper bound `periodicDist1D z z' ≤ 1 / 2` for all `z, z' : ℝ`. -/
theorem periodicDist1D_le_half (z z' : ℝ) : periodicDist1D z z' ≤ 1 / 2 := by
  rw [periodicDist1D_def]
  rcases le_total |z - z'| (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- 1D regularized pairwise interaction potential `V₂(x) = -6 / (x² + 1/100)`. -/
noncomputable def pairwisePotential1D (x : ℝ) : ℝ := -6 / (x ^ 2 + 1 / 100)

lemma pairwisePotential1D_def (x : ℝ) : pairwisePotential1D x = -6 / (x ^ 2 + 1 / 100) := by rfl

/-- Exact derivative of `pairwisePotential1D`:
`V₂'(x) = 12 x / (x² + 1/100)²`. -/
theorem hasDerivAt_pairwisePotential1D (x : ℝ) :
    HasDerivAt pairwisePotential1D (12 * x / (x ^ 2 + 1 / 100) ^ 2) x := by
  have hden_pos : 0 < x ^ 2 + 1 / 100 := by positivity
  have hden : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1 / 100) ((2 : ℕ) * x ^ (2 - 1)) x :=
    (hasDerivAt_pow 2 x).add_const (1 / 100 : ℝ)
  have hq := (hasDerivAt_const x (-6 : ℝ)).div hden hden_pos.ne'
  rw [show pairwisePotential1D = fun y : ℝ ↦ (-6 : ℝ) / (y ^ 2 + 1 / 100) from
    funext pairwisePotential1D_def]
  have hval : (0 * (x ^ 2 + 1 / 100) - (-6) * ((2 : ℕ) * x ^ (2 - 1))) /
      (x ^ 2 + 1 / 100) ^ 2 = 12 * x / (x ^ 2 + 1 / 100) ^ 2 := by norm_num; ring
  rw [← hval]
  exact hq

/-- Evenness of `pairwisePotential1D`: `V₂(-x) = V₂(x)`. -/
@[simp]
theorem pairwisePotential1D_neg (x : ℝ) : pairwisePotential1D (-x) = pairwisePotential1D x := by
  rw [pairwisePotential1D_def, pairwisePotential1D_def, neg_sq]

/-- Global lower bound `-600 ≤ pairwisePotential1D x`. -/
theorem pairwisePotential1D_ge (x : ℝ) : -600 ≤ pairwisePotential1D x := by
  rw [pairwisePotential1D_def, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

/-- Strict negativity of `pairwisePotential1D`: `V₂(x) < 0` for all `x : ℝ`. -/
theorem pairwisePotential1D_lt_zero (x : ℝ) : pairwisePotential1D x < 0 := by
  rw [pairwisePotential1D_def]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- Explicit derivative `V₁'(x) = 30 π sin(2 π (x - 1/2))` of `externalPotential1D`. -/
noncomputable def externalPotential1DDeriv (x : ℝ) : ℝ :=
  30 * Real.pi * Real.sin (2 * Real.pi * (x - 1 / 2))

lemma externalPotential1DDeriv_def (x : ℝ) :
    externalPotential1DDeriv x = 30 * Real.pi * Real.sin (2 * Real.pi * (x - 1 / 2)) := by rfl

/-- Signed periodic displacement on `(-1, 1)` wrapping into `[-1/2, 1/2]`. -/
noncomputable def periodicWrap1D (x : ℝ) : ℝ :=
  if 1 / 2 < x then x - 1 else if x < -(1 / 2) then x + 1 else x

lemma periodicWrap1D_def (x : ℝ) :
    periodicWrap1D x = if 1 / 2 < x then x - 1 else if x < -(1 / 2) then x + 1 else x := by rfl

/-- On `[0, 1] × [0, 1]`, `|periodicWrap1D (z - z')|` equals `periodicDist1D z z'`. -/
theorem abs_periodicWrap1D_eq_periodicDist1D {z z' : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hz' : z' ∈ Set.Icc (0 : ℝ) 1) :
    |periodicWrap1D (z - z')| = periodicDist1D z z' := by
  rw [periodicWrap1D_def, periodicDist1D_def]
  have hlo : -1 ≤ z - z' := by linarith [hz.1, hz'.2]
  have hhi : z - z' ≤ 1 := by linarith [hz.2, hz'.1]
  split_ifs with h1 h2
  · have ha : |z - z'| = z - z' := abs_of_pos (by linarith)
    rw [abs_of_nonpos (by linarith), ha, min_eq_right (by linarith)]; ring
  · have ha : |z - z'| = -(z - z') := abs_of_neg (by linarith)
    rw [abs_of_nonneg (by linarith), ha, min_eq_right (by linarith)]; ring
  · have habs : |z - z'| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [min_eq_left (by linarith)]

/-- Two-body 1D periodic pairwise potential `V₂(periodicDist1D z z')` on `[0, 1]`. -/
noncomputable def pairwisePotential1DPeriodic (z z' : ℝ) : ℝ :=
  pairwisePotential1D (periodicDist1D z z')

lemma pairwisePotential1DPeriodic_def (z z' : ℝ) :
    pairwisePotential1DPeriodic z z' = pairwisePotential1D (periodicDist1D z z') := by rfl

/-- Symmetry of `pairwisePotential1DPeriodic`. -/
theorem pairwisePotential1DPeriodic_symm (z z' : ℝ) :
    pairwisePotential1DPeriodic z z' = pairwisePotential1DPeriodic z' z := by
  rw [pairwisePotential1DPeriodic_def, pairwisePotential1DPeriodic_def, periodicDist1D_symm]

/-- On `[0, 1] × [0, 1]`, `pairwisePotential1DPeriodic z z'` equals
`pairwisePotential1D (periodicWrap1D (z - z'))`. -/
theorem pairwisePotential1DPeriodic_eq_wrap {z z' : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hz' : z' ∈ Set.Icc (0 : ℝ) 1) :
    pairwisePotential1DPeriodic z z' = pairwisePotential1D (periodicWrap1D (z - z')) := by
  rw [pairwisePotential1DPeriodic_def, pairwisePotential1D_def, pairwisePotential1D_def,
    ← abs_periodicWrap1D_eq_periodicDist1D hz hz', sq_abs]

/-- Derivative kernel `V₂'(periodicWrap1D x)` for the 1D periodic pairwise interaction potential,
evaluated directly on cell-center differences `x_j - x_i ∈ (-1, 1)` in `potentialCellFlux1D`. -/
noncomputable def pairwisePotential1DPeriodicDeriv (x : ℝ) : ℝ :=
  12 * periodicWrap1D x / (periodicWrap1D x ^ 2 + 1 / 100) ^ 2

lemma pairwisePotential1DPeriodicDeriv_def (x : ℝ) :
    pairwisePotential1DPeriodicDeriv x =
      12 * periodicWrap1D x / (periodicWrap1D x ^ 2 + 1 / 100) ^ 2 := by rfl

private lemma hasDerivAt_pairwisePotential1D_shift (c z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ pairwisePotential1D (w + c))
      (12 * (z + c) / ((z + c) ^ 2 + 1 / 100) ^ 2) z := by
  have hden_pos : 0 < (z + c) ^ 2 + 1 / 100 := by positivity
  have hlin : HasDerivAt (fun w : ℝ ↦ w + c) 1 z := (hasDerivAt_id z).add_const c
  have hsq : HasDerivAt (fun w : ℝ ↦ (w + c) ^ 2) ((2 : ℕ) * (z + c) ^ (2 - 1) * 1) z :=
    hlin.pow 2
  have hden : HasDerivAt (fun w : ℝ ↦ (w + c) ^ 2 + 1 / 100)
      ((2 : ℕ) * (z + c) ^ (2 - 1) * 1) z := hsq.add_const (1 / 100 : ℝ)
  have hq := (hasDerivAt_const z (-6 : ℝ)).div hden hden_pos.ne'
  rw [show (fun w : ℝ ↦ pairwisePotential1D (w + c)) =
      fun w : ℝ ↦ (-6 : ℝ) / ((w + c) ^ 2 + 1 / 100) from
    funext fun w ↦ pairwisePotential1D_def (w + c)]
  have hval : (0 * ((z + c) ^ 2 + 1 / 100) - (-6) * ((2 : ℕ) * (z + c) ^ (2 - 1) * 1)) /
      ((z + c) ^ 2 + 1 / 100) ^ 2 = 12 * (z + c) / ((z + c) ^ 2 + 1 / 100) ^ 2 := by
    norm_num; ring
  rw [← hval]
  exact hq

/-- Exact derivative of `z ↦ pairwisePotential1DPeriodic z z'` off the periodic cut locus
`|z - z'| = 1 / 2`, matching `pairwisePotential1DPeriodicDeriv (z - z')` (and in particular on all
interior pairs in `[0, 1] × [0, 1]` away from `|z - z'| = 1 / 2`). -/
theorem hasDerivAt_pairwisePotential1DPeriodic {z z' : ℝ} (hcut : |z - z'| ≠ 1 / 2) :
    HasDerivAt (fun w ↦ pairwisePotential1DPeriodic w z')
      (pairwisePotential1DPeriodicDeriv (z - z')) z := by
  rcases lt_or_gt_of_ne hcut with hlt | hgt
  · have hopen : IsOpen {w : ℝ | |w - z'| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : (fun w ↦ pairwisePotential1DPeriodic w z') =ᶠ[nhds z]
        fun w ↦ pairwisePotential1D (w + (-z')) := by
      filter_upwards [hopen.mem_nhds hlt] with w hw
      have hmin : periodicDist1D w z' = |w - z'| := by
        rw [periodicDist1D_def, min_eq_left (by linarith)]
      rw [pairwisePotential1DPeriodic_def, hmin, pairwisePotential1D_def, pairwisePotential1D_def,
        sq_abs, show w + -z' = w - z' by ring]
    have hwrap : periodicWrap1D (z - z') = z - z' := by
      have habs := abs_lt.mp hlt
      rw [periodicWrap1D_def]
      split_ifs <;> linarith
    have hd : HasDerivAt (fun w ↦ pairwisePotential1D (w + (-z')))
        (pairwisePotential1DPeriodicDeriv (z - z')) z := by
      rw [pairwisePotential1DPeriodicDeriv_def, hwrap]
      simpa [sub_eq_add_neg] using hasDerivAt_pairwisePotential1D_shift (-z') z
    exact hd.congr_of_eventuallyEq hev
  · rcases le_or_gt 0 (z - z') with hpos | hneg
    · have hz_gt : 1 / 2 < z - z' := by rwa [abs_of_nonneg hpos] at hgt
      have hopen : IsOpen {w : ℝ | 1 / 2 < w - z'} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const)
      have hev : (fun w ↦ pairwisePotential1DPeriodic w z') =ᶠ[nhds z]
          fun w ↦ pairwisePotential1D (w + (-z' - 1)) := by
        filter_upwards [hopen.mem_nhds hz_gt] with w hw
        have hmin : periodicDist1D w z' = 1 - (w - z') := by
          rw [periodicDist1D_def, abs_of_pos (by linarith), min_eq_right (by linarith)]
        rw [pairwisePotential1DPeriodic_def, hmin, pairwisePotential1D_def, pairwisePotential1D_def,
          show (1 - (w - z')) ^ 2 = (w + (-z' - 1)) ^ 2 by ring]
      have hwrap : periodicWrap1D (z - z') = z - z' - 1 := by
        simp only [periodicWrap1D_def, hz_gt, ↓reduceIte]
      have hd : HasDerivAt (fun w ↦ pairwisePotential1D (w + (-z' - 1)))
          (pairwisePotential1DPeriodicDeriv (z - z')) z := by
        rw [pairwisePotential1DPeriodicDeriv_def, hwrap,
          show z - z' - 1 = z + (-z' - 1) by ring]
        exact hasDerivAt_pairwisePotential1D_shift (-z' - 1) z
      exact hd.congr_of_eventuallyEq hev
    · have hz_lt : z - z' < -(1 / 2) := by
        have h' := hgt; rw [abs_of_neg hneg] at h'; linarith
      have hopen : IsOpen {w : ℝ | w - z' < -(1 / 2)} :=
        isOpen_lt (continuous_id.sub continuous_const) continuous_const
      have hev : (fun w ↦ pairwisePotential1DPeriodic w z') =ᶠ[nhds z]
          fun w ↦ pairwisePotential1D (w + (-z' + 1)) := by
        filter_upwards [hopen.mem_nhds hz_lt] with w hw
        have hmin : periodicDist1D w z' = 1 + (w - z') := by
          rw [periodicDist1D_def, abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
        rw [pairwisePotential1DPeriodic_def, hmin, pairwisePotential1D_def, pairwisePotential1D_def,
          show (1 + (w - z')) ^ 2 = (w + (-z' + 1)) ^ 2 by ring]
      have hwrap : periodicWrap1D (z - z') = z - z' + 1 := by
        rw [periodicWrap1D_def]
        split_ifs <;> linarith
      have hd : HasDerivAt (fun w ↦ pairwisePotential1D (w + (-z' + 1)))
          (pairwisePotential1DPeriodicDeriv (z - z')) z := by
        rw [pairwisePotential1DPeriodicDeriv_def, hwrap,
          show z - z' + 1 = z + (-z' + 1) by ring]
        exact hasDerivAt_pairwisePotential1D_shift (-z' + 1) z
      exact hd.congr_of_eventuallyEq hev

/-- Exact total-mass conservation of the 1D Dean–Kawasaki drift under the explicit confining
potential `externalPotential1DDeriv` and periodic pairwise interaction kernel
`pairwisePotential1DPeriodicDeriv`. -/
theorem sum_dkDrift1D_exp1D (m : ℕ) [NeZero m] (β : ℝ) (ρ : ZMod m → ℝ) :
    ∑ j : ZMod m,
      dkDrift1D m β externalPotential1DDeriv pairwisePotential1DPeriodicDeriv ρ j = 0 :=
  sum_dkDrift1D m β externalPotential1DDeriv pairwisePotential1DPeriodicDeriv ρ

end Potentials1D

/-! ### 8. Concrete Nontrivial Witnesses on `ZMod 4` -/

section Witnesses1D

/-- Concrete `ZMod 4` witness: the uniform cell-average state `ρ ≡ 1` has cell mass in
`Convexity.openSimplex (ZMod 4)` and is an exact fixed point of the noiseless zero-potential
Euler–Maruyama step. -/
theorem uniform_four_witness :
    cellMass1D 4 (fun _ : ZMod 4 ↦ (1 : ℝ)) ∈ Convexity.openSimplex (ZMod 4) ∧
      eulerMaruyamaStep1D 4 1 10 (meshSize1D 4 * 10) (1 / 100) 0 0
        (fun _ : ZMod 4 ↦ (1 : ℝ)) 0 = fun _ ↦ 1 := by
  refine ⟨cellMass1D_mem_openSimplex 4 (fun _ ↦ zero_lt_one) (by simp), ?_⟩
  symm
  rw [eulerMaruyamaStep1D_def, ← eq_eulerMaruyamaStepRaw1D_iff 4 (by norm_num) (by norm_num)]
  intro j
  have hcl : clamp5 0 = 0 := (clamp5_eq_self_iff 0).mpr ⟨by norm_num, by norm_num⟩
  simp only [potentialInterfaceFlux1D_zero, Pi.zero_apply, sub_self, mul_zero,
    stochFlux1D_apply, Function.comp_apply, hcl]
  ring

/-- Concrete `ZMod 4` witness: a strictly positive non-uniform density profile summing to `4`
maps into `Convexity.openSimplex (ZMod 4)` and retains both strict positivity and total mass `4`
under a noiseless zero-potential semi-implicit diffusion step. -/
theorem nonuniform_four_witness :
    let ρ₀ : ZMod 4 → ℝ := fun j ↦
      if j.val = 0 then 2 else if j.val = 1 then 1 / 2 else if j.val = 2 then 1 else 1 / 2
    cellMass1D 4 ρ₀ ∈ Convexity.openSimplex (ZMod 4) ∧
      cellMass1D 4 (eulerMaruyamaStep1D 4 1 10 (meshSize1D 4 * 10) (1 / 100) 0 0 ρ₀ 0) ∈
        Convexity.openSimplex (ZMod 4) := by
  let ρ₀ : ZMod 4 → ℝ := fun j ↦
    if j.val = 0 then 2 else if j.val = 1 then 1 / 2 else if j.val = 2 then 1 else 1 / 2
  have hpos : ∀ j : ZMod 4, 0 < ρ₀ j := fun j ↦ by
    fin_cases j <;> simp only [ρ₀, ZMod.val] <;> norm_num
  have hsum : ∑ j : ZMod 4, ρ₀ j = (4 : ℝ) := by
    change ∑ j : Fin 4, ρ₀ j = 4
    rw [Fin.sum_univ_four]
    simp only [ZMod.val]
    norm_num
  refine ⟨cellMass1D_mem_openSimplex 4 hpos hsum,
    cellMass1D_mem_openSimplex 4
      (eulerMaruyamaStep1D_zero_potential_zero_noise_pos 4 (by norm_num) (by norm_num) 10
        (meshSize1D 4 * 10) hpos) ?_⟩
  rw [sum_eulerMaruyamaStep1D 4 (by norm_num) (by norm_num)]
  exact hsum

/-- Negative and positive sign witnesses on `ZMod 4`: the modified arithmetic mean vanishes on an
interface adjacent to a zero-density cell (`ρ 0 = 0`), while remaining strictly positive on
strictly positive interfaces, and `cellMass1D 4 ρ` lies outside `Convexity.openSimplex (ZMod 4)`. -/
theorem modArithMean1D_four_sign_witness :
    let ρ : ZMod 4 → ℝ := fun j ↦ if j = 0 then 0 else 1
    modArithMean1D (meshSize1D 4) ρ 0 = 0 ∧
      0 < modArithMean1D (meshSize1D 4) ρ 1 ∧
      cellMass1D 4 ρ ∉ Convexity.openSimplex (ZMod 4) := by
  let ρ : ZMod 4 → ℝ := fun j ↦ if j = 0 then 0 else 1
  have hα : 0 < meshSize1D 4 := meshSize1D_pos 4
  have h1 : (1 : ZMod 4) ≠ 0 := by decide
  have h2 : (1 + 1 : ZMod 4) ≠ 0 := by decide
  refine ⟨(modArithMean1D_eq_zero_iff hα ρ 0).mpr (Or.inl (by simp [ρ])),
    (modArithMean1D_pos_iff hα ρ 1).mpr ⟨by simp [ρ, h1], by simp [ρ, h2]⟩, fun hmem ↦ ?_⟩
  have h0pos := (Convexity.mem_openSimplex_iff.mp hmem).1 0
  simp only [cellMass1D_apply, ↓reduceIte, mul_zero, lt_self_iff_false] at h0pos

/-- Concrete `ZMod 4` witness on a non-uniform profile `ρ` (`ρ 0 = 2`, `ρ 1 = 1/2`, `ρ 2 = 1`,
`ρ 3 = 1/2`): demonstrates nontrivial unequal-density Roe speed and left- and right-upwind flux
selection across `0 → 1`, together with exact drift and Euler–Maruyama mass conservation under
the Section 4.2 potentials `externalPotential1DDeriv` and `pairwisePotential1DPeriodicDeriv`. -/
theorem exp1D_potential_and_roe_witness :
    let ρ : ZMod 4 → ℝ := fun j ↦
      if j.val = 0 then 2 else if j.val = 1 then 1 / 2 else if j.val = 2 then 1 else 1 / 2
    roeSpeed1D 4 (fun _ ↦ -1) 0 ρ 0 = -1 ∧
      potentialInterfaceFlux1D 4 (fun _ ↦ -1) 0 ρ 0 =
        potentialCellFlux1D 4 (fun _ ↦ -1) 0 ρ 0 ∧
      roeSpeed1D 4 (fun _ ↦ 1) 0 ρ 0 = 1 ∧
      potentialInterfaceFlux1D 4 (fun _ ↦ 1) 0 ρ 0 =
        potentialCellFlux1D 4 (fun _ ↦ 1) 0 ρ 1 ∧
      ∑ j : ZMod 4,
        dkDrift1D 4 (1 / 20) externalPotential1DDeriv pairwisePotential1DPeriodicDeriv ρ j = 0 ∧
      ∑ j : ZMod 4,
        eulerMaruyamaStep1D 4 (1 / 20) 1000 (meshSize1D 4 * 1000) (1 / 5000)
          externalPotential1DDeriv pairwisePotential1DPeriodicDeriv ρ 0 j = 4 := by
  intro ρ
  have hval1 : (1 : ZMod 4).val = 1 := by decide
  have hρ0 : ρ 0 = 2 := by simp [ρ]
  have hρ1 : ρ 1 = 1 / 2 := by simp only [ρ, hval1]; norm_num
  have hne : ρ (0 + 1) ≠ ρ 0 := by rw [zero_add, hρ1, hρ0]; norm_num
  have hfneg0 : potentialCellFlux1D 4 (fun _ ↦ -1) 0 ρ 0 = -2 := by
    simp [potentialCellFlux1D_apply, hρ0]
  have hfneg1 : potentialCellFlux1D 4 (fun _ ↦ -1) 0 ρ 1 = -(1 / 2) := by
    simp [potentialCellFlux1D_apply, hρ1]
  have hfpos0 : potentialCellFlux1D 4 (fun _ ↦ 1) 0 ρ 0 = 2 := by
    simp [potentialCellFlux1D_apply, hρ0]
  have hfpos1 : potentialCellFlux1D 4 (fun _ ↦ 1) 0 ρ 1 = 1 / 2 := by
    simp [potentialCellFlux1D_apply, hρ1]
  have hspeed_neg : roeSpeed1D 4 (fun _ ↦ -1) 0 ρ 0 = -1 := by
    rw [roeSpeed1D_apply, zero_add, hfneg1, hfneg0, hρ1, hρ0]; norm_num
  have hspeed_pos : roeSpeed1D 4 (fun _ ↦ 1) 0 ρ 0 = 1 := by
    rw [roeSpeed1D_apply, zero_add, hfpos1, hfpos0, hρ1, hρ0]; norm_num
  have hsum : ∑ j : ZMod 4, ρ j = 4 := by
    change ∑ j : Fin 4, ρ j = 4
    rw [Fin.sum_univ_four]
    simp only [ZMod.val]
    norm_num
  refine ⟨hspeed_neg, ?_, hspeed_pos, ?_, sum_dkDrift1D_exp1D 4 (1 / 20) ρ, ?_⟩
  · exact potentialInterfaceFlux1D_eq_left_of_neg 4 (fun _ ↦ -1) 0
      (by rw [zero_add, hfneg1, hfneg0, hρ1, hρ0]; norm_num)
  · exact potentialInterfaceFlux1D_eq_right_of_nonneg 4 (fun _ ↦ 1) 0 hne
      (by rw [zero_add, hfpos1, hfpos0, hρ1, hρ0]; norm_num)
  · rw [sum_eulerMaruyamaStep1D 4 (by norm_num) (by norm_num), hsum]

end Witnesses1D

end Papers.arxiv_2503_22816
