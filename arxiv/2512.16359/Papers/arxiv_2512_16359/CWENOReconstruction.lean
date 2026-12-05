module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amelie Porfetye, Zhuyan Tang, Shaoshuai
   Chu, Christiane Helzel, Mária Lukáčová-Medvid’ová, "New Fully Discrete Active Flux Methods
   with Truly Multi-Dimensional Evolution Operators and WENO Reconstruction", arXiv:2512.16359,
   https://arxiv.org/abs/2512.16359v1, DOI: https://doi.org/10.1007/s10915-026-03446-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Calculus.CubicTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Third-Order 2D CWENO Reconstruction and Linear Spectral Stability Condition

Formalization of Section 5 (`\label{sec:CWENO}`, Table 9) and the discrete spectral stability
criterion of Section 4.1 of Porfetye, Tang, Chu, Helzel, and
Lukáčová-Medvid'ová (`arXiv:2512.16359v1`):

1. **Modal Basis and Cell-Average Conservation**:
   - The six bivariate modal basis functions `cwenoBasis` $N_0, \dots, N_5$ on reference
     coordinates $(\xi, \eta) \in [-1, 1]^2$ (Table 9), proof that $N_1, \dots, N_5$ have zero
     cell average (`refCellAvg_cwenoBasis_pos`), and exact cell-average conservation
     `refCellAvg_cwenoReconPoly` ($C_0 = Q_{i,j}$).
2. **Smoothness Indicators, Nonlinear Weights, and Optimal Linear-Weight Recovery**:
   - Central stencil coefficients `cwenoCentralCoeffs`, directional one-sided first differences
     `cwenoDirDiffA` and `cwenoDirDiffB`, scaled averages `cwenoScaledAvgA` and `cwenoScaledAvgB`,
     smoothness indicators `cwenoSmoothness`, linear weights `cwenoLinearWeight`, nonlinear
     weights `cwenoWeight`, and reconstructed polynomial `cwenoReconPoly`.
   - Nonnegativity of smoothness indicators, positivity, bounds in $[0, 1]$, and partition of
     unity (`cwenoWeight_pos`, `cwenoWeight_nonneg`, `cwenoWeight_le_one`,
     `sum_cwenoWeight_eq_one`), exact recovery of central coefficients when all smoothness
     indicators coincide (`cwenoReconCoeffs_of_eq_smoothness`), exact modal coefficient difference
     identities (`cwenoReconCoeffs_sub_central`), constant reproduction (`cwenoReconPoly_const`),
     and an explicit algebraic bridge (`cwenoReconPoly_eq_cwenoCentral`) to
     `NumericalAnalysis.FiniteVolume.cwenoCentral`.
3. **Exact Polynomial Reproduction and Third-Order Local Accuracy ($O(h^3)$)**:
   - `cwenoCentralPoly_exact_of_quadratic`: given the exact cell averages of any bivariate
     quadratic polynomial $P(x, y)$ over a uniform Cartesian mesh, the central modal reconstruction
     reproduces $P(x, y)$ pointwise everywhere on $\mathbb{R}^2$.
   - `cwenoReconPoly_exact_of_affine`: for any $\varepsilon > 0$ and $r \in \mathbb{N}$, the full
     nonlinear CWENO reconstruction reproduces any bivariate affine polynomial identically.
   - `exists_cwenoReconPoly_sub_exact_le`: on any $C^3$ function $f : \mathbb{R}^2 \to \mathbb{R}$,
     the nonlinear CWENO reconstruction achieves third-order local accuracy $O(h^3)$ uniformly
     across the reference cell $[-1, 1]^2$ (Section 5, lines 1255 and 1270).
4. **Discrete Linear Stability Criterion (Section 4.1)**:
   - `spectral_instability_of_eigenvalue_gt_one`: for $U^{n+1} = B U^n$, any eigenvalue $\mu$
     strictly outside the closed unit disk ($1 < \|\mu\|$) forces unbounded growth of $\|B^n v\|$.

## Main declarations

- Modal basis & cell averages: `cwenoBasis`, `refCellAvg`, `refCellAvg_cwenoBasis_zero`,
  `refCellAvg_cwenoBasis_pos`, `refCellAvg_modalPoly`.
- CWENO weights & reconstruction: `cwenoCentralCoeffs`, `cwenoDirDiffA`, `cwenoDirDiffB`,
  `cwenoScaledAvgA`, `cwenoScaledAvgB`, `cwenoSmoothness`, `cwenoLinearWeight`,
  `cwenoUnnormWeight`, `cwenoWeight`, `cwenoReconCoeffs`, `cwenoReconPoly`,
  `cwenoSmoothness_nonneg`, `cwenoWeight_pos`, `cwenoWeight_nonneg`, `cwenoWeight_le_one`,
  `sum_cwenoWeight_eq_one`, `cwenoReconCoeffs_of_eq_smoothness`,
  `cwenoReconCoeffs_sub_central`, `cwenoReconPoly_eq_cwenoCentral`,
  `refCellAvg_cwenoReconPoly`, `cwenoReconPoly_const`.
- Polynomial exactness & local accuracy: `cwenoCentralPoly_exact_of_quadratic`,
  `cwenoReconPoly_exact_of_affine`, `exists_cwenoReconPoly_sub_exact_le`.
- Spectral stability: `spectral_instability_of_eigenvalue_gt_one`.

## Source correspondence

- `Active_Flux.tex`:
  - `\label{sec:stability}` (lines 715–720): `spectral_instability_of_eigenvalue_gt_one`.
  - `\label{sec:CWENO}`, Table 9 `\label{recon}` (lines 1196–1271): `cwenoBasis`,
    `cwenoCentralCoeffs`, `cwenoDirDiffA`, `cwenoDirDiffB`, `cwenoScaledAvgA`, `cwenoScaledAvgB`,
    `cwenoSmoothness`, `cwenoLinearWeight`, `cwenoWeight`, `cwenoReconCoeffs`, `cwenoReconPoly`,
    `refCellAvg_cwenoReconPoly`, `cwenoCentralPoly_exact_of_quadratic`,
    `cwenoReconPoly_exact_of_affine`, `exists_cwenoReconPoly_sub_exact_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory NumericalAnalysis.FiniteVolume Set
open scoped Real

namespace Papers.arxiv_2512_16359

/-! ### 1. Reference Cell Modal Basis and Exact Zero-Mean Property -/

section ModalBasis

/-- The six bivariate modal basis functions $N_0, \dots, N_5$ on reference coordinates
$(\xi, \eta) \in [-1, 1]^2$ (Section 5, Table 9):
$N_0 = 1$, $N_1 = \frac{\xi}{2}$, $N_2 = \frac{\eta}{2}$,
$N_3 = \frac{\xi^2}{4} - \frac{1}{12}$, $N_4 = \frac{\eta^2}{4} - \frac{1}{12}$,
$N_5 = \frac{\xi\eta}{4}$. -/
def cwenoBasis (k : Fin 6) (z : ℝ × ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => z.1 / 2
  | 2 => z.2 / 2
  | 3 => z.1 ^ 2 / 4 - 1 / 12
  | 4 => z.2 ^ 2 / 4 - 1 / 12
  | 5 => (z.1 * z.2) / 4

/-- Normalized cell average $\frac{1}{4}\int_{-1}^1 \int_{-1}^1 g(\xi, \eta)\,d\eta\,d\xi$
over the reference cell $[-1, 1]^2$. -/
def refCellAvg (g : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, g (ξ, η)

theorem refCellAvg_def (g : ℝ × ℝ → ℝ) :
    refCellAvg g = (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, g (ξ, η) := rfl

private lemma integral_neg_one_one_one : (∫ _x in (-1 : ℝ)..1, (1 : ℝ)) = 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

private lemma integral_neg_one_one_id : (∫ x in (-1 : ℝ)..1, x) = 0 := by
  rw [integral_id]; norm_num

private lemma integral_neg_one_one_sq : (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3 := by
  rw [integral_pow]; norm_num

/-- The constant basis function $N_0 = 1$ has reference cell average $1$. -/
@[simp]
theorem refCellAvg_cwenoBasis_zero : refCellAvg (cwenoBasis 0) = 1 := by
  simp only [refCellAvg_def, cwenoBasis, integral_neg_one_one_one]
  norm_num

/-- **Zero-mean property of higher-order modes (Section 5, line 1234)**: every basis function
$N_k$ with $k \in \{1, 2, 3, 4, 5\}$ has zero cell average over $[-1, 1]^2$. -/
theorem refCellAvg_cwenoBasis_pos {k : Fin 6} (hk : k ≠ 0) :
    refCellAvg (cwenoBasis k) = 0 := by
  fin_cases k
  · exact absurd rfl hk
  · simp only [refCellAvg_def, cwenoBasis, intervalIntegral.integral_const, smul_eq_mul,
      div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_neg_one_one_id]
    norm_num
  · simp only [refCellAvg_def, cwenoBasis, intervalIntegral.integral_div,
      integral_neg_one_one_id, zero_div, intervalIntegral.integral_zero, mul_zero]
  · simp only [refCellAvg_def, cwenoBasis]
    simp_rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
      intervalIntegral.integral_div, integral_neg_one_one_sq,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · simp only [refCellAvg_def, cwenoBasis]
    have hinner : (∫ η in (-1 : ℝ)..1, (η ^ 2 / 4 - 1 / 12)) = 0 := by
      rw [intervalIntegral.integral_sub
            (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
            (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
          intervalIntegral.integral_div, integral_neg_one_one_sq,
          intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    simp only [hinner, intervalIntegral.integral_zero, mul_zero]
  · simp only [refCellAvg_def, cwenoBasis]
    have hinner : ∀ ξ : ℝ, (∫ η in (-1 : ℝ)..1, (ξ * η) / 4) = 0 := fun ξ ↦ by
      simp_rw [div_eq_mul_inv, mul_comm (ξ * _) _, ← mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_neg_one_one_id, mul_zero]
    simp only [hinner, intervalIntegral.integral_zero, mul_zero]

/-- **Cell-average conservation for any modal expansion**: the reference cell average of
$\sum_{k=0}^5 C_k N_k(\xi, \eta)$ equals $C_0$. -/
theorem refCellAvg_modalPoly (C : Fin 6 → ℝ) :
    refCellAvg (fun z ↦ ∑ k : Fin 6, C k * cwenoBasis k z) = C 0 := by
  have hbasis_cont : ∀ k : Fin 6, Continuous (cwenoBasis k) := fun k ↦ by
    fin_cases k <;> (change Continuous (fun z : ℝ × ℝ ↦ _); dsimp only [cwenoBasis]; fun_prop)
  have hswap1 : ∀ ξ : ℝ, (∫ η in (-1 : ℝ)..1, ∑ k : Fin 6, C k * cwenoBasis k (ξ, η)) =
      ∑ k : Fin 6, C k * ∫ η in (-1 : ℝ)..1, cwenoBasis k (ξ, η) := fun ξ ↦ by
    rw [intervalIntegral.integral_finsetSum (f := fun k η ↦ C k * cwenoBasis k (ξ, η)) fun k _ ↦
      (continuous_const.mul ((hbasis_cont k).comp (by fun_prop))).intervalIntegrable (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul]
  have hcont_inner : ∀ k : Fin 6, Continuous fun ξ : ℝ ↦ ∫ η in (-1 : ℝ)..1, cwenoBasis k (ξ, η) :=
    fun k ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ξ η ↦ cwenoBasis k (ξ, η)) (hbasis_cont k) (-1) 1
  rw [refCellAvg_def]
  simp_rw [hswap1]
  rw [intervalIntegral.integral_finsetSum
    (f := fun k ξ ↦ C k * ∫ η in (-1 : ℝ)..1, cwenoBasis k (ξ, η)) fun k _ ↦
    (continuous_const.mul (hcont_inner k)).intervalIntegrable (-1) 1]
  simp_rw [intervalIntegral.integral_const_mul]
  have hterm : ∀ k : Fin 6,
      C k * (∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, cwenoBasis k (ξ, η)) =
        4 * (C k * refCellAvg (cwenoBasis k)) := fun k ↦ by rw [refCellAvg_def]; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_six, refCellAvg_cwenoBasis_zero,
    refCellAvg_cwenoBasis_pos (by decide : (1 : Fin 6) ≠ 0),
    refCellAvg_cwenoBasis_pos (by decide : (2 : Fin 6) ≠ 0),
    refCellAvg_cwenoBasis_pos (by decide : (3 : Fin 6) ≠ 0),
    refCellAvg_cwenoBasis_pos (by decide : (4 : Fin 6) ≠ 0),
    refCellAvg_cwenoBasis_pos (by decide : (5 : Fin 6) ≠ 0)]
  ring

end ModalBasis

/-! ### 2. Nonlinear CWENO Weights, Smoothness Indicators, and Reconstruction -/

section CWENODefsAndWeights

/-- Auxiliary central quadratic coefficients $c_0, \dots, c_5$ computed from the $3 \times 3$
cell-average stencil around cell `(i, j)` (Section 5, lines 1236–1242). -/
def cwenoCentralCoeffs (Q : ℤ → ℤ → ℝ) (i j : ℤ) (k : Fin 6) : ℝ :=
  match k with
  | 0 => Q i j
  | 1 => (1 / 2 : ℝ) * (Q (i + 1) j - Q (i - 1) j)
  | 2 => (1 / 2 : ℝ) * (Q i (j + 1) - Q i (j - 1))
  | 3 => (1 / 2 : ℝ) * (Q (i + 1) j + Q (i - 1) j) - Q i j
  | 4 => (1 / 2 : ℝ) * (Q i (j + 1) + Q i (j - 1)) - Q i j
  | 5 => (1 / 4 : ℝ) *
      (Q (i + 1) (j + 1) - Q (i + 1) (j - 1) - Q (i - 1) (j + 1) + Q (i - 1) (j - 1))

/-- One-sided $x$-differences $a_1, a_2, a_3, a_4$ associated with the four directional
substencils (east–north, west–north, west–south, east–south; Section 5, line 1246). -/
def cwenoDirDiffA (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 4) : ℝ :=
  match m with
  | 0 => Q (i + 1) j - Q i j
  | 1 => Q i j - Q (i - 1) j
  | 2 => Q i j - Q (i - 1) j
  | 3 => Q (i + 1) j - Q i j

/-- One-sided $y$-differences $b_1, b_2, b_3, b_4$ associated with the four directional
substencils (east–north, west–north, west–south, east–south; Section 5, line 1247). -/
def cwenoDirDiffB (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 4) : ℝ :=
  match m with
  | 0 => Q i (j + 1) - Q i j
  | 1 => Q i (j + 1) - Q i j
  | 2 => Q i j - Q i (j - 1)
  | 3 => Q i j - Q i (j - 1)

/-- Scaled average $S_a = \frac{1}{8}\sum_{m=1}^4 a_m$ (Section 5, line 1252). -/
def cwenoScaledAvgA (Q : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 8 : ℝ) * ∑ m : Fin 4, cwenoDirDiffA Q i j m

/-- Scaled average $S_b = \frac{1}{8}\sum_{m=1}^4 b_m$ (Section 5, line 1253). -/
def cwenoScaledAvgB (Q : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 8 : ℝ) * ∑ m : Fin 4, cwenoDirDiffB Q i j m

/-- Smoothness indicators $\beta_0, \beta_1, \beta_2, \beta_3, \beta_4$ (Section 5,
lines 1263–1269). -/
def cwenoSmoothness (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 5) : ℝ :=
  match m with
  | 0 =>
      let c := cwenoCentralCoeffs Q i j
      let sa := cwenoScaledAvgA Q i j
      let sb := cwenoScaledAvgB Q i j
      4 * (c 1 - sa) ^ 2 + 4 * (c 2 - sb) ^ 2 +
        (5 / 3 : ℝ) * (c 3 ^ 2 + c 4 ^ 2) + (4 / 3 : ℝ) * c 5 ^ 2
  | ⟨1, _⟩ => (cwenoDirDiffA Q i j 0) ^ 2 + (cwenoDirDiffB Q i j 0) ^ 2
  | ⟨2, _⟩ => (cwenoDirDiffA Q i j 1) ^ 2 + (cwenoDirDiffB Q i j 1) ^ 2
  | ⟨3, _⟩ => (cwenoDirDiffA Q i j 2) ^ 2 + (cwenoDirDiffB Q i j 2) ^ 2
  | ⟨4, _⟩ => (cwenoDirDiffA Q i j 3) ^ 2 + (cwenoDirDiffB Q i j 3) ^ 2

/-- Optimal linear CWENO weights $\gamma_0 = \frac{1}{2}$ and
$\gamma_1 = \gamma_2 = \gamma_3 = \gamma_4 = \frac{1}{8}$ (Section 5, line 1259). -/
def cwenoLinearWeight (m : Fin 5) : ℝ :=
  match m with
  | 0 => 1 / 2
  | _ => 1 / 8

/-- Unnormalized nonlinear CWENO weight $\tilde{\omega}_m = \gamma_m / (\varepsilon + \beta_m)^r$
(Section 5, line 1257). -/
def cwenoUnnormWeight (ε : ℝ) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 5) : ℝ :=
  cwenoLinearWeight m / (ε + cwenoSmoothness Q i j m) ^ r

/-- Normalized nonlinear CWENO weight $\omega_m = \tilde{\omega}_m / \sum_{s=0}^4 \tilde{\omega}_s$
(Section 5, line 1257). -/
def cwenoWeight (ε : ℝ) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 5) : ℝ :=
  cwenoUnnormWeight ε r Q i j m / ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s

/-- Nonlinearly blended modal coefficients $C_0, \dots, C_5$ (Section 5, Table 9). -/
def cwenoReconCoeffs (ε : ℝ) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) (k : Fin 6) : ℝ :=
  let ω := cwenoWeight ε r Q i j
  let c := cwenoCentralCoeffs Q i j
  let sa := cwenoScaledAvgA Q i j
  let sb := cwenoScaledAvgB Q i j
  match k with
  | 0 => Q i j
  | 1 => 2 * ω 0 * (c 1 - sa) + ∑ m : Fin 4, ω m.succ * cwenoDirDiffA Q i j m
  | 2 => 2 * ω 0 * (c 2 - sb) + ∑ m : Fin 4, ω m.succ * cwenoDirDiffB Q i j m
  | 3 => 2 * ω 0 * c 3
  | 4 => 2 * ω 0 * c 4
  | 5 => 2 * ω 0 * c 5

/-- Reconstructed local quadratic polynomial $q_{i,j}(\xi, \eta) = \sum_{k=0}^5 C_k N_k(\xi, \eta)$
on reference cell $[-1, 1]^2$ (Section 5, Equation (4) with $m = 5$ and Table 9). -/
def cwenoReconPoly (ε : ℝ) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) (z : ℝ × ℝ) : ℝ :=
  ∑ k : Fin 6, cwenoReconCoeffs ε r Q i j k * cwenoBasis k z

/-- The optimal linear CWENO weights sum to $1$. -/
@[simp]
theorem sum_cwenoLinearWeight : ∑ m : Fin 5, cwenoLinearWeight m = 1 := by
  rw [Fin.sum_univ_five]
  norm_num [cwenoLinearWeight]

/-- Every CWENO smoothness indicator $\beta_m$ is nonnegative. -/
theorem cwenoSmoothness_nonneg (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 5) :
    0 ≤ cwenoSmoothness Q i j m := by
  fin_cases m <;> dsimp [cwenoSmoothness] <;> positivity

/-- Every normalized nonlinear CWENO weight $\omega_m$ is strictly positive when $\varepsilon > 0$
(Section 5, line 1259). -/
theorem cwenoWeight_pos {ε : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 5) :
    0 < cwenoWeight ε r Q i j m := by
  have hlin : ∀ s : Fin 5, 0 < cwenoLinearWeight s := fun s ↦ by
    fin_cases s <;> norm_num [cwenoLinearWeight]
  have hunnorm : ∀ s : Fin 5, 0 < cwenoUnnormWeight ε r Q i j s := fun s ↦
    div_pos (hlin s) (pow_pos (by linarith [cwenoSmoothness_nonneg Q i j s]) r)
  have hsum : 0 < ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s :=
    Finset.sum_pos (fun s _ ↦ hunnorm s) Finset.univ_nonempty
  exact div_pos (hunnorm m) hsum

/-- Every normalized nonlinear CWENO weight $\omega_m$ is nonnegative when $\varepsilon > 0$. -/
theorem cwenoWeight_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 5) :
    0 ≤ cwenoWeight ε r Q i j m :=
  (cwenoWeight_pos hε r Q i j m).le

/-- **Partition of unity of nonlinear CWENO weights (Section 5, line 1259)**:
$\sum_{m=0}^4 \omega_m = 1$ whenever $\varepsilon > 0$. -/
theorem sum_cwenoWeight_eq_one {ε : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) :
    ∑ m : Fin 5, cwenoWeight ε r Q i j m = 1 := by
  have hlin : ∀ s : Fin 5, 0 < cwenoLinearWeight s := fun s ↦ by
    fin_cases s <;> norm_num [cwenoLinearWeight]
  have hunnorm : ∀ s : Fin 5, 0 < cwenoUnnormWeight ε r Q i j s := fun s ↦
    div_pos (hlin s) (pow_pos (by linarith [cwenoSmoothness_nonneg Q i j s]) r)
  have hsum : ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s ≠ 0 :=
    (Finset.sum_pos (fun s _ ↦ hunnorm s) Finset.univ_nonempty).ne'
  simp only [cwenoWeight, ← Finset.sum_div]
  exact div_self hsum

/-- Every normalized nonlinear CWENO weight $\omega_m$ is at most $1$ when $\varepsilon > 0$. -/
theorem cwenoWeight_le_one {ε : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) (m : Fin 5) :
    cwenoWeight ε r Q i j m ≤ 1 := by
  have hle := Finset.single_le_sum (f := cwenoWeight ε r Q i j)
    (fun s _ ↦ cwenoWeight_nonneg hε r Q i j s) (Finset.mem_univ m)
  linarith [sum_cwenoWeight_eq_one hε r Q i j]

/-- When all five smoothness indicators are equal, the nonlinear weights recover the optimal
linear weights $\gamma_m$ (for $\varepsilon > 0$). -/
theorem cwenoWeight_of_eq_smoothness {ε β₀ : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ)
    (hβ : ∀ m : Fin 5, cwenoSmoothness Q i j m = β₀) (m : Fin 5) :
    cwenoWeight ε r Q i j m = cwenoLinearWeight m := by
  have hβ0 : 0 ≤ β₀ := by rw [← hβ 0]; exact cwenoSmoothness_nonneg Q i j 0
  have hden : (ε + β₀) ^ r ≠ 0 := (pow_pos (by linarith) r).ne'
  simp only [cwenoWeight, cwenoUnnormWeight, hβ, ← Finset.sum_div, sum_cwenoLinearWeight, one_div]
  field_simp [hden]

/-- When all five smoothness indicators coincide, the CWENO modal coefficients recover the central
quadratic coefficients $c_k$ identically. -/
theorem cwenoReconCoeffs_of_eq_smoothness {ε β₀ : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ)
    (i j : ℤ) (hβ : ∀ m : Fin 5, cwenoSmoothness Q i j m = β₀) (k : Fin 6) :
    cwenoReconCoeffs ε r Q i j k = cwenoCentralCoeffs Q i j k := by
  have hω : ∀ m : Fin 5, cwenoWeight ε r Q i j m = cwenoLinearWeight m :=
    cwenoWeight_of_eq_smoothness hε r Q i j hβ
  have hlin0 : cwenoLinearWeight 0 = 1 / 2 := rfl
  have hlinS : ∀ m : Fin 4, cwenoLinearWeight m.succ = 1 / 8 := fun m ↦ by fin_cases m <;> rfl
  fin_cases k
  · simp [cwenoReconCoeffs, cwenoCentralCoeffs]
  · simp only [cwenoReconCoeffs, cwenoCentralCoeffs, hω, hlin0, hlinS, Fin.sum_univ_four,
      cwenoScaledAvgA]
    ring
  · simp only [cwenoReconCoeffs, cwenoCentralCoeffs, hω, hlin0, hlinS, Fin.sum_univ_four,
      cwenoScaledAvgB]
    ring
  · simp only [cwenoReconCoeffs, cwenoCentralCoeffs, hω, hlin0]; ring
  · simp only [cwenoReconCoeffs, cwenoCentralCoeffs, hω, hlin0]; ring
  · simp only [cwenoReconCoeffs, cwenoCentralCoeffs, hω, hlin0]; ring

/-- **Exact algebraic difference between nonlinear and central modal coefficients**: for
$\varepsilon > 0$, every deviation $C_k - c_k$ factors through a second-order central difference
($c_3$, $c_4$, or $c_5$) multiplied by a linear combination of the nonlinear weights $\omega_m$. -/
theorem cwenoReconCoeffs_sub_central {ε : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ)
    (i j : ℤ) (k : Fin 6) :
    let ω := cwenoWeight ε r Q i j
    let c := cwenoCentralCoeffs Q i j
    cwenoReconCoeffs ε r Q i j k - c k =
      match k with
      | 0 => 0
      | 1 => (ω 1 - ω 2 - ω 3 + ω 4) * c 3
      | 2 => (ω 1 + ω 2 - ω 3 - ω 4) * c 4
      | 3 => (2 * ω 0 - 1) * c 3
      | 4 => (2 * ω 0 - 1) * c 4
      | 5 => (2 * ω 0 - 1) * c 5 := by
  intro ω c
  have hsum := sum_cwenoWeight_eq_one hε r Q i j
  rw [Fin.sum_univ_five] at hsum
  have h01 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := rfl
  have h12 : (Fin.succ (1 : Fin 4) : Fin 5) = 2 := rfl
  have h23 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
  have h34 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
  fin_cases k
  · simp [cwenoReconCoeffs, c, cwenoCentralCoeffs]
  · simp only [cwenoReconCoeffs, Fin.sum_univ_four, h01, h12, h23, h34, c, ω,
      cwenoCentralCoeffs, cwenoDirDiffA, cwenoScaledAvgA]
    linear_combination ((1 / 2 : ℝ) * (Q (i + 1) j - Q (i - 1) j)) * hsum
  · simp only [cwenoReconCoeffs, Fin.sum_univ_four, h01, h12, h23, h34, c, ω,
      cwenoCentralCoeffs, cwenoDirDiffB, cwenoScaledAvgB]
    linear_combination ((1 / 2 : ℝ) * (Q i (j + 1) - Q i (j - 1))) * hsum
  · simp only [cwenoReconCoeffs, c, ω, cwenoCentralCoeffs]; ring
  · simp only [cwenoReconCoeffs, c, ω, cwenoCentralCoeffs]; ring
  · simp only [cwenoReconCoeffs, c, ω, cwenoCentralCoeffs]; ring

/-- **Exact bridge to `NumericalAnalysis.FiniteVolume.cwenoCentral`**: for any nonlinear weights
$\omega_0, \dots, \omega_4$ summing to $1$ ($\varepsilon > 0$), the CWENO polynomial of Table 9 is
the $\omega$-weighted convex combination of the central polynomial
`cwenoCentral cwenoLinearWeight pOpt pDir` and the four directional linear polynomials
$P_m(\xi, \eta) = Q_{i,j} + a_m \frac{\xi}{2} + b_m \frac{\eta}{2}$. -/
theorem cwenoReconPoly_eq_cwenoCentral {ε : ℝ} (hε : 0 < ε) (r : ℕ) (Q : ℤ → ℤ → ℝ)
    (i j : ℤ) (z : ℝ × ℝ) :
    let pOpt : ℝ := ∑ k : Fin 6, cwenoCentralCoeffs Q i j k * cwenoBasis k z
    let pDir : Fin 4 → ℝ := fun m ↦
      Q i j + cwenoDirDiffA Q i j m * (z.1 / 2) + cwenoDirDiffB Q i j m * (z.2 / 2)
    cwenoReconPoly ε r Q i j z =
      cwenoWeight ε r Q i j 0 * cwenoCentral cwenoLinearWeight pOpt pDir +
        ∑ m : Fin 4, cwenoWeight ε r Q i j m.succ * pDir m := by
  intro pOpt pDir
  have hsum := sum_cwenoWeight_eq_one hε r Q i j
  rw [Fin.sum_univ_five] at hsum
  have hlin0 : cwenoLinearWeight 0 = 1 / 2 := rfl
  have hlinS : ∀ m : Fin 4, cwenoLinearWeight m.succ = 1 / 8 := fun m ↦ by fin_cases m <;> rfl
  simp only [cwenoReconPoly, Fin.sum_univ_six, cwenoReconCoeffs, cwenoBasis, cwenoCentral_def,
    hlin0, hlinS, Fin.sum_univ_four, pOpt, pDir, cwenoCentralCoeffs, cwenoScaledAvgA,
    cwenoScaledAvgB]
  have h01 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := rfl
  have h12 : (Fin.succ (1 : Fin 4) : Fin 5) = 2 := rfl
  have h23 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
  have h34 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
  rw [h01, h12, h23, h34]
  linear_combination Q i j * hsum.symm

/-- **Cell-average conservation of the nonlinear CWENO reconstruction (Section 5, line 1234)**:
the reference cell average of `cwenoReconPoly ε r Q i j` equals `Q i j` identically. -/
theorem refCellAvg_cwenoReconPoly (ε : ℝ) (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ) :
    refCellAvg (cwenoReconPoly ε r Q i j) = Q i j := by
  have hrew : cwenoReconPoly ε r Q i j =
      fun z ↦ ∑ k : Fin 6, cwenoReconCoeffs ε r Q i j k * cwenoBasis k z := rfl
  rw [hrew, refCellAvg_modalPoly]
  rfl

/-- **Constant state preservation**: on a constant grid $Q_{m,n} \equiv q_0$, the CWENO
reconstruction reproduces $q_0$ identically at every point $(\xi, \eta) \in \mathbb{R}^2$. -/
theorem cwenoReconPoly_const {ε : ℝ} (hε : 0 < ε) (r : ℕ) (q₀ : ℝ) (i j : ℤ) (z : ℝ × ℝ) :
    cwenoReconPoly ε r (fun _ _ ↦ q₀) i j z = q₀ := by
  have hβ0 : ∀ m : Fin 5, cwenoSmoothness (fun _ _ ↦ q₀) i j m = 0 := fun m ↦ by
    fin_cases m
    · dsimp [cwenoSmoothness, cwenoCentralCoeffs, cwenoDirDiffA, cwenoDirDiffB,
        cwenoScaledAvgA, cwenoScaledAvgB]
      rw [Fin.sum_univ_four]
      ring
    · simp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]
    · simp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]
    · simp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]
    · simp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]
  simp only [cwenoReconPoly, cwenoReconCoeffs_of_eq_smoothness hε r _ i j hβ0, Fin.sum_univ_six,
    cwenoCentralCoeffs, cwenoBasis]
  ring

end CWENODefsAndWeights

/-! ### 3. Exact Polynomial Reproduction and Third-Order Local Accuracy -/

section QuadraticExactness

/-- Cell average of a bivariate polynomial $P(x, y)$ over cell
$[x_0 + m \Delta x - \Delta x / 2, x_0 + m \Delta x + \Delta x / 2] \times
 [y_0 + n \Delta y - \Delta y / 2, y_0 + n \Delta y + \Delta y / 2]$. -/
def cartesianCellAvg (P : ℝ × ℝ → ℝ) (x₀ y₀ Δx Δy : ℝ) (m n : ℤ) : ℝ :=
  (Δx * Δy)⁻¹ *
    ∫ x in (x₀ + (m : ℝ) * Δx - Δx / 2)..(x₀ + (m : ℝ) * Δx + Δx / 2),
      ∫ y in (y₀ + (n : ℝ) * Δy - Δy / 2)..(y₀ + (n : ℝ) * Δy + Δy / 2), P (x, y)

private lemma cellAvg_biv_quad (a₀ a₁ a₂ a₃ a₄ a₅ x₀ y₀ Δx Δy : ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (m n : ℤ) :
    let P : ℝ × ℝ → ℝ := fun z ↦
      a₀ + a₁ * z.1 + a₂ * z.2 + a₃ * z.1 ^ 2 + a₄ * (z.1 * z.2) + a₅ * z.2 ^ 2
    let xc := x₀ + (m : ℝ) * Δx
    let yc := y₀ + (n : ℝ) * Δy
    cartesianCellAvg P x₀ y₀ Δx Δy m n =
      a₀ + a₁ * xc + a₂ * yc + a₃ * (xc ^ 2 + Δx ^ 2 / 12) +
        a₄ * (xc * yc) + a₅ * (yc ^ 2 + Δy ^ 2 / 12) := by
  intro P xc yc
  have hint1 : ∀ c d α β γ : ℝ, (∫ t in (c - d / 2)..(c + d / 2), (α + β * t + γ * t ^ 2)) =
      (α + β * c + γ * (c ^ 2 + d ^ 2 / 12)) * d := fun c d α β γ ↦ by
    have h0 : (∫ _t in (c - d / 2)..(c + d / 2), α) = α * d := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h1 : (∫ t in (c - d / 2)..(c + d / 2), β * t) = β * (c * d) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have h2 : (∫ t in (c - d / 2)..(c + d / 2), γ * t ^ 2) = γ * ((c ^ 2 + d ^ 2 / 12) * d) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), h0, h1, h2]; ring
  have hinner : ∀ x : ℝ, (∫ y in (yc - Δy / 2)..(yc + Δy / 2), P (x, y)) =
      ((a₀ + a₁ * x + a₃ * x ^ 2) + (a₂ + a₄ * x) * yc + a₅ * (yc ^ 2 + Δy ^ 2 / 12)) * Δy :=
    fun x ↦ by
      have heq : (fun y : ℝ ↦ P (x, y)) = fun y ↦
          (a₀ + a₁ * x + a₃ * x ^ 2) + (a₂ + a₄ * x) * y + a₅ * y ^ 2 := by ext y; dsimp [P]; ring
      rw [heq]; exact hint1 yc Δy _ _ _
  rw [cartesianCellAvg]; dsimp only [xc, yc] at hinner
  have houter : (∫ x in (x₀ + (m : ℝ) * Δx - Δx / 2)..(x₀ + (m : ℝ) * Δx + Δx / 2),
      ∫ y in (y₀ + (n : ℝ) * Δy - Δy / 2)..(y₀ + (n : ℝ) * Δy + Δy / 2), P (x, y)) =
      ((a₀ + a₂ * yc + a₅ * (yc ^ 2 + Δy ^ 2 / 12)) + (a₁ + a₄ * yc) * xc +
        a₃ * (xc ^ 2 + Δx ^ 2 / 12)) * Δx * Δy := by
    simp_rw [hinner]; rw [intervalIntegral.integral_mul_const]
    have heq : (fun x : ℝ ↦
        (a₀ + a₁ * x + a₃ * x ^ 2) + (a₂ + a₄ * x) * yc + a₅ * (yc ^ 2 + Δy ^ 2 / 12)) =
        fun x ↦ (a₀ + a₂ * yc + a₅ * (yc ^ 2 + Δy ^ 2 / 12)) + (a₁ + a₄ * yc) * x + a₃ * x ^ 2 := by
      ext x; ring
    rw [heq, hint1 xc Δx _ _ _]
  rw [houter]; field_simp [hΔx, hΔy]; ring

/-- **Exact quadratic polynomial reproduction of the central 2D modal reconstruction (Section 5)**:
given the exact cell averages `Q = cartesianCellAvg P x₀ y₀ Δx Δy` of any bivariate quadratic
polynomial $P(x, y) = a_0 + a_1 x + a_2 y + a_3 x^2 + a_4 x y + a_5 y^2$ on a uniform Cartesian
grid with $\Delta x \ne 0, \Delta y \ne 0$, the central modal polynomial
$\sum_{k=0}^5 c_k N_k\left(\frac{2(x - x_i)}{\Delta x}, \frac{2(y - y_j)}{\Delta y}\right)$
reproduces $P(x, y)$ **identically** at every point $(x, y) \in \mathbb{R}^2$. -/
theorem cwenoCentralPoly_exact_of_quadratic (a₀ a₁ a₂ a₃ a₄ a₅ x₀ y₀ Δx Δy : ℝ)
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (i j : ℤ) (z : ℝ × ℝ) :
    let P : ℝ × ℝ → ℝ := fun w ↦
      a₀ + a₁ * w.1 + a₂ * w.2 + a₃ * w.1 ^ 2 + a₄ * (w.1 * w.2) + a₅ * w.2 ^ 2
    let Q := cartesianCellAvg P x₀ y₀ Δx Δy
    let xi := 2 * (z.1 - (x₀ + (i : ℝ) * Δx)) / Δx
    let eta := 2 * (z.2 - (y₀ + (j : ℝ) * Δy)) / Δy
    (∑ k : Fin 6, cwenoCentralCoeffs Q i j k * cwenoBasis k (xi, eta)) = P z := by
  intro P Q xi eta
  have hQ : ∀ m n : ℤ, Q m n =
      a₀ + a₁ * (x₀ + (m : ℝ) * Δx) + a₂ * (y₀ + (n : ℝ) * Δy) +
        a₃ * ((x₀ + (m : ℝ) * Δx) ^ 2 + Δx ^ 2 / 12) +
        a₄ * ((x₀ + (m : ℝ) * Δx) * (y₀ + (n : ℝ) * Δy)) +
        a₅ * ((y₀ + (n : ℝ) * Δy) ^ 2 + Δy ^ 2 / 12) := fun m n ↦
    cellAvg_biv_quad a₀ a₁ a₂ a₃ a₄ a₅ x₀ y₀ Δx Δy hΔx hΔy m n
  simp only [Fin.sum_univ_six, cwenoCentralCoeffs, cwenoBasis, hQ, Int.cast_add, Int.cast_sub,
    Int.cast_one]
  dsimp only [xi, eta, P]
  field_simp [hΔx, hΔy]; ring

/-- **Exact affine reproduction of the nonlinear 2D CWENO3 reconstruction**: for any
$\varepsilon > 0$ and $r \in \mathbb{N}$, given the exact cell averages of any bivariate affine
function $P(x, y) = a_0 + a_1 x + a_2 y$ on a uniform Cartesian grid with $\Delta x \ne 0$,
$\Delta y \ne 0$, all five smoothness indicators coincide at $(a_1 \Delta x)^2 + (a_2 \Delta y)^2$
and the full nonlinear CWENO reconstruction reproduces $P(x, y)$ identically on $\mathbb{R}^2$. -/
theorem cwenoReconPoly_exact_of_affine {ε : ℝ} (hε : 0 < ε) (r : ℕ)
    (a₀ a₁ a₂ x₀ y₀ Δx Δy : ℝ) (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (i j : ℤ) (z : ℝ × ℝ) :
    let P : ℝ × ℝ → ℝ := fun w ↦ a₀ + a₁ * w.1 + a₂ * w.2
    let Q := cartesianCellAvg P x₀ y₀ Δx Δy
    let xi := 2 * (z.1 - (x₀ + (i : ℝ) * Δx)) / Δx
    let eta := 2 * (z.2 - (y₀ + (j : ℝ) * Δy)) / Δy
    cwenoReconPoly ε r Q i j (xi, eta) = P z := by
  intro P Q xi eta
  have hQ : ∀ m n : ℤ, Q m n = a₀ + a₁ * (x₀ + (m : ℝ) * Δx) + a₂ * (y₀ + (n : ℝ) * Δy) :=
    fun m n ↦ by
      have h := cellAvg_biv_quad a₀ a₁ a₂ 0 0 0 x₀ y₀ Δx Δy hΔx hΔy m n
      simpa [P, Q] using h
  have hβ : ∀ m : Fin 5, cwenoSmoothness Q i j m = (a₁ * Δx) ^ 2 + (a₂ * Δy) ^ 2 := fun m ↦ by
    fin_cases m
    · dsimp [cwenoSmoothness, cwenoCentralCoeffs, cwenoDirDiffA, cwenoDirDiffB,
        cwenoScaledAvgA, cwenoScaledAvgB]
      simp only [Fin.sum_univ_four, hQ]; push_cast; ring
    · dsimp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]; simp only [hQ]; push_cast; ring
    · dsimp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]; simp only [hQ]; push_cast; ring
    · dsimp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]; simp only [hQ]; push_cast; ring
    · dsimp [cwenoSmoothness, cwenoDirDiffA, cwenoDirDiffB]; simp only [hQ]; push_cast; ring
  have hquad := cwenoCentralPoly_exact_of_quadratic a₀ a₁ a₂ 0 0 0 x₀ y₀ Δx Δy hΔx hΔy i j z
  simp only [zero_mul, add_zero] at hquad
  simpa only [cwenoReconPoly, cwenoReconCoeffs_of_eq_smoothness hε r Q i j hβ] using hquad

private lemma pow_add_sub_pow_le {ε β B : ℝ} (hε : 0 ≤ ε) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (r : ℕ) :
    (ε + β) ^ r - ε ^ r ≤ (r : ℝ) * (ε + B) ^ (r - 1) * β := by
  induction r with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hB0 : 0 ≤ B := hβ0.trans hβB
      have h1 : (ε + β) ^ (m + 1 + 1) - ε ^ (m + 1 + 1) =
          (ε + β) * ((ε + β) ^ (m + 1) - ε ^ (m + 1)) + β * ε ^ (m + 1) := by ring
      have h2 : (ε + β) * ((ε + β) ^ (m + 1) - ε ^ (m + 1)) ≤
          (ε + B) * (((m + 1 : ℕ) : ℝ) * (ε + B) ^ m * β) :=
        mul_le_mul (by linarith) (by simpa using ih)
          (sub_nonneg.mpr (pow_le_pow_left₀ hε (by linarith) _)) (by linarith)
      have h3 : β * ε ^ (m + 1) ≤ β * (ε + B) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε (by linarith) _) hβ0
      calc (ε + β) ^ (m + 1 + 1) - ε ^ (m + 1 + 1)
          = (ε + β) * ((ε + β) ^ (m + 1) - ε ^ (m + 1)) + β * ε ^ (m + 1) := h1
        _ ≤ (ε + B) * (((m + 1 : ℕ) : ℝ) * (ε + B) ^ m * β) + β * (ε + B) ^ (m + 1) :=
            add_le_add h2 h3
        _ = ((m + 1 + 1 : ℕ) : ℝ) * (ε + B) ^ (m + 1) * β := by push_cast; ring

private lemma abs_cwenoWeight_sub_linearWeight_le {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (r : ℕ)
    (Q : ℤ → ℤ → ℝ) (i j : ℤ) (hβ : ∀ m : Fin 5, cwenoSmoothness Q i j m ≤ B) (m : Fin 5) :
    |cwenoWeight ε r Q i j m - cwenoLinearWeight m| ≤
      ((r : ℝ) * (ε + B) ^ (r - 1) / ε ^ r) * B := by
  let D : ℝ := (r : ℝ) * (ε + B) ^ (r - 1) * B
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hεr : 0 < ε ^ r := pow_pos hε r
  have hDr : 0 < ε ^ r + D := by linarith
  have hlin_pos : ∀ s : Fin 5, 0 < cwenoLinearWeight s := fun s ↦ by
    fin_cases s <;> norm_num [cwenoLinearWeight]
  have hlin_le_one : cwenoLinearWeight m ≤ 1 := by fin_cases m <;> norm_num [cwenoLinearWeight]
  have hu_hi : ∀ s : Fin 5, cwenoUnnormWeight ε r Q i j s ≤ cwenoLinearWeight s / ε ^ r :=
    fun s ↦ div_le_div_of_nonneg_left (hlin_pos s).le hεr
      (pow_le_pow_left₀ hε.le (by linarith [cwenoSmoothness_nonneg Q i j s]) r)
  have hu_lo : ∀ s : Fin 5, cwenoLinearWeight s / (ε ^ r + D) ≤ cwenoUnnormWeight ε r Q i j s :=
    fun s ↦ by
      have hpow := pow_add_sub_pow_le hε.le (cwenoSmoothness_nonneg Q i j s) (hβ s) r
      have hmul_b : (r : ℝ) * (ε + B) ^ (r - 1) * cwenoSmoothness Q i j s ≤
          (r : ℝ) * (ε + B) ^ (r - 1) * B := mul_le_mul_of_nonneg_left (hβ s) (by positivity)
      have hden : (ε + cwenoSmoothness Q i j s) ^ r ≤ ε ^ r + D := by dsimp only [D]; linarith
      exact div_le_div_of_nonneg_left (hlin_pos s).le
        (pow_pos (by linarith [cwenoSmoothness_nonneg Q i j s]) r) hden
  have hsum_hi : ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s ≤ 1 / ε ^ r := by
    calc ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s
        ≤ ∑ s : Fin 5, cwenoLinearWeight s / ε ^ r := Finset.sum_le_sum fun s _ ↦ hu_hi s
      _ = 1 / ε ^ r := by rw [← Finset.sum_div, sum_cwenoLinearWeight]
  have hsum_lo : 1 / (ε ^ r + D) ≤ ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s := by
    calc 1 / (ε ^ r + D)
        = ∑ s : Fin 5, cwenoLinearWeight s / (ε ^ r + D) := by
          rw [← Finset.sum_div, sum_cwenoLinearWeight]
      _ ≤ ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s := Finset.sum_le_sum fun s _ ↦ hu_lo s
  have hsum_pos : 0 < ∑ s : Fin 5, cwenoUnnormWeight ε r Q i j s :=
    lt_of_lt_of_le (div_pos zero_lt_one hDr) hsum_lo
  have hω_hi : cwenoWeight ε r Q i j m ≤ cwenoLinearWeight m * (ε ^ r + D) / ε ^ r := by
    rw [cwenoWeight, div_le_div_iff₀ hsum_pos hεr]
    have h1 : cwenoUnnormWeight ε r Q i j m * ε ^ r ≤ cwenoLinearWeight m := by
      rw [← le_div_iff₀ hεr]; exact hu_hi m
    have h2 : cwenoLinearWeight m ≤ cwenoLinearWeight m * (ε ^ r + D) * (1 / (ε ^ r + D)) := by
      field_simp [hDr.ne']; linarith
    exact h1.trans (h2.trans
      (mul_le_mul_of_nonneg_left hsum_lo (mul_nonneg (hlin_pos m).le hDr.le)))
  have hω_lo : cwenoLinearWeight m * ε ^ r / (ε ^ r + D) ≤ cwenoWeight ε r Q i j m := by
    rw [cwenoWeight, div_le_div_iff₀ hDr hsum_pos]
    have h1 := mul_le_mul_of_nonneg_left hsum_hi (mul_nonneg (hlin_pos m).le hεr.le)
    have h2 : cwenoLinearWeight m * ε ^ r * (1 / ε ^ r) = cwenoLinearWeight m := by
      field_simp [hεr.ne']
    have h3 : cwenoLinearWeight m ≤ cwenoUnnormWeight ε r Q i j m * (ε ^ r + D) := by
      rw [← div_le_iff₀ hDr]; exact hu_lo m
    linarith
  have hcoeff : ((r : ℝ) * (ε + B) ^ (r - 1) / ε ^ r) * B = D / ε ^ r := by dsimp only [D]; ring
  rw [hcoeff, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hstep : cwenoLinearWeight m * (ε ^ r + D) / ε ^ r - cwenoLinearWeight m =
        cwenoLinearWeight m * (D / ε ^ r) := by field_simp [hεr.ne']; ring
    nlinarith [(hlin_pos m).le, div_nonneg hD0 hεr.le]
  · have hstep : cwenoLinearWeight m - cwenoLinearWeight m * ε ^ r / (ε ^ r + D) =
        cwenoLinearWeight m * D / (ε ^ r + D) := by field_simp [hDr.ne']; ring
    have hstep2 : cwenoLinearWeight m * D / (ε ^ r + D) ≤ D / ε ^ r := by
      rw [div_le_div_iff₀ hDr hεr]
      calc cwenoLinearWeight m * D * ε ^ r ≤ 1 * D * (ε ^ r + D) := by gcongr; linarith
        _ = D * (ε ^ r + D) := by ring
    linarith

private lemma abs_cwenoBasis_le_one {ξ η : ℝ} (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1) (k : Fin 6) :
    |cwenoBasis k (ξ, η)| ≤ 1 := by
  have hquad : ∀ t : ℝ, |t| ≤ 1 → |t ^ 2 / 4 - 1 / 12| ≤ 1 := fun t ht ↦ by
    have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    have h1 := abs_sub (t ^ 2 / 4) (1 / 12 : ℝ)
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at h1; linarith
  fin_cases k
  · norm_num [cwenoBasis]
  · dsimp [cwenoBasis]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  · dsimp [cwenoBasis]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  · exact hquad ξ hξ
  · exact hquad η hη
  · dsimp [cwenoBasis]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [abs_nonneg ξ, abs_nonneg η]

private lemma abs_cwenoReconPoly_sub_central_le {ε B C₂ : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (r : ℕ) (Q : ℤ → ℤ → ℝ) (i j : ℤ)
    (hβ : ∀ m : Fin 5, cwenoSmoothness Q i j m ≤ B)
    (hc3 : |cwenoCentralCoeffs Q i j 3| ≤ C₂) (hc4 : |cwenoCentralCoeffs Q i j 4| ≤ C₂)
    (hc5 : |cwenoCentralCoeffs Q i j 5| ≤ C₂) {ξ η : ℝ} (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1) :
    |cwenoReconPoly ε r Q i j (ξ, η) -
        ∑ k : Fin 6, cwenoCentralCoeffs Q i j k * cwenoBasis k (ξ, η)| ≤
      14 * ((r : ℝ) * (ε + B) ^ (r - 1) / ε ^ r) * B * C₂ := by
  let δ : ℝ := ((r : ℝ) * (ε + B) ^ (r - 1) / ε ^ r) * B
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hω := abs_cwenoWeight_sub_linearWeight_le hε hB r Q i j hβ
  have hb := abs_cwenoBasis_le_one hξ hη
  let ω := cwenoWeight ε r Q i j
  let c := cwenoCentralCoeffs Q i j
  have hlin0 : cwenoLinearWeight 0 = 1 / 2 := rfl
  have hlin1 : cwenoLinearWeight 1 = 1 / 8 := rfl
  have hlin2 : cwenoLinearWeight 2 = 1 / 8 := rfl
  have hlin3 : cwenoLinearWeight 3 = 1 / 8 := rfl
  have hlin4 : cwenoLinearWeight 4 = 1 / 8 := rfl
  have h4 : ∀ s₂ s₃ s₄ : ℝ, |s₂| = 1 → |s₃| = 1 → |s₄| = 1 →
      |(ω 1 - cwenoLinearWeight 1) + s₂ * (ω 2 - cwenoLinearWeight 2) +
        s₃ * (ω 3 - cwenoLinearWeight 3) + s₄ * (ω 4 - cwenoLinearWeight 4)| ≤ 4 * δ :=
    fun s₂ s₃ s₄ hs₂ hs₃ hs₄ ↦ by
      have h2 : |s₂ * (ω 2 - cwenoLinearWeight 2)| ≤ δ := by
        rw [abs_mul, hs₂, one_mul]; exact hω 2
      have h3 : |s₃ * (ω 3 - cwenoLinearWeight 3)| ≤ δ := by
        rw [abs_mul, hs₃, one_mul]; exact hω 3
      have h4' : |s₄ * (ω 4 - cwenoLinearWeight 4)| ≤ δ := by
        rw [abs_mul, hs₄, one_mul]; exact hω 4
      linarith [abs_add_le ((ω 1 - cwenoLinearWeight 1) + s₂ * (ω 2 - cwenoLinearWeight 2) +
          s₃ * (ω 3 - cwenoLinearWeight 3)) (s₄ * (ω 4 - cwenoLinearWeight 4)),
        abs_add_le ((ω 1 - cwenoLinearWeight 1) + s₂ * (ω 2 - cwenoLinearWeight 2))
          (s₃ * (ω 3 - cwenoLinearWeight 3)),
        abs_add_le (ω 1 - cwenoLinearWeight 1) (s₂ * (ω 2 - cwenoLinearWeight 2)),
        hω 1]
  have hw1 : |ω 1 - ω 2 - ω 3 + ω 4| ≤ 4 * δ := by
    have heq : ω 1 - ω 2 - ω 3 + ω 4 = (ω 1 - cwenoLinearWeight 1) +
        (-1) * (ω 2 - cwenoLinearWeight 2) + (-1) * (ω 3 - cwenoLinearWeight 3) +
        1 * (ω 4 - cwenoLinearWeight 4) := by rw [hlin1, hlin2, hlin3, hlin4]; ring
    rw [heq]; exact h4 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  have hw2 : |ω 1 + ω 2 - ω 3 - ω 4| ≤ 4 * δ := by
    have heq : ω 1 + ω 2 - ω 3 - ω 4 = (ω 1 - cwenoLinearWeight 1) +
        1 * (ω 2 - cwenoLinearWeight 2) + (-1) * (ω 3 - cwenoLinearWeight 3) +
        (-1) * (ω 4 - cwenoLinearWeight 4) := by rw [hlin1, hlin2, hlin3, hlin4]; ring
    rw [heq]; exact h4 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  have hw0 : |2 * ω 0 - 1| ≤ 2 * δ := by
    have heq : 2 * ω 0 - 1 = 2 * (ω 0 - cwenoLinearWeight 0) := by rw [hlin0]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hω 0]
  have hterm : ∀ (w ck m : ℝ) (k : Fin 6), 0 ≤ m → |w| ≤ m * δ → |ck| ≤ C₂ →
      |w * ck * cwenoBasis k (ξ, η)| ≤ m * δ * C₂ := fun w ck m k hm hw hck ↦ by
    rw [abs_mul, abs_mul]
    have h12 : |w| * |ck| ≤ m * δ * C₂ := mul_le_mul hw hck (abs_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (hb k)).trans h12
  have hdiff : cwenoReconPoly ε r Q i j (ξ, η) - ∑ k : Fin 6, c k * cwenoBasis k (ξ, η) =
      ∑ k : Fin 6, (cwenoReconCoeffs ε r Q i j k - c k) * cwenoBasis k (ξ, η) := by
    simp only [cwenoReconPoly, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub := cwenoReconCoeffs_sub_central hε r Q i j
  dsimp only at hsub
  rw [Fin.sum_univ_six]
  simp only [c, hsub, zero_mul, abs_zero, zero_add]
  linarith [hterm _ _ 4 1 (by norm_num) hw1 hc3, hterm _ _ 4 2 (by norm_num) hw2 hc4,
    hterm _ _ 2 3 (by norm_num) hw0 hc3, hterm _ _ 2 4 (by norm_num) hw0 hc4,
    hterm _ _ 2 5 (by norm_num) hw0 hc5]

private lemma exists_taylorRemainder2_bound {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x₀ y₀ h₀ : ℝ) :
    ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ d : ℝ × ℝ, ‖d‖ ≤ 3 * max h₀ 0 →
      |ContDiff.taylorRemainder2 f (x₀, y₀) d| ≤ (1 / 6 : ℝ) * M₃ * ‖d‖ ^ 3 := by
  let p₀ : ℝ × ℝ := (x₀, y₀)
  let R₀ : ℝ := 3 * max h₀ 0
  have hR₀ : 0 ≤ R₀ := by positivity
  have hcont3 : Continuous fun z : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z :=
    (((hf.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)).fderiv_right
      (m := 0) (by decide)).continuous
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall p₀ R₀).exists_bound_of_continuousOn hcont3.continuousOn
  refine ⟨M₃, (norm_nonneg _).trans (hM₃ p₀ (Metric.mem_closedBall_self hR₀)), fun d hd ↦ ?_⟩
  rw [← Real.norm_eq_abs, ContDiff.taylorRemainder2_eq_integral_three hf p₀ d,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (p₀ + t • d) d d d‖ ≤
        (1 - t) ^ 2 * (M₃ * ‖d‖ ^ 3) := fun t ht ↦ by
    have hz : p₀ + t • d ∈ Metric.closedBall p₀ R₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le]; nlinarith [ht.2, norm_nonneg d]
    have hD3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (p₀ + t • d) d d d‖ ≤ M₃ * ‖d‖ ^ 3 := by
      have h0 : 0 ≤ ‖d‖ := norm_nonneg d
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (p₀ + t • d) d d d‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (p₀ + t • d) d d‖ * ‖d‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (p₀ + t • d) d‖ * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) h0
        _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (p₀ + t • d)‖ * ‖d‖) * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) h0) h0
        _ ≤ ((M₃ * ‖d‖) * ‖d‖) * ‖d‖ := by gcongr; exact hM₃ _ hz
        _ = M₃ * ‖d‖ ^ 3 := by ring
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (1 - t))]
    exact mul_le_mul_of_nonneg_left hD3 (sq_nonneg (1 - t))
  have hint :
      ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (p₀ + t • d) d d d‖ ≤
        (1 / 3 : ℝ) * (M₃ * ‖d‖ ^ 3) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hpt)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2 * (M₃ * ‖d‖ ^ 3)).intervalIntegrable
        0 1)).trans_eq ?_
    have hi : (∫ t in (0 : ℝ)..1, (1 - t) ^ 2) = 1 / 3 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2)
        (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_zero, sub_self, integral_pow] at hsub
      linarith
    rw [intervalIntegral.integral_mul_const, hi]
  nlinarith

private lemma biv_taylor2_poly_eq (f : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) :
    let p₀ : ℝ × ℝ := (x₀, y₀)
    let L₁ := fderiv ℝ f p₀
    let L₂ := fderiv ℝ (fderiv ℝ f) p₀
    let u₁ : ℝ := L₁ (1, 0)
    let u₂ : ℝ := L₁ (0, 1)
    let v₁₁ : ℝ := (1 / 2 : ℝ) * L₂ (1, 0) (1, 0)
    let v₁₂ : ℝ := (1 / 2 : ℝ) * (L₂ (1, 0) (0, 1) + L₂ (0, 1) (1, 0))
    let v₂₂ : ℝ := (1 / 2 : ℝ) * L₂ (0, 1) (0, 1)
    let a₀ : ℝ := f p₀ - u₁ * x₀ - u₂ * y₀ + v₁₁ * x₀ ^ 2 + v₁₂ * (x₀ * y₀) + v₂₂ * y₀ ^ 2
    let a₁ : ℝ := u₁ - 2 * v₁₁ * x₀ - v₁₂ * y₀
    let a₂ : ℝ := u₂ - v₁₂ * x₀ - 2 * v₂₂ * y₀
    ∀ w : ℝ × ℝ,
      a₀ + a₁ * w.1 + a₂ * w.2 + v₁₁ * w.1 ^ 2 + v₁₂ * (w.1 * w.2) + v₂₂ * w.2 ^ 2 =
        f p₀ + L₁ (w - p₀) + (1 / 2 : ℝ) * L₂ (w - p₀) (w - p₀) := by
  intro p₀ L₁ L₂ u₁ u₂ v₁₁ v₁₂ v₂₂ a₀ a₁ a₂ w
  have hw : w - p₀ = (w.1 - x₀) • ((1 : ℝ), (0 : ℝ)) + (w.2 - y₀) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [p₀]
  have h1 : L₁ (w - p₀) = (w.1 - x₀) * u₁ + (w.2 - y₀) * u₂ := by
    rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2 : L₂ (w - p₀) (w - p₀) =
      (w.1 - x₀) ^ 2 * L₂ (1, 0) (1, 0) +
      (w.1 - x₀) * (w.2 - y₀) * (L₂ (1, 0) (0, 1) + L₂ (0, 1) (1, 0)) +
      (w.2 - y₀) ^ 2 * L₂ (0, 1) (0, 1) := by
    simp only [hw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  rw [h1, h2]; dsimp only [a₀, a₁, a₂, v₁₁, v₁₂, v₂₂]; ring

private lemma cartesianCellAvg_sub_le_of_pt_le {f g : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (x₀ y₀ h E : ℝ) (hh : 0 < h) (m n : ℤ)
    (hpt : ∀ x ∈ Ioc (x₀ + (m : ℝ) * h - h / 2) (x₀ + (m : ℝ) * h + h / 2),
      ∀ y ∈ Ioc (y₀ + (n : ℝ) * h - h / 2) (y₀ + (n : ℝ) * h + h / 2), |f (x, y) - g (x, y)| ≤ E) :
    |cartesianCellAvg f x₀ y₀ h h m n - cartesianCellAvg g x₀ y₀ h h m n| ≤ E := by
  have hint_y : ∀ x ∈ Ioc (x₀ + (m : ℝ) * h - h / 2) (x₀ + (m : ℝ) * h + h / 2),
      ‖∫ y in (y₀ + (n : ℝ) * h - h / 2)..(y₀ + (n : ℝ) * h + h / 2),
          (f (x, y) - g (x, y))‖ ≤ E * h := fun x hx ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun y hy ↦ hpt x hx y hy) intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hint_x :
      ‖∫ x in (x₀ + (m : ℝ) * h - h / 2)..(x₀ + (m : ℝ) * h + h / 2),
          ∫ y in (y₀ + (n : ℝ) * h - h / 2)..(y₀ + (n : ℝ) * h + h / 2),
            (f (x, y) - g (x, y))‖ ≤ E * h * h := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall hint_y) intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hsub : cartesianCellAvg f x₀ y₀ h h m n - cartesianCellAvg g x₀ y₀ h h m n =
      (h * h)⁻¹ * ∫ x in (x₀ + (m : ℝ) * h - h / 2)..(x₀ + (m : ℝ) * h + h / 2),
        ∫ y in (y₀ + (n : ℝ) * h - h / 2)..(y₀ + (n : ℝ) * h + h / 2), (f (x, y) - g (x, y)) := by
    dsimp only [cartesianCellAvg]
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ f (x, y)) hf _ _).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ g (x, y)) hg _ _).intervalIntegrable _ _)]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y : ℝ ↦ f (x, y)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ ↦ g (x, y)).intervalIntegrable _ _)]
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hh hh)), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hint_x (by positivity)).trans_eq (by field_simp [hh.ne'])

private lemma cwenoCentralCoeffs_sub_le (Qf QP : ℤ → ℤ → ℝ) {E : ℝ}
    (hQ : ∀ m n : ℤ, |m| ≤ 1 → |n| ≤ 1 → |Qf m n - QP m n| ≤ E) :
    |cwenoCentralCoeffs Qf 0 0 0 - cwenoCentralCoeffs QP 0 0 0| ≤ E ∧
    |cwenoCentralCoeffs Qf 0 0 1 - cwenoCentralCoeffs QP 0 0 1| ≤ E ∧
    |cwenoCentralCoeffs Qf 0 0 2 - cwenoCentralCoeffs QP 0 0 2| ≤ E ∧
    |cwenoCentralCoeffs Qf 0 0 3 - cwenoCentralCoeffs QP 0 0 3| ≤ 2 * E ∧
    |cwenoCentralCoeffs Qf 0 0 4 - cwenoCentralCoeffs QP 0 0 4| ≤ 2 * E ∧
    |cwenoCentralCoeffs Qf 0 0 5 - cwenoCentralCoeffs QP 0 0 5| ≤ E := by
  have h2 : ∀ a b c d : ℝ, |a - b| ≤ E → |c - d| ≤ E →
      |(1 / 2 : ℝ) * (a - c) - (1 / 2 : ℝ) * (b - d)| ≤ E := fun a b c d hab hcd ↦ by
    have heq : (1 / 2 : ℝ) * (a - c) - (1 / 2 : ℝ) * (b - d) =
        (1 / 2 : ℝ) * ((a - b) - (c - d)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_sub (a - b) (c - d)]
  have h3 : ∀ a b c d e f : ℝ, |a - b| ≤ E → |c - d| ≤ E → |e - f| ≤ E →
      |((1 / 2 : ℝ) * (a + c) - e) - ((1 / 2 : ℝ) * (b + d) - f)| ≤ 2 * E :=
    fun a b c d e f hab hcd hef ↦ by
      have heq : ((1 / 2 : ℝ) * (a + c) - e) - ((1 / 2 : ℝ) * (b + d) - f) =
          (1 / 2 : ℝ) * ((a - b) + (c - d)) - (e - f) := by ring
      rw [heq]; have h1 := abs_sub ((1 / 2 : ℝ) * ((a - b) + (c - d))) (e - f)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith [abs_add_le (a - b) (c - d)]
  refine ⟨hQ 0 0 (by decide) (by decide),
    (by simpa [cwenoCentralCoeffs] using
      h2 _ _ _ _ (hQ 1 0 (by decide) (by decide)) (hQ (-1) 0 (by decide) (by decide))),
    (by simpa [cwenoCentralCoeffs] using
      h2 _ _ _ _ (hQ 0 1 (by decide) (by decide)) (hQ 0 (-1) (by decide) (by decide))),
    (by
      simpa [cwenoCentralCoeffs] using
        h3 _ _ _ _ _ _ (hQ 1 0 (by decide) (by decide))
          (hQ (-1) 0 (by decide) (by decide)) (hQ 0 0 (by decide) (by decide))),
    (by
      simpa [cwenoCentralCoeffs] using
        h3 _ _ _ _ _ _ (hQ 0 1 (by decide) (by decide))
          (hQ 0 (-1) (by decide) (by decide)) (hQ 0 0 (by decide) (by decide))), ?_⟩
  simp only [cwenoCentralCoeffs, zero_add, zero_sub]
  have heq : (1 / 4 : ℝ) * (Qf 1 1 - Qf 1 (-1) - Qf (-1) 1 + Qf (-1) (-1)) -
        (1 / 4 : ℝ) * (QP 1 1 - QP 1 (-1) - QP (-1) 1 + QP (-1) (-1)) =
      (1 / 4 : ℝ) * ((Qf 1 1 - QP 1 1) - (Qf 1 (-1) - QP 1 (-1)) -
        (Qf (-1) 1 - QP (-1) 1) + (Qf (-1) (-1) - QP (-1) (-1))) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [abs_add_le ((Qf 1 1 - QP 1 1) - (Qf 1 (-1) - QP 1 (-1)) -
      (Qf (-1) 1 - QP (-1) 1)) (Qf (-1) (-1) - QP (-1) (-1)),
    abs_sub ((Qf 1 1 - QP 1 1) - (Qf 1 (-1) - QP 1 (-1))) (Qf (-1) 1 - QP (-1) 1),
    abs_sub (Qf 1 1 - QP 1 1) (Qf 1 (-1) - QP 1 (-1)),
    hQ 1 1 (by decide) (by decide), hQ 1 (-1) (by decide) (by decide),
    hQ (-1) 1 (by decide) (by decide), hQ (-1) (-1) (by decide) (by decide)]

private lemma cwenoSmoothness_le_eight_sq (Q : ℤ → ℤ → ℝ) {K : ℝ}
    (hc1 : |cwenoCentralCoeffs Q 0 0 1| ≤ K) (hc2 : |cwenoCentralCoeffs Q 0 0 2| ≤ K)
    (hc3 : |cwenoCentralCoeffs Q 0 0 3| ≤ K) (hc4 : |cwenoCentralCoeffs Q 0 0 4| ≤ K)
    (hc5 : |cwenoCentralCoeffs Q 0 0 5| ≤ K) (m : Fin 5) :
    cwenoSmoothness Q 0 0 m ≤ 8 * K ^ 2 := by
  have hsq : ∀ k : Fin 6, |cwenoCentralCoeffs Q 0 0 k| ≤ K →
      cwenoCentralCoeffs Q 0 0 k ^ 2 ≤ K ^ 2 := fun k hk ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hk 2
  have hs1 := hsq 1 hc1; have hs2 := hsq 2 hc2; have hs3 := hsq 3 hc3
  have hs4 := hsq 4 hc4; have hs5 := hsq 5 hc5
  have ha_sq : ∀ s : Fin 4, cwenoDirDiffA Q 0 0 s ^ 2 ≤ 4 * K ^ 2 := fun s ↦ by
    have heq : cwenoDirDiffA Q 0 0 s = cwenoCentralCoeffs Q 0 0 1 + cwenoCentralCoeffs Q 0 0 3 ∨
        cwenoDirDiffA Q 0 0 s = cwenoCentralCoeffs Q 0 0 1 - cwenoCentralCoeffs Q 0 0 3 := by
      fin_cases s <;> [left; right; right; left] <;> dsimp [cwenoDirDiffA,
        cwenoCentralCoeffs] <;> ring
    rcases heq with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (cwenoCentralCoeffs Q 0 0 1 - cwenoCentralCoeffs Q 0 0 3),
        sq_nonneg (cwenoCentralCoeffs Q 0 0 1 + cwenoCentralCoeffs Q 0 0 3)]
  have hb_sq : ∀ s : Fin 4, cwenoDirDiffB Q 0 0 s ^ 2 ≤ 4 * K ^ 2 := fun s ↦ by
    have heq : cwenoDirDiffB Q 0 0 s = cwenoCentralCoeffs Q 0 0 2 + cwenoCentralCoeffs Q 0 0 4 ∨
        cwenoDirDiffB Q 0 0 s = cwenoCentralCoeffs Q 0 0 2 - cwenoCentralCoeffs Q 0 0 4 := by
      fin_cases s <;> [left; left; right; right] <;> dsimp [cwenoDirDiffB,
        cwenoCentralCoeffs] <;> ring
    rcases heq with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (cwenoCentralCoeffs Q 0 0 2 - cwenoCentralCoeffs Q 0 0 4),
        sq_nonneg (cwenoCentralCoeffs Q 0 0 2 + cwenoCentralCoeffs Q 0 0 4)]
  fin_cases m
  · have hA : cwenoScaledAvgA Q 0 0 = (1 / 2 : ℝ) * cwenoCentralCoeffs Q 0 0 1 := by
      dsimp [cwenoScaledAvgA, cwenoDirDiffA, cwenoCentralCoeffs]; rw [Fin.sum_univ_four]; ring
    have hB : cwenoScaledAvgB Q 0 0 = (1 / 2 : ℝ) * cwenoCentralCoeffs Q 0 0 2 := by
      dsimp [cwenoScaledAvgB, cwenoDirDiffB, cwenoCentralCoeffs]; rw [Fin.sum_univ_four]; ring
    have hsq1 : 4 * (cwenoCentralCoeffs Q 0 0 1 - (1 / 2 : ℝ) * cwenoCentralCoeffs Q 0 0 1) ^ 2 =
        cwenoCentralCoeffs Q 0 0 1 ^ 2 := by ring
    have hsq2 : 4 * (cwenoCentralCoeffs Q 0 0 2 - (1 / 2 : ℝ) * cwenoCentralCoeffs Q 0 0 2) ^ 2 =
        cwenoCentralCoeffs Q 0 0 2 ^ 2 := by ring
    dsimp [cwenoSmoothness]; rw [hA, hB, hsq1, hsq2]; linarith [sq_nonneg K]
  · dsimp [cwenoSmoothness]; linarith [ha_sq 0, hb_sq 0]
  · dsimp [cwenoSmoothness]; linarith [ha_sq 1, hb_sq 1]
  · dsimp [cwenoSmoothness]; linarith [ha_sq 2, hb_sq 2]
  · dsimp [cwenoSmoothness]; linarith [ha_sq 3, hb_sq 3]

private lemma cwenoReconPoly_sub_quad_le {ε : ℝ} (hε : 0 < ε) (r : ℕ)
    (a₀ a₁ a₂ a₃ a₄ a₅ x₀ y₀ h₀ E₃ : ℝ) (hE₃ : 0 ≤ E₃) :
    let P₂ : ℝ × ℝ → ℝ := fun w ↦
      a₀ + a₁ * w.1 + a₂ * w.2 + a₃ * w.1 ^ 2 + a₄ * (w.1 * w.2) + a₅ * w.2 ^ 2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ Qf : ℤ → ℤ → ℝ,
        (∀ m n : ℤ, |m| ≤ 1 → |n| ≤ 1 → |Qf m n - cartesianCellAvg P₂ x₀ y₀ h h m n| ≤ E₃ * h ^ 3) →
        ∀ ξ η : ℝ, |ξ| ≤ 1 → |η| ≤ 1 →
          |cwenoReconPoly ε r Qf 0 0 (ξ, η) - P₂ (x₀ + ξ * h / 2, y₀ + η * h / 2)| ≤ C * h ^ 3 := by
  intro P₂
  let H₀ : ℝ := max h₀ 0
  have hH₀_nonneg : 0 ≤ H₀ := le_max_right _ _
  let K₂ : ℝ := max |a₃| (max |a₄| |a₅|) + 2 * E₃ * H₀
  have hK₂_nonneg : 0 ≤ K₂ := by
    dsimp only [K₂]; linarith [abs_nonneg a₃, le_max_left |a₃| (max |a₄| |a₅|),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * E₃) hH₀_nonneg]
  let K₁ : ℝ := max (|a₁ + 2 * a₃ * x₀ + a₄ * y₀| + E₃ * H₀ ^ 2)
    (max (|a₂ + a₄ * x₀ + 2 * a₅ * y₀| + E₃ * H₀ ^ 2) (K₂ * H₀))
  have hK₁_nonneg : 0 ≤ K₁ := by
    dsimp only [K₁]; linarith [abs_nonneg (a₁ + 2 * a₃ * x₀ + a₄ * y₀), sq_nonneg H₀,
      mul_nonneg hE₃ (sq_nonneg H₀),
      le_max_left (|a₁ + 2 * a₃ * x₀ + a₄ * y₀| + E₃ * H₀ ^ 2)
        (max (|a₂ + a₄ * x₀ + 2 * a₅ * y₀| + E₃ * H₀ ^ 2) (K₂ * H₀))]
  let D_r : ℝ := (r : ℝ) * (ε + 8 * K₁ ^ 2 * H₀ ^ 2) ^ (r - 1) / ε ^ r
  have hDr_nonneg : 0 ≤ D_r := by dsimp only [D_r]; positivity
  refine ⟨112 * D_r * K₁ ^ 2 * K₂ * H₀ + 8 * E₃, by positivity, ?_⟩
  intro h hh hh₀ Qf hQ_diff ξ η hξ hη
  have hh_ne : h ≠ 0 := hh.ne'
  have hH₀ : h ≤ H₀ := hh₀.trans (le_max_left _ _)
  let QP := cartesianCellAvg P₂ x₀ y₀ h h
  have hQP_val : ∀ m n : ℤ, QP m n =
      a₀ + a₁ * (x₀ + (m : ℝ) * h) + a₂ * (y₀ + (n : ℝ) * h) +
        a₃ * ((x₀ + (m : ℝ) * h) ^ 2 + h ^ 2 / 12) +
        a₄ * ((x₀ + (m : ℝ) * h) * (y₀ + (n : ℝ) * h)) +
        a₅ * ((y₀ + (n : ℝ) * h) ^ 2 + h ^ 2 / 12) := fun m n ↦
    cellAvg_biv_quad a₀ a₁ a₂ a₃ a₄ a₅ x₀ y₀ h h hh_ne hh_ne m n
  have hcP1 : cwenoCentralCoeffs QP 0 0 1 = (a₁ + 2 * a₃ * x₀ + a₄ * y₀) * h := by
    simp only [cwenoCentralCoeffs, hQP_val, Int.cast_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one]; ring
  have hcP2 : cwenoCentralCoeffs QP 0 0 2 = (a₂ + a₄ * x₀ + 2 * a₅ * y₀) * h := by
    simp only [cwenoCentralCoeffs, hQP_val, Int.cast_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one]; ring
  have hcP3 : cwenoCentralCoeffs QP 0 0 3 = a₃ * h ^ 2 := by
    simp only [cwenoCentralCoeffs, hQP_val, Int.cast_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one]; ring
  have hcP4 : cwenoCentralCoeffs QP 0 0 4 = a₅ * h ^ 2 := by
    simp only [cwenoCentralCoeffs, hQP_val, Int.cast_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one]; ring
  have hcP5 : cwenoCentralCoeffs QP 0 0 5 = a₄ * h ^ 2 := by
    simp only [cwenoCentralCoeffs, hQP_val, Int.cast_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one]; ring
  obtain ⟨hcd0, hcd1, hcd2, hcd3, hcd4, hcd5⟩ := cwenoCentralCoeffs_sub_le Qf QP hQ_diff
  have hcf_q : ∀ (k : Fin 6) (ck wk : ℝ), 0 ≤ wk → cwenoCentralCoeffs QP 0 0 k = ck * h ^ 2 →
      |cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k| ≤ wk * E₃ * h ^ 3 →
      |ck| + wk * E₃ * H₀ ≤ K₂ → |cwenoCentralCoeffs Qf 0 0 k| ≤ K₂ * h ^ 2 :=
    fun k ck wk hwk0 hck hdiff hK ↦ by
      have htri : |cwenoCentralCoeffs Qf 0 0 k| ≤ |cwenoCentralCoeffs QP 0 0 k| +
          |cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k| := by
        simpa using abs_add_le (cwenoCentralCoeffs QP 0 0 k)
          (cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k)
      have hqp : |cwenoCentralCoeffs QP 0 0 k| = |ck| * h ^ 2 := by
        rw [hck, abs_mul, abs_pow, abs_of_pos hh]
      have hwk : wk * E₃ * h ≤ wk * E₃ * H₀ := mul_le_mul_of_nonneg_left hH₀ (by positivity)
      calc |cwenoCentralCoeffs Qf 0 0 k|
          ≤ |cwenoCentralCoeffs QP 0 0 k| +
              |cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k| := htri
        _ ≤ |ck| * h ^ 2 + wk * E₃ * h ^ 3 := by rw [hqp]; exact add_le_add le_rfl hdiff
        _ = (|ck| + wk * E₃ * h) * h ^ 2 := by ring
        _ ≤ K₂ * h ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
  have hcf3 : |cwenoCentralCoeffs Qf 0 0 3| ≤ K₂ * h ^ 2 :=
    hcf_q 3 a₃ 2 (by norm_num) hcP3 (by linarith)
      (by have := le_max_left |a₃| (max |a₄| |a₅|); dsimp only [K₂]; linarith)
  have hcf4 : |cwenoCentralCoeffs Qf 0 0 4| ≤ K₂ * h ^ 2 :=
    hcf_q 4 a₅ 2 (by norm_num) hcP4 (by linarith)
      (by have := le_trans (le_max_right |a₄| |a₅|) (le_max_right |a₃| (max |a₄| |a₅|))
          dsimp only [K₂]; linarith)
  have hcf5 : |cwenoCentralCoeffs Qf 0 0 5| ≤ K₂ * h ^ 2 :=
    hcf_q 5 a₄ 1 zero_le_one hcP5 (by linarith)
      (by have := le_trans (le_max_left |a₄| |a₅|) (le_max_right |a₃| (max |a₄| |a₅|))
          dsimp only [K₂]; linarith [mul_nonneg hE₃ hH₀_nonneg])
  have hh2 : h ^ 2 ≤ H₀ ^ 2 := pow_le_pow_left₀ hh.le hH₀ 2
  have hcf_l : ∀ (k : Fin 6) (ck : ℝ), cwenoCentralCoeffs QP 0 0 k = ck * h →
      |cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k| ≤ E₃ * h ^ 3 →
      |ck| + E₃ * H₀ ^ 2 ≤ K₁ → |cwenoCentralCoeffs Qf 0 0 k| ≤ K₁ * h := fun k ck hck hdiff hK ↦ by
    have htri : |cwenoCentralCoeffs Qf 0 0 k| ≤ |cwenoCentralCoeffs QP 0 0 k| +
        |cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k| := by
      simpa using abs_add_le (cwenoCentralCoeffs QP 0 0 k)
        (cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k)
    have hqp : |cwenoCentralCoeffs QP 0 0 k| = |ck| * h := by rw [hck, abs_mul, abs_of_pos hh]
    have hE2 : E₃ * h ^ 2 ≤ E₃ * H₀ ^ 2 := mul_le_mul_of_nonneg_left hh2 hE₃
    calc |cwenoCentralCoeffs Qf 0 0 k|
        ≤ |cwenoCentralCoeffs QP 0 0 k| +
            |cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k| := htri
      _ ≤ |ck| * h + E₃ * h ^ 3 := by rw [hqp]; exact add_le_add le_rfl hdiff
      _ = (|ck| + E₃ * h ^ 2) * h := by ring
      _ ≤ K₁ * h := mul_le_mul_of_nonneg_right (by linarith) hh.le
  have hcf1 : |cwenoCentralCoeffs Qf 0 0 1| ≤ K₁ * h :=
    hcf_l 1 (a₁ + 2 * a₃ * x₀ + a₄ * y₀) hcP1 hcd1 (le_max_left _ _)
  have hcf2 : |cwenoCentralCoeffs Qf 0 0 2| ≤ K₁ * h :=
    hcf_l 2 (a₂ + a₄ * x₀ + 2 * a₅ * y₀) hcP2 hcd2 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hcf_qh : ∀ k : Fin 6,
      |cwenoCentralCoeffs Qf 0 0 k| ≤ K₂ * h ^ 2 → |cwenoCentralCoeffs Qf 0 0 k| ≤ K₁ * h :=
    fun k hk ↦ hk.trans ((by ring : K₂ * h ^ 2 = (K₂ * h) * h).trans_le
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hH₀ hK₂_nonneg).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))) hh.le))
  let B₀ : ℝ := 8 * K₁ ^ 2 * h ^ 2
  have hB₀_nonneg : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hβ_B₀ : ∀ m : Fin 5, cwenoSmoothness Qf 0 0 m ≤ B₀ := fun m ↦
    (cwenoSmoothness_le_eight_sq Qf hcf1 hcf2
      (hcf_qh 3 hcf3) (hcf_qh 4 hcf4) (hcf_qh 5 hcf5) m).trans_eq (by dsimp only [B₀]; ring)
  have hnl :
      |cwenoReconPoly ε r Qf 0 0 (ξ, η) -
          ∑ k : Fin 6, cwenoCentralCoeffs Qf 0 0 k * cwenoBasis k (ξ, η)| ≤
        (112 * D_r * K₁ ^ 2 * K₂ * H₀) * h ^ 3 := by
    have h1 := abs_cwenoReconPoly_sub_central_le hε hB₀_nonneg
      r Qf 0 0 hβ_B₀ hcf3 hcf4 hcf5 hξ hη
    have hB₀_le : B₀ ≤ 8 * K₁ ^ 2 * H₀ ^ 2 := by
      dsimp only [B₀]; exact mul_le_mul_of_nonneg_left hh2 (by positivity)
    have hpow_le : (r : ℝ) * (ε + B₀) ^ (r - 1) / ε ^ r ≤ D_r := by dsimp only [D_r]; gcongr
    have h2 : 14 * ((r : ℝ) * (ε + B₀) ^ (r - 1) / ε ^ r) * B₀ * (K₂ * h ^ 2) ≤
        14 * D_r * B₀ * (K₂ * h ^ 2) := by gcongr
    have h3 : 14 * D_r * B₀ * (K₂ * h ^ 2) = (112 * D_r * K₁ ^ 2 * K₂ * h) * h ^ 3 := by
      dsimp only [B₀]; ring
    have h4 : (112 * D_r * K₁ ^ 2 * K₂ * h) * h ^ 3 ≤ (112 * D_r * K₁ ^ 2 * K₂ * H₀) * h ^ 3 := by
      gcongr
    linarith
  let w : ℝ × ℝ := (x₀ + ξ * h / 2, y₀ + η * h / 2)
  have hquad_w : (∑ k : Fin 6, cwenoCentralCoeffs QP 0 0 k * cwenoBasis k (ξ, η)) = P₂ w := by
    have hq := cwenoCentralPoly_exact_of_quadratic a₀ a₁ a₂ a₃ a₄ a₅ x₀ y₀ h h hh_ne hh_ne 0 0 w
    have hxi_w : 2 * (w.1 - (x₀ + ((0 : ℤ) : ℝ) * h)) / h = ξ := by
      dsimp [w]; field_simp [hh_ne]; ring
    have heta_w : 2 * (w.2 - (y₀ + ((0 : ℤ) : ℝ) * h)) / h = η := by
      dsimp [w]; field_simp [hh_ne]; ring
    rw [hxi_w, heta_w] at hq; exact hq
  have hcent_P₂ :
      |∑ k : Fin 6, cwenoCentralCoeffs Qf 0 0 k * cwenoBasis k (ξ, η) - P₂ w| ≤ 8 * E₃ * h ^ 3 := by
    rw [← hquad_w, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Fin.sum_univ_six]
    have hb := abs_cwenoBasis_le_one hξ hη
    have hbnd : ∀ (k : Fin 6) (B1 : ℝ),
        |cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k| ≤ B1 →
        |(cwenoCentralCoeffs Qf 0 0 k - cwenoCentralCoeffs QP 0 0 k) * cwenoBasis k (ξ, η)| ≤ B1 :=
      fun k B1 hd ↦ by rw [abs_mul]; nlinarith [hb k, abs_nonneg (cwenoCentralCoeffs Qf 0 0 k -
        cwenoCentralCoeffs QP 0 0 k), abs_nonneg (cwenoBasis k (ξ, η))]
    linarith [hbnd 0 _ hcd0, hbnd 1 _ hcd1, hbnd 2 _ hcd2, hbnd 3 _ hcd3, hbnd 4 _ hcd4,
      hbnd 5 _ hcd5]
  have htot : cwenoReconPoly ε r Qf 0 0 (ξ, η) - P₂ w =
      (cwenoReconPoly ε r Qf 0 0 (ξ, η) -
        ∑ k : Fin 6, cwenoCentralCoeffs Qf 0 0 k * cwenoBasis k (ξ, η)) +
      (∑ k : Fin 6, cwenoCentralCoeffs Qf 0 0 k * cwenoBasis k (ξ, η) - P₂ w) := by ring
  change |cwenoReconPoly ε r Qf 0 0 (ξ, η) - P₂ w| ≤ _; rw [htot]
  linarith [abs_add_le (cwenoReconPoly ε r Qf 0 0 (ξ, η) -
        ∑ k : Fin 6, cwenoCentralCoeffs Qf 0 0 k * cwenoBasis k (ξ, η))
      (∑ k : Fin 6, cwenoCentralCoeffs Qf 0 0 k * cwenoBasis k (ξ, η) - P₂ w)]

/-- **Third-order local accuracy ($O(h^3)$) of the nonlinear 2D CWENO3 reconstruction on $C^3$
functions (Section 5, lines 1255 and 1270)**: for any $\varepsilon > 0$, $r \in \mathbb{N}$,
$f \in C^3(\mathbb{R}^2, \mathbb{R})$, base point $(x_0, y_0)$, and mesh-size bound $h_0$, there
exists a constant $C \ge 0$ such that for every $0 < h \le h_0$ and all reference coordinates
$(\xi, \eta) \in [-1, 1]^2$,
$|q_{0,0}(\xi, \eta) - f(x_0 + \xi h / 2, y_0 + \eta h / 2)| \le C h^3$. -/
theorem exists_cwenoReconPoly_sub_exact_le {ε : ℝ} (hε : 0 < ε) (r : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x₀ y₀ h₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ ξ η : ℝ, |ξ| ≤ 1 → |η| ≤ 1 →
        |cwenoReconPoly ε r (cartesianCellAvg f x₀ y₀ h h) 0 0 (ξ, η) -
          f (x₀ + ξ * h / 2, y₀ + η * h / 2)| ≤ C * h ^ 3 := by
  let p₀ : ℝ × ℝ := (x₀, y₀)
  let L₁ := fderiv ℝ f p₀; let L₂ := fderiv ℝ (fderiv ℝ f) p₀
  let u₁ : ℝ := L₁ (1, 0); let u₂ : ℝ := L₁ (0, 1)
  let a₃ : ℝ := (1 / 2 : ℝ) * L₂ (1, 0) (1, 0)
  let a₄ : ℝ := (1 / 2 : ℝ) * (L₂ (1, 0) (0, 1) + L₂ (0, 1) (1, 0))
  let a₅ : ℝ := (1 / 2 : ℝ) * L₂ (0, 1) (0, 1)
  let a₀ : ℝ := f p₀ - u₁ * x₀ - u₂ * y₀ + a₃ * x₀ ^ 2 + a₄ * (x₀ * y₀) + a₅ * y₀ ^ 2
  let a₁ : ℝ := u₁ - 2 * a₃ * x₀ - a₄ * y₀; let a₂ : ℝ := u₂ - a₄ * x₀ - 2 * a₅ * y₀
  let P₂ : ℝ × ℝ → ℝ := fun w ↦
    a₀ + a₁ * w.1 + a₂ * w.2 + a₃ * w.1 ^ 2 + a₄ * (w.1 * w.2) + a₅ * w.2 ^ 2
  have hf_sub_P₂ : ∀ w : ℝ × ℝ, f w - P₂ w = ContDiff.taylorRemainder2 f p₀ (w - p₀) := fun w ↦ by
    have hP₂ := biv_taylor2_poly_eq f x₀ y₀ w
    change P₂ w = f p₀ + L₁ (w - p₀) + (1 / 2 : ℝ) * L₂ (w - p₀) (w - p₀) at hP₂
    rw [hP₂, ContDiff.taylorRemainder2_apply, add_sub_cancel, smul_eq_mul]; ring
  obtain ⟨M₃, hM₃_nonneg, hM₃⟩ := exists_taylorRemainder2_bound hf x₀ y₀ h₀
  let E₃ : ℝ := (9 / 16 : ℝ) * M₃
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ :=
    cwenoReconPoly_sub_quad_le hε r a₀ a₁ a₂ a₃ a₄ a₅ x₀ y₀ h₀ E₃ (by positivity)
  refine ⟨C₁ + (1 / 48 : ℝ) * M₃, by positivity, fun h hh hh₀ ξ η hξ hη ↦ ?_⟩
  have hH₀ : h ≤ max h₀ 0 := hh₀.trans (le_max_left _ _)
  have hQ_diff : ∀ m n : ℤ, |m| ≤ 1 → |n| ≤ 1 →
      |cartesianCellAvg f x₀ y₀ h h m n - cartesianCellAvg P₂ x₀ y₀ h h m n| ≤ E₃ * h ^ 3 :=
    fun m n hm hn ↦ cartesianCellAvg_sub_le_of_pt_le hf.continuous (by dsimp [P₂]; fun_prop)
      x₀ y₀ h (E₃ * h ^ 3) hh m n fun x hx y hy ↦ by
        have hm_r : |(m : ℝ)| ≤ 1 := by exact_mod_cast hm
        have hn_r : |(n : ℝ)| ≤ 1 := by exact_mod_cast hn
        have hx_b : |x - x₀| ≤ (3 / 2 : ℝ) * h := by
          rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, (abs_le.mp hm_r).1,
            (abs_le.mp hm_r).2]
        have hy_b : |y - y₀| ≤ (3 / 2 : ℝ) * h := by
          rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2, (abs_le.mp hn_r).1,
            (abs_le.mp hn_r).2]
        rw [hf_sub_P₂]
        calc |ContDiff.taylorRemainder2 f p₀ ((x, y) - p₀)|
            ≤ (1 / 6 : ℝ) * M₃ * ‖(x, y) - p₀‖ ^ 3 :=
              hM₃ _ (by rw [Prod.norm_def]; exact (max_le hx_b hy_b).trans (by linarith))
          _ ≤ (1 / 6 : ℝ) * M₃ * ((3 / 2 : ℝ) * h) ^ 3 := by
              gcongr; rw [Prod.norm_def]; exact max_le hx_b hy_b
          _ = E₃ * h ^ 3 := by dsimp [E₃]; ring
  let w : ℝ × ℝ := (x₀ + ξ * h / 2, y₀ + η * h / 2)
  have hP₂_f : |P₂ w - f w| ≤ (1 / 48 : ℝ) * M₃ * h ^ 3 := by
    have hw1 : |w.1 - x₀| ≤ (1 / 2 : ℝ) * h := by
      dsimp [w]; rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hh,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
    have hw2 : |w.2 - y₀| ≤ (1 / 2 : ℝ) * h := by
      dsimp [w]; rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hh,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
    rw [abs_sub_comm, hf_sub_P₂]
    calc |ContDiff.taylorRemainder2 f p₀ (w - p₀)|
        ≤ (1 / 6 : ℝ) * M₃ * ‖w - p₀‖ ^ 3 :=
          hM₃ _ (by rw [Prod.norm_def]; exact (max_le hw1 hw2).trans (by linarith))
      _ ≤ (1 / 6 : ℝ) * M₃ * ((1 / 2 : ℝ) * h) ^ 3 := by
          gcongr; rw [Prod.norm_def]; exact max_le hw1 hw2
      _ = (1 / 48 : ℝ) * M₃ * h ^ 3 := by ring
  have h1 := hC₁ h hh hh₀ (cartesianCellAvg f x₀ y₀ h h) hQ_diff ξ η hξ hη
  have htot : cwenoReconPoly ε r (cartesianCellAvg f x₀ y₀ h h) 0 0 (ξ, η) - f w =
      (cwenoReconPoly ε r (cartesianCellAvg f x₀ y₀ h h) 0 0 (ξ, η) - P₂ w) + (P₂ w - f w) := by
        ring
  change |cwenoReconPoly ε r (cartesianCellAvg f x₀ y₀ h h) 0 0 (ξ, η) - f w| ≤ _; rw [htot]
  linarith [abs_add_le (cwenoReconPoly ε r (cartesianCellAvg f x₀ y₀ h h) 0 0 (ξ, η) - P₂ w)
    (P₂ w - f w)]

end QuadraticExactness

/-! ### 4. Discrete Linear Stability Criterion (Section 4.1) -/

section LinearStability

/-- **Spectral instability outside the unit disk (Section 4.1, line 720)**: for a discrete linear
evolution step $U^{n+1} = B U^n$, if $B$ possesses a nonzero eigenvector $v \ne 0$ with eigenvalue
$\mu \in \mathbb{C}$ satisfying $1 < \|\mu\|$, then the iterates $\|B^n v\|$ grow unboundedly as
$n \to \infty$, proving that having all eigenvalues inside the closed unit disk is necessary for
linear stability. -/
theorem spectral_instability_of_eigenvalue_gt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (B : E →L[ℂ] E) {v : E} (hv : v ≠ 0) {μ : ℂ} (hμ : 1 < ‖μ‖)
    (heig : B v = μ • v) (M : ℝ) :
    ∃ n : ℕ, M < ‖(B ^ n) v‖ := by
  have hiter : ∀ n : ℕ, (B ^ n) v = μ ^ n • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, heig, map_smul,
        ih, smul_smul, pow_succ, mul_comm]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htend : Tendsto (fun n : ℕ ↦ ‖μ‖ ^ n * ‖v‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const hv_pos
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (M + 1)).exists
  refine ⟨n, ?_⟩
  rw [hiter n, norm_smul, norm_pow]
  linarith

end LinearStability

end Papers.arxiv_2512_16359
