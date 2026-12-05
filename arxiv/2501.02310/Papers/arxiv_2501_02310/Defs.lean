module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siqi Wei, Victoria Guenter, Raymond J.
   Spiteri, "Improving the stability and efficiency of high-order operator-splitting methods",
   arXiv:2501.02310, https://arxiv.org/abs/2501.02310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.FractionalStep
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions, Runge–Kutta Sub-Integrators, FSRK Stability Functions, and Splitting Tableaus

Core definitions and sub-integrator characterizations for Wei, Guenter, and Spiteri,
*"Improving the stability and efficiency of high-order operator-splitting methods"*
(`arXiv:2501.02310`).

## Main declarations

- `Papers.arxiv_2501_02310.strangTwoSplit_fractionalStep_eq`: three-substep Strang decomposition.
- `Papers.arxiv_2501_02310.forwardEulerTableau_stabilityFunction`,
  `Papers.arxiv_2501_02310.kuttaRK3Tableau`,
  `Papers.arxiv_2501_02310.kuttaRK3Tableau_stabilityFunction`,
  `Papers.arxiv_2501_02310.sdirk23Gamma`,
  `Papers.arxiv_2501_02310.sdirk23Tableau`,
  `Papers.arxiv_2501_02310.sdirk23Tableau_stabilityFunction`,
  `Papers.arxiv_2501_02310.sdirk23Tableau_isAStable`: Runge–Kutta sub-integrators and their
  complex linear stability functions.
- `Papers.arxiv_2501_02310.fsrkStabilityFunction`,
  `Papers.arxiv_2501_02310.drStabilityFunction`,
  `Papers.arxiv_2501_02310.rdStabilityFunction`,
  `Papers.arxiv_2501_02310.IsInPracticalStabilityRegion`,
  `Papers.arxiv_2501_02310.IsRightmostNegativeXIntercept`: bivariate and single-variable FSRK
  stability functions and practical stability region definitions.
- `Papers.arxiv_2501_02310.ruthTwoSplit`,
  `Papers.arxiv_2501_02310.aks3PrintedTwoSplit`,
  `Papers.arxiv_2501_02310.os437MinLEMPrintedTwoSplit`,
  `Papers.arxiv_2501_02310.os437DRMinXPrintedTwoSplit`: classical and optimized two-split
  operator-splitting methods studied in the paper.
- `Papers.arxiv_2501_02310.monodomainReactionRHS`,
  `Papers.arxiv_2501_02310.monodomainDiffusionRHS`,
  `Papers.arxiv_2501_02310.monodomainFullRHS`,
  `Papers.arxiv_2501_02310.mrmsError`: monodomain reaction–diffusion operator split and mixed
  root-mean-square error metric.

## Source correspondence

- `beat_ruth_thesis.tex` (`arXiv:2501.02310`):
  - Section 1:
    - `\cref{eq:Strang}`: `strangTwoSplit_fractionalStep_eq`.
    - `\cref{eq:fsrk_stab}`: `fsrkStabilityFunction`.
  - Section 2.1, `\cref{tab:Ruthcoeff}`: `ruthTwoSplit`.
  - Section 2.3, `\cref{tab:Emb32AKScoeff}`: `aks3PrintedTwoSplit`.
  - Section 2.4, `\cref{eq:fsrk_stab_single_var_dr}`,
    `\cref{eq:fsrk_stab_single_var_rd}`: `drStabilityFunction`, `rdStabilityFunction`,
    `stabilitySublevelSet`, `IsInPracticalStabilityRegion`, `IsRightmostNegativeXIntercept`.
  - Section 3.1, `\cref{tab:osftscoeff}`:
    `os437MinLEMPrintedTwoSplit`.
  - Section 3.2: `forwardEulerTableau_stabilityFunction`,
    `kuttaRK3Tableau`, `kuttaRK3Tableau_stabilityFunction`, `sdirk23Gamma`, `sdirk23Tableau`,
    `sdirk23Tableau_stabilityFunction`, `sdirk23Tableau_isAStable`.
  - Section 4, `\cref{niederer}`, `\cref{tab:os437DR_minx}`:
    `os437DRMinXPrintedTwoSplit`, `monodomainReactionRHS`, `monodomainDiffusionRHS`,
    `monodomainFullRHS`, `mrmsError`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and `FSRKStability.lean` for the
right half-plane amplification comparison in Section 4.4.
-/

@[expose] public section

open NumericalAnalysis

namespace Papers.arxiv_2501_02310

/-! ### Three-Substep Evaluation of Strang Splitting -/

section StrangEvaluation

/-- Evaluating `strangTwoSplit.fractionalStep` when `φ₂ 0` is the identity recovers the classical
three-substep composition `φ₁ ((1 / 2) * dt) (φ₂ dt (φ₁ ((1 / 2) * dt) x))`. -/
theorem strangTwoSplit_fractionalStep_eq {E : Type*} {φ₁ φ₂ : ℝ → E → E}
    (hφ₂_zero : ∀ y : E, φ₂ 0 y = y) (dt : ℝ) (x : E) :
    strangTwoSplit.fractionalStep φ₁ φ₂ dt x =
      φ₁ ((1 / 2) * dt) (φ₂ dt (φ₁ ((1 / 2) * dt) x)) := by
  rw [TwoSplitMethod.fractionalStep_def]
  simp [List.finRange_succ, hφ₂_zero]

end StrangEvaluation

/-! ### Forward Euler, Kutta's Explicit RK3, and Nørsett's SDIRK(2,3) -/

section SubIntegrators

/-- Explicit linear stability function `R_FE(z) = 1 + z` of Forward Euler. -/
theorem forwardEulerTableau_stabilityFunction (z : ℂ) :
    forwardEulerTableau.stabilityFunction z = 1 + z := by
  have hpencil : forwardEulerTableau.stabilityPencil z = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [ButcherTableau.stabilityPencil_apply]
  have hdet : (forwardEulerTableau.stabilityPencil z).det ≠ 0 := by
    rw [hpencil, Matrix.det_one]
    exact one_ne_zero
  rw [forwardEulerTableau.stabilityFunction_of_det_ne_zero hdet, hpencil, inv_one,
    Matrix.one_mulVec]
  simp [ButcherTableau.complexWeights_apply, dotProduct]

/-- Kutta's classical 3-stage explicit third-order Runge–Kutta tableau (`c = (0, 1/2, 1)`,
`b = (1/6, 2/3, 1/6)`, `a₁₀ = 1/2`, `a₂₀ = -1`, `a₂₁ = 2`). -/
noncomputable def kuttaRK3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 0 => -1
    | 2, 1 => 2
    | _, _ => 0
  weights := fun i ↦
    match i.1 with
    | 0 => 1 / 6
    | 1 => 2 / 3
    | _ => 1 / 6
  nodes := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | _ => 1

/-- Definitional unfolding of `kuttaRK3Tableau`. -/
lemma kuttaRK3Tableau_def :
    kuttaRK3Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1 / 2
          | 2, 0 => -1
          | 2, 1 => 2
          | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma kuttaRK3Tableau_matrix_apply (i j : Fin 3) :
    kuttaRK3Tableau.matrix i j =
      match i.1, j.1 with
      | 1, 0 => 1 / 2
      | 2, 0 => -1
      | 2, 1 => 2
      | _, _ => 0 := rfl

@[simp, grind =] lemma kuttaRK3Tableau_weights_apply (i : Fin 3) :
    kuttaRK3Tableau.weights i =
      match i.1 with
      | 0 => 1 / 6
      | 1 => 2 / 3
      | _ => 1 / 6 := rfl

@[simp, grind =] lemma kuttaRK3Tableau_nodes_apply (i : Fin 3) :
    kuttaRK3Tableau.nodes i =
      match i.1 with
      | 0 => 0
      | 1 => 1 / 2
      | _ => 1 := rfl

/-- Kutta's RK3 tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem kuttaRK3Tableau_isNodeConsistent : kuttaRK3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three]
  norm_num

/-- Kutta's RK3 tableau is explicit (`a_{ij} = 0` for `i ≤ j`). -/
theorem kuttaRK3Tableau_isExplicit : kuttaRK3Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij
  fin_cases i
  all_goals fin_cases j <;> simp at hij ⊢

/-- Kutta's RK3 tableau satisfies all classical order-3 Butcher conditions. -/
theorem kuttaRK3Tableau_isOrderThree : kuttaRK3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [Fin.sum_univ_three]

/-- Determinant of Kutta's RK3 stability pencil: `det(I_3 - z A_ℂ) = 1` for all `z : ℂ`. -/
theorem det_kuttaRK3Tableau_stabilityPencil (z : ℂ) :
    (kuttaRK3Tableau.stabilityPencil z).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [ButcherTableau.stabilityPencil_apply]

/-- Explicit cubic stability polynomial `R_RK3(z) = 1 + z + z ^ 2 / 2 + z ^ 3 / 6` for Kutta's
third-order method. -/
@[simp, grind =] theorem kuttaRK3Tableau_stabilityFunction (z : ℂ) :
    kuttaRK3Tableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  have hdet : (kuttaRK3Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_kuttaRK3Tableau_stabilityPencil]
    exact one_ne_zero
  rw [kuttaRK3Tableau.stabilityFunction_eq_det_div hdet, det_kuttaRK3Tableau_stabilityPencil,
    div_one, Matrix.det_fin_three]
  simp [ButcherTableau.stabilityPencil_apply, ButcherTableau.complexWeights_apply]
  ring

/-- Kutta's explicit RK3 tableau is not `A`-stable (`|R_RK3(-3)| = |-2| = 2 > 1`). -/
theorem not_kuttaRK3Tableau_isAStable : ¬ kuttaRK3Tableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro hA
  have h3 := (hA (-3) (by simp)).2
  rw [kuttaRK3Tableau_stabilityFunction] at h3
  norm_num at h3

/-- Diagonal parameter `γ = (3 + √3) / 6` of the 2-stage third-order SDIRK(2,3) method. -/
noncomputable def sdirk23Gamma : ℝ := (3 + Real.sqrt 3) / 6

/-- Definitional unfolding of `sdirk23Gamma`. -/
lemma sdirk23Gamma_def : sdirk23Gamma = (3 + Real.sqrt 3) / 6 := rfl

/-- Characteristic quadratic identity `6 γ^2 - 6 γ + 1 = 0` for `sdirk23Gamma`. -/
theorem sdirk23Gamma_sq : 6 * sdirk23Gamma ^ 2 - 6 * sdirk23Gamma + 1 = 0 := by
  rw [sdirk23Gamma_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 6 : ℝ) * hsq

/-- Positivity `0 < sdirk23Gamma`. -/
theorem sdirk23Gamma_pos : 0 < sdirk23Gamma := by
  rw [sdirk23Gamma_def]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Nonvanishing `sdirk23Gamma ≠ 0`. -/
theorem sdirk23Gamma_ne_zero : sdirk23Gamma ≠ 0 := sdirk23Gamma_pos.ne'

/-- Nørsett's 2-stage third-order SDIRK(2,3) Butcher tableau with `γ = (3 + √3) / 6`:
`A = [[γ, 0], [1 - 2γ, γ]]`, `b = [1/2, 1/2]`, `c = [γ, 1 - γ]`. -/
noncomputable def sdirk23Tableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => sdirk23Gamma
    | 1, 0 => 1 - 2 * sdirk23Gamma
    | 1, 1 => sdirk23Gamma
    | _, _ => 0
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.1 with | 0 => sdirk23Gamma | _ => 1 - sdirk23Gamma

/-- Definitional unfolding of `sdirk23Tableau`. -/
lemma sdirk23Tableau_def :
    sdirk23Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => sdirk23Gamma
          | 1, 0 => 1 - 2 * sdirk23Gamma
          | 1, 1 => sdirk23Gamma
          | _, _ => 0,
        fun _ ↦ 1 / 2,
        fun i ↦ match i.1 with | 0 => sdirk23Gamma | _ => 1 - sdirk23Gamma⟩ := rfl

@[simp, grind =] lemma sdirk23Tableau_matrix_apply (i j : Fin 2) :
    sdirk23Tableau.matrix i j =
      match i.1, j.1 with
      | 0, 0 => sdirk23Gamma
      | 1, 0 => 1 - 2 * sdirk23Gamma
      | 1, 1 => sdirk23Gamma
      | _, _ => 0 := rfl

@[simp, grind =] lemma sdirk23Tableau_weights_apply (i : Fin 2) :
    sdirk23Tableau.weights i = 1 / 2 := rfl

@[simp, grind =] lemma sdirk23Tableau_nodes_apply (i : Fin 2) :
    sdirk23Tableau.nodes i = match i.1 with | 0 => sdirk23Gamma | _ => 1 - sdirk23Gamma := rfl

/-- The SDIRK(2,3) tableau is node-consistent. -/
theorem sdirk23Tableau_isNodeConsistent : sdirk23Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]
  ring

/-- The SDIRK(2,3) tableau is diagonally implicit. -/
theorem sdirk23Tableau_isDiagonallyImplicit : sdirk23Tableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i
  all_goals fin_cases j <;> simp at hij ⊢

/-- The SDIRK(2,3) tableau is not explicit (`a₀₀ = γ ≠ 0`). -/
theorem not_sdirk23Tableau_isExplicit : ¬ sdirk23Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro hExp
  have h00 := hExp 0 0 (le_refl 0)
  simp [sdirk23Gamma_ne_zero] at h00

/-- The SDIRK(2,3) tableau satisfies all classical order-3 Butcher conditions. -/
theorem sdirk23Tableau_isOrderThree : sdirk23Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  have hγ := sdirk23Gamma_sq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp
  · simp [Fin.sum_univ_two]
    ring
  · simp only [sdirk23Tableau_weights_apply, one_div, sdirk23Tableau_nodes_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
    calc
      2⁻¹ * sdirk23Gamma ^ 2 + 2⁻¹ * (1 - sdirk23Gamma) ^ 2
          = 3⁻¹ + (1 / 6 : ℝ) * (6 * sdirk23Gamma ^ 2 - 6 * sdirk23Gamma + 1) := by ring
      _ = 3⁻¹ := by rw [hγ, mul_zero, add_zero]
  · simp only [sdirk23Tableau_weights_apply, one_div, sdirk23Tableau_matrix_apply,
      sdirk23Tableau_nodes_apply, Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.mod_succ, Fin.val_eq_zero_iff, one_ne_zero, imp_self, implies_true,
      mul_zero, zero_mul, add_zero]
    calc
      2⁻¹ * sdirk23Gamma * sdirk23Gamma +
          (2⁻¹ * (1 - 2 * sdirk23Gamma) * sdirk23Gamma +
            2⁻¹ * sdirk23Gamma * (1 - sdirk23Gamma))
          = 6⁻¹ + (-1 / 6 : ℝ) * (6 * sdirk23Gamma ^ 2 - 6 * sdirk23Gamma + 1) := by ring
      _ = 6⁻¹ := by rw [hγ, mul_zero, add_zero]

/-- Determinant of the SDIRK(2,3) stability pencil: `det(I_2 - z A_ℂ) = (1 - γ z)^2`. -/
theorem det_sdirk23Tableau_stabilityPencil (z : ℂ) :
    (sdirk23Tableau.stabilityPencil z).det = (1 - (sdirk23Gamma : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [ButcherTableau.stabilityPencil_apply]
  ring

/-- Rational linear stability function of SDIRK(2,3) away from the pole `γ z = 1`, matching
both the partial-fraction expression in Section 3.2 and the reduced rational form. -/
theorem sdirk23Tableau_stabilityFunction {z : ℂ} (hz : (sdirk23Gamma : ℂ) * z ≠ 1) :
    sdirk23Tableau.stabilityFunction z =
      1 - z ^ 2 * (2 * (sdirk23Gamma : ℂ) - 1) / (2 * ((sdirk23Gamma : ℂ) * z - 1) ^ 2) -
        z / ((sdirk23Gamma : ℂ) * z - 1) := by
  have h2 : 1 - (sdirk23Gamma : ℂ) * z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h2_rev : 1 - z * (sdirk23Gamma : ℂ) ≠ 0 := by
    rwa [mul_comm]
  have hdet : (sdirk23Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_sdirk23Tableau_stabilityPencil]
    exact pow_ne_zero 2 h2
  have hlin_eq : (sdirk23Gamma : ℂ) * z - 1 = -(1 - (sdirk23Gamma : ℂ) * z) := by ring
  have hsq_eq : ((sdirk23Gamma : ℂ) * z - 1) ^ 2 = (1 - (sdirk23Gamma : ℂ) * z) ^ 2 := by ring
  rw [sdirk23Tableau.stabilityFunction_eq_det_div hdet, det_sdirk23Tableau_stabilityPencil,
    Matrix.det_fin_two, hsq_eq, hlin_eq]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply,
    sdirk23Tableau_weights_apply, sdirk23Tableau_matrix_apply, smul_eq_mul,
    Fin.isValue, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero, Fin.val_zero, Fin.val_one]
  push_cast
  have hden2 : 1 - z * (sdirk23Gamma : ℂ) * 2 + z ^ 2 * (sdirk23Gamma : ℂ) ^ 2 ≠ 0 := by
    have heq : 1 - z * (sdirk23Gamma : ℂ) * 2 + z ^ 2 * (sdirk23Gamma : ℂ) ^ 2 =
        (1 - z * (sdirk23Gamma : ℂ)) ^ 2 := by ring
    rw [heq]
    exact pow_ne_zero 2 h2_rev
  field_simp [h2, h2_rev, pow_ne_zero 2 h2, pow_ne_zero 2 h2_rev, hden2]
  ring

/-- The 2-stage SDIRK(2,3) tableau is `A`-stable (`|R_SDIRK(2,3)(z)| ≤ 1` for `Re z ≤ 0`). -/
theorem sdirk23Tableau_isAStable : sdirk23Tableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro z hz_re
  have hγ_pos : 0 < sdirk23Gamma := sdirk23Gamma_pos
  have hγ_sq : 6 * sdirk23Gamma ^ 2 - 6 * sdirk23Gamma + 1 = 0 := sdirk23Gamma_sq
  have hden_re : 1 ≤ (1 - (sdirk23Gamma : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hden_ne : 1 - (sdirk23Gamma : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith
  have hden_rev : 1 - z * (sdirk23Gamma : ℂ) ≠ 0 := by
    rwa [mul_comm]
  have hz_ne : (sdirk23Gamma : ℂ) * z ≠ 1 := fun h1 ↦ hden_ne (sub_eq_zero.mpr h1.symm)
  have hdet_ne : (sdirk23Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_sdirk23Tableau_stabilityPencil]
    exact pow_ne_zero 2 hden_ne
  refine ⟨hdet_ne, ?_⟩
  rw [sdirk23Tableau_stabilityFunction hz_ne]
  have hlin_eq : (sdirk23Gamma : ℂ) * z - 1 = -(1 - (sdirk23Gamma : ℂ) * z) := by ring
  have hsq_eq : ((sdirk23Gamma : ℂ) * z - 1) ^ 2 = (1 - (sdirk23Gamma : ℂ) * z) ^ 2 := by ring
  have hden2 : 1 - z * (sdirk23Gamma : ℂ) * 2 + z ^ 2 * (sdirk23Gamma : ℂ) ^ 2 ≠ 0 := by
    have heq : 1 - z * (sdirk23Gamma : ℂ) * 2 + z ^ 2 * (sdirk23Gamma : ℂ) ^ 2 =
        (1 - z * (sdirk23Gamma : ℂ)) ^ 2 := by ring
    rw [heq]
    exact pow_ne_zero 2 hden_rev
  have hrew :
      1 - z ^ 2 * (2 * (sdirk23Gamma : ℂ) - 1) / (2 * ((sdirk23Gamma : ℂ) * z - 1) ^ 2) -
          z / ((sdirk23Gamma : ℂ) * z - 1) =
        (1 + (1 - 2 * (sdirk23Gamma : ℂ)) * z +
            ((sdirk23Gamma : ℂ) ^ 2 - 2 * (sdirk23Gamma : ℂ) + 1 / 2) * z ^ 2) /
          (1 - (sdirk23Gamma : ℂ) * z) ^ 2 := by
    rw [hsq_eq, hlin_eq]
    field_simp [hden_ne, hden_rev, pow_ne_zero 2 hden_ne, pow_ne_zero 2 hden_rev, hden2]
    ring
  have hden_norm_pos : (0 : ℝ) < ‖(1 - (sdirk23Gamma : ℂ) * z) ^ 2‖ :=
    norm_pos_iff.mpr (pow_ne_zero 2 hden_ne)
  rw [hrew, norm_div, div_le_one hden_norm_pos]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pow, ← pow_mul]
  have hnorm4 : ‖1 - (sdirk23Gamma : ℂ) * z‖ ^ (2 * 2) =
      (‖1 - (sdirk23Gamma : ℂ) * z‖ ^ 2) ^ 2 := by ring
  rw [hnorm4]
  set x : ℝ := -z.re
  have hx : 0 ≤ x := neg_nonneg.mpr hz_re
  have hz_mk : z = ⟨-x, z.im⟩ := by
    apply Complex.ext <;> simp [x]
  have hden_mk : 1 - (sdirk23Gamma : ℂ) * z = ⟨1 + sdirk23Gamma * x, -(sdirk23Gamma * z.im)⟩ := by
    rw [hz_mk]
    apply Complex.ext <;> simp
  have hnum_mk :
      1 + (1 - 2 * (sdirk23Gamma : ℂ)) * z +
          ((sdirk23Gamma : ℂ) ^ 2 - 2 * (sdirk23Gamma : ℂ) + 1 / 2) * z ^ 2 =
        ⟨1 - (1 - 2 * sdirk23Gamma) * x +
            (sdirk23Gamma ^ 2 - 2 * sdirk23Gamma + 1 / 2) * (x ^ 2 - z.im ^ 2),
          (1 - 2 * sdirk23Gamma) * z.im -
            2 * (sdirk23Gamma ^ 2 - 2 * sdirk23Gamma + 1 / 2) * x * z.im⟩ := by
    rw [hz_mk]
    apply Complex.ext
    · simp [sq]
      ring
    · simp [sq]
      ring
  rw [hden_mk, hnum_mk, Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
  have hpoly :
      ((1 + sdirk23Gamma * x) * (1 + sdirk23Gamma * x) +
          -(sdirk23Gamma * z.im) * -(sdirk23Gamma * z.im)) ^ 2 -
        ((1 - (1 - 2 * sdirk23Gamma) * x +
            (sdirk23Gamma ^ 2 - 2 * sdirk23Gamma + 1 / 2) * (x ^ 2 - z.im ^ 2)) *
          (1 - (1 - 2 * sdirk23Gamma) * x +
            (sdirk23Gamma ^ 2 - 2 * sdirk23Gamma + 1 / 2) * (x ^ 2 - z.im ^ 2)) +
          ((1 - 2 * sdirk23Gamma) * z.im -
            2 * (sdirk23Gamma ^ 2 - 2 * sdirk23Gamma + 1 / 2) * x * z.im) *
          ((1 - 2 * sdirk23Gamma) * z.im -
            2 * (sdirk23Gamma ^ 2 - 2 * sdirk23Gamma + 1 / 2) * x * z.im)) =
      2 * x +
        (8 * sdirk23Gamma - 2) * x ^ 2 +
        (10 * sdirk23Gamma ^ 2 - 6 * sdirk23Gamma + 1) * x * (x ^ 2 + z.im ^ 2) +
        (4 * sdirk23Gamma ^ 3 - 5 * sdirk23Gamma ^ 2 + 2 * sdirk23Gamma - 1 / 4) *
          (x ^ 2 + z.im ^ 2) ^ 2 := by
    ring
  rw [← sub_nonneg, hpoly]
  have hγ_gt : 1 / 2 < sdirk23Gamma := by
    rw [sdirk23Gamma_def]
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hc2 : 0 ≤ 8 * sdirk23Gamma - 2 := by linarith
  have hc3 : 10 * sdirk23Gamma ^ 2 - 6 * sdirk23Gamma + 1 = 4 * sdirk23Gamma ^ 2 := by
    linear_combination hγ_sq
  have hc4 : 4 * sdirk23Gamma ^ 3 - 5 * sdirk23Gamma ^ 2 + 2 * sdirk23Gamma - 1 / 4 =
      ((4 * sdirk23Gamma - 1) / 6) * (6 * sdirk23Gamma ^ 2 - 6 * sdirk23Gamma + 1) +
        (4 * sdirk23Gamma - 1) / 12 := by ring
  have hc4_nn : 0 ≤ 4 * sdirk23Gamma ^ 3 - 5 * sdirk23Gamma ^ 2 + 2 * sdirk23Gamma - 1 / 4 := by
    rw [hc4, hγ_sq]
    linarith
  rw [hc3]
  positivity

end SubIntegrators

/-! ### FSRK Linear Stability Functions and Practical Stability Regions -/

section FSRKStabilityDefs

/-- Bivariate linear stability function `R(z^[1], z^[2])` of an `s`-stage two-split FSRK method
with stagewise sub-integrator stability functions `R₁ k, R₂ k : ℂ → ℂ`. -/
def fsrkStabilityFunction {s : ℕ} (M : TwoSplitMethod s)
    (R₁ R₂ : Fin s → ℂ → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ k : Fin s, R₁ k (M.weights1 k * z₁) * R₂ k (M.weights2 k * z₂)

/-- Definitional unfolding of `fsrkStabilityFunction`. -/
lemma fsrkStabilityFunction_def {s : ℕ} (M : TwoSplitMethod s)
    (R₁ R₂ : Fin s → ℂ → ℂ) (z₁ z₂ : ℂ) :
    fsrkStabilityFunction M R₁ R₂ z₁ z₂ =
      ∏ k : Fin s, R₁ k (M.weights1 k * z₁) * R₂ k (M.weights2 k * z₂) := rfl

/-- Single-variable diffusion–reaction (`DR`) FSRK stability function
`R_{DR}(z) = ∏_k R_k^{[D]}(ρ α_k^{[1]} z) R_k^{[R]}(α_k^{[2]} z)` with stiffness ratio
`ρ = λ^{[D]} / λ^{[R]}`. -/
def drStabilityFunction {s : ℕ} (M : TwoSplitMethod s)
    (R_D R_R : Fin s → ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  fsrkStabilityFunction M R_D R_R ((ρ : ℂ) * z) z

/-- Definitional unfolding of `drStabilityFunction`. -/
lemma drStabilityFunction_def {s : ℕ} (M : TwoSplitMethod s)
    (R_D R_R : Fin s → ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    drStabilityFunction M R_D R_R ρ z =
      ∏ k : Fin s, R_D k (M.weights1 k * ((ρ : ℂ) * z)) * R_R k (M.weights2 k * z) := rfl

/-- Single-variable reaction–diffusion (`RD`) FSRK stability function
`R_{RD}(z) = ∏_k R_k^{[R]}(α_k^{[1]} z) R_k^{[D]}(ρ α_k^{[2]} z)` with stiffness ratio
`ρ = λ^{[D]} / λ^{[R]}`. -/
def rdStabilityFunction {s : ℕ} (M : TwoSplitMethod s)
    (R_D R_R : Fin s → ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  fsrkStabilityFunction M R_R R_D z ((ρ : ℂ) * z)

/-- Definitional unfolding of `rdStabilityFunction`. -/
lemma rdStabilityFunction_def {s : ℕ} (M : TwoSplitMethod s)
    (R_D R_R : Fin s → ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    rdStabilityFunction M R_D R_R ρ z =
      ∏ k : Fin s, R_R k (M.weights1 k * z) * R_D k (M.weights2 k * ((ρ : ℂ) * z)) := rfl

/-- Linear stability sublevel set `{z ∈ ℂ | ‖R z‖ ≤ 1}`. -/
def stabilitySublevelSet (R : ℂ → ℂ) : Set ℂ := {z : ℂ | ‖R z‖ ≤ 1}

/-- Membership in the practical stability region: the connected component of `{z | ‖R z‖ ≤ 1}`
containing the origin intersected with the strip `{z | xHat ≤ Re z ≤ 0}`. -/
def IsInPracticalStabilityRegion (R : ℂ → ℂ) (xHat : ℝ) (z : ℂ) : Prop :=
  z ∈ connectedComponentIn (stabilitySublevelSet R) 0 ∧ xHat ≤ z.re ∧ z.re ≤ 0

/-- `xHat < 0` is the right-most negative `x`-intercept of `‖R(x)‖ = 1` on `(-∞, 0)`. -/
def IsRightmostNegativeXIntercept (R : ℂ → ℂ) (xHat : ℝ) : Prop :=
  xHat < 0 ∧ ‖R xHat‖ = 1 ∧ ∀ x : ℝ, xHat < x → x < 0 → ‖R x‖ ≠ 1

end FSRKStabilityDefs

/-! ### Two-Split Operator-Splitting Methods Studied in the Paper -/

section PaperTwoSplitMethods

/-- Ruth's classical 3-stage third-order two-split method (`α^[1] = (7/24, 3/4, -1/24)`,
`α^[2] = (2/3, -2/3, 1)`). -/
noncomputable def ruthTwoSplit : TwoSplitMethod 3 where
  weights1 := fun k ↦
    match k.1 with
    | 0 => 7 / 24
    | 1 => 3 / 4
    | _ => -1 / 24
  weights2 := fun k ↦
    match k.1 with
    | 0 => 2 / 3
    | 1 => -2 / 3
    | _ => 1

/-- Definitional unfolding of `ruthTwoSplit`. -/
lemma ruthTwoSplit_def :
    ruthTwoSplit =
      ⟨fun k ↦ match k.1 with | 0 => 7 / 24 | 1 => 3 / 4 | _ => -1 / 24,
        fun k ↦ match k.1 with | 0 => 2 / 3 | 1 => -2 / 3 | _ => 1⟩ := rfl

@[simp, grind =] lemma ruthTwoSplit_weights1 (k : Fin 3) :
    ruthTwoSplit.weights1 k = match k.1 with | 0 => 7 / 24 | 1 => 3 / 4 | _ => -1 / 24 := rfl

@[simp, grind =] lemma ruthTwoSplit_weights2 (k : Fin 3) :
    ruthTwoSplit.weights2 k = match k.1 with | 0 => 2 / 3 | 1 => -2 / 3 | _ => 1 := rfl

/-- The 3-stage palindromic `Emb 3/2 AKS` method (`AKS3`) tabulated to 15 decimal places. -/
noncomputable def aks3PrintedTwoSplit : TwoSplitMethod 3 where
  weights1 := fun k ↦
    match k.1 with
    | 0 => 268330095673069 / 10 ^ 15
    | 1 => -187991620228223 / 10 ^ 15
    | _ => 919661524555154 / 10 ^ 15
  weights2 := fun k ↦
    match k.1 with
    | 0 => 919661524555154 / 10 ^ 15
    | 1 => -187991620228223 / 10 ^ 15
    | _ => 268330095673069 / 10 ^ 15

@[simp, grind =] lemma aks3PrintedTwoSplit_weights1 (k : Fin 3) :
    aks3PrintedTwoSplit.weights1 k =
      match k.1 with
      | 0 => 268330095673069 / 10 ^ 15
      | 1 => -187991620228223 / 10 ^ 15
      | _ => 919661524555154 / 10 ^ 15 := rfl

@[simp, grind =] lemma aks3PrintedTwoSplit_weights2 (k : Fin 3) :
    aks3PrintedTwoSplit.weights2 k =
      match k.1 with
      | 0 => 919661524555154 / 10 ^ 15
      | 1 => -187991620228223 / 10 ^ 15
      | _ => 268330095673069 / 10 ^ 15 := rfl

/-- The 4-stage, 7-subintegration `OS_2(4,3)7_{minLEM}` method tabulated to 15 decimal places
(`α_4^[2] = 0`). -/
noncomputable def os437MinLEMPrintedTwoSplit : TwoSplitMethod 4 where
  weights1 := fun k ↦
    match k.1 with
    | 0 => 675603619637542 / 10 ^ 15
    | 1 => -175603577692365 / 10 ^ 15
    | 2 => -175603614267295 / 10 ^ 15
    | _ => 675603572322118 / 10 ^ 15
  weights2 := fun k ↦
    match k.1 with
    | 0 => 1351207213243766 / 10 ^ 15
    | 1 => -1702414383919316 / 10 ^ 15
    | 2 => 1351207170675550 / 10 ^ 15
    | _ => 0

@[simp, grind =] lemma os437MinLEMPrintedTwoSplit_weights1 (k : Fin 4) :
    os437MinLEMPrintedTwoSplit.weights1 k =
      match k.1 with
      | 0 => 675603619637542 / 10 ^ 15
      | 1 => -175603577692365 / 10 ^ 15
      | 2 => -175603614267295 / 10 ^ 15
      | _ => 675603572322118 / 10 ^ 15 := rfl

@[simp, grind =] lemma os437MinLEMPrintedTwoSplit_weights2 (k : Fin 4) :
    os437MinLEMPrintedTwoSplit.weights2 k =
      match k.1 with
      | 0 => 1351207213243766 / 10 ^ 15
      | 1 => -1702414383919316 / 10 ^ 15
      | 2 => 1351207170675550 / 10 ^ 15
      | _ => 0 := rfl

/-- The 4-stage, 7-subintegration `OS_2(4,3)7_{DR x̂}` method with optimized diffusion–reaction
linear stability tabulated to 15 decimal places (`α_1^[1] = 0`). -/
noncomputable def os437DRMinXPrintedTwoSplit : TwoSplitMethod 4 where
  weights1 := fun k ↦
    match k.1 with
    | 0 => 0
    | 1 => 511486052225367 / 10 ^ 15
    | 2 => -501427388979812 / 10 ^ 15
    | _ => 989941336754445 / 10 ^ 15
  weights2 := fun k ↦
    match k.1 with
    | 0 => 214870149852186 / 10 ^ 15
    | 1 => 668690687888393 / 10 ^ 15
    | 2 => -41956908041494 / 10 ^ 15
    | _ => 158396070300915 / 10 ^ 15

@[simp, grind =] lemma os437DRMinXPrintedTwoSplit_weights1 (k : Fin 4) :
    os437DRMinXPrintedTwoSplit.weights1 k =
      match k.1 with
      | 0 => 0
      | 1 => 511486052225367 / 10 ^ 15
      | 2 => -501427388979812 / 10 ^ 15
      | _ => 989941336754445 / 10 ^ 15 := rfl

@[simp, grind =] lemma os437DRMinXPrintedTwoSplit_weights2 (k : Fin 4) :
    os437DRMinXPrintedTwoSplit.weights2 k =
      match k.1 with
      | 0 => 214870149852186 / 10 ^ 15
      | 1 => 668690687888393 / 10 ^ 15
      | 2 => -41956908041494 / 10 ^ 15
      | _ => 158396070300915 / 10 ^ 15 := rfl

end PaperTwoSplitMethods

/-! ### Monodomain Operator Split and Mixed Root-Mean-Square Error Metric -/

section MonodomainAndMRMS

/-- Reaction subsystem vector field `F^{[R]}(t, (v, s)) = (-I_ion(s, v) / C_m, f(t, s, v))`
for the cardiac monodomain model. -/
noncomputable def monodomainReactionRHS {V S : Type*} [Neg V] [Div V]
    (cM : V) (iIon : S → V → V) (f : ℝ → S → V → S) (t : ℝ) (u : V × S) : V × S :=
  (-(iIon u.2 u.1 / cM), f t u.2 u.1)

/-- Diffusion subsystem vector field `F^{[D]}(t, (v, s)) = (div(σ ∇ v) / (χ C_m), 0)`
for the cardiac monodomain model. -/
noncomputable def monodomainDiffusionRHS {V S : Type*} [Mul V] [Div V] [Zero S]
    (chi cM : V) (diffOp : V → V) (_t : ℝ) (u : V × S) : V × S :=
  (diffOp u.1 / (chi * cM), 0)

/-- Full monodomain evolution right-hand side `F(t, (v, s))`. -/
noncomputable def monodomainFullRHS {V S : Type*} [Neg V] [Add V] [Mul V] [Div V]
    (chi cM : V) (iIon : S → V → V) (diffOp : V → V) (f : ℝ → S → V → S)
    (t : ℝ) (u : V × S) : V × S :=
  (diffOp u.1 / (chi * cM) + -(iIon u.2 u.1 / cM), f t u.2 u.1)

/-- Additive decomposition `F = F^{[D]} + F^{[R]}` of the monodomain system. -/
theorem monodomainFullRHS_eq_add {V S : Type*} [Neg V] [Add V] [Mul V] [Div V] [AddZeroClass S]
    (chi cM : V) (iIon : S → V → V) (diffOp : V → V) (f : ℝ → S → V → S)
    (t : ℝ) (u : V × S) :
    monodomainFullRHS chi cM iIon diffOp f t u =
      monodomainDiffusionRHS chi cM diffOp t u + monodomainReactionRHS cM iIon f t u := by
  ext <;> simp [monodomainFullRHS, monodomainDiffusionRHS, monodomainReactionRHS]

/-- Mixed root-mean-square (`MRMS`) error metric
`√((1 / M) ∑_i ((X_i - X_i^{ref}) / (1 + |X_i^{ref}|))^2)` on `Fin M → ℝ`. -/
noncomputable def mrmsError {M : ℕ} (x xRef : Fin M → ℝ) : ℝ :=
  Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, ((x i - xRef i) / (1 + |xRef i|)) ^ 2)

/-- Definitional unfolding of `mrmsError`. -/
lemma mrmsError_def {M : ℕ} (x xRef : Fin M → ℝ) :
    mrmsError x xRef =
      Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, ((x i - xRef i) / (1 + |xRef i|)) ^ 2) := rfl

/-- Nonnegativity of `mrmsError`. -/
theorem mrmsError_nonneg {M : ℕ} (x xRef : Fin M → ℝ) : 0 ≤ mrmsError x xRef :=
  Real.sqrt_nonneg _

/-- Exact recovery `mrmsError xRef xRef = 0`. -/
@[simp, grind =] theorem mrmsError_self {M : ℕ} (xRef : Fin M → ℝ) :
    mrmsError xRef xRef = 0 := by
  simp [mrmsError_def]

end MonodomainAndMRMS

end Papers.arxiv_2501_02310
