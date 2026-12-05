module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, "Quantitative Flow
   Approximation Properties of Narrow Neural ODEs", arXiv:2503.04068,
   https://arxiv.org/abs/2503.04068. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2503_04068.NodeDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formalization Notes Counterexamples for Narrow Neural ODE Bounds

This module constructs compiling Lean 4 counterexamples on the genuine $\ell^1$ state space
`L1Vec d`, real matrix algebras `Matrix (Fin d) (Fin d) ℝ`, standard activation maps (`relu`,
`id`), and canonical Carathéodory / classical ODE solutions (`forwardSol`, `ODE.nonautFlow`)
demonstrating each discrepancy in the un-repaired inequalities of the source paper.

## Main declarations

- **Euclidean vs. $\ell^1$ operator norm on constant term**: `l2GrowthA`, `l2GrowthW`,
  `l2Growthb`, `l2Growth_counterexample_at_zero`, `l2Growth_counterexample_at_unit`,
  `not_growthBound_with_l2OpNorm`.
- **Missing width factor `m` on linear growth term**: `missingWidthA`, `missingWidthW`,
  `missingWidthb`, `missingWidthX`, `missingWidth_counterexample`,
  `not_growthBound_without_widthFactor`.
- **Index range `N` vs. `m` mismatch in Lipschitz and growth suprema**: `indexMismatchA`,
  `indexMismatchW`, `indexMismatchb`, `indexMismatch_lip_counterexample`,
  `indexMismatch_growth_counterexample`, `not_lipBound_sup_over_N`.
- **Distinct initial conditions in flow approximation**: `distinctInitA`, `distinctInitW`,
  `distinctInitb`, `distinctInitZ₀`, `distinctInitZ₀_def`, `distinctInitY₀`,
  `distinctInitY₀_def`, `distinctInit_counterexample`, `not_flowApprox_distinctInit`.
- **Missing width factor `m` in trajectory growth exponent `L` (same initial state)**:
  `sameInitA`, `sameInitW`, `sameInitb`, `sameInitZ₀`, `sameInitZ₀_def`,
  `sameInit_forwardSol_at_one`, `sameInit_nonautFlow_at_one`, `sameInit_counterexample`,
  `not_flowApprox_with_unscaled_L`.

## Source correspondence

- `main.tex`:
  - Proposition 3 Eq. (10) (`\label{prop:bndlip}`, line 237):
    `l2Growth_counterexample_at_zero`, `l2Growth_counterexample_at_unit`,
    `not_growthBound_with_l2OpNorm`, `missingWidth_counterexample`,
    `not_growthBound_without_widthFactor`.
  - Proposition 3 Eq. (11) and Lemma 4 (`\label{prop:bndlip}` line 243, lines 257–258):
    `indexMismatch_lip_counterexample`, `indexMismatch_growth_counterexample`,
    `not_lipBound_sup_over_N`.
  - Lemma 4 Eq. (12) (lines 249–261):
    `distinctInit_counterexample`, `not_flowApprox_distinctInit`,
    `sameInit_counterexample`, `not_flowApprox_with_unscaled_L`.

## Formalization Notes

All items in this file are explicit counterexamples refuting the un-repaired source inequalities
described in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2503_04068

/-! ### 1(a). Euclidean vs. $\ell^1$ operator norm on the constant term -/

section L2OpNormCounterexample

open scoped Matrix.Norms.L2Operator

/-- Outer matrix `[[1, 0], [1, 0]]` for the single-neuron `ℓ²`-vs-`ℓ¹` norm counterexample. -/
def l2GrowthA : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional expansion of `l2GrowthA`. -/
theorem l2GrowthA_def (i : Fin 1) :
    l2GrowthA i = Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0 := rfl

/-- Entrywise formula for `l2GrowthA`. -/
@[simp, grind =]
theorem l2GrowthA_apply (i : Fin 1) (r c : Fin 2) :
    l2GrowthA i r c = if c = 0 then 1 else 0 := rfl

/-- Inner weight matrix `I₂` for the `ℓ²`-vs-`ℓ¹` norm counterexample. -/
def l2GrowthW : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Definitional expansion of `l2GrowthW`. -/
theorem l2GrowthW_def (i : Fin 1) : l2GrowthW i = 1 := rfl

/-- Bias vector `(1, 0)` for the `ℓ²`-vs-`ℓ¹` norm counterexample. -/
def l2Growthb : Fin 1 → L1Vec 2 := fun _ ↦ WithLp.toLp 1 ![1, 0]

/-- Definitional expansion of `l2Growthb`. -/
theorem l2Growthb_def (i : Fin 1) : l2Growthb i = WithLp.toLp 1 ![1, 0] := rfl

private lemma l2GrowthA_maxRowL1 : Matrix.maxRowL1Norm (l2GrowthA 0) = 1 := by
  have hrow : ∀ r : Fin 2, Matrix.rowL1Norm (l2GrowthA 0) r = 1 := fun r ↦ by
    fin_cases r <;> simp [Matrix.rowL1Norm_def, Fin.sum_univ_two]
  exact le_antisymm ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨by norm_num, fun r ↦ (hrow r).le⟩)
    (hrow 0 ▸ Matrix.rowL1Norm_le_maxRowL1Norm _ 0)

private lemma l2GrowthA_maxColL1 : Matrix.maxColL1Norm (l2GrowthA 0) = 2 := by
  have hcol0 : Matrix.colL1Norm (l2GrowthA 0) 0 = 2 := by
    simp [Matrix.colL1Norm_def]
  have hcol1 : Matrix.colL1Norm (l2GrowthA 0) 1 = 0 := by
    simp [Matrix.colL1Norm_def]
  exact le_antisymm
    ((Matrix.maxColL1Norm_le_iff _).mpr
      ⟨by norm_num, fun j ↦ by fin_cases j <;> simp [hcol0, hcol1]⟩)
    (hcol0 ▸ Matrix.colL1Norm_le_maxColL1Norm _ 0)

/-- Exact induced `ℓ¹` and Euclidean `ℓ²` norms of `l2GrowthA 0`, `l2GrowthW 0`, and `l2Growthb 0`.
-/
theorem l2Growth_norms :
    ‖toL1CLM (l2GrowthA 0)‖ = 2 ∧ ‖toL1CLM (l2GrowthW 0)‖ = 1 ∧
      ‖vecAct relu (l2Growthb 0)‖ = 1 ∧ ‖l2GrowthA 0‖ = Real.sqrt 2 := by
  have hA1 : ‖toL1CLM (l2GrowthA 0)‖ = 2 := by
    rw [norm_toL1CLM_eq, l2GrowthA_maxColL1]
  have hW1 : ‖toL1CLM (l2GrowthW 0)‖ = 1 := by
    rw [norm_toL1CLM_eq]
    have hcol : ∀ j : Fin 2, Matrix.colL1Norm (l2GrowthW 0) j = 1 := fun j ↦ by
      fin_cases j <;> simp [Matrix.colL1Norm_def, Fin.sum_univ_two, l2GrowthW_def]
    exact le_antisymm ((Matrix.maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ (hcol j).le⟩)
      (hcol 0 ▸ Matrix.colL1Norm_le_maxColL1Norm _ 0)
  have hb : ‖vecAct relu (l2Growthb 0)‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [vecAct_apply, relu_def, l2Growthb_def]
  have hA2_ub : ‖l2GrowthA 0‖ ≤ Real.sqrt 2 := by
    calc ‖l2GrowthA 0‖
        ≤ Real.sqrt (Matrix.maxRowL1Norm (l2GrowthA 0) * Matrix.maxColL1Norm (l2GrowthA 0)) :=
          Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 _
      _ = Real.sqrt 2 := by rw [l2GrowthA_maxRowL1, l2GrowthA_maxColL1, one_mul]
  have hA2_lb : Real.sqrt 2 ≤ ‖l2GrowthA 0‖ := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hx : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x]
    have hAx : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (l2GrowthA 0 *ᵥ x)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Matrix.mulVec, dotProduct, x]; norm_num
    have hsq : (2 : ℝ) ≤ ‖l2GrowthA 0‖ ^ 2 := by
      calc (2 : ℝ) = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (l2GrowthA 0 *ᵥ x)‖ ^ 2 := hAx.symm
        _ ≤ (‖l2GrowthA 0‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((l2GrowthA 0).l2_opNorm_mulVec x) 2
        _ = ‖l2GrowthA 0‖ ^ 2 := by rw [mul_pow, hx, mul_one]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact ⟨hA1, hW1, hb, le_antisymm hA2_ub hA2_lb⟩

/-- At `x = 0`, both `wideField` and `switchingField` exceed the growth bound written with
Euclidean operator norm `‖A_i‖₂` instead of induced `ℓ¹` operator norm `‖A_i‖₁`. -/
theorem l2Growth_counterexample_at_zero (N : ℕ) (T t : ℝ) :
    (1 : ℝ) * (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) +
        (1 : ℝ) * ‖toL1CLM (l2GrowthA 0)‖ * ‖toL1CLM (l2GrowthW 0)‖ * ‖(0 : L1Vec 2)‖ <
      ‖wideField relu l2GrowthA l2GrowthW l2Growthb 0‖ ∧
    (1 : ℝ) * (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) +
        (1 : ℝ) * ‖toL1CLM (l2GrowthA 0)‖ * ‖toL1CLM (l2GrowthW 0)‖ * ‖(0 : L1Vec 2)‖ <
      ‖switchingField relu l2GrowthA l2GrowthW l2Growthb N T t 0‖ := by
  obtain ⟨_, _, hb, hA2⟩ := l2Growth_norms
  have hsup : (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) = Real.sqrt 2 := by
    have hfn : (fun i : Fin 1 ↦ ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) =
        fun _ ↦ Real.sqrt 2 := by
      funext i; fin_cases i; dsimp; rw [hA2, hb, mul_one]
    rw [hfn, ciSup_const]
  have hrhs : (1 : ℝ) * (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) +
      (1 : ℝ) * ‖toL1CLM (l2GrowthA 0)‖ * ‖toL1CLM (l2GrowthW 0)‖ * ‖(0 : L1Vec 2)‖ < 2 := by
    rw [hsup, norm_zero, mul_zero, add_zero, one_mul]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hwide : ‖wideField relu l2GrowthA l2GrowthW l2Growthb 0‖ = 2 := by
    rw [wideField_def, Fin.sum_univ_one, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [toL1CLM_apply, vecAct_apply, relu_def, l2Growthb_def, Matrix.mulVec, dotProduct]
    norm_num
  have hsw : ‖switchingField relu l2GrowthA l2GrowthW l2Growthb N T t 0‖ = 2 := by
    rw [switchingField_def, show switchIndex 1 N T t = 0 from Fin.eq_zero _,
      Nat.cast_one, one_smul, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [toL1CLM_apply, vecAct_apply, relu_def, l2Growthb_def, Matrix.mulVec, dotProduct]
    norm_num
  exact ⟨hwide ▸ hrhs, hsw ▸ hrhs⟩

/-- At the nonzero vector `x = (1, 0)`, both `wideField` and `switchingField` exceed the growth
bound written with Euclidean operator norm `‖A_i‖₂`. -/
theorem l2Growth_counterexample_at_unit (N : ℕ) (T t : ℝ) :
    let x : L1Vec 2 := WithLp.toLp 1 ![1, 0]
    (1 : ℝ) * (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) +
        (1 : ℝ) * ‖toL1CLM (l2GrowthA 0)‖ * ‖toL1CLM (l2GrowthW 0)‖ * ‖x‖ <
      ‖wideField relu l2GrowthA l2GrowthW l2Growthb x‖ ∧
    (1 : ℝ) * (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) +
        (1 : ℝ) * ‖toL1CLM (l2GrowthA 0)‖ * ‖toL1CLM (l2GrowthW 0)‖ * ‖x‖ <
      ‖switchingField relu l2GrowthA l2GrowthW l2Growthb N T t x‖ := by
  intro x
  obtain ⟨hA1, hW1, hb, hA2⟩ := l2Growth_norms
  have hx : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [x]
  have hsup : (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) = Real.sqrt 2 := by
    have hfn : (fun i : Fin 1 ↦ ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) =
        fun _ ↦ Real.sqrt 2 := by
      funext i; fin_cases i; dsimp; rw [hA2, hb, mul_one]
    rw [hfn, ciSup_const]
  have hrhs : (1 : ℝ) * (⨆ i : Fin 1, ‖l2GrowthA i‖ * ‖vecAct relu (l2Growthb i)‖) +
      (1 : ℝ) * ‖toL1CLM (l2GrowthA 0)‖ * ‖toL1CLM (l2GrowthW 0)‖ * ‖x‖ < 4 := by
    rw [hsup, hA1, hW1, hx]
    have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hwide : ‖wideField relu l2GrowthA l2GrowthW l2Growthb x‖ = 4 := by
    rw [wideField_def, Fin.sum_univ_one, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [toL1CLM_apply, vecAct_apply, relu_def, l2GrowthW_def, l2Growthb_def, x,
      Matrix.mulVec, dotProduct]
    norm_num
  have hsw : ‖switchingField relu l2GrowthA l2GrowthW l2Growthb N T t x‖ = 4 := by
    rw [switchingField_def, show switchIndex 1 N T t = 0 from Fin.eq_zero _,
      Nat.cast_one, one_smul, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [toL1CLM_apply, vecAct_apply, relu_def, l2GrowthW_def, l2Growthb_def, x,
      Matrix.mulVec, dotProduct]
    norm_num
  exact ⟨hwide ▸ hrhs, hsw ▸ hrhs⟩

/-- The general linear-growth inequality with Euclidean operator norm `‖A_i‖₂` on the bias term
fails even for `m = 1, N = 1, T = 1`, `K = 1`, and strictly positive matrix/bias norms. -/
theorem not_growthBound_with_l2OpNorm :
    ¬ ∀ (m d N : ℕ) [NeZero m], 0 < N → ∀ (T : ℝ), 0 < T →
        ∀ (σ : ℝ → ℝ) (K : ℝ≥0), 0 < K → LipschitzWith K σ →
        ∀ (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
        (x : L1Vec d) (i : Fin m),
        ‖wideField σ A W b x‖ ≤
          (m : ℝ) * (⨆ j : Fin m, ‖A j‖ * ‖vecAct σ (b j)‖) +
            (K : ℝ) * ‖toL1CLM (A i)‖ * ‖toL1CLM (W i)‖ * ‖x‖ := by
  intro h
  have hbad :
      ‖wideField relu l2GrowthA l2GrowthW l2Growthb 0‖ ≤
        (1 : ℝ) * (⨆ j : Fin 1, ‖l2GrowthA j‖ * ‖vecAct relu (l2Growthb j)‖) +
          (1 : ℝ) * ‖toL1CLM (l2GrowthA 0)‖ * ‖toL1CLM (l2GrowthW 0)‖ * ‖(0 : L1Vec 2)‖ := by
    simpa only [Nat.cast_one, NNReal.coe_one] using
      h 1 2 1 one_pos 1 zero_lt_one relu 1 zero_lt_one lipschitzWith_relu
        l2GrowthA l2GrowthW l2Growthb 0 0
  exact not_lt_of_ge hbad (l2Growth_counterexample_at_zero 1 1 0).1

end L2OpNormCounterexample

/-! ### 1(b). Missing width factor `m` on the linear term in the growth bound -/

section MissingWidthCounterexample

open scoped Matrix.Norms.L2Operator

/-- Outer weights `1` on `ℝ¹` for `m = 2` neurons, refuting the linear growth bound without `m`. -/
def missingWidthA : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

/-- Definitional expansion of `missingWidthA`. -/
theorem missingWidthA_def (i : Fin 2) : missingWidthA i = 1 := rfl

/-- Inner weights `1` on `ℝ¹` for `m = 2` neurons. -/
def missingWidthW : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

/-- Definitional expansion of `missingWidthW`. -/
theorem missingWidthW_def (i : Fin 2) : missingWidthW i = 1 := rfl

/-- Bias vectors `![1]` on `ℝ¹` for `m = 2` neurons. -/
def missingWidthb : Fin 2 → L1Vec 1 := fun _ ↦ WithLp.toLp 1 ![1]

/-- Definitional expansion of `missingWidthb`. -/
theorem missingWidthb_def (i : Fin 2) : missingWidthb i = WithLp.toLp 1 ![1] := rfl

/-- Evaluation state `![1]` in `L1Vec 1`. -/
def missingWidthX : L1Vec 1 := WithLp.toLp 1 ![1]

/-- Definitional expansion of `missingWidthX`. -/
theorem missingWidthX_def : missingWidthX = WithLp.toLp 1 ![1] := rfl

/-- Norm computations for `missingWidthA`, `missingWidthW`, `missingWidthb`, and `missingWidthX`. -/
theorem missingWidth_norms (i : Fin 2) :
    ‖toL1CLM (missingWidthA i)‖ = 1 ∧ ‖toL1CLM (missingWidthW i)‖ = 1 ∧
      ‖vecAct relu (missingWidthb i)‖ = 1 ∧ ‖missingWidthA i‖ = 1 ∧ ‖missingWidthX‖ = 1 := by
  have h1 : Matrix.maxColL1Norm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    have hcol : ∀ j : Fin 1, Matrix.colL1Norm (1 : Matrix (Fin 1) (Fin 1) ℝ) j = 1 := fun j ↦ by
      fin_cases j; simp [Matrix.colL1Norm_def]
    exact le_antisymm ((Matrix.maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ (hcol j).le⟩)
      (hcol 0 ▸ Matrix.colL1Norm_le_maxColL1Norm _ 0)
  have hA1 : ‖toL1CLM (missingWidthA i)‖ = 1 := by
    rw [missingWidthA_def, norm_toL1CLM_eq, h1]
  have hW1 : ‖toL1CLM (missingWidthW i)‖ = 1 := by
    rw [norm_toL1CLM_eq, missingWidthW_def, h1]
  have hb : ‖vecAct relu (missingWidthb i)‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [vecAct_apply, relu_def, missingWidthb_def]
  have hA2_ub : ‖missingWidthA i‖ ≤ 1 := by
    have hr : Matrix.maxRowL1Norm (missingWidthA i) = 1 := by
      have hrow : ∀ r : Fin 1, Matrix.rowL1Norm (missingWidthA i) r = 1 := fun r ↦ by
        fin_cases r; simp [Matrix.rowL1Norm_def, missingWidthA_def]
      exact le_antisymm ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨by norm_num, fun r ↦ (hrow r).le⟩)
        (hrow 0 ▸ Matrix.rowL1Norm_le_maxRowL1Norm _ 0)
    calc ‖missingWidthA i‖
        ≤ Real.sqrt (Matrix.maxRowL1Norm (missingWidthA i) *
            Matrix.maxColL1Norm (missingWidthA i)) :=
          Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 _
      _ = 1 := by rw [hr, missingWidthA_def, h1, mul_one, Real.sqrt_one]
  have hA2_lb : 1 ≤ ‖missingWidthA i‖ := by
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hx : ‖x‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [x]
    have hAx : ‖WithLp.toLp 2 (missingWidthA i *ᵥ x.ofLp)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [missingWidthA_def, x]
    simpa [hx, hAx] using (missingWidthA i).l2_opNorm_mulVec x
  have hx : ‖missingWidthX‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_one]; simp [missingWidthX_def]
  exact ⟨hA1, hW1, hb, le_antisymm hA2_ub hA2_lb, hx⟩

/-- Both `wideField` and `switchingField` evaluate to norm `4` at `missingWidthX`, strictly
exceeding `2 + 1 = 3` (the bound missing `m = 2` on the linear term, whether `‖A_j‖₁` or `‖A_j‖₂`
is used on the constant term). -/
theorem missingWidth_counterexample (N : ℕ) (T t : ℝ) (i : Fin 2) :
    (2 : ℝ) * (⨆ j : Fin 2, ‖toL1CLM (missingWidthA j)‖ * ‖vecAct relu (missingWidthb j)‖) +
        (1 : ℝ) * ‖toL1CLM (missingWidthA i)‖ * ‖toL1CLM (missingWidthW i)‖ * ‖missingWidthX‖ <
      ‖wideField relu missingWidthA missingWidthW missingWidthb missingWidthX‖ ∧
    (2 : ℝ) * (⨆ j : Fin 2, ‖missingWidthA j‖ * ‖vecAct relu (missingWidthb j)‖) +
        (1 : ℝ) * ‖toL1CLM (missingWidthA i)‖ * ‖toL1CLM (missingWidthW i)‖ * ‖missingWidthX‖ <
      ‖switchingField relu missingWidthA missingWidthW missingWidthb N T t missingWidthX‖ := by
  obtain ⟨hA1, hW1, _, _, hx⟩ := missingWidth_norms i
  have hsup1 :
      (⨆ j : Fin 2, ‖toL1CLM (missingWidthA j)‖ * ‖vecAct relu (missingWidthb j)‖) = 1 := by
    have hfn : (fun j : Fin 2 ↦ ‖toL1CLM (missingWidthA j)‖ * ‖vecAct relu (missingWidthb j)‖) =
        fun _ ↦ 1 := by
      funext j; obtain ⟨ha, _, hb, _, _⟩ := missingWidth_norms j; rw [ha, hb, mul_one]
    rw [hfn, ciSup_const]
  have hsup2 : (⨆ j : Fin 2, ‖missingWidthA j‖ * ‖vecAct relu (missingWidthb j)‖) = 1 := by
    have hfn : (fun j : Fin 2 ↦ ‖missingWidthA j‖ * ‖vecAct relu (missingWidthb j)‖) =
        fun _ ↦ 1 := by
      funext j; obtain ⟨_, _, hb, ha2, _⟩ := missingWidth_norms j; rw [ha2, hb, mul_one]
    rw [hfn, ciSup_const]
  have hwide : ‖wideField relu missingWidthA missingWidthW missingWidthb missingWidthX‖ = 4 := by
    rw [wideField_def, Fin.sum_univ_two, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [toL1CLM_apply, vecAct_apply, relu_def, missingWidthA_def, missingWidthW_def,
      missingWidthb_def, missingWidthX_def]
    norm_num
  have hsw :
      ‖switchingField relu missingWidthA missingWidthW missingWidthb N T t missingWidthX‖ = 4 := by
    rw [switchingField_def, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [toL1CLM_apply, vecAct_apply, relu_def, missingWidthA_def, missingWidthW_def,
      missingWidthb_def, missingWidthX_def]
    norm_num
  rw [hsup1, hsup2, hA1, hW1, hx, hwide, hsw]
  norm_num

/-- Refutation of the universal linear-growth inequality lacking the width factor `m` on the
linear term, even when using `‖A_j‖₁` on the bias term and positive constants. -/
theorem not_growthBound_without_widthFactor :
    ¬ ∀ (m d N : ℕ) [NeZero m], 0 < N → ∀ (T : ℝ), 0 < T →
        ∀ (σ : ℝ → ℝ) (K : ℝ≥0), 0 < K → LipschitzWith K σ →
        ∀ (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
        (x : L1Vec d) (i : Fin m),
        ‖wideField σ A W b x‖ ≤
          (m : ℝ) * (⨆ j : Fin m, ‖toL1CLM (A j)‖ * ‖vecAct σ (b j)‖) +
            (K : ℝ) * ‖toL1CLM (A i)‖ * ‖toL1CLM (W i)‖ * ‖x‖ := by
  intro h
  have hbad :
      ‖wideField relu missingWidthA missingWidthW missingWidthb missingWidthX‖ ≤
        (2 : ℝ) *
            (⨆ j : Fin 2, ‖toL1CLM (missingWidthA j)‖ * ‖vecAct relu (missingWidthb j)‖) +
          (1 : ℝ) * ‖toL1CLM (missingWidthA 0)‖ * ‖toL1CLM (missingWidthW 0)‖ *
            ‖missingWidthX‖ := by
    simpa only [Nat.cast_ofNat, NNReal.coe_one] using
      h 2 1 1 one_pos 1 zero_lt_one relu 1 zero_lt_one lipschitzWith_relu
        missingWidthA missingWidthW missingWidthb missingWidthX 0
  exact not_lt_of_ge hbad (missingWidth_counterexample 1 1 0 0).1

end MissingWidthCounterexample

/-! ### 2. Index range `N` vs. `m` mismatch in Lipschitz and growth suprema -/

section IndexMismatchCounterexample

/-- Outer weights `![0, 1]` on `ℝ¹` for `m = 2`, vanishing on index `0 < N = 1`. -/
def indexMismatchA : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 0 else 1

/-- Definitional expansion of `indexMismatchA`. -/
theorem indexMismatchA_def (i : Fin 2) :
    indexMismatchA i = if i = 0 then (0 : Matrix (Fin 1) (Fin 1) ℝ) else 1 := rfl

/-- Inner weights `![0, 1]` on `ℝ¹` for `m = 2`, vanishing on index `0 < N = 1`. -/
def indexMismatchW : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 0 else 1

/-- Definitional expansion of `indexMismatchW`. -/
theorem indexMismatchW_def (i : Fin 2) :
    indexMismatchW i = if i = 0 then (0 : Matrix (Fin 1) (Fin 1) ℝ) else 1 := rfl

/-- Bias vectors `![0, ![1]]` on `ℝ¹` for `m = 2`, vanishing on index `0 < N = 1`. -/
def indexMismatchb : Fin 2 → L1Vec 1 := fun i ↦ if i = 0 then 0 else WithLp.toLp 1 ![1]

/-- Definitional expansion of `indexMismatchb`. -/
theorem indexMismatchb_def (i : Fin 2) :
    indexMismatchb i = if i = 0 then (0 : L1Vec 1) else WithLp.toLp 1 ![1] := rfl

/-- When the supremum is taken over `j : Fin 1` (`N = 1 < m = 2`), both the Lipschitz constant and
the growth constant vanish on `indexMismatchA, indexMismatchW, indexMismatchb`. -/
theorem indexMismatch_badConsts_eq_zero :
    (2 : ℝ) * (⨆ j : Fin 1,
        (1 : ℝ) * ‖toL1CLM (indexMismatchA ⟨j.val, by omega⟩)‖ *
          ‖toL1CLM (indexMismatchW ⟨j.val, by omega⟩)‖) = 0 ∧
    (2 : ℝ) * (⨆ j : Fin 1,
        ‖toL1CLM (indexMismatchA ⟨j.val, by omega⟩)‖ *
          ‖vecAct relu (indexMismatchb ⟨j.val, by omega⟩)‖) = 0 := by
  have h0A : ‖toL1CLM (indexMismatchA 0)‖ = 0 := by
    simp [norm_toL1CLM_eq, indexMismatchA_def]
  have hfnK : (fun j : Fin 1 ↦
      (1 : ℝ) * ‖toL1CLM (indexMismatchA ⟨j.val, by omega⟩)‖ *
        ‖toL1CLM (indexMismatchW ⟨j.val, by omega⟩)‖) = fun _ ↦ 0 := by
    funext j; fin_cases j; simp [h0A]
  have hfnC : (fun j : Fin 1 ↦
      ‖toL1CLM (indexMismatchA ⟨j.val, by omega⟩)‖ *
        ‖vecAct relu (indexMismatchb ⟨j.val, by omega⟩)‖) = fun _ ↦ 0 := by
    funext j; fin_cases j; simp [h0A]
  rw [hfnK, hfnC, ciSup_const]
  norm_num

/-- Both `wideField` and `switchingField` (at `t = 3 / 4 ∈ [0, 1]`) violate the Lipschitz bound
formed using `sup_{j : Fin N}` when `N = 1 < m = 2`. -/
theorem indexMismatch_lip_counterexample :
    let K_bad : ℝ := (2 : ℝ) * (⨆ j : Fin 1,
      (1 : ℝ) * ‖toL1CLM (indexMismatchA ⟨j.val, by omega⟩)‖ *
        ‖toL1CLM (indexMismatchW ⟨j.val, by omega⟩)‖)
    let x₁ : L1Vec 1 := WithLp.toLp 1 ![1]
    let x₀ : L1Vec 1 := 0
    K_bad * ‖x₁ - x₀‖ <
        ‖wideField relu indexMismatchA indexMismatchW indexMismatchb x₁ -
          wideField relu indexMismatchA indexMismatchW indexMismatchb x₀‖ ∧
      K_bad * ‖x₁ - x₀‖ <
        ‖switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) x₁ -
          switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) x₀‖ := by
  intro K_bad x₁ x₀
  have hK : K_bad = 0 := indexMismatch_badConsts_eq_zero.1
  have hwide :
      ‖wideField relu indexMismatchA indexMismatchW indexMismatchb x₁ -
        wideField relu indexMismatchA indexMismatchW indexMismatchb x₀‖ = 1 := by
    rw [wideField_def, wideField_def, Fin.sum_univ_two, Fin.sum_univ_two, PiLp.norm_eq_of_L1,
      Fin.sum_univ_one]
    simp [toL1CLM_apply, vecAct_apply, relu_def, indexMismatchA_def, indexMismatchW_def,
      indexMismatchb_def, x₁, x₀]
  have ht : (3 / 4 : ℝ) ∈
      Ico ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) + ((1 : Fin 2) : ℝ) * (1 / (((2 : ℕ) : ℝ) * (1 : ℕ))))
        ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) +
          (((1 : Fin 2) : ℝ) + 1) * (1 / (((2 : ℕ) : ℝ) * (1 : ℕ)))) := by
    norm_num
  have hsw1 : switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) x₁ =
      WithLp.toLp 1 ![4] := by
    rw [switchingField_eq_smul relu indexMismatchA indexMismatchW indexMismatchb one_pos zero_lt_one
      0 1 ht]
    ext i; fin_cases i
    simp [toL1CLM_apply, vecAct_apply, relu_def, indexMismatchA_def, indexMismatchW_def,
      indexMismatchb_def, x₁]
    norm_num
  have hsw0 : switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) x₀ =
      WithLp.toLp 1 ![2] := by
    rw [switchingField_eq_smul relu indexMismatchA indexMismatchW indexMismatchb one_pos zero_lt_one
      0 1 ht]
    ext i; fin_cases i
    simp [toL1CLM_apply, vecAct_apply, relu_def, indexMismatchA_def, indexMismatchW_def,
      indexMismatchb_def, x₀]
  have hsw :
      ‖switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) x₁ -
        switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) x₀‖ = 2 := by
    rw [hsw1, hsw0, PiLp.norm_eq_of_L1, Fin.sum_univ_one]; norm_num
  rw [hK, zero_mul, hwide, hsw]
  norm_num

/-- Both `wideField` and `switchingField` (at `t = 3 / 4 ∈ [0, 1]`) violate the constant-term
growth bound at `x = 0` when `sup` is restricted to `j : Fin N` (`N = 1 < m = 2`). -/
theorem indexMismatch_growth_counterexample :
    let c_bad : ℝ := (2 : ℝ) * (⨆ j : Fin 1,
      ‖toL1CLM (indexMismatchA ⟨j.val, by omega⟩)‖ *
        ‖vecAct relu (indexMismatchb ⟨j.val, by omega⟩)‖)
    c_bad < ‖wideField relu indexMismatchA indexMismatchW indexMismatchb 0‖ ∧
      c_bad <
        ‖switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) 0‖ := by
  intro c_bad
  have hc : c_bad = 0 := indexMismatch_badConsts_eq_zero.2
  have hwide : ‖wideField relu indexMismatchA indexMismatchW indexMismatchb 0‖ = 1 := by
    rw [wideField_def, Fin.sum_univ_two, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [toL1CLM_apply, vecAct_apply, relu_def, indexMismatchA_def, indexMismatchb_def]
  have ht : (3 / 4 : ℝ) ∈
      Ico ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) + ((1 : Fin 2) : ℝ) * (1 / (((2 : ℕ) : ℝ) * (1 : ℕ))))
        ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) +
          (((1 : Fin 2) : ℝ) + 1) * (1 / (((2 : ℕ) : ℝ) * (1 : ℕ)))) := by
    norm_num
  have hsw :
      ‖switchingField relu indexMismatchA indexMismatchW indexMismatchb 1 1 (3 / 4) 0‖ = 2 := by
    rw [switchingField_eq_smul relu indexMismatchA indexMismatchW indexMismatchb one_pos zero_lt_one
      0 1 ht, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [toL1CLM_apply, vecAct_apply, relu_def, indexMismatchA_def, indexMismatchb_def]
  rw [hc, hwide, hsw]
  norm_num

/-- Refutation of the universal Lipschitz bound when the supremum index set is `Fin N` instead of
`Fin m`. -/
theorem not_lipBound_sup_over_N :
    ¬ ∀ (m d N : ℕ) [NeZero m] [NeZero N] (hNm : N ≤ m)
        (σ : ℝ → ℝ) (K : ℝ≥0), 0 < K → LipschitzWith K σ →
        ∀ (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
        (x y : L1Vec d),
        ‖wideField σ A W b x - wideField σ A W b y‖ ≤
          ((m : ℝ) * (⨆ j : Fin N,
            (K : ℝ) * ‖toL1CLM (A ⟨j.val, Nat.lt_of_lt_of_le j.isLt hNm⟩)‖ *
              ‖toL1CLM (W ⟨j.val, Nat.lt_of_lt_of_le j.isLt hNm⟩)‖)) * ‖x - y‖ := by
  intro h
  have hbad :
      ‖wideField relu indexMismatchA indexMismatchW indexMismatchb (WithLp.toLp 1 ![1]) -
          wideField relu indexMismatchA indexMismatchW indexMismatchb 0‖ ≤
        ((2 : ℝ) * (⨆ j : Fin 1,
          (1 : ℝ) * ‖toL1CLM (indexMismatchA ⟨j.val, by omega⟩)‖ *
            ‖toL1CLM (indexMismatchW ⟨j.val, by omega⟩)‖)) *
          ‖WithLp.toLp 1 ![1] - (0 : L1Vec 1)‖ := by
    simpa only [Nat.cast_ofNat, NNReal.coe_one] using
      h 2 1 1 (by omega) relu 1 zero_lt_one lipschitzWith_relu
        indexMismatchA indexMismatchW indexMismatchb (WithLp.toLp 1 ![1]) 0
  exact not_lt_of_ge hbad indexMismatch_lip_counterexample.1

end IndexMismatchCounterexample

/-! ### 3(a). Distinct initial data in the quantitative flow bound -/

section DistinctInitCounterexample

/-- Outer weight `(1 / 100) • 1` on `ℝ¹` for `m = 1` in the distinct-initial-state example. -/
noncomputable def distinctInitA : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / 100 : ℝ) • 1

/-- Definitional expansion of `distinctInitA`. -/
theorem distinctInitA_def (i : Fin 1) :
    distinctInitA i = (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Inner weight `1` on `ℝ¹` for `m = 1`. -/
def distinctInitW : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

/-- Definitional expansion of `distinctInitW`. -/
theorem distinctInitW_def (i : Fin 1) : distinctInitW i = 1 := rfl

/-- Bias vector `![1]` on `ℝ¹` for `m = 1`. -/
def distinctInitb : Fin 1 → L1Vec 1 := fun _ ↦ WithLp.toLp 1 ![1]

/-- Definitional expansion of `distinctInitb`. -/
theorem distinctInitb_def (i : Fin 1) : distinctInitb i = WithLp.toLp 1 ![1] := rfl

/-- Initial state `![1] ∈ Metric.ball 0 2` for the switching trajectory `z`. -/
def distinctInitZ₀ : L1Vec 1 := WithLp.toLp 1 ![1]

/-- Definitional expansion of `distinctInitZ₀`. -/
theorem distinctInitZ₀_def : distinctInitZ₀ = WithLp.toLp 1 ![1] := rfl

/-- Initial state `![-1] ∈ Metric.ball 0 2` for the wide trajectory `y`. -/
def distinctInitY₀ : L1Vec 1 := WithLp.toLp 1 ![-1]

/-- Definitional expansion of `distinctInitY₀`. -/
theorem distinctInitY₀_def : distinctInitY₀ = WithLp.toLp 1 ![-1] := rfl

/-- Constants, ball membership, and positivity checks for the distinct-initial-state example. -/
theorem distinctInit_params_pos :
    let c : ℝ := (1 : ℝ) *
      (⨆ i : Fin 1, ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖)
    let L : ℝ := (1 : ℝ) * ‖toL1CLM (distinctInitA 0)‖ * ‖toL1CLM (distinctInitW 0)‖
    let Ktilde : ℝ := (1 : ℝ) * (⨆ i : Fin 1,
      (1 : ℝ) * ‖toL1CLM (distinctInitA i)‖ * ‖toL1CLM (distinctInitW i)‖)
    c = 1 / 100 ∧ L = 1 / 100 ∧ Ktilde = 1 / 100 ∧
      0 < c ∧ 0 < L ∧ 0 < Ktilde ∧
      distinctInitZ₀ ∈ Metric.ball 0 (2 : ℝ) ∧ distinctInitY₀ ∈ Metric.ball 0 (2 : ℝ) := by
  intro c L Ktilde
  have h1 : Matrix.maxColL1Norm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    have hcol : ∀ j : Fin 1, Matrix.colL1Norm (1 : Matrix (Fin 1) (Fin 1) ℝ) j = 1 := fun j ↦ by
      fin_cases j; simp [Matrix.colL1Norm_def]
    exact le_antisymm ((Matrix.maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ (hcol j).le⟩)
      (hcol 0 ▸ Matrix.colL1Norm_le_maxColL1Norm _ 0)
  have hA : ∀ i : Fin 1, ‖toL1CLM (distinctInitA i)‖ = 1 / 100 := fun i ↦ by
    rw [norm_toL1CLM_eq, distinctInitA_def, Matrix.maxColL1Norm_smul, h1,
      Real.norm_of_nonneg (by norm_num), mul_one]
  have hW : ∀ i : Fin 1, ‖toL1CLM (distinctInitW i)‖ = 1 := fun i ↦ by
    rw [norm_toL1CLM_eq, distinctInitW_def, h1]
  have hb : ∀ i : Fin 1, ‖vecAct relu (distinctInitb i)‖ = 1 := fun i ↦ by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [vecAct_apply, relu_def, distinctInitb_def]
  have hc : c = 1 / 100 := by
    have hfn : (fun i : Fin 1 ↦ ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖) =
        fun _ ↦ 1 / 100 := by
      funext i; rw [hA i, hb i, mul_one]
    dsimp [c]; rw [hfn, ciSup_const, one_mul]
  have hL : L = 1 / 100 := by dsimp [L]; rw [hA 0, hW 0]; norm_num
  have hKt : Ktilde = 1 / 100 := by
    have hfn : (fun i : Fin 1 ↦
        (1 : ℝ) * ‖toL1CLM (distinctInitA i)‖ * ‖toL1CLM (distinctInitW i)‖) =
        fun _ ↦ 1 / 100 := by
      funext i; rw [hA i, hW i]; norm_num
    dsimp [Ktilde]; rw [hfn, ciSup_const, one_mul]
  have hz : distinctInitZ₀ ∈ Metric.ball 0 (2 : ℝ) := by
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [distinctInitZ₀]
  have hy : distinctInitY₀ ∈ Metric.ball 0 (2 : ℝ) := by
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [distinctInitY₀]
  refine ⟨hc, hL, hKt, by linarith, by linarith, by linarith, hz, hy⟩

/-- Without assuming `z(0) = y(0)`, the quantitative flow bound already fails at `t = 0` for the
canonical Carathéodory switching solution `z` and classical wide solution `y`, with `N = 100`,
`T = 1`, `r = 2`, `z(0), y(0) ∈ Metric.ball 0 2`, and strictly positive `c, L, Ktilde, K`. -/
theorem distinctInit_counterexample :
    let hf := isCaratheodoryLipschitzOn_switchingField lipschitzWith_relu
      distinctInitA distinctInitW distinctInitb 100 (zero_le_one : (0 : ℝ) ≤ 1)
    let z : ℝ → L1Vec 1 := hf.forwardSol distinctInitZ₀
    let y : ℝ → L1Vec 1 :=
      ODE.nonautFlow (fun _ x ↦ wideField relu distinctInitA distinctInitW distinctInitb x) 0 1 0
        distinctInitY₀
    let c : ℝ := (1 : ℝ) * (⨆ i : Fin 1,
      ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖)
    let L : ℝ := (1 : ℝ) * ‖toL1CLM (distinctInitA 0)‖ * ‖toL1CLM (distinctInitW 0)‖
    let Ktilde : ℝ := (1 : ℝ) * (⨆ i : Fin 1,
      (1 : ℝ) * ‖toL1CLM (distinctInitA i)‖ * ‖toL1CLM (distinctInitW i)‖)
    let X : ℝ := c + L * (2 + c * 0) * Real.exp (L * 0)
    z 0 ∈ Metric.ball 0 (2 : ℝ) ∧ y 0 ∈ Metric.ball 0 (2 : ℝ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        z t = z 0 + ∫ s in (0 : ℝ)..t,
          switchingField relu distinctInitA distinctInitW distinctInitb 100 1 s (z s)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt y (wideField relu distinctInitA distinctInitW distinctInitb (y t)) t) ∧
      (2 * ((1 : ℝ) / 100) * X + Ktilde * X * (1 : ℝ) ^ 2 / (2 * 100)) *
          Real.exp (Ktilde * 1) < ‖z 0 - y 0‖ := by
  intro hf z y c L Ktilde X
  obtain ⟨hc, hL, hKt, _, _, _, hz_ball, hy_ball⟩ := distinctInit_params_pos
  have hz0 : z 0 = distinctInitZ₀ := hf.forwardSol_initial distinctInitZ₀
  have hy0 : y 0 = distinctInitY₀ := ODE.nonautFlow_init _ ⟨le_rfl, zero_le_one⟩ distinctInitY₀
  have hF_cont : ContinuousOn
      (Function.uncurry fun (_ : ℝ) x ↦ wideField relu distinctInitA distinctInitW distinctInitb x)
      (Icc 0 1 ×ˢ univ) :=
    ((lipschitzWith_wideField lipschitzWith_relu
      distinctInitA distinctInitW distinctInitb).continuous.comp continuous_snd).continuousOn
  have hF_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x₂,
      ‖wideField relu distinctInitA distinctInitW distinctInitb x₁ -
        wideField relu distinctInitA distinctInitW distinctInitb x₂‖ ≤
        wideLipConst 1 distinctInitA distinctInitW * ‖x₁ - x₂‖ := fun _ _ x₁ x₂ ↦
    norm_wideField_sub_le (fun u v ↦ by
      simpa [Real.dist_eq] using lipschitzWith_relu.dist_le_mul u v)
      distinctInitA distinctInitW distinctInitb x₁ x₂
  have hz_sol : ∀ t ∈ Icc (0 : ℝ) 1,
      z t = z 0 + ∫ s in (0 : ℝ)..t,
        switchingField relu distinctInitA distinctInitW distinctInitb 100 1 s (z s) :=
    fun t ht ↦ by rw [hz0]; exact hf.forwardSol_eq_add_intervalIntegral distinctInitZ₀ t ht
  have hy_sol : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt y (wideField relu distinctInitA distinctInitW distinctInitb (y t)) t :=
    fun t ht ↦ ODE.hasDerivAt_nonautFlow ⟨le_rfl, zero_le_one⟩ hF_cont hF_lip distinctInitY₀ ht
  have hX : X = 3 / 100 := by
    dsimp only [X, c, L]; rw [hc, hL]; norm_num
  have hexp : Real.exp (1 / 100 : ℝ) < 3 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans_lt Real.exp_one_lt_three
  have hrhs :
      (2 * ((1 : ℝ) / 100) * X + Ktilde * X * (1 : ℝ) ^ 2 / (2 * 100)) *
          Real.exp (Ktilde * 1) < 2 := by
    dsimp only [Ktilde]
    rw [hX, hKt, mul_one]
    have hcoeff :
        0 ≤ (2 * ((1 : ℝ) / 100) * (3 / 100) + (1 / 100) * (3 / 100) * 1 ^ 2 / (2 * 100)) := by
      norm_num
    nlinarith
  have hnorm : ‖z 0 - y 0‖ = 2 := by
    rw [hz0, hy0, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    simp [distinctInitZ₀, distinctInitY₀]
    norm_num
  refine ⟨hz0 ▸ hz_ball, hy0 ▸ hy_ball, hz_sol, hy_sol, hnorm ▸ hrhs⟩

/-- Refutation of the universal quantitative flow bound when `z(0)` and `y(0)` are only assumed
to lie in `Metric.ball 0 r` rather than satisfying `z(0) = y(0)`. -/
theorem not_flowApprox_distinctInit :
    ¬ ∀ (m d N : ℕ) [NeZero m], 0 < N → ∀ (T r : ℝ) (hT : 0 < T), 0 < r →
        ∀ (σ : ℝ → ℝ) (K : ℝ≥0), 0 < K → ∀ (hσ : LipschitzWith K σ)
        (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
        (z₀ y₀ : L1Vec d), z₀ ∈ Metric.ball 0 r → y₀ ∈ Metric.ball 0 r → ∀ (i₀ : Fin m),
        let hf := isCaratheodoryLipschitzOn_switchingField hσ A W b N hT.le
        let z := hf.forwardSol z₀
        let y := ODE.nonautFlow (fun _ x ↦ wideField σ A W b x) 0 T 0 y₀
        let c := (m : ℝ) * (⨆ i : Fin m, ‖toL1CLM (A i)‖ * ‖vecAct σ (b i)‖)
        let L := (K : ℝ) * ‖toL1CLM (A i₀)‖ * ‖toL1CLM (W i₀)‖
        let Ktilde := (m : ℝ) * (⨆ i : Fin m, (K : ℝ) * ‖toL1CLM (A i)‖ * ‖toL1CLM (W i)‖)
        ∀ t ∈ Icc 0 T,
          let X := c + L * (r + c * t) * Real.exp (L * t)
          0 < c → 0 < L → 0 < Ktilde →
            ‖z t - y t‖ ≤
              (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N)) * Real.exp (Ktilde * T) := by
  intro h
  obtain ⟨_, _, _, hc_pos, hL_pos, hKt_pos, hz_ball, hy_ball⟩ := distinctInit_params_pos
  have hc_pos' : 0 < ((1 : ℕ) : ℝ) *
      (⨆ i : Fin 1, ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖) := by
    simpa only [Nat.cast_one] using hc_pos
  have hL_pos' : 0 < ((1 : ℝ≥0) : ℝ) * ‖toL1CLM (distinctInitA 0)‖ *
      ‖toL1CLM (distinctInitW 0)‖ := by
    simpa only [NNReal.coe_one] using hL_pos
  have hKt_pos' : 0 < ((1 : ℕ) : ℝ) * (⨆ i : Fin 1,
      ((1 : ℝ≥0) : ℝ) * ‖toL1CLM (distinctInitA i)‖ * ‖toL1CLM (distinctInitW i)‖) := by
    simpa only [Nat.cast_one, NNReal.coe_one] using hKt_pos
  have hbad := h 1 1 100 (by omega) 1 2 zero_lt_one (by norm_num) relu 1 zero_lt_one
    lipschitzWith_relu distinctInitA distinctInitW distinctInitb distinctInitZ₀ distinctInitY₀
    hz_ball hy_ball 0 0 ⟨le_rfl, zero_le_one⟩ hc_pos' hL_pos' hKt_pos'
  have hbad' :
      ‖(isCaratheodoryLipschitzOn_switchingField lipschitzWith_relu
          distinctInitA distinctInitW distinctInitb 100 zero_le_one).forwardSol
          distinctInitZ₀ 0 -
        ODE.nonautFlow (fun _ x ↦ wideField relu distinctInitA distinctInitW distinctInitb x)
          0 1 0 distinctInitY₀ 0‖ ≤
        (2 * ((1 : ℝ) / 100) *
            ((1 : ℝ) * (⨆ i : Fin 1,
                ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖) +
              (1 : ℝ) * ‖toL1CLM (distinctInitA 0)‖ * ‖toL1CLM (distinctInitW 0)‖ *
                  (2 + (1 : ℝ) *
                      (⨆ i : Fin 1,
                        ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖) * 0) *
                Real.exp
                  ((1 : ℝ) * ‖toL1CLM (distinctInitA 0)‖ * ‖toL1CLM (distinctInitW 0)‖ * 0)) +
          (1 : ℝ) * (⨆ i : Fin 1,
              (1 : ℝ) * ‖toL1CLM (distinctInitA i)‖ * ‖toL1CLM (distinctInitW i)‖) *
              ((1 : ℝ) * (⨆ i : Fin 1,
                  ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖) +
                (1 : ℝ) * ‖toL1CLM (distinctInitA 0)‖ * ‖toL1CLM (distinctInitW 0)‖ *
                    (2 + (1 : ℝ) *
                        (⨆ i : Fin 1,
                          ‖toL1CLM (distinctInitA i)‖ * ‖vecAct relu (distinctInitb i)‖) * 0) *
                  Real.exp
                    ((1 : ℝ) * ‖toL1CLM (distinctInitA 0)‖ * ‖toL1CLM (distinctInitW 0)‖ * 0)) *
            (1 : ℝ) ^ 2 / (2 * 100)) *
          Real.exp ((1 : ℝ) * (⨆ i : Fin 1,
            (1 : ℝ) * ‖toL1CLM (distinctInitA i)‖ * ‖toL1CLM (distinctInitW i)‖) * 1) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, NNReal.coe_one] using hbad
  exact not_lt_of_ge hbad' distinctInit_counterexample.2.2.2.2

end DistinctInitCounterexample

/-! ### 3(b). Missing factor `m` in `L` even when `z(0) = y(0) ∈ Metric.ball 0 r` -/

section SameInitCounterexample

private def e₀ : L1Vec 2 := WithLp.toLp 1 ![1, 0]
private def e₁ : L1Vec 2 := WithLp.toLp 1 ![0, 1]

@[simp] private lemma e₀_apply_zero : e₀ 0 = 1 := rfl
@[simp] private lemma e₀_apply_one : e₀ 1 = 0 := rfl
@[simp] private lemma e₁_apply_zero : e₁ 0 = 0 := rfl
@[simp] private lemma e₁_apply_one : e₁ 1 = 1 := rfl

private lemma basis_comb_apply (u v : ℝ) :
    u • e₀ + v • e₁ = WithLp.toLp 1 ![u, v] := by
  ext i; fin_cases i <;> simp

/-- Outer weight matrices `A_i` of norm `1 / 100` for `m = 100` neurons in `ℝ²`, splitting into
horizontal drift (`i < 50`) and vertical rotation (`50 ≤ i`). -/
noncomputable def sameInitA : Fin 100 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i ↦ (1 / 100 : ℝ) • Matrix.of fun r c ↦
    if i.val < 50 then (if r = 0 ∧ c = 1 then 1 else 0)
    else (if r = 1 ∧ c = 0 then -1 else 0)

/-- Definitional expansion of `sameInitA`. -/
theorem sameInitA_def (i : Fin 100) :
    sameInitA i = (1 / 100 : ℝ) • Matrix.of fun r c ↦
      if i.val < 50 then (if r = 0 ∧ c = 1 then (1 : ℝ) else 0)
      else (if r = 1 ∧ c = 0 then -1 else 0) := rfl

/-- Inner weight matrices `I₂` for `m = 100` neurons in `ℝ²`. -/
def sameInitW : Fin 100 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Definitional expansion of `sameInitW`. -/
theorem sameInitW_def (i : Fin 100) : sameInitW i = 1 := rfl

/-- Bias vectors `b_i` of `ℓ¹` norm `1 / 10000` for `m = 100` neurons in `ℝ²`. -/
noncomputable def sameInitb : Fin 100 → L1Vec 2 :=
  fun i ↦ if i.val < 50 then WithLp.toLp 1 ![0, 1 / 10000] else WithLp.toLp 1 ![1 / 10000, 0]

/-- Definitional expansion of `sameInitb`. -/
theorem sameInitb_def (i : Fin 100) :
    sameInitb i =
      if i.val < 50 then WithLp.toLp 1 ![0, 1 / 10000] else WithLp.toLp 1 ![1 / 10000, 0] := rfl

/-- Shared initial state `(1, 0) ∈ Metric.ball 0 (1001 / 1000)` in `L1Vec 2`. -/
def sameInitZ₀ : L1Vec 2 := WithLp.toLp 1 ![1, 0]

/-- Definitional expansion of `sameInitZ₀`. -/
theorem sameInitZ₀_def : sameInitZ₀ = WithLp.toLp 1 ![1, 0] := rfl

/-- Exact uniform constants `‖A_i‖₁ = 1 / 100`, `‖W_i‖₁ = 1`, `‖Σ(b_i)‖ = 1 / 10000`,
`c = 1 / 10000 > 0`, `L = 1 / 100 > 0`, `Ktilde = 1 > 0`, and
`sameInitZ₀ ∈ Metric.ball 0 (1001 / 1000)`. Because the norms are independent of `i`, `c` and
`Ktilde` take the same values whether the supremum is taken over `Fin 1` or `Fin 100`. -/
theorem sameInit_params_pos :
    (∀ i : Fin 100, ‖toL1CLM (sameInitA i)‖ = 1 / 100 ∧ ‖toL1CLM (sameInitW i)‖ = 1 ∧
      ‖vecAct id (sameInitb i)‖ = 1 / 10000) ∧
    (∀ i : Fin 100,
      let c : ℝ := (100 : ℝ) *
        (⨆ j : Fin 100, ‖toL1CLM (sameInitA j)‖ * ‖vecAct id (sameInitb j)‖)
      let L : ℝ := (1 : ℝ) * ‖toL1CLM (sameInitA i)‖ * ‖toL1CLM (sameInitW i)‖
      let Ktilde : ℝ := (100 : ℝ) * (⨆ j : Fin 100,
        (1 : ℝ) * ‖toL1CLM (sameInitA j)‖ * ‖toL1CLM (sameInitW j)‖)
      c = 1 / 10000 ∧ L = 1 / 100 ∧ Ktilde = 1 ∧ 0 < c ∧ 0 < L ∧ 0 < Ktilde) ∧
    sameInitZ₀ ∈ Metric.ball 0 (1001 / 1000 : ℝ) := by
  have hW : ∀ i : Fin 100, ‖toL1CLM (sameInitW i)‖ = 1 := fun i ↦ by
    rw [norm_toL1CLM_eq, sameInitW_def]
    have hcol : ∀ j : Fin 2, Matrix.colL1Norm (1 : Matrix (Fin 2) (Fin 2) ℝ) j = 1 := fun j ↦ by
      fin_cases j <;> simp [Matrix.colL1Norm_def, Fin.sum_univ_two]
    exact le_antisymm ((Matrix.maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ (hcol j).le⟩)
      (hcol 0 ▸ Matrix.colL1Norm_le_maxColL1Norm _ 0)
  have hA : ∀ i : Fin 100, ‖toL1CLM (sameInitA i)‖ = 1 / 100 := fun i ↦ by
    rw [norm_toL1CLM_eq, sameInitA_def, Matrix.maxColL1Norm_smul, Real.norm_of_nonneg (by norm_num)]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦
      if i.val < 50 then (if r = 0 ∧ c = 1 then (1 : ℝ) else 0)
      else (if r = 1 ∧ c = 0 then -1 else 0)
    change 1 / 100 * Matrix.maxColL1Norm M = 1 / 100
    by_cases hi : i.val < 50
    · have h0 : Matrix.colL1Norm M 0 = 0 := by simp [M, Matrix.colL1Norm_def, hi]
      have h1 : Matrix.colL1Norm M 1 = 1 := by simp [M, Matrix.colL1Norm_def, hi]
      have hmax : Matrix.maxColL1Norm M = 1 :=
        le_antisymm ((Matrix.maxColL1Norm_le_iff _).mpr
            ⟨by norm_num, fun j ↦ by fin_cases j <;> simp [h0, h1]⟩)
          (le_trans (by rw [h1]) (Matrix.colL1Norm_le_maxColL1Norm M 1))
      rw [hmax, mul_one]
    · have h0 : Matrix.colL1Norm M 0 = 1 := by simp [M, Matrix.colL1Norm_def, hi]
      have h1 : Matrix.colL1Norm M 1 = 0 := by simp [M, Matrix.colL1Norm_def, hi]
      have hmax : Matrix.maxColL1Norm M = 1 :=
        le_antisymm ((Matrix.maxColL1Norm_le_iff _).mpr
            ⟨by norm_num, fun j ↦ by fin_cases j <;> simp [h0, h1]⟩)
          (le_trans (by rw [h0]) (Matrix.colL1Norm_le_maxColL1Norm M 0))
      rw [hmax, mul_one]
  have hb : ∀ i : Fin 100, ‖vecAct id (sameInitb i)‖ = 1 / 10000 := fun i ↦ by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, vecAct_apply, vecAct_apply, id_eq, id_eq,
      sameInitb_def]
    by_cases hi : i.val < 50 <;> simp [hi]
  have hnorms : ∀ i : Fin 100,
      ‖toL1CLM (sameInitA i)‖ = 1 / 100 ∧ ‖toL1CLM (sameInitW i)‖ = 1 ∧
        ‖vecAct id (sameInitb i)‖ = 1 / 10000 := fun i ↦ ⟨hA i, hW i, hb i⟩
  have hfnC : (fun j : Fin 100 ↦ ‖toL1CLM (sameInitA j)‖ * ‖vecAct id (sameInitb j)‖) =
      fun _ ↦ (1 / 1000000 : ℝ) := by
    funext j; rw [hA j, hb j]; norm_num
  have hfnKt : (fun j : Fin 100 ↦ (1 : ℝ) * ‖toL1CLM (sameInitA j)‖ * ‖toL1CLM (sameInitW j)‖) =
      fun _ ↦ (1 / 100 : ℝ) := by
    funext j; rw [hA j, hW j]; norm_num
  have hc_val : (100 : ℝ) *
      (⨆ j : Fin 100, ‖toL1CLM (sameInitA j)‖ * ‖vecAct id (sameInitb j)‖) = 1 / 10000 := by
    rw [hfnC, ciSup_const]; norm_num
  have hKt_val : (100 : ℝ) * (⨆ j : Fin 100,
      (1 : ℝ) * ‖toL1CLM (sameInitA j)‖ * ‖toL1CLM (sameInitW j)‖) = 1 := by
    rw [hfnKt, ciSup_const]; norm_num
  have hz_ball : sameInitZ₀ ∈ Metric.ball 0 (1001 / 1000 : ℝ) := by
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [sameInitZ₀_def]; norm_num
  refine ⟨hnorms, fun i ↦ ?_, hz_ball⟩
  refine ⟨hc_val, by rw [hA i, hW i]; norm_num, hKt_val, by linarith, ?_, by linarith⟩
  rw [hA i, hW i]; norm_num

private lemma sameInit_piece_lt {i : Fin 100} (hi : i.val < 50) (x : L1Vec 2) :
    toL1CLM (sameInitA i) (vecAct id (toL1CLM (sameInitW i) x + sameInitb i)) =
      ((1 / 100 : ℝ) * (x 1 + 1 / 10000)) • e₀ := by
  ext r; fin_cases r
  · simp [toL1CLM_apply, vecAct_apply, sameInitA_def, sameInitW_def, sameInitb_def, hi,
      Matrix.mulVec, dotProduct]
  · simp [toL1CLM_apply, vecAct_apply, sameInitA_def, sameInitW_def, sameInitb_def, hi,
      Matrix.mulVec, dotProduct]

private lemma sameInit_piece_ge {i : Fin 100} (hi : ¬ i.val < 50) (x : L1Vec 2) :
    toL1CLM (sameInitA i) (vecAct id (toL1CLM (sameInitW i) x + sameInitb i)) =
      ((1 / 100 : ℝ) * -(x 0 + 1 / 10000)) • e₁ := by
  ext r; fin_cases r
  · simp [toL1CLM_apply, vecAct_apply, sameInitA_def, sameInitW_def, sameInitb_def, hi,
      Matrix.mulVec, dotProduct]
  · simp [toL1CLM_apply, vecAct_apply, sameInitA_def, sameInitW_def, sameInitb_def, hi,
      Matrix.mulVec, dotProduct]
    ring

private lemma sameInit_wideField_eq (x : L1Vec 2) :
    wideField id sameInitA sameInitW sameInitb x =
      ((x 1 + 1 / 10000) / 2) • e₀ + (-(x 0 + 1 / 10000) / 2) • e₁ := by
  rw [wideField_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 100 ↦ i.val < 50)]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ i.val < 50),
      toL1CLM (sameInitA i) (vecAct id (toL1CLM (sameInitW i) x + sameInitb i))) =
      ((x 1 + 1 / 10000) / 2) • e₀ := by
    have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ i.val < 50),
        toL1CLM (sameInitA i) (vecAct id (toL1CLM (sameInitW i) x + sameInitb i))) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin 100 ↦ i.val < 50),
          ((1 / 100 : ℝ) * (x 1 + 1 / 10000)) • e₀ :=
      Finset.sum_congr rfl fun i hi ↦ sameInit_piece_lt (Finset.mem_filter.mp hi).2 x
    have hcard : (Finset.univ.filter (fun i : Fin 100 ↦ i.val < 50)).card = 50 := by decide
    rw [hcongr, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; norm_num; ring
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ ¬ i.val < 50),
      toL1CLM (sameInitA i) (vecAct id (toL1CLM (sameInitW i) x + sameInitb i))) =
      (-(x 0 + 1 / 10000) / 2) • e₁ := by
    have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ ¬ i.val < 50),
        toL1CLM (sameInitA i) (vecAct id (toL1CLM (sameInitW i) x + sameInitb i))) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin 100 ↦ ¬ i.val < 50),
          ((1 / 100 : ℝ) * -(x 0 + 1 / 10000)) • e₁ :=
      Finset.sum_congr rfl fun i hi ↦ sameInit_piece_ge (Finset.mem_filter.mp hi).2 x
    have hcard : (Finset.univ.filter (fun i : Fin 100 ↦ ¬ i.val < 50)).card = 50 := by decide
    rw [hcongr, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; norm_num; ring
  rw [h1, h2]

private lemma sameInit_switchingField_firstHalf {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 2))
    (x : L1Vec 2) :
    switchingField id sameInitA sameInitW sameInitb 1 1 s x = (x 1 + 1 / 10000) • e₀ := by
  let k : ℕ := Nat.floor (s * 100)
  have hk_lt : k < 50 :=
    (Nat.floor_lt (by linarith [hs.1])).mpr (by have := hs.2; norm_num; linarith)
  have hk_le : (k : ℝ) ≤ s * 100 := Nat.floor_le (by linarith [hs.1])
  have hk_up : s * 100 < (k : ℝ) + 1 := Nat.lt_floor_add_one (s * 100)
  let i : Fin 100 := ⟨k, by omega⟩
  have hico : s ∈
      Ico ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) + (i : ℝ) * (1 / (((100 : ℕ) : ℝ) * (1 : ℕ))))
        ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) + ((i : ℝ) + 1) * (1 / (((100 : ℕ) : ℝ) * (1 : ℕ)))) := by
    dsimp [i]; constructor <;> linarith
  rw [switchingField_eq_smul id sameInitA sameInitW sameInitb one_pos zero_lt_one 0 i hico x,
    sameInit_piece_lt hk_lt x, smul_smul]
  congr 1; norm_num; ring

private lemma sameInit_switchingField_secondHalf {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1)
    (x : L1Vec 2) :
    switchingField id sameInitA sameInitW sameInitb 1 1 s x = (-(x 0 + 1 / 10000)) • e₁ := by
  let k : ℕ := Nat.floor (s * 100)
  have hk_ge : 50 ≤ k := Nat.le_floor (by norm_num; linarith [hs.1])
  have hk_lt : k < 100 :=
    (Nat.floor_lt (by linarith [hs.1])).mpr (by have := hs.2; norm_num; linarith)
  have hk_le : (k : ℝ) ≤ s * 100 := Nat.floor_le (by linarith [hs.1])
  have hk_up : s * 100 < (k : ℝ) + 1 := Nat.lt_floor_add_one (s * 100)
  let i : Fin 100 := ⟨k, hk_lt⟩
  have hico : s ∈
      Ico ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) + (i : ℝ) * (1 / (((100 : ℕ) : ℝ) * (1 : ℕ))))
        ((0 : ℤ) * (1 / ((1 : ℕ) : ℝ)) + ((i : ℝ) + 1) * (1 / (((100 : ℕ) : ℝ) * (1 : ℕ)))) := by
    dsimp [i]; constructor <;> linarith
  rw [switchingField_eq_smul id sameInitA sameInitW sameInitb one_pos zero_lt_one 0 i hico x,
    sameInit_piece_ge (by dsimp [i]; omega) x, smul_smul]
  congr 1; norm_num; ring

private noncomputable def sameInitZPw (t : ℝ) : L1Vec 2 :=
  if t ≤ 1 / 2 then (1 + (1 / 10000 : ℝ) * t) • e₀
  else (1 + 1 / 20000 : ℝ) • e₀ + (-(1 + 3 / 20000 : ℝ) * (t - 1 / 2)) • e₁

private lemma sameInitZPw_eq_first {t : ℝ} (ht : t ≤ 1 / 2) :
    sameInitZPw t = (1 + (1 / 10000 : ℝ) * t) • e₀ := by
  dsimp [sameInitZPw]
  split_ifs
  · rfl
  · contradiction

private lemma sameInitZPw_eq_second {t : ℝ} (ht : 1 / 2 < t) :
    sameInitZPw t = (1 + 1 / 20000 : ℝ) • e₀ + (-(1 + 3 / 20000 : ℝ) * (t - 1 / 2)) • e₁ := by
  dsimp [sameInitZPw]
  split_ifs with h
  · exfalso; linarith
  · rfl

private noncomputable def sameInitYExact (t : ℝ) : L1Vec 2 :=
  ((1 + 1 / 10000 : ℝ) * Real.cos (t / 2) + (1 / 10000 : ℝ) * Real.sin (t / 2) - 1 / 10000) • e₀ +
    (-(1 + 1 / 10000 : ℝ) * Real.sin (t / 2) + (1 / 10000 : ℝ) * Real.cos (t / 2) -
      1 / 10000) • e₁

private lemma continuous_sameInitZPw : Continuous sameInitZPw := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
  rw [ht]
  norm_num [sub_self, zero_smul, add_zero]

private lemma sameInitZPw_integral_firstHalf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (∫ s in (0 : ℝ)..t, switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s)) =
      ((1 / 10000 : ℝ) * t) • e₀ := by
  have hne : ∀ᵐ s : ℝ, s ≠ 1 / 2 := by simp [ae_iff, measure_singleton]
  have hcongr : ∀ᵐ s, s ∈ uIoc (0 : ℝ) t →
      switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s) =
        (1 / 10000 : ℝ) • e₀ := by
    filter_upwards [hne] with s hsne hsIoc
    rw [uIoc_of_le ht.1] at hsIoc
    have hs_lt : s < 1 / 2 := lt_of_le_of_ne (hsIoc.2.trans ht.2) hsne
    rw [sameInit_switchingField_firstHalf ⟨hsIoc.1.le, hs_lt⟩ (sameInitZPw s),
      sameInitZPw_eq_first hs_lt.le]
    simp
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, sub_zero,
    smul_smul]
  congr 1; ring

/-- Exact value at `t = 1` of the canonical Carathéodory switching solution `z` starting at
`sameInitZ₀`. -/
theorem sameInit_forwardSol_at_one :
    let hf := isCaratheodoryLipschitzOn_switchingField LipschitzWith.id
      sameInitA sameInitW sameInitb 1 (zero_le_one : (0 : ℝ) ≤ 1)
    hf.forwardSol sameInitZ₀ 1 =
      WithLp.toLp 1 ![1 + 1 / 20000, -(1 + 3 / 20000) / 2] := by
  intro hf
  have hInt_all : IntegrableOn
      (fun s ↦ switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s))
      (Icc 0 1) :=
    hf.integrableOn_comp continuous_sameInitZPw.continuousOn
  have hsol : ∀ t ∈ Icc (0 : ℝ) 1,
      sameInitZPw t = sameInitZ₀ +
        ∫ s in (0 : ℝ)..t,
          switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s) := by
    intro t ht
    have hz₀_eq : sameInitZ₀ = (1 : ℝ) • e₀ := by
      ext r; fin_cases r <;> simp [sameInitZ₀_def]
    by_cases ht_half : t ≤ 1 / 2
    · rw [sameInitZPw_integral_firstHalf ⟨ht.1, ht_half⟩, hz₀_eq, ← add_smul,
        sameInitZPw_eq_first ht_half]
    · have ht_gt : 1 / 2 < t := lt_of_not_ge ht_half
      have hint1 : IntervalIntegrable
          (fun s ↦ switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s))
          volume 0 (1 / 2) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
          (hInt_all.mono_set (Icc_subset_Icc_right (by norm_num)))
      have hint2 : IntervalIntegrable
          (fun s ↦ switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s))
          volume (1 / 2) t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht_gt.le).mpr
          (hInt_all.mono_set (Icc_subset_Icc (by norm_num) ht.2))
      have hsplit : (∫ s in (0 : ℝ)..t,
            switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s)) =
          (∫ s in (0 : ℝ)..(1 / 2),
            switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s)) +
          (∫ s in (1 / 2 : ℝ)..t,
            switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s)) :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hfirst := sameInitZPw_integral_firstHalf (t := 1 / 2) ⟨by norm_num, le_rfl⟩
      have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
      have hcongr2 : ∀ᵐ s, s ∈ uIoc (1 / 2 : ℝ) t →
          switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s) =
            (-(1 + 3 / 20000 : ℝ)) • e₁ := by
        filter_upwards [hne1] with s hs1 hsIoc
        rw [uIoc_of_le ht_gt.le] at hsIoc
        have hs_lt : s < 1 := lt_of_le_of_ne (hsIoc.2.trans ht.2) hs1
        rw [sameInit_switchingField_secondHalf ⟨hsIoc.1.le, hs_lt⟩ (sameInitZPw s),
          sameInitZPw_eq_second hsIoc.1]
        simp
        congr 1; norm_num
      have hsecond : (∫ s in (1 / 2 : ℝ)..t,
            switchingField id sameInitA sameInitW sameInitb 1 1 s (sameInitZPw s)) =
          (-(1 + 3 / 20000 : ℝ) * (t - 1 / 2)) • e₁ := by
        rw [intervalIntegral.integral_congr_ae hcongr2, intervalIntegral.integral_const, smul_smul]
        congr 1; ring
      rw [hsplit, hfirst, hsecond, hz₀_eq, ← add_assoc, ← add_smul, sameInitZPw_eq_second ht_gt]
      congr 2; norm_num
  have heq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral continuous_sameInitZPw.continuousOn hsol
    ⟨zero_le_one, le_rfl⟩
  rw [← heq, sameInitZPw_eq_second (by norm_num), basis_comb_apply]
  congr 1; ext i; fin_cases i
  · simp
  · simp; norm_num

/-- Exact value at `t = 1` of the classical wide neural ODE solution `y` starting at `sameInitZ₀`.
-/
theorem sameInit_nonautFlow_at_one :
    ODE.nonautFlow (fun _ x ↦ wideField id sameInitA sameInitW sameInitb x) 0 1 0 sameInitZ₀ 1 =
      WithLp.toLp 1
        ![(1 + 1 / 10000 : ℝ) * Real.cos (1 / 2) + (1 / 10000 : ℝ) * Real.sin (1 / 2) - 1 / 10000,
          -(1 + 1 / 10000 : ℝ) * Real.sin (1 / 2) + (1 / 10000 : ℝ) * Real.cos (1 / 2) -
            1 / 10000] := by
  have hF_cont : ContinuousOn
      (Function.uncurry fun (_ : ℝ) x ↦ wideField id sameInitA sameInitW sameInitb x)
      (Icc 0 1 ×ˢ univ) :=
    ((lipschitzWith_wideField LipschitzWith.id sameInitA sameInitW sameInitb).continuous.comp
      continuous_snd).continuousOn
  have hF_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x₂,
      ‖wideField id sameInitA sameInitW sameInitb x₁ -
        wideField id sameInitA sameInitW sameInitb x₂‖ ≤
        wideLipConst 1 sameInitA sameInitW * ‖x₁ - x₂‖ := fun _ _ x₁ x₂ ↦
    norm_wideField_sub_le (fun u v ↦ by simp)
      sameInitA sameInitW sameInitb x₁ x₂
  have hy_cont : ContinuousOn sameInitYExact (Icc 0 1) := by
    unfold sameInitYExact
    fun_prop
  have hy_init : sameInitYExact 0 = sameInitZ₀ := by
    ext r; fin_cases r
    · simp [sameInitYExact, Real.cos_zero, Real.sin_zero, sameInitZ₀_def]
    · simp [sameInitYExact, Real.cos_zero, Real.sin_zero, sameInitZ₀_def]
  have hy_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt sameInitYExact
        (wideField id sameInitA sameInitW sameInitb (sameInitYExact t)) t := by
    intro t _
    let c₀ : ℝ → ℝ := fun s ↦
      (1 + 1 / 10000 : ℝ) * Real.cos (s / 2) + (1 / 10000 : ℝ) * Real.sin (s / 2) - 1 / 10000
    let c₁ : ℝ → ℝ := fun s ↦
      -(1 + 1 / 10000 : ℝ) * Real.sin (s / 2) + (1 / 10000 : ℝ) * Real.cos (s / 2) - 1 / 10000
    have hd_half : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hd_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
      hd_half.cos
    have hd_sin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
      hd_half.sin
    have hc0 : HasDerivAt c₀ ((c₁ t + 1 / 10000) / 2) t :=
      ((((hd_cos.const_mul (1 + 1 / 10000 : ℝ)).add (hd_sin.const_mul (1 / 10000 : ℝ))).sub_const
        (1 / 10000 : ℝ))).congr_deriv (by dsimp [c₁]; ring)
    have hc1 : HasDerivAt c₁ (-(c₀ t + 1 / 10000) / 2) t :=
      ((((hd_sin.const_mul (-(1 + 1 / 10000 : ℝ))).add
        (hd_cos.const_mul (1 / 10000 : ℝ))).sub_const (1 / 10000 : ℝ))).congr_deriv
        (by dsimp [c₀]; ring)
    have hvec : wideField id sameInitA sameInitW sameInitb (sameInitYExact t) =
        ((c₁ t + 1 / 10000) / 2) • e₀ + (-(c₀ t + 1 / 10000) / 2) • e₁ := by
      rw [sameInit_wideField_eq]
      have hcoord0 : sameInitYExact t 0 = c₀ t := by simp [sameInitYExact, c₀]
      have hcoord1 : sameInitYExact t 1 = c₁ t := by simp [sameInitYExact, c₁]
      rw [hcoord0, hcoord1]
    rw [hvec]
    exact (hc0.smul_const e₀).add (hc1.smul_const e₁)
  have heq := ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ hF_cont hF_lip
    hy_cont hy_init hy_deriv ⟨zero_le_one, le_rfl⟩
  rw [← heq]
  simp [sameInitYExact, basis_comb_apply]

/-- Even with `z(0) = y(0) ∈ Metric.ball 0 (1001 / 1000)`, all constants `c, L, Ktilde, K, T, N, r`
strictly positive, and identical norms across all `m = 100` neurons, using `L = K ‖A_i‖₁ ‖W_i‖₁`
without the width factor `m` yields a false trajectory bound at `t = 1`. -/
theorem sameInit_counterexample (i₀ : Fin 100) :
    let hf := isCaratheodoryLipschitzOn_switchingField LipschitzWith.id
      sameInitA sameInitW sameInitb 1 (zero_le_one : (0 : ℝ) ≤ 1)
    let z : ℝ → L1Vec 2 := hf.forwardSol sameInitZ₀
    let y : ℝ → L1Vec 2 :=
      ODE.nonautFlow (fun _ x ↦ wideField id sameInitA sameInitW sameInitb x) 0 1 0 sameInitZ₀
    let r : ℝ := 1001 / 1000
    let c : ℝ := (100 : ℝ) *
      (⨆ i : Fin 100, ‖toL1CLM (sameInitA i)‖ * ‖vecAct id (sameInitb i)‖)
    let L : ℝ := (1 : ℝ) * ‖toL1CLM (sameInitA i₀)‖ * ‖toL1CLM (sameInitW i₀)‖
    let Ktilde : ℝ := (100 : ℝ) * (⨆ i : Fin 100,
      (1 : ℝ) * ‖toL1CLM (sameInitA i)‖ * ‖toL1CLM (sameInitW i)‖)
    let X : ℝ := c + L * (r + c * 1) * Real.exp (L * 1)
    z 0 = y 0 ∧ z 0 ∈ Metric.ball 0 r ∧ 0 < c ∧ 0 < L ∧ 0 < Ktilde ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        z t = z 0 + ∫ s in (0 : ℝ)..t,
          switchingField id sameInitA sameInitW sameInitb 1 1 s (z s)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt y (wideField id sameInitA sameInitW sameInitb (y t)) t) ∧
      (2 * ((1 : ℝ) / 1) * X + Ktilde * X * (1 : ℝ) ^ 2 / (2 * 1)) * Real.exp (Ktilde * 1) <
        ‖z 1 - y 1‖ := by
  intro hf z y r c L Ktilde X
  obtain ⟨_, hconsts, hz_ball⟩ := sameInit_params_pos
  obtain ⟨hc, hL, hKt, hc_pos, hL_pos, hKt_pos⟩ := hconsts i₀
  have hz0 : z 0 = sameInitZ₀ := hf.forwardSol_initial sameInitZ₀
  have hy0 : y 0 = sameInitZ₀ := ODE.nonautFlow_init _ ⟨le_rfl, zero_le_one⟩ sameInitZ₀
  have hF_cont : ContinuousOn
      (Function.uncurry fun (_ : ℝ) x ↦ wideField id sameInitA sameInitW sameInitb x)
      (Icc 0 1 ×ˢ univ) :=
    ((lipschitzWith_wideField LipschitzWith.id sameInitA sameInitW sameInitb).continuous.comp
      continuous_snd).continuousOn
  have hF_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ x₂,
      ‖wideField id sameInitA sameInitW sameInitb x₁ -
        wideField id sameInitA sameInitW sameInitb x₂‖ ≤
        wideLipConst 1 sameInitA sameInitW * ‖x₁ - x₂‖ := fun _ _ x₁ x₂ ↦
    norm_wideField_sub_le (fun u v ↦ by simp)
      sameInitA sameInitW sameInitb x₁ x₂
  have hz_sol : ∀ t ∈ Icc (0 : ℝ) 1,
      z t = z 0 + ∫ s in (0 : ℝ)..t,
        switchingField id sameInitA sameInitW sameInitb 1 1 s (z s) := fun t ht ↦ by
    rw [hz0]; exact hf.forwardSol_eq_add_intervalIntegral sameInitZ₀ t ht
  have hy_sol : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt y (wideField id sameInitA sameInitW sameInitb (y t)) t := fun t ht ↦
    ODE.hasDerivAt_nonautFlow ⟨le_rfl, zero_le_one⟩ hF_cont hF_lip sameInitZ₀ ht
  have hexp_sub : Real.exp (1 / 100 : ℝ) < 11 / 10 := by
    have hpow : (Real.exp (1 / 100 : ℝ)) ^ 100 < (11 / 10 : ℝ) ^ 100 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_three.trans (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 100 (by norm_num) hpow
  have hX_lt : X < 112 / 10000 := by
    dsimp only [X, r, c, L]
    rw [hc, hL, mul_one]
    nlinarith
  have hrhs_lt :
      (2 * ((1 : ℝ) / 1) * X + Ktilde * X * (1 : ℝ) ^ 2 / (2 * 1)) * Real.exp (Ktilde * 1) <
        1 / 10 := by
    dsimp only [Ktilde]
    rw [hKt, one_mul, mul_one]
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hX_pos : 0 ≤ X := by
      dsimp only [X, r, c, L]; positivity
    have he1 : (2 * (1 : ℝ) * X + X * 1 ^ 2 / 2) * Real.exp 1 < (5 / 2 * (112 / 10000)) * 3 := by
      have hcoef : 2 * (1 : ℝ) * X + X * 1 ^ 2 / 2 = 5 / 2 * X := by ring
      rw [hcoef]
      exact mul_lt_mul' (by linarith) hexp1 (Real.exp_pos 1).le (by positivity)
    linarith
  have hcos : Real.cos (1 / 2) < 9 / 10 := by
    have h1 := Real.cos_lt_one_div_sqrt_sq_add_one (x := (1 / 2 : ℝ))
      (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi]) (by norm_num)
    have hsq : (10 / 9 : ℝ) < √((1 / 2 : ℝ) ^ 2 + 1) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : 1 / √((1 / 2 : ℝ) ^ 2 + 1) < 9 / 10 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
      linarith
    exact h1.trans h2
  have hsin : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hz1 := sameInit_forwardSol_at_one
  have hy1 := sameInit_nonautFlow_at_one
  have hcoord : (1 / 10 : ℝ) < (z 1) 0 - (y 1) 0 := by
    dsimp [z] at *; dsimp [y] at *
    rw [hz1, hy1]
    simp only [Matrix.cons_val_zero]
    linarith
  have hlhs_gt : (1 / 10 : ℝ) < ‖z 1 - y 1‖ := by
    have hle : (z 1) 0 - (y 1) 0 ≤ ‖z 1 - y 1‖ := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      have ha0 : (z 1) 0 - (y 1) 0 ≤ |(z 1 - y 1) 0| := le_abs_self _
      have ha1 : 0 ≤ |(z 1 - y 1) 1| := abs_nonneg _
      simpa [Real.norm_eq_abs] using add_le_add ha0 ha1
    exact hcoord.trans_le hle
  exact ⟨hz0.trans hy0.symm, hz0 ▸ hz_ball, hc_pos, hL_pos, hKt_pos, hz_sol, hy_sol,
    hrhs_lt.trans hlhs_gt⟩

/-- Refutation of the universal quantitative flow bound when `L = K ‖A_i‖₁ ‖W_i‖₁` omits the width
factor `m`, even under `z(0) = y(0) ∈ Metric.ball 0 r` and strict positivity `0 < c, L, Ktilde`. -/
theorem not_flowApprox_with_unscaled_L :
    ¬ ∀ (m d N : ℕ) [NeZero m], 0 < N → ∀ (T r : ℝ) (hT : 0 < T), 0 < r →
        ∀ (σ : ℝ → ℝ) (K : ℝ≥0), 0 < K → ∀ (hσ : LipschitzWith K σ)
        (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
        (z₀ : L1Vec d), z₀ ∈ Metric.ball 0 r → ∀ (i₀ : Fin m),
        let hf := isCaratheodoryLipschitzOn_switchingField hσ A W b N hT.le
        let z := hf.forwardSol z₀
        let y := ODE.nonautFlow (fun _ x ↦ wideField σ A W b x) 0 T 0 z₀
        let c := (m : ℝ) * (⨆ i : Fin m, ‖toL1CLM (A i)‖ * ‖vecAct σ (b i)‖)
        let L := (K : ℝ) * ‖toL1CLM (A i₀)‖ * ‖toL1CLM (W i₀)‖
        let Ktilde := (m : ℝ) * (⨆ i : Fin m, (K : ℝ) * ‖toL1CLM (A i)‖ * ‖toL1CLM (W i)‖)
        ∀ t ∈ Icc 0 T,
          let X := c + L * (r + c * t) * Real.exp (L * t)
          0 < c → 0 < L → 0 < Ktilde →
            ‖z t - y t‖ ≤
              (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N)) * Real.exp (Ktilde * T) := by
  intro h
  obtain ⟨_, hconsts, hz_ball⟩ := sameInit_params_pos
  obtain ⟨_, _, _, hc_pos, hL_pos, hKt_pos⟩ := hconsts 0
  have hc_pos' : 0 < ((100 : ℕ) : ℝ) *
      (⨆ i : Fin 100, ‖toL1CLM (sameInitA i)‖ * ‖vecAct id (sameInitb i)‖) := by
    simpa only [Nat.cast_ofNat] using hc_pos
  have hL_pos' : 0 < ((1 : ℝ≥0) : ℝ) * ‖toL1CLM (sameInitA 0)‖ *
      ‖toL1CLM (sameInitW 0)‖ := by
    simpa only [NNReal.coe_one] using hL_pos
  have hKt_pos' : 0 < ((100 : ℕ) : ℝ) * (⨆ i : Fin 100,
      ((1 : ℝ≥0) : ℝ) * ‖toL1CLM (sameInitA i)‖ * ‖toL1CLM (sameInitW i)‖) := by
    simpa only [Nat.cast_ofNat, NNReal.coe_one] using hKt_pos
  have hbad := h 100 2 1 one_pos 1 (1001 / 1000) zero_lt_one (by norm_num) id 1 zero_lt_one
    LipschitzWith.id sameInitA sameInitW sameInitb sameInitZ₀ hz_ball 0
    1 ⟨zero_le_one, le_rfl⟩ hc_pos' hL_pos' hKt_pos'
  have hbad' :
      ‖(isCaratheodoryLipschitzOn_switchingField LipschitzWith.id
          sameInitA sameInitW sameInitb 1 zero_le_one).forwardSol sameInitZ₀ 1 -
        ODE.nonautFlow
          (fun _ x ↦ wideField id sameInitA sameInitW sameInitb x) 0 1 0 sameInitZ₀ 1‖ ≤
        (2 * ((1 : ℝ) / 1) *
            ((100 : ℝ) * (⨆ i : Fin 100,
                ‖toL1CLM (sameInitA i)‖ * ‖vecAct id (sameInitb i)‖) +
              (1 : ℝ) * ‖toL1CLM (sameInitA 0)‖ * ‖toL1CLM (sameInitW 0)‖ *
                  (1001 / 1000 + (100 : ℝ) * (⨆ i : Fin 100,
                      ‖toL1CLM (sameInitA i)‖ * ‖vecAct id (sameInitb i)‖) * 1) *
                Real.exp
                  ((1 : ℝ) * ‖toL1CLM (sameInitA 0)‖ * ‖toL1CLM (sameInitW 0)‖ * 1)) +
          (100 : ℝ) * (⨆ i : Fin 100,
              (1 : ℝ) * ‖toL1CLM (sameInitA i)‖ * ‖toL1CLM (sameInitW i)‖) *
              ((100 : ℝ) * (⨆ i : Fin 100,
                  ‖toL1CLM (sameInitA i)‖ * ‖vecAct id (sameInitb i)‖) +
                (1 : ℝ) * ‖toL1CLM (sameInitA 0)‖ * ‖toL1CLM (sameInitW 0)‖ *
                    (1001 / 1000 + (100 : ℝ) * (⨆ i : Fin 100,
                        ‖toL1CLM (sameInitA i)‖ * ‖vecAct id (sameInitb i)‖) * 1) *
                  Real.exp
                    ((1 : ℝ) * ‖toL1CLM (sameInitA 0)‖ * ‖toL1CLM (sameInitW 0)‖ * 1)) *
            (1 : ℝ) ^ 2 / (2 * 1)) *
          Real.exp ((100 : ℝ) * (⨆ i : Fin 100,
            (1 : ℝ) * ‖toL1CLM (sameInitA i)‖ * ‖toL1CLM (sameInitW i)‖) * 1) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, NNReal.coe_one] using hbad
  exact not_lt_of_ge hbad' (sameInit_counterexample 0).2.2.2.2.2.2.2

end SameInitCounterexample

end Papers.arxiv_2503_04068
