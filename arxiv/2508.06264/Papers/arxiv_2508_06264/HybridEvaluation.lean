module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Numerical Considerations
   in Weighted Model Counting", arXiv:2508.06264 (v1), https://arxiv.org/abs/2508.06264v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06264.IntervalEvaluation
public import Papers.arxiv_2508_06264.WmcPrecisionBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target-Precision Format Selection, Cascading Intervals, and Hybrid WMC (`arXiv:2508.06264v1`)

Formalizes nonnegative representation selection, cascading
mixed-weight interval-plus-rational evaluation, and the four-stage
hybrid weighted model counting algorithm of Randal E.
Bryant, *Numerical Considerations in Weighted Model Counting* (`arXiv:2508.06264v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06264.WeightAssignment.toReal`, `Papers.arxiv_2508_06264.wmc_toReal`,
  `Papers.arxiv_2508_06264.WeightAssignment.IsNonneg`,
  `Papers.arxiv_2508_06264.instDecidableWeightAssignmentIsNonneg`,
  `Papers.arxiv_2508_06264.instDecidableIsSmooth`.
- `Papers.arxiv_2508_06264.NonnegFormat`, `Papers.arxiv_2508_06264.satisfiesNonnegPrecision`,
  `Papers.arxiv_2508_06264.selectNonnegFormat`, `Papers.arxiv_2508_06264.evalNonnegByFormat`,
  `Papers.arxiv_2508_06264.decimalPrecision_evalNonneg_selected_ge`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_eq_erd53_of_le_five`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_ten_mem_erd_or_mpf64`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_ten_endpoints`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_fifteen_endpoints`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_thirty_le_mpf128`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_thirtyfive_mem_mpf128_or_mpf256`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_thirtyfive_endpoints`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_eq_mpf256_of_forty_le`,
  `Papers.arxiv_2508_06264.selectNonnegFormat_seventy_endpoints`.
- `Papers.arxiv_2508_06264.evalIntervalWMC`,
  `Papers.arxiv_2508_06264.isBinaryFloatInterval_evalIntervalWMC`,
  `Papers.arxiv_2508_06264.mem_evalIntervalWMC`,
  `Papers.arxiv_2508_06264.intervalDecimalPrecision_evalIntervalWMC_le`,
  `Papers.arxiv_2508_06264.evalMixedCascade`,
  `Papers.arxiv_2508_06264.decimalPrecision_evalMixedCascade_ge`,
  `Papers.arxiv_2508_06264.decimalPrecision_evalMixedCascade_default_ge`.
- `Papers.arxiv_2508_06264.HybridStage`, `Papers.arxiv_2508_06264.hybridWMC30`,
  `Papers.arxiv_2508_06264.hybridWMC`,
  `Papers.arxiv_2508_06264.decimalPrecision_hybridWMC30_ge`,
  `Papers.arxiv_2508_06264.decimalPrecision_hybridWMC_ge`,
  `Papers.arxiv_2508_06264.hybridWMC30_stage_mpf128`,
  `Papers.arxiv_2508_06264.hybridWMC30_stage_mpfi128`,
  `Papers.arxiv_2508_06264.hybridWMC30_stage_mpfi256`,
  `Papers.arxiv_2508_06264.hybridWMC30_stage_mpq`.

## Source correspondence

From `wmc-arxiv.tex` (`arXiv:2508.06264v1`):
- `\label{sect:precision:nonnegative}` (`\label{fig:solution:nonnegative}`, lines 990–1065):
  `NonnegFormat`,
  `satisfiesNonnegPrecision`, `selectNonnegFormat`, `evalNonnegByFormat`,
  `decimalPrecision_evalNonneg_selected_ge`, `selectNonnegFormat_eq_erd53_of_le_five`,
  `selectNonnegFormat_ten_mem_erd_or_mpf64`, `selectNonnegFormat_ten_endpoints`,
  `selectNonnegFormat_fifteen_endpoints`, `selectNonnegFormat_thirty_le_mpf128`,
  `selectNonnegFormat_thirtyfive_mem_mpf128_or_mpf256`, `selectNonnegFormat_thirtyfive_endpoints`,
  `selectNonnegFormat_eq_mpf256_of_forty_le`, `selectNonnegFormat_seventy_endpoints`.
- `\label{sect:precision:mixed}` (`\label{fig:solution:mixed}`, lines 1309–1393):
  `evalIntervalWMC`, `intervalDecimalPrecision_evalIntervalWMC_le`, `evalMixedCascade`,
  `decimalPrecision_evalMixedCascade_ge`, `decimalPrecision_evalMixedCascade_default_ge`.
- `\label{sect:hybrid}` (`\label{tab:compare}`, lines 1394–1567):
  `HybridStage`, `hybridWMC30`, `hybridWMC`, `decimalPrecision_hybridWMC30_ge`,
  `decimalPrecision_hybridWMC_ge`, `hybridWMC30_stage_mpf128`, `hybridWMC30_stage_mpfi128`,
  `hybridWMC30_stage_mpfi256`, `hybridWMC30_stage_mpq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_06264

open BooleanCircuit FloatingPoint NumericalAnalysis

/-! ### Rational-to-real weight coercion, decidable nonnegativity, and decidable smoothness -/

namespace WeightAssignment

/-- Embeds a rational weight assignment `WeightAssignment X ℚ` into `WeightAssignment X ℝ` via
pointwise rational-to-real coercion. -/
def toReal {X : Type*} (w : WeightAssignment X ℚ) : WeightAssignment X ℝ :=
  ⟨fun x ↦ (w.posWeight x : ℝ), fun x ↦ (w.negWeight x : ℝ)⟩
theorem toReal_def {X : Type*} (w : WeightAssignment X ℚ) :
    w.toReal = ⟨fun x ↦ (w.posWeight x : ℝ), fun x ↦ (w.negWeight x : ℝ)⟩ := by rfl
@[simp, grind =] lemma posWeight_toReal {X : Type*} (w : WeightAssignment X ℚ) (x : X) :
    w.toReal.posWeight x = (w.posWeight x : ℝ) := by rfl
@[simp, grind =] lemma negWeight_toReal {X : Type*} (w : WeightAssignment X ℚ) (x : X) :
    w.toReal.negWeight x = (w.negWeight x : ℝ) := by rfl
@[simp, grind =] lemma litWeight_toReal {X : Type*} (w : WeightAssignment X ℚ) (ℓ : Literal X) :
    w.toReal.litWeight ℓ = (w.litWeight ℓ : ℝ) := by cases ℓ <;> simp
@[simp, grind =] lemma varSum_toReal {X : Type*} (w : WeightAssignment X ℚ) (x : X) :
    w.toReal.varSum x = (w.varSum x : ℝ) := by simp [varSum_def]
@[simp, grind =] lemma assignLitWeight_toReal {X : Type*} (w : WeightAssignment X ℚ)
    (α : X → Bool) (x : X) :
    w.toReal.assignLitWeight α x = (w.assignLitWeight α x : ℝ) := by
  rw [assignLitWeight_def, assignLitWeight_def]; cases α x <;> rfl
@[simp, grind =] lemma assignWeight_toReal {X : Type*} [Fintype X] (w : WeightAssignment X ℚ)
    (α : X → Bool) : w.toReal.assignWeight α = (w.assignWeight α : ℝ) := by
  rw [assignWeight_def, assignWeight_def]; simp

/-- Predicate asserting that every positive and negative literal receives a nonnegative weight. -/
def IsNonneg {X R : Type*} [Zero R] [LE R] (w : WeightAssignment X R) : Prop :=
  ∀ ℓ : Literal X, 0 ≤ w.litWeight ℓ
theorem isNonneg_def {X R : Type*} [Zero R] [LE R] (w : WeightAssignment X R) :
    w.IsNonneg = ∀ ℓ : Literal X, 0 ≤ w.litWeight ℓ := by rfl

/-- Variable-wise characterization of `WeightAssignment.IsNonneg`. -/
theorem isNonneg_iff {X R : Type*} [Zero R] [LE R] (w : WeightAssignment X R) :
    w.IsNonneg ↔ ∀ x : X, 0 ≤ w.posWeight x ∧ 0 ≤ w.negWeight x :=
  ⟨fun h x ↦ ⟨by simpa using h (.pos x), by simpa using h (.neg x)⟩,
    fun h ℓ ↦ by cases ℓ with | pos x => simpa using (h x).1 | neg x => simpa using (h x).2⟩

@[simp, grind =] theorem isNonneg_toReal_iff {X : Type*} (w : WeightAssignment X ℚ) :
    w.toReal.IsNonneg ↔ w.IsNonneg := by simp [isNonneg_iff]

/-- The unit weight assignment `w(x) = w(¬x) = 1` is nonnegative whenever `0 ≤ 1`. -/
@[simp] theorem isNonneg_unit {X R : Type*} [Zero R] [One R] [LE R] [ZeroLEOneClass R] :
    (WeightAssignment.unit X R).IsNonneg := fun ℓ ↦ by simp [zero_le_one]

end WeightAssignment

/-- Exact weighted model counting commutes with coercing rational weights to `ℝ`. -/
@[simp, grind =] theorem wmc_toReal {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    wmc w.toReal φ = ((wmc w φ : ℚ) : ℝ) := by rw [wmc_def, wmc_def]; simp

@[simp, grind =] theorem tauWeights_toReal (n : ℕ) : (tauWeights n).toReal = tauWeightsReal n := by
  ext x <;> simp [tauWeightsReal_def]

/-- Computable decision procedure for nonnegativity of a rational weight assignment over a finite
variable set. -/
instance instDecidableWeightAssignmentIsNonneg {X : Type*} [Fintype X]
    (w : WeightAssignment X ℚ) : Decidable w.IsNonneg :=
  decidable_of_iff (∀ x : X, 0 ≤ w.posWeight x ∧ 0 ≤ w.negWeight x) w.isNonneg_iff.symm

/-- Recursive decision procedure for syntactic smoothness of an NNF formula over a decidable
variable type. -/
instance instDecidableIsSmooth {X : Type*} [DecidableEq X] :
    (φ : NNFFormula X) → Decidable (IsSmooth φ)
  | .const b => isTrue (isSmooth_const b)
  | .posVar x => isTrue (isSmooth_posVar x)
  | .negVar x => isTrue (isSmooth_negVar x)
  | .inf φ₁ φ₂ =>
    let _ := instDecidableIsSmooth φ₁; let _ := instDecidableIsSmooth φ₂
    decidable_of_iff (IsSmooth φ₁ ∧ IsSmooth φ₂) (isSmooth_inf φ₁ φ₂).symm
  | .sup φ₁ φ₂ =>
    let _ := instDecidableIsSmooth φ₁; let _ := instDecidableIsSmooth φ₂
    decidable_of_iff (nnfVars φ₁ = nnfVars φ₂ ∧ IsSmooth φ₁ ∧ IsSmooth φ₂)
      (isSmooth_sup φ₁ φ₂).symm

/-! ### Nonnegative target-precision format selection -/

/-- Numeric representation selected for rescaled nonnegative-weight evaluation at a given target
decimal precision. -/
inductive NonnegFormat where
  /-- Extended-Range Double floating-point arithmetic (`53`-bit significand, `64`-bit exponent). -/
  | erd53 : NonnegFormat
  /-- Multi-precision floating-point arithmetic with a `64`-bit significand (`MPF-64`). -/
  | mpf64 : NonnegFormat
  /-- Multi-precision floating-point arithmetic with a `128`-bit significand (`MPF-128`). -/
  | mpf128 : NonnegFormat
  /-- Multi-precision floating-point arithmetic with a `256`-bit significand (`MPF-256`). -/
  | mpf256 : NonnegFormat
  /-- Exact arbitrary-precision rational arithmetic (`MPQ`). -/
  | mpqExact : NonnegFormat
  deriving DecidableEq, Repr

namespace NonnegFormat
/-- Default numeric format (`erd53`) for nonnegative-weight evaluation. -/
instance instInhabited : Inhabited NonnegFormat := ⟨.erd53⟩
/-- `NonnegFormat` has distinct numeric representation tags. -/
instance instNontrivial : Nontrivial NonnegFormat := ⟨⟨.erd53, .mpqExact, by decide⟩⟩
end NonnegFormat

/-- Sufficient binary significand-width condition for rescaled nonnegative Decision-DNNF WMC over
`N` variables to achieve target decimal precision `D`: requires both `2 * (1 + log₂ N) ≤ p` and
`D * log₂ 10 + log₂ N + 2.9 ≤ p`. -/
def satisfiesNonnegPrecision (D : ℝ) (N p : ℕ) : Prop :=
  2 * (1 + Real.logb 2 (N : ℝ)) ≤ (p : ℝ) ∧
    D * Real.logb 2 10 + Real.logb 2 (N : ℝ) + 2.9 ≤ (p : ℝ)
theorem satisfiesNonnegPrecision_def (D : ℝ) (N p : ℕ) :
    satisfiesNonnegPrecision D N p =
      (2 * (1 + Real.logb 2 (N : ℝ)) ≤ (p : ℝ) ∧
        D * Real.logb 2 10 + Real.logb 2 (N : ℝ) + 2.9 ≤ (p : ℝ)) := by rfl
@[simp, grind =] theorem satisfiesNonnegPrecision_iff (D : ℝ) (N p : ℕ) :
    satisfiesNonnegPrecision D N p ↔
      2 * (1 + Real.logb 2 (N : ℝ)) ≤ (p : ℝ) ∧
        D * Real.logb 2 10 + Real.logb 2 (N : ℝ) + 2.9 ≤ (p : ℝ) := Iff.rfl

/-- Scoped noncomputable decidability of `satisfiesNonnegPrecision` via real inequalities. -/
noncomputable scoped instance instDecidableSatisfiesNonnegPrecision (D : ℝ) (N p : ℕ) :
    Decidable (satisfiesNonnegPrecision D N p) :=
  decidable_of_iff _ (satisfiesNonnegPrecision_iff D N p).symm

/-- Selects the narrowest numeric representation guaranteeing target decimal precision `D` over `N`
variables for nonnegative weights: tries `53` (`erd53`), `64` (`mpf64`), `128` (`mpf128`), and
`256` (`mpf256`), falling back to `mpqExact` for still higher target precisions. -/
noncomputable def selectNonnegFormat (D : ℝ) (N : ℕ) : NonnegFormat :=
  if satisfiesNonnegPrecision D N 53 then .erd53
  else if satisfiesNonnegPrecision D N 64 then .mpf64
  else if satisfiesNonnegPrecision D N 128 then .mpf128
  else if satisfiesNonnegPrecision D N 256 then .mpf256
  else .mpqExact
theorem selectNonnegFormat_def (D : ℝ) (N : ℕ) : selectNonnegFormat D N =
    if satisfiesNonnegPrecision D N 53 then .erd53
    else if satisfiesNonnegPrecision D N 64 then .mpf64
    else if satisfiesNonnegPrecision D N 128 then .mpf128
    else if satisfiesNonnegPrecision D N 256 then .mpf256
    else .mpqExact := by rfl

/-- Evaluates rescaled nonnegative weighted model counting using the numeric format `fmt`: `ERD`
at `erd53`, `flRescaledWMC (rnBinade p)` for `p ∈ {64, 128, 256}`, and exact rational `wmc` cast to
`ℝ` at `mpqExact`. -/
noncomputable def evalNonnegByFormat {X : Type*} [Fintype X] [DecidableEq X]
    (fmt : NonnegFormat) (w : WeightAssignment X ℚ) (φ : NNFFormula X) : ℝ :=
  match fmt with
  | .erd53 => (erdRescaledWMC w.toReal φ).toReal
  | .mpf64 => flRescaledWMC (rnBinade 64) w.toReal φ
  | .mpf128 => flRescaledWMC (rnBinade 128) w.toReal φ
  | .mpf256 => flRescaledWMC (rnBinade 256) w.toReal φ
  | .mpqExact => ((wmc w φ : ℚ) : ℝ)
theorem evalNonnegByFormat_def {X : Type*} [Fintype X] [DecidableEq X]
    (fmt : NonnegFormat) (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalNonnegByFormat fmt w φ = match fmt with
      | .erd53 => (erdRescaledWMC w.toReal φ).toReal
      | .mpf64 => flRescaledWMC (rnBinade 64) w.toReal φ
      | .mpf128 => flRescaledWMC (rnBinade 128) w.toReal φ
      | .mpf256 => flRescaledWMC (rnBinade 256) w.toReal φ
      | .mpqExact => ((wmc w φ : ℚ) : ℝ) := by rfl
@[simp, grind =] lemma evalNonnegByFormat_erd53 {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalNonnegByFormat .erd53 w φ = (erdRescaledWMC w.toReal φ).toReal := by rfl
@[simp, grind =] lemma evalNonnegByFormat_mpf64 {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalNonnegByFormat .mpf64 w φ = flRescaledWMC (rnBinade 64) w.toReal φ := by rfl
@[simp, grind =] lemma evalNonnegByFormat_mpf128 {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalNonnegByFormat .mpf128 w φ = flRescaledWMC (rnBinade 128) w.toReal φ := by rfl
@[simp, grind =] lemma evalNonnegByFormat_mpf256 {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalNonnegByFormat .mpf256 w φ = flRescaledWMC (rnBinade 256) w.toReal φ := by rfl
@[simp, grind =] lemma evalNonnegByFormat_mpqExact {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalNonnegByFormat .mpqExact w φ = ((wmc w φ : ℚ) : ℝ) := by rfl

/-- **Target-precision soundness of `selectNonnegFormat`**: for every nonempty finite variable set
`X`, every `IsDecisionDNNF` formula `φ`, every nonnegative rational weight assignment `w`, and
every target `D : ℝ`, evaluating `φ` under `selectNonnegFormat D (Fintype.card X)` achieves at
least `D` decimal digits of precision. -/
theorem decimalPrecision_evalNonneg_selected_ge {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) {w : WeightAssignment X ℚ}
    (hw : w.IsNonneg) (D : ℝ) :
    (D : EReal) ≤
      decimalPrecision (evalNonnegByFormat (selectNonnegFormat D (Fintype.card X)) w φ)
        (wmc w.toReal φ) := by
  have hwR : ∀ ℓ, 0 ≤ w.toReal.litWeight ℓ := w.isNonneg_toReal_iff.mpr hw
  rw [selectNonnegFormat_def]; split_ifs with h53 h64 h128 h256
  · rw [evalNonnegByFormat_erd53, toReal_erdRescaledWMC]
    exact precision_selection_rescaled_wmc hφ hwR h53.1 h53.2
  · exact precision_selection_rescaled_wmc hφ hwR h64.1 h64.2
  · exact precision_selection_rescaled_wmc hφ hwR h128.1 h128.2
  · exact precision_selection_rescaled_wmc hφ hwR h256.1 h256.2
  · rw [evalNonnegByFormat_mpqExact, ← wmc_toReal, decimalPrecision_self]; exact le_top

private lemma logb_two_ten_bounds :
    (93 : ℝ) / 28 < Real.logb 2 10 ∧ Real.logb 2 10 < (196 : ℝ) / 59 := by
  have hpos : (0 : ℝ) < Real.logb 2 10 := Real.logb_pos (by norm_num) (by norm_num)
  have hprod : Real.logb 2 10 * Real.logb 10 2 = 1 := by
    rw [Real.logb, Real.logb, div_mul_div_cancel₀ (Real.log_pos (by norm_num)).ne',
      div_self (Real.log_pos (by norm_num)).ne']
  exact ⟨by linarith [mul_lt_mul_of_pos_left logb_ten_two_lt hpos],
    by linarith [mul_lt_mul_of_pos_left logb_ten_two_gt hpos]⟩

private lemma satisfiesNonnegPrecision_of_le_ten_pow_seven {N p : ℕ} (hN1 : 1 ≤ N)
    (hN : N ≤ 10 ^ 7) (hp53 : 53 ≤ p) {D d : ℝ} (hD : D ≤ d) (hd0 : 0 ≤ d)
    (hbnd : (d + 7) * (196 / 59) + 2.9 ≤ (p : ℝ)) :
    satisfiesNonnegPrecision D N p := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_le : (N : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by exact_mod_cast hN
  have hlog2_10_pos : (0 : ℝ) < Real.logb 2 10 := Real.logb_pos (by norm_num) (by norm_num)
  have hlog2_10_lt : Real.logb 2 10 < (196 : ℝ) / 59 := logb_two_ten_bounds.2
  have hlogN : Real.logb 2 (N : ℝ) ≤ 7 * Real.logb 2 10 :=
    (Real.logb_le_logb_of_le (by norm_num) hN_pos hN_le).trans_eq (by rw [Real.logb_pow]; norm_num)
  have hpR : (53 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp53
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_right hD hlog2_10_pos.le
  nlinarith

/-- For `1 ≤ N ≤ 10 ^ 7` variables and any target precision `D ≤ 5` (including `D = 1` and
`D = 5`), `selectNonnegFormat D N` always selects Extended-Range Double (`erd53`). -/
theorem selectNonnegFormat_eq_erd53_of_le_five {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ 10 ^ 7)
    {D : ℝ} (hD : D ≤ 5) : selectNonnegFormat D N = .erd53 :=
  selectNonnegFormat_def D N ▸ ite_eq_left
    (satisfiesNonnegPrecision_of_le_ten_pow_seven hN1 hN le_rfl hD (by norm_num) (by norm_num))

/-- At target precision `D = 10` over `1 ≤ N ≤ 10 ^ 7` variables, `selectNonnegFormat 10 N` always
selects either `erd53` or `mpf64`. -/
theorem selectNonnegFormat_ten_mem_erd_or_mpf64 {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ 10 ^ 7) :
    selectNonnegFormat 10 N = .erd53 ∨ selectNonnegFormat 10 N = .mpf64 := by
  have h64 := satisfiesNonnegPrecision_of_le_ten_pow_seven hN1 hN (by omega : 53 ≤ 64)
    (le_rfl : (10 : ℝ) ≤ 10) (by norm_num) (by norm_num)
  rw [selectNonnegFormat_def]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Both `erd53` and `mpf64` occur at `D = 10` across `1 ≤ N ≤ 10 ^ 7`: `selectNonnegFormat 10 1 =
.erd53` while `selectNonnegFormat 10 (10 ^ 7) = .mpf64`. -/
theorem selectNonnegFormat_ten_endpoints :
    selectNonnegFormat 10 1 = .erd53 ∧ selectNonnegFormat 10 (10 ^ 7) = .mpf64 := by
  obtain ⟨hlo, hhi⟩ := logb_two_ten_bounds
  have h1 : satisfiesNonnegPrecision 10 1 53 := by
    rw [satisfiesNonnegPrecision_iff, Nat.cast_one, Real.logb_one]; norm_num; linarith
  have hnot53 : ¬ satisfiesNonnegPrecision 10 (10 ^ 7) 53 := by
    rintro ⟨_, hrnd⟩
    have hlog7 : Real.logb 2 ((10 ^ 7 : ℕ) : ℝ) = 7 * Real.logb 2 10 := by
      rw [show ((10 ^ 7 : ℕ) : ℝ) = (10 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow]; norm_num
    rw [hlog7] at hrnd; norm_num at hrnd; linarith
  have h64 := satisfiesNonnegPrecision_of_le_ten_pow_seven (by omega : 1 ≤ 10 ^ 7) le_rfl
    (by omega : 53 ≤ 64) (le_rfl : (10 : ℝ) ≤ 10) (by norm_num) (by norm_num)
  exact ⟨by rw [selectNonnegFormat_def, ite_eq_left h1],
    by rw [selectNonnegFormat_def, ite_eq_right hnot53, ite_eq_left h64]⟩

/-- For `1 ≤ N ≤ 10 ^ 7` variables and any target precision `D ≤ 30`, `selectNonnegFormat D N`
selects among `{erd53, mpf64, mpf128}`, never requiring `mpf256` or `mpqExact`. -/
theorem selectNonnegFormat_thirty_le_mpf128 {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ 10 ^ 7)
    {D : ℝ} (hD : D ≤ 30) :
    selectNonnegFormat D N ∈ ({.erd53, .mpf64, .mpf128} : Set NonnegFormat) := by
  have h128 := satisfiesNonnegPrecision_of_le_ten_pow_seven hN1 hN (by omega : 53 ≤ 128) hD
    (by norm_num : (0 : ℝ) ≤ 30) (by norm_num)
  rw [selectNonnegFormat_def]; split_ifs <;> simp

private lemma satisfiesNonnegPrecision_of_le_pow_ten {N k p : ℕ} (hN1 : 1 ≤ N)
    (hN : N ≤ 10 ^ k) (hk : 2 * (1 + (k : ℝ) * (196 / 59)) ≤ (p : ℝ)) {D d : ℝ}
    (hD : D ≤ d) (hd0 : 0 ≤ d) (hbnd : (d + (k : ℝ)) * (196 / 59) + 2.9 ≤ (p : ℝ)) :
    satisfiesNonnegPrecision D N p := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_le : (N : ℝ) ≤ (10 : ℝ) ^ k := by exact_mod_cast hN
  have hlog2_10_pos : (0 : ℝ) < Real.logb 2 10 := Real.logb_pos (by norm_num) (by norm_num)
  have hlog2_10_lt : Real.logb 2 10 < (196 : ℝ) / 59 := logb_two_ten_bounds.2
  have hlogN : Real.logb 2 (N : ℝ) ≤ (k : ℝ) * Real.logb 2 10 :=
    (Real.logb_le_logb_of_le (by norm_num) hN_pos hN_le).trans_eq (by rw [Real.logb_pow])
  refine ⟨by nlinarith, ?_⟩
  have := mul_le_mul_of_nonneg_right hD hlog2_10_pos.le
  nlinarith

private lemma not_satisfiesNonnegPrecision_of_pow_ten {N k p : ℕ} (hkN : 10 ^ k ≤ N)
    {D : ℝ} (hDk : 0 ≤ D + (k : ℝ)) (hbnd : (p : ℝ) < (D + (k : ℝ)) * (93 / 28) + 2.9) :
    ¬ satisfiesNonnegPrecision D N p := by
  rintro ⟨_, hrnd⟩
  have hlog2_10_pos : (0 : ℝ) < Real.logb 2 10 := Real.logb_pos (by norm_num) (by norm_num)
  have hlog2_10_gt : (93 : ℝ) / 28 < Real.logb 2 10 := logb_two_ten_bounds.1
  have hk_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have hk_le : (10 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hkN
  have hlogN : (k : ℝ) * Real.logb 2 10 ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hk_pos hk_le
  nlinarith

/-- At `D = 15`, `selectNonnegFormat 15 N` attains `erd53` for small `N` (`N = 1`), `mpf64` for
moderate `N` (`N = 10 ^ 2`), and `mpf128` at the upper variable bound (`N = 10 ^ 7`). -/
theorem selectNonnegFormat_fifteen_endpoints :
    selectNonnegFormat 15 1 = .erd53 ∧
      selectNonnegFormat 15 (10 ^ 2) = .mpf64 ∧
      selectNonnegFormat 15 (10 ^ 7) = .mpf128 := by
  have h1_53 : satisfiesNonnegPrecision 15 1 53 :=
    satisfiesNonnegPrecision_of_le_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
      (le_rfl : (15 : ℝ) ≤ 15) (by norm_num) (by norm_num)
  have h100_not53 : ¬ satisfiesNonnegPrecision 15 (10 ^ 2) 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 2) le_rfl (by norm_num) (by norm_num)
  have h100_64 : satisfiesNonnegPrecision 15 (10 ^ 2) 64 :=
    satisfiesNonnegPrecision_of_le_pow_ten (k := 2) (by omega) le_rfl (by norm_num)
      (le_rfl : (15 : ℝ) ≤ 15) (by norm_num) (by norm_num)
  have h1e7_not53 : ¬ satisfiesNonnegPrecision 15 (10 ^ 7) 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_not64 : ¬ satisfiesNonnegPrecision 15 (10 ^ 7) 64 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_128 : satisfiesNonnegPrecision 15 (10 ^ 7) 128 :=
    satisfiesNonnegPrecision_of_le_pow_ten (k := 7) (by omega) le_rfl (by norm_num)
      (le_rfl : (15 : ℝ) ≤ 15) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [selectNonnegFormat_def, ite_eq_left h1_53]
  · rw [selectNonnegFormat_def, ite_eq_right h100_not53, ite_eq_left h100_64]
  · rw [selectNonnegFormat_def, ite_eq_right h1e7_not53, ite_eq_right h1e7_not64,
      ite_eq_left h1e7_128]

/-- At target precision `D = 35` over `1 ≤ N ≤ 10 ^ 7` variables, `selectNonnegFormat 35 N` always
selects either `mpf128` or `mpf256`. -/
theorem selectNonnegFormat_thirtyfive_mem_mpf128_or_mpf256 {N : ℕ} (hN1 : 1 ≤ N)
    (hN : N ≤ 10 ^ 7) :
    selectNonnegFormat 35 N = .mpf128 ∨ selectNonnegFormat 35 N = .mpf256 := by
  have hnot53 : ¬ satisfiesNonnegPrecision 35 N 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) (by simpa using hN1) (by norm_num)
      (by norm_num)
  have hnot64 : ¬ satisfiesNonnegPrecision 35 N 64 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) (by simpa using hN1) (by norm_num)
      (by norm_num)
  have h256 : satisfiesNonnegPrecision 35 N 256 :=
    satisfiesNonnegPrecision_of_le_ten_pow_seven hN1 hN (by omega : 53 ≤ 256)
      (le_rfl : (35 : ℝ) ≤ 35) (by norm_num) (by norm_num)
  rw [selectNonnegFormat_def, ite_eq_right hnot53, ite_eq_right hnot64]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Both `mpf128` and `mpf256` occur at `D = 35` across `1 ≤ N ≤ 10 ^ 7`:
`selectNonnegFormat 35 1 = .mpf128` while `selectNonnegFormat 35 (10 ^ 7) = .mpf256`. -/
theorem selectNonnegFormat_thirtyfive_endpoints :
    selectNonnegFormat 35 1 = .mpf128 ∧ selectNonnegFormat 35 (10 ^ 7) = .mpf256 := by
  have h1_not53 : ¬ satisfiesNonnegPrecision 35 1 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
  have h1_not64 : ¬ satisfiesNonnegPrecision 35 1 64 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
  have h1_128 : satisfiesNonnegPrecision 35 1 128 :=
    satisfiesNonnegPrecision_of_le_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
      (le_rfl : (35 : ℝ) ≤ 35) (by norm_num) (by norm_num)
  have h1e7_not53 : ¬ satisfiesNonnegPrecision 35 (10 ^ 7) 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_not64 : ¬ satisfiesNonnegPrecision 35 (10 ^ 7) 64 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_not128 : ¬ satisfiesNonnegPrecision 35 (10 ^ 7) 128 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_256 : satisfiesNonnegPrecision 35 (10 ^ 7) 256 :=
    satisfiesNonnegPrecision_of_le_ten_pow_seven (by omega : 1 ≤ 10 ^ 7) le_rfl
      (by omega : 53 ≤ 256) (le_rfl : (35 : ℝ) ≤ 35) (by norm_num) (by norm_num)
  exact ⟨by rw [selectNonnegFormat_def, ite_eq_right h1_not53, ite_eq_right h1_not64,
      ite_eq_left h1_128],
    by rw [selectNonnegFormat_def, ite_eq_right h1e7_not53, ite_eq_right h1e7_not64,
      ite_eq_right h1e7_not128, ite_eq_left h1e7_256]⟩

/-- For `1 ≤ N ≤ 10 ^ 7` variables and any target precision `40 ≤ D ≤ 69`, `selectNonnegFormat D N`
always selects `mpf256`. -/
theorem selectNonnegFormat_eq_mpf256_of_forty_le {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ 10 ^ 7)
    {D : ℝ} (hD_lo : 40 ≤ D) (hD_hi : D ≤ 69) : selectNonnegFormat D N = .mpf256 := by
  have hnot53 : ¬ satisfiesNonnegPrecision D N 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) (by simpa using hN1)
      (by norm_num; linarith) (by norm_num; linarith)
  have hnot64 : ¬ satisfiesNonnegPrecision D N 64 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) (by simpa using hN1)
      (by norm_num; linarith) (by norm_num; linarith)
  have hnot128 : ¬ satisfiesNonnegPrecision D N 128 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) (by simpa using hN1)
      (by norm_num; linarith) (by norm_num; linarith)
  have h256 : satisfiesNonnegPrecision D N 256 :=
    satisfiesNonnegPrecision_of_le_ten_pow_seven hN1 hN (by omega : 53 ≤ 256) hD_hi
      (by norm_num : (0 : ℝ) ≤ 69) (by norm_num)
  rw [selectNonnegFormat_def, ite_eq_right hnot53, ite_eq_right hnot64, ite_eq_right hnot128,
    ite_eq_left h256]

/-- At the upper benchmark target precision `D = 70` across `1 ≤ N ≤ 10 ^ 7`,
`selectNonnegFormat 70 1 = .mpf256` while `selectNonnegFormat 70 (10 ^ 7) = .mpqExact`. -/
theorem selectNonnegFormat_seventy_endpoints :
    selectNonnegFormat 70 1 = .mpf256 ∧ selectNonnegFormat 70 (10 ^ 7) = .mpqExact := by
  have h1_not53 : ¬ satisfiesNonnegPrecision 70 1 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
  have h1_not64 : ¬ satisfiesNonnegPrecision 70 1 64 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
  have h1_not128 : ¬ satisfiesNonnegPrecision 70 1 128 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
  have h1_256 : satisfiesNonnegPrecision 70 1 256 :=
    satisfiesNonnegPrecision_of_le_pow_ten (k := 0) le_rfl (by norm_num) (by norm_num)
      (le_rfl : (70 : ℝ) ≤ 70) (by norm_num) (by norm_num)
  have h1e7_not53 : ¬ satisfiesNonnegPrecision 70 (10 ^ 7) 53 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_not64 : ¬ satisfiesNonnegPrecision 70 (10 ^ 7) 64 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_not128 : ¬ satisfiesNonnegPrecision 70 (10 ^ 7) 128 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  have h1e7_not256 : ¬ satisfiesNonnegPrecision 70 (10 ^ 7) 256 :=
    not_satisfiesNonnegPrecision_of_pow_ten (k := 7) le_rfl (by norm_num) (by norm_num)
  exact ⟨by rw [selectNonnegFormat_def, ite_eq_right h1_not53, ite_eq_right h1_not64,
      ite_eq_right h1_not128, ite_eq_left h1_256],
    by rw [selectNonnegFormat_def, ite_eq_right h1e7_not53, ite_eq_right h1e7_not64,
      ite_eq_right h1e7_not128, ite_eq_right h1e7_not256]⟩

/-! ### Cascading mixed-weight interval + rational evaluation -/

/-- Dispatches outward-rounded precision-`p` interval WMC to `intervalDirectWMC` on smooth
full-dependency formulas and to `intervalCombinedWMC` otherwise. -/
noncomputable def evalIntervalWMC {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℕ) (w : WeightAssignment X ℝ) (φ : NNFFormula X) : RealInterval :=
  if IsSmooth φ ∧ nnfVars φ = Finset.univ then intervalDirectWMC p w φ
  else intervalCombinedWMC p w φ
theorem evalIntervalWMC_def {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℕ) (w : WeightAssignment X ℝ) (φ : NNFFormula X) : evalIntervalWMC p w φ =
      if IsSmooth φ ∧ nnfVars φ = Finset.univ then intervalDirectWMC p w φ
      else intervalCombinedWMC p w φ := by rfl

/-- When `φ` is smooth and mentions all variables in `X`, `evalIntervalWMC` coincides with
`intervalDirectWMC`. -/
theorem evalIntervalWMC_of_smooth {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℕ) (w : WeightAssignment X ℝ) {φ : NNFFormula X}
    (hsmooth : IsSmooth φ) (hvars : nnfVars φ = Finset.univ) :
    evalIntervalWMC p w φ = intervalDirectWMC p w φ := by
  rw [evalIntervalWMC_def, ite_eq_left ⟨hsmooth, hvars⟩]

/-- `evalIntervalWMC p w φ` has precision-`p` binary floating-point endpoints whenever `1 ≤ p`. -/
theorem isBinaryFloatInterval_evalIntervalWMC {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : 1 ≤ p) (w : WeightAssignment X ℝ) (φ : NNFFormula X) :
    IsBinaryFloatInterval p (evalIntervalWMC p w φ) := by
  rw [evalIntervalWMC_def]; split_ifs
  · exact isBinaryFloatInterval_intervalDirectWMC hp w φ
  · exact isBinaryFloatInterval_intervalCombinedWMC hp w φ

/-- `evalIntervalWMC p w φ` encloses the exact weighted model count `wmc w φ` for every
decomposable deterministic formula `φ` and arbitrary mixed-sign real weight assignment `w`. -/
theorem mem_evalIntervalWMC {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℕ) (w : WeightAssignment X ℝ) {φ : NNFFormula X}
    (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) :
    (evalIntervalWMC p w φ).mem (wmc w φ) := by
  rw [evalIntervalWMC_def]; split_ifs with h
  · exact mem_intervalDirectWMC_of_smooth p w hdec hdet h.1 h.2
  · exact mem_intervalCombinedWMC p w hdec hdet

/-- **Certified midpoint precision soundness for `evalIntervalWMC`**: for `1 ≤ p` and any
decomposable deterministic formula `φ`, `intervalDecimalPrecision (evalIntervalWMC p w φ)` is at
most the true decimal precision of the rounded midpoint `rnBinade p (evalIntervalWMC p w φ).mid`. -/
theorem intervalDecimalPrecision_evalIntervalWMC_le {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : 1 ≤ p) (w : WeightAssignment X ℝ) {φ : NNFFormula X}
    (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) :
    intervalDecimalPrecision (evalIntervalWMC p w φ) ≤
      decimalPrecision (rnBinade p (evalIntervalWMC p w φ).mid) (wmc w φ) := by
  obtain ⟨hlo, hhi⟩ :=
    (isBinaryFloatInterval_iff p _).mp (isBinaryFloatInterval_evalIntervalWMC hp w φ)
  exact intervalDecimalPrecision_le_decimalPrecision_rnBinade_mid hp hlo hhi
    (mem_evalIntervalWMC p w hdec hdet)

/-- Iterates outward-rounded interval evaluation across candidate significand precisions
`ps : List ℕ`: returns `(rnBinade p I.mid, some p)` at the first `p ∈ ps` whose interval
`I = evalIntervalWMC p w.toReal φ` certifies `D ≤ intervalDecimalPrecision I`, and falls back to
exact rational evaluation `(((wmc w φ : ℚ) : ℝ), none)` if all candidate precisions fail. -/
noncomputable def evalMixedCascade {X : Type*} [Fintype X] [DecidableEq X]
    (ps : List ℕ) (D : ℝ) (w : WeightAssignment X ℚ) (φ : NNFFormula X) : ℝ × Option ℕ :=
  match ps with
  | [] => (((wmc w φ : ℚ) : ℝ), none)
  | p :: rest =>
    let I := evalIntervalWMC p w.toReal φ
    if (D : EReal) ≤ intervalDecimalPrecision I then (rnBinade p I.mid, some p)
    else evalMixedCascade rest D w φ
@[simp, grind =] lemma evalMixedCascade_nil {X : Type*} [Fintype X] [DecidableEq X]
    (D : ℝ) (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalMixedCascade [] D w φ = (((wmc w φ : ℚ) : ℝ), none) := by rfl
@[simp, grind =] lemma evalMixedCascade_cons {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℕ) (rest : List ℕ) (D : ℝ) (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    evalMixedCascade (p :: rest) D w φ =
      let I := evalIntervalWMC p w.toReal φ
      if (D : EReal) ≤ intervalDecimalPrecision I then (rnBinade p I.mid, some p)
      else evalMixedCascade rest D w φ := by rfl

/-- Whenever `evalMixedCascade` terminates at an interval stage `some p`, `p` belongs to `ps`. -/
theorem mem_of_evalMixedCascade_snd_eq_some {X : Type*} [Fintype X] [DecidableEq X]
    {ps : List ℕ} {D : ℝ} {w : WeightAssignment X ℚ} {φ : NNFFormula X} {p : ℕ}
    (h : (evalMixedCascade ps D w φ).2 = some p) : p ∈ ps := by
  induction ps with
  | nil => rw [evalMixedCascade_nil] at h; cases h
  | cons q rest ih =>
    rw [evalMixedCascade_cons] at h; dsimp only at h; split_ifs at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (ih h)

/-- **Universal cascade soundness**: for every schedule `ps : List ℕ` of positive precisions
(`∀ p ∈ ps, 1 ≤ p`), every target `D : ℝ`, every decomposable deterministic formula `φ`, and every
mixed-sign rational weight assignment `w`, `evalMixedCascade ps D w φ` achieves at least `D`
decimal digits of precision. -/
theorem decimalPrecision_evalMixedCascade_ge {X : Type*} [Fintype X] [DecidableEq X]
    {ps : List ℕ} (hps : ∀ p ∈ ps, 1 ≤ p) (D : ℝ) (w : WeightAssignment X ℚ)
    {φ : NNFFormula X} (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) :
    (D : EReal) ≤ decimalPrecision (evalMixedCascade ps D w φ).1 (wmc w.toReal φ) := by
  induction ps with
  | nil => rw [evalMixedCascade_nil, ← wmc_toReal, decimalPrecision_self]; exact le_top
  | cons p rest ih =>
    rw [evalMixedCascade_cons]; dsimp only; split_ifs with hD
    · exact hD.trans
        (intervalDecimalPrecision_evalIntervalWMC_le (hps p List.mem_cons_self) w.toReal hdec hdet)
    · exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))

/-- Specialization of `decimalPrecision_evalMixedCascade_ge` to the standard three-level interval
cascade `[64, 128, 256]` (`MPFI-64` → `MPFI-128` → `MPFI-256` → `MPQ`). -/
theorem decimalPrecision_evalMixedCascade_default_ge {X : Type*} [Fintype X] [DecidableEq X]
    (D : ℝ) (w : WeightAssignment X ℚ) {φ : NNFFormula X}
    (hdec : IsDecomposable φ) (hdet : IsDeterministic φ) :
    (D : EReal) ≤ decimalPrecision (evalMixedCascade [64, 128, 256] D w φ).1 (wmc w.toReal φ) :=
  decimalPrecision_evalMixedCascade_ge (by simp) D w hdec hdet

/-! ### Hybrid WMC algorithm and complete four-stage reachability -/

/-- Completion stage of the four-stage hybrid weighted model counting algorithm for target decimal
precision `30`. -/
inductive HybridStage where
  /-- Rescaled floating-point evaluation with a `128`-bit significand (`MPF-128`). -/
  | mpf128 : HybridStage
  /-- Outward-rounded interval evaluation with `128`-bit endpoints (`MPFI-128`). -/
  | mpfi128 : HybridStage
  /-- Outward-rounded interval evaluation with `256`-bit endpoints (`MPFI-256`). -/
  | mpfi256 : HybridStage
  /-- Exact arbitrary-precision rational evaluation (`MPQ`). -/
  | mpq : HybridStage
  deriving DecidableEq, Repr

namespace HybridStage
/-- Default hybrid stage (`mpf128`). -/
instance instInhabited : Inhabited HybridStage := ⟨.mpf128⟩
/-- `HybridStage` has distinct completion stage tags. -/
instance instNontrivial : Nontrivial HybridStage := ⟨⟨.mpf128, .mpq, by decide⟩⟩
end HybridStage

/-- Four-stage hybrid weighted model counting evaluator for target decimal precision `30`:
uses rescaled `128`-bit floating-point arithmetic (`mpf128`) when `w.IsNonneg`, and otherwise tries
`128`-bit interval evaluation (`mpfi128`), `256`-bit interval evaluation (`mpfi256`), and exact
rational fallback (`mpq`). -/
noncomputable def hybridWMC30 {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) : ℝ × HybridStage :=
  if w.IsNonneg then (flRescaledWMC (rnBinade 128) w.toReal φ, .mpf128)
  else
    let I₁ := evalIntervalWMC 128 w.toReal φ
    if ((30 : ℝ) : EReal) ≤ intervalDecimalPrecision I₁ then (rnBinade 128 I₁.mid, .mpfi128)
    else
      let I₂ := evalIntervalWMC 256 w.toReal φ
      if ((30 : ℝ) : EReal) ≤ intervalDecimalPrecision I₂ then (rnBinade 256 I₂.mid, .mpfi256)
      else (((wmc w φ : ℚ) : ℝ), .mpq)
theorem hybridWMC30_def {X : Type*} [Fintype X] [DecidableEq X]
    (w : WeightAssignment X ℚ) (φ : NNFFormula X) : hybridWMC30 w φ =
      if w.IsNonneg then (flRescaledWMC (rnBinade 128) w.toReal φ, .mpf128)
      else
        let I₁ := evalIntervalWMC 128 w.toReal φ
        if ((30 : ℝ) : EReal) ≤ intervalDecimalPrecision I₁ then (rnBinade 128 I₁.mid, .mpfi128)
        else
          let I₂ := evalIntervalWMC 256 w.toReal φ
          if ((30 : ℝ) : EReal) ≤ intervalDecimalPrecision I₂ then (rnBinade 256 I₂.mid, .mpfi256)
          else (((wmc w φ : ℚ) : ℝ), .mpq) := by rfl

/-- When all literal weights are nonnegative, `hybridWMC30` returns the `MPF-128` rescaled value
and stage `.mpf128`. -/
theorem hybridWMC30_of_isNonneg {X : Type*} [Fintype X] [DecidableEq X]
    {w : WeightAssignment X ℚ} (hw : w.IsNonneg) (φ : NNFFormula X) :
    hybridWMC30 w φ = (flRescaledWMC (rnBinade 128) w.toReal φ, .mpf128) := by
  rw [hybridWMC30_def, ite_eq_left hw]

/-- On mixed-sign weight assignments (`¬ w.IsNonneg`), the numerical output of `hybridWMC30` agrees
with `evalMixedCascade [128, 256] 30 w φ`. -/
theorem hybridWMC30_fst_of_not_isNonneg {X : Type*} [Fintype X] [DecidableEq X]
    {w : WeightAssignment X ℚ} (hw : ¬ w.IsNonneg) (φ : NNFFormula X) :
    (hybridWMC30 w φ).1 = (evalMixedCascade [128, 256] 30 w φ).1 := by
  rw [hybridWMC30_def, ite_eq_right hw, evalMixedCascade_cons, evalMixedCascade_cons,
    evalMixedCascade_nil]
  dsimp only; split_ifs <;> rfl

/-- General-target hybrid weighted model counting evaluator for target decimal precision `D` and
interval precision schedule `ps`: uses `selectNonnegFormat D (Fintype.card X)` when `w.IsNonneg`
and `evalMixedCascade ps D w φ` otherwise. -/
noncomputable def hybridWMC {X : Type*} [Fintype X] [DecidableEq X]
    (D : ℝ) (ps : List ℕ) (w : WeightAssignment X ℚ) (φ : NNFFormula X) : ℝ :=
  if w.IsNonneg then evalNonnegByFormat (selectNonnegFormat D (Fintype.card X)) w φ
  else (evalMixedCascade ps D w φ).1
theorem hybridWMC_def {X : Type*} [Fintype X] [DecidableEq X]
    (D : ℝ) (ps : List ℕ) (w : WeightAssignment X ℚ) (φ : NNFFormula X) :
    hybridWMC D ps w φ =
      if w.IsNonneg then evalNonnegByFormat (selectNonnegFormat D (Fintype.card X)) w φ
      else (evalMixedCascade ps D w φ).1 := by rfl

/-- **End-to-end `30`-digit soundness of `hybridWMC30`**: for every nonempty finite variable set
`X` with `Fintype.card X ≤ 10 ^ 7`, every `IsDecisionDNNF` formula `φ`, and every rational weight
assignment `w` (both nonnegative and mixed-sign), `hybridWMC30 w φ` achieves at least `30` decimal
digits of precision. -/
theorem decimalPrecision_hybridWMC30_ge {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (hN : Fintype.card X ≤ 10 ^ 7) {φ : NNFFormula X} (hφ : IsDecisionDNNF φ)
    (w : WeightAssignment X ℚ) :
    ((30 : ℝ) : EReal) ≤ decimalPrecision (hybridWMC30 w φ).1 (wmc w.toReal φ) := by
  by_cases hw : w.IsNonneg
  · rw [hybridWMC30_of_isNonneg hw]
    exact (mpf128_guarantees_30_digits hN hφ (w.isNonneg_toReal_iff.mpr hw)).1
  · rw [hybridWMC30_fst_of_not_isNonneg hw]
    exact decimalPrecision_evalMixedCascade_ge (by simp) 30 w hφ.isDecomposable hφ.isDeterministic

/-- **End-to-end target-`D` soundness of `hybridWMC`**: for every nonempty finite variable set `X`
(with no upper bound on `Fintype.card X`), every positive precision schedule `ps` (`∀ p ∈ ps,
1 ≤ p`), every target `D : ℝ`, every `IsDecisionDNNF` formula `φ`, and every rational weight
assignment `w`, `hybridWMC D ps w φ` achieves at least `D` decimal digits of precision. -/
theorem decimalPrecision_hybridWMC_ge {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {ps : List ℕ} (hps : ∀ p ∈ ps, 1 ≤ p) (D : ℝ) {φ : NNFFormula X}
    (hφ : IsDecisionDNNF φ) (w : WeightAssignment X ℚ) :
    (D : EReal) ≤ decimalPrecision (hybridWMC D ps w φ) (wmc w.toReal φ) := by
  rw [hybridWMC_def]; split_ifs with hw
  · exact decimalPrecision_evalNonneg_selected_ge hφ hw D
  · exact decimalPrecision_evalMixedCascade_ge hps D w hφ.isDecomposable hφ.isDeterministic

/-! ### Four-stage reachability witnesses for `hybridWMC30` -/

private lemma flIntervalOfReal_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : flIntervalOfReal p x = RealInterval.singleton x := by
  ext <;> simp [roundDownBinade_eq_self_of_isBinaryFloat hp hx,
    roundUpBinade_eq_self_of_isBinaryFloat hp hx]

private lemma flIntervalMul_singleton_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hxy : IsBinaryFloat p (x * y)) :
    flIntervalMul p (RealInterval.singleton x) (RealInterval.singleton y) =
      RealInterval.singleton (x * y) := by
  ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi,
    roundDownBinade_eq_self_of_isBinaryFloat hp hxy,
    roundUpBinade_eq_self_of_isBinaryFloat hp hxy]

private lemma flIntervalAdd_singleton_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hxy : IsBinaryFloat p (x + y)) :
    flIntervalAdd p (RealInterval.singleton x) (RealInterval.singleton y) =
      RealInterval.singleton (x + y) := by
  ext <;> simp [RealInterval.add_lo, RealInterval.add_hi,
    roundDownBinade_eq_self_of_isBinaryFloat hp hxy,
    roundUpBinade_eq_self_of_isBinaryFloat hp hxy]

private lemma singleton_mid (x : ℝ) : (RealInterval.singleton x).mid = x := by
  rw [RealInterval.mid_def, RealInterval.singleton_lo, RealInterval.singleton_hi]; ring

/-- **Reachability of `.mpf128`**: on `WeightAssignment.unit X ℚ` and any `IsDecisionDNNF`
formula `φ` over `1 ≤ Fintype.card X ≤ 10 ^ 7` variables, `hybridWMC30` completes in `.mpf128`
with at least `30` decimal digits of precision. -/
theorem hybridWMC30_stage_mpf128 {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (hN : Fintype.card X ≤ 10 ^ 7) {φ : NNFFormula X} (hφ : IsDecisionDNNF φ) :
    (hybridWMC30 (WeightAssignment.unit X ℚ) φ).2 = .mpf128 ∧
      ((30 : ℝ) : EReal) ≤ decimalPrecision (hybridWMC30 (WeightAssignment.unit X ℚ) φ).1
        (wmc (WeightAssignment.unit X ℚ).toReal φ) :=
  ⟨by rw [hybridWMC30_of_isNonneg WeightAssignment.isNonneg_unit],
    decimalPrecision_hybridWMC30_ge hN hφ (WeightAssignment.unit X ℚ)⟩

/-- **Reachability of `.mpfi128`**: on `Fin 2`, the smooth Decision-DNNF formula
`(x₀ ∧ x₁) ∨ (¬x₀ ∧ x₁)` with mixed-sign exact binary-float weights `w(x₀) = 2`, `w(¬x₀) = -1`,
`w(x₁) = 1`, `w(¬x₁) = 1` bypasses `mpf128` and completes at `mpfi128` with exact count `1`. -/
theorem hybridWMC30_stage_mpfi128 :
    let φ : NNFFormula (Fin 2) :=
      .sup (.inf (.posVar 0) (.posVar 1)) (.inf (.negVar 0) (.posVar 1))
    let w : WeightAssignment (Fin 2) ℚ :=
      ⟨fun i ↦ if i = 0 then 2 else 1, fun i ↦ if i = 0 then -1 else 1⟩
    IsDecisionDNNF φ ∧ ¬ w.IsNonneg ∧ wmc w.toReal φ = 1 ∧ hybridWMC30 w φ = (1, .mpfi128) := by
  intro φ w
  have hdecDNNF : IsDecisionDNNF φ :=
    IsDecisionDNNF.decision 0 (by simp) (by simp) (.posVar 1) (.posVar 1)
  have hsmooth : IsSmooth φ := by
    dsimp only [φ]; rw [isSmooth_sup, isSmooth_inf, isSmooth_inf]
    exact ⟨by ext i; fin_cases i <;> simp, ⟨isSmooth_posVar 0, isSmooth_posVar 1⟩,
      isSmooth_negVar 0, isSmooth_posVar 1⟩
  have hvars : nnfVars φ = Finset.univ := by ext i; dsimp only [φ]; fin_cases i <;> simp
  have hnot_nn : ¬ w.IsNonneg := fun h ↦ by have h0 := h (.neg 0); simp [w] at h0; norm_num at h0
  have hp128 : (1 : ℕ) ≤ 128 := by omega
  have hfl2 : IsBinaryFloat 128 2 := by simpa using isBinaryFloat_zpow_two hp128 1
  have hfl1 : IsBinaryFloat 128 1 := isBinaryFloat_one hp128
  have hI₁ : evalIntervalWMC 128 w.toReal φ = RealInterval.singleton 1 := by
    rw [evalIntervalWMC_of_smooth 128 w.toReal hsmooth hvars, intervalDirectWMC_def]; dsimp only [φ]
    simp only [intervalArithEval_sup, intervalArithEval_inf, intervalArithEval_posVar,
      intervalArithEval_negVar, WeightAssignment.litWeight_pos, WeightAssignment.litWeight_neg,
      WeightAssignment.posWeight_toReal, WeightAssignment.negWeight_toReal]
    have hw0p : (w.posWeight 0 : ℝ) = 2 := by simp [w]
    have hw0n : (w.negWeight 0 : ℝ) = -1 := by simp [w]
    have hw1p : (w.posWeight 1 : ℝ) = 1 := by simp [w]
    rw [hw0p, hw0n, hw1p, flIntervalOfReal_of_isBinaryFloat hp128 hfl2,
      flIntervalOfReal_of_isBinaryFloat hp128 hfl1,
      flIntervalOfReal_of_isBinaryFloat hp128 hfl1.neg,
      flIntervalMul_singleton_of_isBinaryFloat hp128 (by simpa using hfl2),
      flIntervalMul_singleton_of_isBinaryFloat hp128 (by simpa using hfl1.neg),
      flIntervalAdd_singleton_of_isBinaryFloat hp128 (by norm_num; exact hfl1)]
    norm_num
  have hdp₁ : intervalDecimalPrecision (evalIntervalWMC 128 w.toReal φ) = ⊤ := by
    rw [hI₁, intervalDecimalPrecision_eq_top_iff]; rfl
  have hwmc : wmc w.toReal φ = 1 := by
    rw [wmc_eq_arithEval_of_smooth w.toReal hdecDNNF.isDecomposable hdecDNNF.isDeterministic
      hsmooth hvars]; dsimp only [φ]
    simp only [arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar,
      WeightAssignment.litWeight_pos, WeightAssignment.litWeight_neg,
      WeightAssignment.posWeight_toReal, WeightAssignment.negWeight_toReal, w]
    norm_num
  refine ⟨hdecDNNF, hnot_nn, hwmc, ?_⟩
  rw [hybridWMC30_def, ite_eq_right hnot_nn]; dsimp only
  rw [hdp₁, ite_eq_left le_top, hI₁, singleton_mid, rnBinade_one hp128]

private lemma binadeUlp_128_one_add {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    binadeUlp 128 (1 + ε) = (2 : ℝ) ^ (-127 : ℤ) := by
  have hv_pos : 0 < 1 + ε := by linarith
  have hexp : binadeExponent (1 + ε) = 0 := by
    rw [binadeExponent_eq_iff hv_pos.ne', abs_of_pos hv_pos, zpow_zero, zero_add, zpow_one]
    exact ⟨by linarith, by linarith⟩
  rw [binadeUlp_of_ne_zero 128 hv_pos.ne', hexp]; norm_num

private lemma roundDown_roundUp_128_one_add_two_zpow_neg_150 :
    roundDownBinade 128 (1 + (2 : ℝ) ^ (-150 : ℤ)) = 1 ∧
      roundUpBinade 128 (1 + (2 : ℝ) ^ (-150 : ℤ)) = 1 + (2 : ℝ) ^ (-127 : ℤ) := by
  have hε_pos : (0 : ℝ) < (2 : ℝ) ^ (-150 : ℤ) := zpow_pos (by norm_num) (-150)
  have hε_lt : (2 : ℝ) ^ (-150 : ℤ) < 1 := by
    have h := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : (-150 : ℤ) < 0)
    rwa [zpow_zero] at h
  have hv_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-150 : ℤ) := add_pos zero_lt_one hε_pos
  have hulp : binadeUlp 128 (1 + (2 : ℝ) ^ (-150 : ℤ)) = (2 : ℝ) ^ (-127 : ℤ) :=
    binadeUlp_128_one_add hε_pos hε_lt
  have hquot : (1 + (2 : ℝ) ^ (-150 : ℤ)) / binadeUlp 128 (1 + (2 : ℝ) ^ (-150 : ℤ)) =
      (((2 : ℤ) ^ 127 : ℤ) : ℝ) + (2 : ℝ) ^ (-23 : ℤ) := by
    rw [hulp, div_eq_mul_inv, ← zpow_neg, neg_neg, add_mul, one_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Int.cast_pow, Int.cast_ofNat, ← zpow_natCast]
    norm_num
  have h23_pos : (0 : ℝ) < (2 : ℝ) ^ (-23 : ℤ) := by positivity
  have h23_lt : (2 : ℝ) ^ (-23 : ℤ) < 1 := by
    simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : (-23 : ℤ) < 0)
  have hfl : ⌊(((2 : ℤ) ^ 127 : ℤ) : ℝ) + (2 : ℝ) ^ (-23 : ℤ)⌋ = (2 : ℤ) ^ 127 :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hcl : ⌈(((2 : ℤ) ^ 127 : ℤ) : ℝ) + (2 : ℝ) ^ (-23 : ℤ)⌉ = (2 : ℤ) ^ 127 + 1 :=
    Int.ceil_eq_iff.mpr ⟨by rw [Int.cast_add, Int.cast_one]; linarith,
      by rw [Int.cast_add, Int.cast_one]; linarith⟩
  rw [roundDownBinade_of_ne_zero 128 hv_pos.ne', roundUpBinade_of_ne_zero 128 hv_pos.ne',
    hquot, hfl, hcl, hulp]
  exact ⟨by rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num,
    by rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one, add_mul, one_mul,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num⟩

private lemma isBinaryFloat_256_one_add_two_zpow_neg_150 :
    IsBinaryFloat 256 (1 + (2 : ℝ) ^ (-150 : ℤ)) := by
  have h105 : (2 : ℕ) ^ 105 < 2 ^ 255 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h256 : (2 : ℕ) ^ 256 = 2 ^ 255 + 2 ^ 255 := by
    rw [show 256 = 255 + 1 from rfl, Nat.pow_succ]; omega
  set m : ℤ := (2 : ℤ) ^ 255 + (2 : ℤ) ^ 105
  have hm_abs : m.natAbs = 2 ^ 255 + 2 ^ 105 := by
    have hm_nn : 0 ≤ m := by dsimp only [m]; positivity
    exact (Nat.cast_inj (R := ℤ)).mp (by rw [Int.natAbs_of_nonneg hm_nn]; push_cast; rfl)
  refine (isBinaryFloat_iff 256 _).mpr (Or.inr ⟨0, m, by omega, by omega, ?_⟩)
  dsimp only [m]
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, add_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- **Reachability of `.mpfi256`**: on `Fin 2`, the smooth Decision-DNNF formula
`(x₀ ∧ x₁) ∨ (¬x₀ ∧ ¬x₁)` with `w(x₀) = 1`, `w(¬x₀) = -1`, `w(x₁) = 1 + 2 ^ (-150)`, and
`w(¬x₁) = 1` produces the zero-containing interval `[0, 2 ^ (-127)]` (`intervalDecimalPrecision =
0 < 30`) at `p = 128`, then tightens to `[2 ^ (-150), 2 ^ (-150)]` (`intervalDecimalPrecision = ⊤`)
at `p = 256`, completing in `.mpfi256`. -/
theorem hybridWMC30_stage_mpfi256 :
    let φ : NNFFormula (Fin 2) :=
      .sup (.inf (.posVar 0) (.posVar 1)) (.inf (.negVar 0) (.negVar 1))
    let w : WeightAssignment (Fin 2) ℚ :=
      ⟨fun i ↦ if i = 0 then 1 else 1 + (2 : ℚ) ^ (-150 : ℤ),
       fun i ↦ if i = 0 then -1 else 1⟩
    IsDecisionDNNF φ ∧ ¬ w.IsNonneg ∧ wmc w.toReal φ = (2 : ℝ) ^ (-150 : ℤ) ∧
      intervalDecimalPrecision (evalIntervalWMC 128 w.toReal φ) = 0 ∧
      hybridWMC30 w φ = ((2 : ℝ) ^ (-150 : ℤ), .mpfi256) := by
  intro φ w
  have hdecDNNF : IsDecisionDNNF φ :=
    IsDecisionDNNF.decision 0 (by simp) (by simp) (.posVar 1) (.negVar 1)
  have hsmooth : IsSmooth φ := by
    dsimp only [φ]; rw [isSmooth_sup, isSmooth_inf, isSmooth_inf]
    exact ⟨by ext i; fin_cases i <;> simp, ⟨isSmooth_posVar 0, isSmooth_posVar 1⟩,
      isSmooth_negVar 0, isSmooth_negVar 1⟩
  have hvars : nnfVars φ = Finset.univ := by ext i; dsimp only [φ]; fin_cases i <;> simp
  have hnot_nn : ¬ w.IsNonneg := fun h ↦ by have h0 := h (.neg 0); simp [w] at h0; norm_num at h0
  have hp128 : (1 : ℕ) ≤ 128 := by omega
  have hp256 : (1 : ℕ) ≤ 256 := by omega
  have hw0p : (w.posWeight 0 : ℝ) = 1 := by simp [w]
  have hw0n : (w.negWeight 0 : ℝ) = -1 := by simp [w]
  have hw1p : (w.posWeight 1 : ℝ) = 1 + (2 : ℝ) ^ (-150 : ℤ) := by simp [w]
  have hw1n : (w.negWeight 1 : ℝ) = 1 := by simp [w]
  obtain ⟨hrd_v, hru_v⟩ := roundDown_roundUp_128_one_add_two_zpow_neg_150
  have hfl_u128 : IsBinaryFloat 128 (1 + (2 : ℝ) ^ (-127 : ℤ)) := by
    have h128_split : (2 : ℕ) ^ 128 = 2 ^ 127 + 2 ^ 127 := by
      rw [show 128 = 127 + 1 from rfl, Nat.pow_succ]; omega
    have hpos127 : 1 < (2 : ℕ) ^ 127 := Nat.one_lt_pow (by omega) (by omega)
    set m : ℤ := (2 : ℤ) ^ 127 + 1
    have hm_abs : m.natAbs = 2 ^ 127 + 1 := by
      have hm_nn : 0 ≤ m := by dsimp only [m]; positivity
      exact (Nat.cast_inj (R := ℤ)).mp (by rw [Int.natAbs_of_nonneg hm_nn]; push_cast; rfl)
    refine (isBinaryFloat_iff 128 _).mpr (Or.inr ⟨0, m, by omega, by omega, ?_⟩)
    dsimp only [m]
    rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one, add_mul, one_mul,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hI₁_bounds : (evalIntervalWMC 128 w.toReal φ).lo = 0 ∧
      (evalIntervalWMC 128 w.toReal φ).hi = (2 : ℝ) ^ (-127 : ℤ) := by
    rw [evalIntervalWMC_of_smooth 128 w.toReal hsmooth hvars, intervalDirectWMC_def]; dsimp only [φ]
    simp only [intervalArithEval_sup, intervalArithEval_inf, intervalArithEval_posVar,
      intervalArithEval_negVar, WeightAssignment.litWeight_pos, WeightAssignment.litWeight_neg,
      WeightAssignment.posWeight_toReal, WeightAssignment.negWeight_toReal, hw0p, hw0n, hw1p, hw1n]
    have hmul_left :
        ((flIntervalOfReal 128 1).mul (flIntervalOfReal 128 (1 + (2 : ℝ) ^ (-150 : ℤ)))).lo = 1 ∧
        ((flIntervalOfReal 128 1).mul (flIntervalOfReal 128 (1 + (2 : ℝ) ^ (-150 : ℤ)))).hi =
          1 + (2 : ℝ) ^ (-127 : ℤ) := by
      rw [RealInterval.mul_lo, RealInterval.mul_hi]
      simp only [flIntervalOfReal_lo, flIntervalOfReal_hi,
        roundDownBinade_eq_self_of_isBinaryFloat hp128 (isBinaryFloat_one hp128),
        roundUpBinade_eq_self_of_isBinaryFloat hp128 (isBinaryFloat_one hp128), hrd_v, hru_v,
        one_mul, min_self, max_self]
      have hle : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-127 : ℤ) := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-127 : ℤ) by positivity]
      exact ⟨min_eq_left hle, max_eq_right hle⟩
    have hmul_right : flIntervalMul 128 (flIntervalOfReal 128 (-1)) (flIntervalOfReal 128 1) =
        RealInterval.singleton (-1) := by
      rw [flIntervalOfReal_of_isBinaryFloat hp128 (isBinaryFloat_one hp128).neg,
        flIntervalOfReal_of_isBinaryFloat hp128 (isBinaryFloat_one hp128),
        flIntervalMul_singleton_of_isBinaryFloat hp128
          (by simpa using (isBinaryFloat_one hp128).neg)]
      norm_num
    rw [hmul_right]
    exact ⟨by rw [flIntervalAdd_lo, RealInterval.add_lo, flIntervalMul_lo, hmul_left.1,
        roundDownBinade_eq_self_of_isBinaryFloat hp128 (isBinaryFloat_one hp128),
        RealInterval.singleton_lo, add_neg_cancel, roundDownBinade_zero],
      by rw [flIntervalAdd_hi, RealInterval.add_hi, flIntervalMul_hi, hmul_left.2,
        roundUpBinade_eq_self_of_isBinaryFloat hp128 hfl_u128, RealInterval.singleton_hi,
        add_neg_cancel_comm,
        roundUpBinade_eq_self_of_isBinaryFloat hp128 (isBinaryFloat_zpow_two hp128 (-127))]⟩
  have hdp₁ : intervalDecimalPrecision (evalIntervalWMC 128 w.toReal φ) = 0 := by
    set I₁ := evalIntervalWMC 128 w.toReal φ
    have hmem0 : I₁.mem 0 := by
      rw [RealInterval.mem_def, hI₁_bounds.1, hI₁_bounds.2]; exact ⟨le_rfl, by positivity⟩
    have hlt : I₁.lo < I₁.hi := by rw [hI₁_bounds.1, hI₁_bounds.2]; positivity
    rw [intervalDecimalPrecision_def, intervalApproxError_of_mem_zero_of_lt hmem0 hlt,
      ite_eq_right one_ne_zero]; simp
  have hfl_z150 : IsBinaryFloat 256 ((2 : ℝ) ^ (-150 : ℤ)) := isBinaryFloat_zpow_two hp256 (-150)
  have hsum_eq : 1 * (1 + (2 : ℝ) ^ (-150 : ℤ)) + -1 * 1 = (2 : ℝ) ^ (-150 : ℤ) := by
    generalize (2 : ℝ) ^ (-150 : ℤ) = ε; ring
  have hI₂ : evalIntervalWMC 256 w.toReal φ = RealInterval.singleton ((2 : ℝ) ^ (-150 : ℤ)) := by
    rw [evalIntervalWMC_of_smooth 256 w.toReal hsmooth hvars, intervalDirectWMC_def]; dsimp only [φ]
    simp only [intervalArithEval_sup, intervalArithEval_inf, intervalArithEval_posVar,
      intervalArithEval_negVar, WeightAssignment.litWeight_pos, WeightAssignment.litWeight_neg,
      WeightAssignment.posWeight_toReal, WeightAssignment.negWeight_toReal, hw0p, hw0n, hw1p, hw1n]
    have hfl_v256 := isBinaryFloat_256_one_add_two_zpow_neg_150
    have hfl1_256 := isBinaryFloat_one hp256
    rw [flIntervalOfReal_of_isBinaryFloat hp256 hfl1_256,
      flIntervalOfReal_of_isBinaryFloat hp256 hfl_v256,
      flIntervalOfReal_of_isBinaryFloat hp256 hfl1_256.neg,
      flIntervalMul_singleton_of_isBinaryFloat hp256 (by simpa using hfl_v256),
      flIntervalMul_singleton_of_isBinaryFloat hp256 (by simpa using hfl1_256.neg),
      flIntervalAdd_singleton_of_isBinaryFloat hp256 (hsum_eq.symm ▸ hfl_z150), hsum_eq]
  have hdp₂ : intervalDecimalPrecision (evalIntervalWMC 256 w.toReal φ) = ⊤ := by
    rw [hI₂, intervalDecimalPrecision_eq_top_iff]; rfl
  have hwmc : wmc w.toReal φ = (2 : ℝ) ^ (-150 : ℤ) := by
    rw [wmc_eq_arithEval_of_smooth w.toReal hdecDNNF.isDecomposable hdecDNNF.isDeterministic
      hsmooth hvars]; dsimp only [φ]
    simp only [arithEval_sup, arithEval_inf, arithEval_posVar, arithEval_negVar,
      WeightAssignment.litWeight_pos, WeightAssignment.litWeight_neg,
      WeightAssignment.posWeight_toReal, WeightAssignment.negWeight_toReal, hw0p, hw0n, hw1p, hw1n]
    exact hsum_eq
  refine ⟨hdecDNNF, hnot_nn, hwmc, hdp₁, ?_⟩
  have hnot30 : ¬ (((30 : ℝ) : EReal) ≤ 0) := by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  rw [hybridWMC30_def, ite_eq_right hnot_nn]; dsimp only
  rw [hdp₁, ite_eq_right hnot30, hdp₂, ite_eq_left le_top, hI₂, singleton_mid,
    rnBinade_eq_self_of_isBinaryFloat hp256 hfl_z150]

/-- **Reachability of `.mpq`**: on `tauFormula 5` (`6` variables) under `tauWeights 5`, both
`MPFI-128` and `MPFI-256` enclose `0` and certify `0` decimal digits of precision, forcing
`hybridWMC30` to fall back to exact rational arithmetic (`.mpq`) and return `10 ^ (-45)`. -/
theorem hybridWMC30_stage_mpq :
    let hn : 1 ≤ 5 := by omega
    IsDecisionDNNF (tauFormula 5 hn) ∧ ¬ (tauWeights 5).IsNonneg ∧
      hybridWMC30 (tauWeights 5) (tauFormula 5 hn) = (((10 : ℚ) ^ (-45 : ℤ) : ℝ), .mpq) := by
  intro hn
  have hdecDNNF : IsDecisionDNNF (tauFormula 5 hn) := isDecisionDNNF_tauFormula (by omega)
  have hnot_nn : ¬ (tauWeights 5).IsNonneg := fun h ↦ by
    have h0 := h (.neg none); simp at h0; norm_num at h0
  obtain ⟨_, hdp128, _, hdp256⟩ := mem_zero_intervalDirectWMC_tauFormula_five
  have heval128 : evalIntervalWMC 128 (tauWeights 5).toReal (tauFormula 5 hn) =
      intervalDirectWMC 128 (tauWeightsReal 5) (tauFormula 5 hn) := by
    rw [tauWeights_toReal, evalIntervalWMC_of_smooth 128 (tauWeightsReal 5)
      (isSmooth_tauFormula 5 hn) (nnfVars_tauFormula 5 hn)]
  have heval256 : evalIntervalWMC 256 (tauWeights 5).toReal (tauFormula 5 hn) =
      intervalDirectWMC 256 (tauWeightsReal 5) (tauFormula 5 hn) := by
    rw [tauWeights_toReal, evalIntervalWMC_of_smooth 256 (tauWeightsReal 5)
      (isSmooth_tauFormula 5 hn) (nnfVars_tauFormula 5 hn)]
  have hnot30 : ¬ (((30 : ℝ) : EReal) ≤ 0) := by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  refine ⟨hdecDNNF, hnot_nn, ?_⟩
  rw [hybridWMC30_def, ite_eq_right hnot_nn]; dsimp only
  rw [heval128, hdp128, ite_eq_right hnot30, heval256, hdp256, ite_eq_right hnot30,
    wmc_tauFormula_rat]
  norm_num

end Papers.arxiv_2508_06264
