/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawang Nie, Xindong Tang, Jinling Zhou,
   "Robust Completion for Rank-1 Tensors with Noises", arXiv:2504.00398,
   https://arxiv.org/abs/2504.00398, DOI: https://doi.org/10.1007/s10915-026-03306-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00398.Retrieval
import Mathlib.Analysis.Real.Sqrt

/-!
# Numerical Quality Metrics, Algebraic Examples, and Non-Vacuity Witness

Formalizes the completion quality metrics (`observationDensity`, `absCompletionError`,
`relCompletionError`, `errorRatio`), the exact algebraic examples of Section 5 (Example 5.4
exhibiting two distinct exact rank-1 completions from a separable moment matrix, and Example 5.5
constructing a `3 × 3 × 7` partial tensor whose biquadratic objective equals `‖a ⊗ b‖² + h(a, b)`
for Choi's non-SOS biquadratic form `h` and exhibits a strict relaxation gap `d* = p* < f* = 1`),
and a concrete non-degenerate `2 × 2 × 2` joint satisfiability witness for all hypotheses of
Theorems 3.1 and 3.4 in Nie–Tang–Zhou, *Robust Completion for Rank-1 Tensors with Noises*
(`arXiv:2504.00398`).

## Main declarations

- `observationDensity`, `absCompletionError`, `relCompletionError`, `errorRatio` and basic
  nonnegativity and exact-recovery lemmas.
- `ex54Omega`, `ex54Tensor`, `ex54A₁`, `ex54B₁`, `ex54C₁`, `ex54A₂`, `ex54B₂`, `ex54C₂`, and
  `example_two_separable_exact_completions`.
- `choiOmega`, `choiTensor`, `choiRetrievedC`, and `example_choi_tensor_strict_gap`.
- `jointWitnessOmega`, `jointWitnessA`, `jointWitnessB`, `jointWitnessC`, and
  `exists_joint_satisfiability_witness_theorems`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:num}`, lines 1710–1726,
Example 5.4 at lines 1850–1880, and Example 5.5 `\label{exmp:choi}` at lines 1895–1974).

## Formalization Notes

- **Erratum (`\label{exmp:choi}`, line 1915)**: `main.tex` states that the minimum value `f* = 1`
  of `\eqref{pri-find-ab}` is achieved at `a = b = (1, 0, 0)`. In fact, `h((1,0,0), (1,0,0)) = 1`,
  so `f((1,0,0), (1,0,0)) = 2`, whereas `f* = 1` is achieved at `a = (1, 0, 0)`, `b = (0, 0, 1)`
  (and cyclic coordinate shifts). Meanwhile `((1, 0, 0), (1, 0, 0))` is the nonsingular pair
  extracted from the fourth eigenvector `p⁽⁴⁾` (line 1959).
- **Erratum (`\label{exmp:choi}`, line 1965)**: `main.tex` displays `c⁽⁴⁾ = (14.0396, 10.4821,
  3.5440, 17.4921)` (a copy-paste from line 1837 of Example 5.3); the exact least-squares vector at
  `a = b = (1, 0, 0)` is `c⁽⁴⁾ = (1, √3, √3, √3, 1, 1, 1) ∈ ℝ⁷`, giving `err-abs = √2` and
  `err-rel = √2 / √15`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_00398

/-! ### 1. Completion Quality Metrics (`main.tex` lines 1713–1725) -/

section QualityMetrics
variable {n₁ n₂ n₃ : ℕ}

/-- Observation density `den = |Ω| / (n₁ n₂ n₃)` (`main.tex` line 1713). -/
noncomputable def observationDensity (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) : ℝ :=
  (Ω.card : ℝ) / ((n₁ * n₂ * n₃ : ℕ) : ℝ)

theorem observationDensity_def (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    observationDensity Ω = (Ω.card : ℝ) / ((n₁ * n₂ * n₃ : ℕ) : ℝ) := by rfl

theorem observationDensity_nonneg (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    0 ≤ observationDensity Ω := by
  rw [observationDensity_def]; positivity

theorem observationDensity_le_one (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    observationDensity Ω ≤ 1 := by
  rw [observationDensity_def]
  have hcard : (Ω.card : ℝ) ≤ ((n₁ * n₂ * n₃ : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_univ Ω).trans_eq (by simp [mul_assoc])
  exact div_le_one_of_le₀ hcard (Nat.cast_nonneg _)

/-- Absolute completion error `err-abs = ‖𝒜 - a ⊗ b ⊗ c‖_Ω` (`main.tex` line 1719). -/
noncomputable def absCompletionError (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) : ℝ :=
  tensorNormOn Ω (𝒜 - rankOneTensor a b c)

theorem absCompletionError_def (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) :
    absCompletionError Ω 𝒜 a b c = tensorNormOn Ω (𝒜 - rankOneTensor a b c) := by rfl

theorem absCompletionError_nonneg (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) :
    0 ≤ absCompletionError Ω 𝒜 a b c :=
  tensorNormOn_nonneg Ω _

@[simp] theorem absCompletionError_rankOneTensor (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))
    (c : EuclideanSpace ℝ (Fin n₃)) :
    absCompletionError Ω (rankOneTensor a b c) a b c = 0 := by
  simp [absCompletionError_def, tensorNormOn_def]

/-- Relative completion error `err-rel = err-abs / ‖𝒜‖_Ω` (`main.tex` line 1720). -/
noncomputable def relCompletionError (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) : ℝ :=
  absCompletionError Ω 𝒜 a b c / tensorNormOn Ω 𝒜

theorem relCompletionError_def (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) :
    relCompletionError Ω 𝒜 a b c = absCompletionError Ω 𝒜 a b c / tensorNormOn Ω 𝒜 := by rfl

theorem relCompletionError_nonneg (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) :
    0 ≤ relCompletionError Ω 𝒜 a b c :=
  div_nonneg (absCompletionError_nonneg Ω 𝒜 a b c) (tensorNormOn_nonneg Ω 𝒜)

/-- Conditioning error ratio `err-rat = err-abs / ‖δ𝒜‖_Ω` (`main.tex` line 1724). -/
noncomputable def errorRatio (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 δ𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) : ℝ :=
  absCompletionError Ω 𝒜 a b c / tensorNormOn Ω δ𝒜

theorem errorRatio_def (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 δ𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) :
    errorRatio Ω 𝒜 δ𝒜 a b c = absCompletionError Ω 𝒜 a b c / tensorNormOn Ω δ𝒜 := by rfl

theorem errorRatio_nonneg (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 δ𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (c : EuclideanSpace ℝ (Fin n₃)) :
    0 ≤ errorRatio Ω 𝒜 δ𝒜 a b c :=
  div_nonneg (absCompletionError_nonneg Ω 𝒜 a b c) (tensorNormOn_nonneg Ω δ𝒜)

end QualityMetrics

/-! ### 2. Example 5.4 (`main.tex` lines 1850–1880): Two Distinct Exact Rank-1 Completions -/

section Example54

/-- Observed 13-element index set `Ω` of Example 5.4 (`main.tex` lines 1854–1856, 0-indexed). -/
def ex54Omega : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0, 2, 0), (0, 2, 2), (1, 0, 2), (0, 0, 1), (1, 2, 1), (0, 1, 1), (2, 0, 1),
   (1, 0, 0), (2, 1, 1), (2, 2, 2), (2, 2, 0), (1, 1, 0), (1, 1, 2)}

theorem card_ex54Omega : ex54Omega.card = 13 := by decide

/-- Observed `3 × 3 × 3` tensor `𝒜` of Example 5.4 (`main.tex` lines 1854–1856, zero elsewhere). -/
noncomputable def ex54Tensor : CubicTensor 3 3 3 :=
  mkCubicTensor fun i j k ↦ match i.1, j.1, k.1 with
    | 0, 2, 0 => 4
    | 0, 2, 2 => 4
    | 1, 0, 2 => 1
    | 0, 0, 1 => 4
    | 1, 2, 1 => 16
    | 0, 1, 1 => 4
    | 2, 0, 1 => 2
    | 1, 0, 0 => 1
    | 2, 1, 1 => 2
    | 2, 2, 2 => 2
    | 2, 2, 0 => 2
    | 1, 1, 0 => 1
    | 1, 1, 2 => 1
    | _, _, _ => 0

/-- First unit factor `a⁽¹⁾ = (2/3, -2/3, 1/3)` in Example 5.4. -/
noncomputable def ex54A₁ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 / 3, -2 / 3, 1 / 3]

/-- First unit factor `b⁽¹⁾ = (-√2/6, -√2/6, 2√2/3)` in Example 5.4. -/
noncomputable def ex54B₁ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-√2 / 6, -√2 / 6, 2 * √2 / 3]

/-- First retrieved factor `c⁽¹⁾ = (9√2/2, -18√2, 9√2/2)` in Example 5.4. -/
noncomputable def ex54C₁ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![9 * √2 / 2, -18 * √2, 9 * √2 / 2]

/-- Second unit factor `a⁽²⁾ = (2/3, 2/3, 1/3)` in Example 5.4. -/
noncomputable def ex54A₂ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 / 3, 2 / 3, 1 / 3]

/-- Second unit factor `b⁽²⁾ = (√2/6, √2/6, 2√2/3)` in Example 5.4. -/
noncomputable def ex54B₂ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![√2 / 6, √2 / 6, 2 * √2 / 3]

/-- Second retrieved factor `c⁽²⁾ = (9√2/2, 18√2, 9√2/2)` in Example 5.4. -/
noncomputable def ex54C₂ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![9 * √2 / 2, 18 * √2, 9 * √2 / 2]

private theorem norm_ex54A₁ : ‖ex54A₁‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [ex54A₁]
  norm_num

private theorem norm_ex54A₂ : ‖ex54A₂‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [ex54A₂]
  norm_num

private theorem norm_ex54B₁ : ‖ex54B₁‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [ex54B₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (-√2 / 6) ^ 2 + (-√2 / 6) ^ 2 + (2 * √2 / 3) ^ 2 = (1 / 2 : ℝ) * √2 ^ 2 by ring]

private theorem norm_ex54B₂ : ‖ex54B₂‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [ex54B₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (√2 / 6) ^ 2 + (√2 / 6) ^ 2 + (2 * √2 / 3) ^ 2 = (1 / 2 : ℝ) * √2 ^ 2 by ring]

private theorem ex54_agree_one {t : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ ex54Omega) :
    ex54Tensor.ofLp t = (rankOneTensor ex54A₁ ex54B₁ ex54C₁).ofLp t := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ex54Omega, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ex54Tensor, rankOneTensor_apply, ex54A₁, ex54B₁, ex54C₁] <;>
    linarith

private theorem ex54_agree_two {t : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ ex54Omega) :
    ex54Tensor.ofLp t = (rankOneTensor ex54A₂ ex54B₂ ex54C₂).ofLp t := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ex54Omega, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ex54Tensor, rankOneTensor_apply, ex54A₂, ex54B₂, ex54C₂] <;>
    linarith

private theorem ex54_isNonsingularPair_one : IsNonsingularPair ex54Omega ex54A₁ ex54B₁ := by
  have hsq : √2 ≠ 0 := by positivity
  refine ⟨fun h ↦ by have := norm_ex54A₁; simp [h] at this,
    fun h ↦ by have := norm_ex54B₁; simp [h] at this, fun k ↦ ?_⟩
  fin_cases k
  · refine ⟨(1, 0), mem_slicePairs_iff.mpr (by decide), ?_⟩
    simp only [ex54A₁, ex54B₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (by norm_num) (div_ne_zero (neg_ne_zero.mpr hsq) (by norm_num))
  · refine ⟨(0, 0), mem_slicePairs_iff.mpr (by decide), ?_⟩
    simp only [ex54A₁, ex54B₁, Matrix.cons_val_zero]
    exact mul_ne_zero (by norm_num) (div_ne_zero (neg_ne_zero.mpr hsq) (by norm_num))
  · refine ⟨(1, 0), mem_slicePairs_iff.mpr (by decide), ?_⟩
    simp only [ex54A₁, ex54B₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (by norm_num) (div_ne_zero (neg_ne_zero.mpr hsq) (by norm_num))

private theorem ex54_isNonsingularPair_two : IsNonsingularPair ex54Omega ex54A₂ ex54B₂ := by
  refine ⟨fun h ↦ by have := norm_ex54A₂; simp [h] at this,
    fun h ↦ by have := norm_ex54B₂; simp [h] at this, fun k ↦ ?_⟩
  fin_cases k
  · refine ⟨(1, 0), mem_slicePairs_iff.mpr (by decide), ?_⟩
    simp only [ex54A₂, ex54B₂, Matrix.cons_val_zero, Matrix.cons_val_one]; positivity
  · refine ⟨(0, 0), mem_slicePairs_iff.mpr (by decide), ?_⟩
    simp only [ex54A₂, ex54B₂, Matrix.cons_val_zero]; positivity
  · refine ⟨(1, 0), mem_slicePairs_iff.mpr (by decide), ?_⟩
    simp only [ex54A₂, ex54B₂, Matrix.cons_val_zero, Matrix.cons_val_one]; positivity

private theorem leastSquaresC_congr_on_omega {n₁ n₂ n₃ : ℕ}
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 ℬ : CubicTensor n₁ n₂ n₃}
    (h : ∀ t ∈ Ω, 𝒜.ofLp t = ℬ.ofLp t)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    leastSquaresC Ω 𝒜 a b = leastSquaresC Ω ℬ a b := by
  ext k; simp only [leastSquaresC_apply]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [h _ (mem_slicePairs_iff.mp hp)]

private theorem biquadObj_congr_on_omega {n₁ n₂ n₃ : ℕ}
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 ℬ : CubicTensor n₁ n₂ n₃}
    (h : ∀ t ∈ Ω, 𝒜.ofLp t = ℬ.ofLp t)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadObj Ω 𝒜 a b = biquadObj Ω ℬ a b := by
  rw [biquadObj_eq_restrictTensor, biquadObj_eq_restrictTensor Ω ℬ]
  congr 1; ext t; by_cases ht : t ∈ Ω <;> simp [restrictTensor_apply, ht, h]

/-- Example 5.4 (`main.tex` lines 1850–1880): the partial `3 × 3 × 3` tensor `ex54Tensor` on
`ex54Omega` admits two nonsingular unit-sphere minimizers `(ex54A₁, ex54B₁)` and
`(ex54A₂, ex54B₂)` with zero biquadratic optimal value, yielding two distinct exact rank-1
completions `ex54A₁ ⊗ ex54B₁ ⊗ ex54C₁ ≠ ex54A₂ ⊗ ex54B₂ ⊗ ex54C₂`. -/
theorem example_two_separable_exact_completions :
    (‖ex54A₁‖ = 1 ∧ ‖ex54B₁‖ = 1 ∧ ‖ex54A₂‖ = 1 ∧ ‖ex54B₂‖ = 1) ∧
    (IsBiquadMinimizer ex54Omega ex54Tensor ex54A₁ ex54B₁ ∧
      IsBiquadMinimizer ex54Omega ex54Tensor ex54A₂ ex54B₂ ∧
      biquadOptVal ex54Omega ex54Tensor = 0) ∧
    (IsNonsingularPair ex54Omega ex54A₁ ex54B₁ ∧
      IsNonsingularPair ex54Omega ex54A₂ ex54B₂) ∧
    (leastSquaresC ex54Omega ex54Tensor ex54A₁ ex54B₁ = ex54C₁ ∧
      leastSquaresC ex54Omega ex54Tensor ex54A₂ ex54B₂ = ex54C₂) ∧
    (absCompletionError ex54Omega ex54Tensor ex54A₁ ex54B₁ ex54C₁ = 0 ∧
      absCompletionError ex54Omega ex54Tensor ex54A₂ ex54B₂ ex54C₂ = 0) ∧
    rankOneTensor ex54A₁ ex54B₁ ex54C₁ ≠ rankOneTensor ex54A₂ ex54B₂ ex54C₂ := by
  have hobj1 : biquadObj ex54Omega ex54Tensor ex54A₁ ex54B₁ = 0 := by
    rw [biquadObj_congr_on_omega (@ex54_agree_one), biquadObj_rankOneTensor_eq_zero]
  have hobj2 : biquadObj ex54Omega ex54Tensor ex54A₂ ex54B₂ = 0 := by
    rw [biquadObj_congr_on_omega (@ex54_agree_two), biquadObj_rankOneTensor_eq_zero]
  have hsph1 : (ex54A₁, ex54B₁) ∈ unitSphereProd 3 3 :=
    mem_unitSphereProd_iff.mpr ⟨norm_ex54A₁, norm_ex54B₁⟩
  have hsph2 : (ex54A₂, ex54B₂) ∈ unitSphereProd 3 3 :=
    mem_unitSphereProd_iff.mpr ⟨norm_ex54A₂, norm_ex54B₂⟩
  have hopt : biquadOptVal ex54Omega ex54Tensor = 0 :=
    le_antisymm ((biquadOptVal_le hsph1).trans_eq hobj1)
      (biquadOptVal_nonneg ex54Omega ex54Tensor)
  have hmin1 : IsBiquadMinimizer ex54Omega ex54Tensor ex54A₁ ex54B₁ :=
    isBiquadMinimizer_iff_biquadOptVal_eq.mpr ⟨hsph1, hobj1.trans hopt.symm⟩
  have hmin2 : IsBiquadMinimizer ex54Omega ex54Tensor ex54A₂ ex54B₂ :=
    isBiquadMinimizer_iff_biquadOptVal_eq.mpr ⟨hsph2, hobj2.trans hopt.symm⟩
  have hc1 : leastSquaresC ex54Omega ex54Tensor ex54A₁ ex54B₁ = ex54C₁ := by
    rw [leastSquaresC_congr_on_omega (@ex54_agree_one),
      leastSquaresC_rankOneTensor ex54_isNonsingularPair_one]
  have hc2 : leastSquaresC ex54Omega ex54Tensor ex54A₂ ex54B₂ = ex54C₂ := by
    rw [leastSquaresC_congr_on_omega (@ex54_agree_two),
      leastSquaresC_rankOneTensor ex54_isNonsingularPair_two]
  have herr1 : absCompletionError ex54Omega ex54Tensor ex54A₁ ex54B₁ ex54C₁ = 0 := by
    rw [absCompletionError_def, tensorNormOn_def,
      Finset.sum_eq_zero fun t ht ↦ by simp [PiLp.sub_apply, ex54_agree_one ht], Real.sqrt_zero]
  have herr2 : absCompletionError ex54Omega ex54Tensor ex54A₂ ex54B₂ ex54C₂ = 0 := by
    rw [absCompletionError_def, tensorNormOn_def,
      Finset.sum_eq_zero fun t ht ↦ by simp [PiLp.sub_apply, ex54_agree_two ht], Real.sqrt_zero]
  have hneq : rankOneTensor ex54A₁ ex54B₁ ex54C₁ ≠ rankOneTensor ex54A₂ ex54B₂ ex54C₂ := by
    intro h
    have h000 := congrArg (fun T : CubicTensor 3 3 3 ↦ T.ofLp (0, 0, 0)) h
    simp only [rankOneTensor_apply, ex54A₁, ex54B₁, ex54C₁, ex54A₂, ex54B₂, ex54C₂,
      Matrix.cons_val_zero] at h000
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith [show (2 / 3 : ℝ) * (-√2 / 6) * (9 * √2 / 2) = -(1 / 2 : ℝ) * √2 ^ 2 by ring,
      show (2 / 3 : ℝ) * (√2 / 6) * (9 * √2 / 2) = (1 / 2 : ℝ) * √2 ^ 2 by ring]
  exact ⟨⟨norm_ex54A₁, norm_ex54B₁, norm_ex54A₂, norm_ex54B₂⟩, ⟨hmin1, hmin2, hopt⟩,
    ⟨ex54_isNonsingularPair_one, ex54_isNonsingularPair_two⟩, ⟨hc1, hc2⟩, ⟨herr1, herr2⟩, hneq⟩

end Example54

/-! ### 3. Example 5.5: Choi's Tensor & Strict Relaxation Gap -/

section Example55

/-- Observed 15-element index set `Ω` of Example 5.5 (`main.tex` lines 1900–1902, 0-indexed). -/
def choiOmega : Finset (Fin 3 × Fin 3 × Fin 7) :=
  {(0, 0, 0), (1, 1, 0), (2, 2, 0), (0, 0, 4), (0, 0, 5), (0, 0, 6),
   (0, 1, 1), (1, 2, 2), (2, 0, 3), (0, 2, 4), (1, 0, 5), (2, 1, 6),
   (0, 0, 1), (0, 0, 2), (0, 0, 3)}

theorem card_choiOmega : choiOmega.card = 15 := by decide

/-- Partially observed `3 × 3 × 7` tensor `𝒜` of Example 5.5 (`main.tex` lines 1900–1902). -/
noncomputable def choiTensor : CubicTensor 3 3 7 :=
  mkCubicTensor fun i j k ↦ match i.1, j.1, k.1 with
    | 0, 0, 0 | 1, 1, 0 | 2, 2, 0 | 0, 0, 4 | 0, 0, 5 | 0, 0, 6 => 1
    | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 => √3
    | _, _, _ => 0

/-- Exact least-squares vector `c⁽⁴⁾ = (1, √3, √3, √3, 1, 1, 1)` at `(e₀, e₀)` in Example 5.5. -/
noncomputable def choiRetrievedC : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![1, √3, √3, √3, 1, 1, 1]

private theorem choi_slicePairs_zero : slicePairs choiOmega 0 = {(0, 0), (1, 1), (2, 2)} := by
  ext p; rw [mem_slicePairs_iff]; revert p; decide

private theorem choi_slicePairs_one : slicePairs choiOmega 1 = {(0, 0), (0, 1)} := by
  ext p; rw [mem_slicePairs_iff]; revert p; decide

private theorem choi_slicePairs_two : slicePairs choiOmega 2 = {(0, 0), (1, 2)} := by
  ext p; rw [mem_slicePairs_iff]; revert p; decide

private theorem choi_slicePairs_three : slicePairs choiOmega 3 = {(0, 0), (2, 0)} := by
  ext p; rw [mem_slicePairs_iff]; revert p; decide

private theorem choi_slicePairs_four : slicePairs choiOmega 4 = {(0, 0), (0, 2)} := by
  ext p; rw [mem_slicePairs_iff]; revert p; decide

private theorem choi_slicePairs_five : slicePairs choiOmega 5 = {(0, 0), (1, 0)} := by
  ext p; rw [mem_slicePairs_iff]; revert p; decide

private theorem choi_slicePairs_six : slicePairs choiOmega 6 = {(0, 0), (2, 1)} := by
  ext p; rw [mem_slicePairs_iff]; revert p; decide

private theorem choi_sliceOrderedPairs_zero :
    sliceOrderedPairs choiOmega 0 = {((0, 0), (1, 1)), ((0, 0), (2, 2)), ((1, 1), (2, 2))} := by
  ext pq; simp only [mem_sliceOrderedPairs_iff, mem_slicePairs_iff]; revert pq; decide

private theorem choi_sliceOrderedPairs_one :
    sliceOrderedPairs choiOmega 1 = {((0, 0), (0, 1))} := by
  ext pq; simp only [mem_sliceOrderedPairs_iff, mem_slicePairs_iff]; revert pq; decide

private theorem choi_sliceOrderedPairs_two :
    sliceOrderedPairs choiOmega 2 = {((0, 0), (1, 2))} := by
  ext pq; simp only [mem_sliceOrderedPairs_iff, mem_slicePairs_iff]; revert pq; decide

private theorem choi_sliceOrderedPairs_three :
    sliceOrderedPairs choiOmega 3 = {((0, 0), (2, 0))} := by
  ext pq; simp only [mem_sliceOrderedPairs_iff, mem_slicePairs_iff]; revert pq; decide

private theorem choi_sliceOrderedPairs_four :
    sliceOrderedPairs choiOmega 4 = {((0, 0), (0, 2))} := by
  ext pq; simp only [mem_sliceOrderedPairs_iff, mem_slicePairs_iff]; revert pq; decide

private theorem choi_sliceOrderedPairs_five :
    sliceOrderedPairs choiOmega 5 = {((0, 0), (1, 0))} := by
  ext pq; simp only [mem_sliceOrderedPairs_iff, mem_slicePairs_iff]; revert pq; decide

private theorem choi_sliceOrderedPairs_six :
    sliceOrderedPairs choiOmega 6 = {((0, 0), (2, 1))} := by
  ext pq; simp only [mem_sliceOrderedPairs_iff, mem_slicePairs_iff]; revert pq; decide

private theorem choi_biquadObj_eq (a b : EuclideanSpace ℝ (Fin 3)) :
    biquadObj choiOmega choiTensor a b =
      ‖Matrix.kronOuterVec a b‖ ^ 2 + Matrix.choiBiquadForm a b := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [biquadObj_def, Fin.sum_univ_seven, choi_sliceOrderedPairs_zero,
    choi_sliceOrderedPairs_one, choi_sliceOrderedPairs_two, choi_sliceOrderedPairs_three,
    choi_sliceOrderedPairs_four, choi_sliceOrderedPairs_five, choi_sliceOrderedPairs_six,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton, Matrix.norm_kronOuterVec, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp [phiVal_def, choiTensor, Matrix.choiBiquadForm_def]
  linear_combination
    ((a.ofLp 0 * b.ofLp 1) ^ 2 + (a.ofLp 1 * b.ofLp 2) ^ 2 + (a.ofLp 2 * b.ofLp 0) ^ 2) * h3

/-- Example 5.5 (`\label{exmp:choi}`, `main.tex` lines 1895–1974): for `choiTensor` on
`choiOmega`:
1. `biquadObj choiOmega choiTensor a b = ‖a ⊗ b‖² + Matrix.choiBiquadForm a b`.
2. The minimum value on `unitSphereProd 3 3` is `f* = 1`, achieved at `(e₀, e₂)` where
   `e₀ = (1, 0, 0)` and `e₂ = (0, 0, 1)` (while at `(e₀, e₀)`, `biquadObj` evaluates to `2`).
3. `biquadObjCoeff choiOmega choiTensor - 1 • Matrix.biquadTraceVec 3 3 = Matrix.choiBiquadCoeff`,
   which does not belong to `Matrix.biquadSosCone 3 3`.
4. The biquadratic moment–SOS relaxation exhibits a strict gap `d* = p* < 1`.
5. The pair `(e₀, e₀)` is nonsingular and yields `leastSquaresC = (1, √3, √3, √3, 1, 1, 1)` with
   `err-abs = √2` and `err-rel = √2 / √15`. -/
theorem example_choi_tensor_strict_gap :
    let e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    (∀ a b : EuclideanSpace ℝ (Fin 3),
      biquadObj choiOmega choiTensor a b =
        ‖Matrix.kronOuterVec a b‖ ^ 2 + Matrix.choiBiquadForm a b) ∧
    (IsBiquadMinimizer choiOmega choiTensor e₀ e₂ ∧
      biquadOptVal choiOmega choiTensor = 1 ∧
      biquadObj choiOmega choiTensor e₀ e₀ = 2) ∧
    (biquadObjCoeff choiOmega choiTensor - (1 : ℝ) • Matrix.biquadTraceVec 3 3 =
        Matrix.choiBiquadCoeff ∧
      biquadObjCoeff choiOmega choiTensor - (1 : ℝ) • Matrix.biquadTraceVec 3 3 ∉
        Matrix.biquadSosCone 3 3) ∧
    (Matrix.biquadSosOptVal (biquadObjCoeff choiOmega choiTensor) =
        Matrix.biquadMomentOptVal (biquadObjCoeff choiOmega choiTensor) ∧
      Matrix.biquadMomentOptVal (biquadObjCoeff choiOmega choiTensor) < (1 : EReal)) ∧
    (IsNonsingularPair choiOmega e₀ e₀ ∧
      leastSquaresC choiOmega choiTensor e₀ e₀ = choiRetrievedC ∧
      absCompletionError choiOmega choiTensor e₀ e₀ choiRetrievedC = √2 ∧
      relCompletionError choiOmega choiTensor e₀ e₀ choiRetrievedC = √2 / √15) := by
  intro e₀ e₂
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have hval_e₀e₂ : biquadObj choiOmega choiTensor e₀ e₂ = 1 := by
    rw [choi_biquadObj_eq, Matrix.norm_kronOuterVec, he₀, he₂, Matrix.choiBiquadForm_def]
    simp [e₀, e₂, EuclideanSpace.single]
  have hval_e₀e₀ : biquadObj choiOmega choiTensor e₀ e₀ = 2 := by
    rw [choi_biquadObj_eq, Matrix.norm_kronOuterVec, he₀, Matrix.choiBiquadForm_def]
    simp [e₀, EuclideanSpace.single]
    norm_num
  have hge1 : ∀ a b, (a, b) ∈ unitSphereProd 3 3 → 1 ≤ biquadObj choiOmega choiTensor a b := by
    intro a b hab
    obtain ⟨ha, hb⟩ := mem_unitSphereProd_iff.mp hab
    rw [choi_biquadObj_eq, Matrix.norm_kronOuterVec, ha, hb, one_mul, one_pow]
    linarith [Matrix.choiBiquadForm_nonneg a b]
  have hmin : IsBiquadMinimizer choiOmega choiTensor e₀ e₂ :=
    isBiquadMinimizer_iff.mpr
      ⟨mem_unitSphereProd_iff.mpr ⟨he₀, he₂⟩, fun a b hab ↦ hval_e₀e₂.symm ▸ hge1 a b hab⟩
  have hopt : biquadOptVal choiOmega choiTensor = 1 :=
    (isBiquadMinimizer_iff_biquadOptVal_eq.mp hmin).2.symm.trans hval_e₀e₂
  have hcoeff : biquadObjCoeff choiOmega choiTensor - (1 : ℝ) • Matrix.biquadTraceVec 3 3 =
      Matrix.choiBiquadCoeff := by
    refine sub_eq_zero.mp (Matrix.eq_zero_of_forall_biquadFormEval_eq_zero fun a b ↦ ?_)
    rw [Matrix.biquadFormEval_sub_left, Matrix.biquadFormEval_sub_left,
      Matrix.biquadFormEval_smul_left, biquadFormEval_biquadObjCoeff,
      Matrix.biquadFormEval_biquadTraceVec, Matrix.biquadFormEval_choiBiquadCoeff,
      choi_biquadObj_eq]
    ring
  have hnot_sos : biquadObjCoeff choiOmega choiTensor - (1 : ℝ) • Matrix.biquadTraceVec 3 3 ∉
      Matrix.biquadSosCone 3 3 := by
    rw [hcoeff]; exact Matrix.choiBiquadCoeff_not_mem_biquadSosCone
  have hgap := Matrix.biquadSosOptVal_lt_of_not_mem_biquadSosCone
    (by norm_num : 0 < 3) (by norm_num : 0 < 3) he₀ he₂
    (by rw [biquadFormEval_biquadObjCoeff, hval_e₀e₂]) hnot_sos
  have hns : IsNonsingularPair choiOmega e₀ e₀ := by
    refine ⟨fun h ↦ by simp [h] at he₀, fun h ↦ by simp [h] at he₀, fun k ↦ ?_⟩
    exact ⟨(0, 0), mem_slicePairs_iff.mpr (by fin_cases k <;> decide),
      by simp [e₀, EuclideanSpace.single]⟩
  have hsp (k : Fin 7) : sliceProdNormSq choiOmega k e₀ e₀ = 1 := by
    rw [sliceProdNormSq_def]
    fin_cases k <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 7) = 0 from rfl, choi_slicePairs_zero]
      simp [e₀, EuclideanSpace.single]
    · rw [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, choi_slicePairs_one]
      simp [e₀, EuclideanSpace.single]
    · rw [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, choi_slicePairs_two]
      simp [e₀, EuclideanSpace.single]
    · rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, choi_slicePairs_three]
      simp [e₀, EuclideanSpace.single]
    · rw [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, choi_slicePairs_four]
      simp [e₀, EuclideanSpace.single]
    · rw [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, choi_slicePairs_five]
      simp [e₀, EuclideanSpace.single]
    · rw [show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, choi_slicePairs_six]
      simp [e₀, EuclideanSpace.single]
  have hc : leastSquaresC choiOmega choiTensor e₀ e₀ = choiRetrievedC := by
    ext k; rw [leastSquaresC_apply, hsp k, div_one]
    fin_cases k <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 7) = 0 from rfl, choi_slicePairs_zero]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
    · rw [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, choi_slicePairs_one]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
    · rw [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, choi_slicePairs_two]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
    · rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, choi_slicePairs_three]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
    · rw [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, choi_slicePairs_four]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
    · rw [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, choi_slicePairs_five]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
    · rw [show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, choi_slicePairs_six]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
  have herr_abs : absCompletionError choiOmega choiTensor e₀ e₀ choiRetrievedC = √2 := by
    rw [absCompletionError_def, tensorNormOn_def]
    have hsum : ∑ t ∈ choiOmega, ((choiTensor - rankOneTensor e₀ e₀ choiRetrievedC).ofLp t) ^ 2 =
        2 := by
      rw [choiOmega]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      simp [choiTensor, choiRetrievedC, e₀, EuclideanSpace.single]
      norm_num
    rw [hsum]
  have herr_rel : relCompletionError choiOmega choiTensor e₀ e₀ choiRetrievedC = √2 / √15 := by
    rw [relCompletionError_def, herr_abs, tensorNormOn_def]
    have hsum : ∑ t ∈ choiOmega, (choiTensor.ofLp t) ^ 2 = 15 := by
      rw [choiOmega]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      simp [choiTensor]
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [show (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 +
        0 ^ 2 + 0 ^ 2 + 0 ^ 2 + √3 ^ 2 + √3 ^ 2 + √3 ^ 2 = 6 + 3 * √3 ^ 2 by ring]
    rw [hsum]
  exact ⟨choi_biquadObj_eq, ⟨hmin, hopt, hval_e₀e₀⟩, ⟨hcoeff, hnot_sos⟩, hgap,
    ⟨hns, hc, herr_abs, herr_rel⟩⟩

end Example55

/-! ### 4. Intended-Domain Joint Satisfiability Witness for Theorems 3.1 & 3.4 -/

section JointSatisfiabilityWitness

/-- Full `2 × 2 × 2` observation set `Ω = Finset.univ` for the joint satisfiability witness. -/
def jointWitnessOmega : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ

/-- Non-degenerate unit vector `â = (1/√2, 1/√2) ∈ ℝ²` for the joint satisfiability witness. -/
noncomputable def jointWitnessA : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / √2, 1 / √2]

/-- Non-degenerate unit vector `b̂ = (1/√2, 1/√2) ∈ ℝ²` for the joint satisfiability witness. -/
noncomputable def jointWitnessB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / √2, 1 / √2]

/-- Nonzero slice-weight vector `ĉ = (1, 1) ∈ ℝ²` for the joint satisfiability witness. -/
noncomputable def jointWitnessC : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private theorem norm_jointWitnessA : ‖jointWitnessA‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [jointWitnessA, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
  linarith

private theorem norm_jointWitnessB : ‖jointWitnessB‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [jointWitnessB, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
  linarith

private theorem jointWitness_isUniqueCommonZero :
    IsUniqueCommonZeroPhiOnSphere jointWitnessOmega
      (rankOneTensor jointWitnessA jointWitnessB jointWitnessC) jointWitnessA jointWitnessB := by
  rw [isUniqueCommonZeroPhiOnSphere_iff]
  intro a b hab hzero
  rw [isCommonZeroPhi_iff] at hzero
  obtain ⟨ha, hb⟩ := mem_unitSphereProd_iff.mp hab
  have h2 : √2 ≠ 0 := by positivity
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h01_0 : phiVal (rankOneTensor jointWitnessA jointWitnessB jointWitnessC)
      (0, 0) (1, 0) 0 a b = 0 :=
    hzero 0 (0, 0) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
      (1, 0) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
  have h01_1 : phiVal (rankOneTensor jointWitnessA jointWitnessB jointWitnessC)
      (0, 1) (1, 1) 0 a b = 0 :=
    hzero 0 (0, 1) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
      (1, 1) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
  have h02_0 : phiVal (rankOneTensor jointWitnessA jointWitnessB jointWitnessC)
      (0, 0) (0, 1) 0 a b = 0 :=
    hzero 0 (0, 0) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
      (0, 1) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
  have h02_1 : phiVal (rankOneTensor jointWitnessA jointWitnessB jointWitnessC)
      (1, 0) (1, 1) 0 a b = 0 :=
    hzero 0 (1, 0) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
      (1, 1) (mem_slicePairs_iff.mpr (Finset.mem_univ _))
  simp only [phiVal_def, rankOneTensor_apply, jointWitnessA, jointWitnessB, jointWitnessC,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01_0 h01_1 h02_0 h02_1
  have hc : (1 / √2) * (1 / √2) * (1 : ℝ) ≠ 0 := by positivity
  have ha_mul_b0 : (a.ofLp 1 - a.ofLp 0) * b.ofLp 0 = 0 := by
    apply mul_left_cancel₀ hc; linear_combination h01_0
  have ha_mul_b1 : (a.ofLp 1 - a.ofLp 0) * b.ofLp 1 = 0 := by
    apply mul_left_cancel₀ hc; linear_combination h01_1
  have hb_mul_a0 : (b.ofLp 1 - b.ofLp 0) * a.ofLp 0 = 0 := by
    apply mul_left_cancel₀ hc; linear_combination h02_0
  have hb_mul_a1 : (b.ofLp 1 - b.ofLp 0) * a.ofLp 1 = 0 := by
    apply mul_left_cancel₀ hc; linear_combination h02_1
  have ha_sq : a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ha
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
    exact h
  have hb_sq : b.ofLp 0 ^ 2 + b.ofLp 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hb
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
    exact h
  have ha01 : a.ofLp 0 = a.ofLp 1 := by
    rcases mul_eq_zero.mp ha_mul_b0 with h | hb0
    · exact (sub_eq_zero.mp h).symm
    · rcases mul_eq_zero.mp ha_mul_b1 with h | hb1
      · exact (sub_eq_zero.mp h).symm
      · exfalso; rw [hb0, hb1] at hb_sq; norm_num at hb_sq
  have hb01 : b.ofLp 0 = b.ofLp 1 := by
    rcases mul_eq_zero.mp hb_mul_a0 with h | ha0
    · exact (sub_eq_zero.mp h).symm
    · rcases mul_eq_zero.mp hb_mul_a1 with h | ha1
      · exact (sub_eq_zero.mp h).symm
      · exfalso; rw [ha0, ha1] at ha_sq; norm_num at ha_sq
  have ha_pm : a = jointWitnessA ∨ a = -jointWitnessA := by
    have hsq : a.ofLp 0 ^ 2 = (1 / √2) ^ 2 := by
      have : 2 * a.ofLp 0 ^ 2 = 1 := by linarith [show a.ofLp 1 ^ 2 = a.ofLp 0 ^ 2 by rw [ha01]]
      have : (1 / √2) ^ 2 = 1 / 2 := by field_simp; linarith
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left; ext i; fin_cases i <;> simp [jointWitnessA, h, ← ha01]
    · right; ext i; fin_cases i <;> simp [jointWitnessA, h, ← ha01]
  have hb_pm : b = jointWitnessB ∨ b = -jointWitnessB := by
    have hsq : b.ofLp 0 ^ 2 = (1 / √2) ^ 2 := by
      have : 2 * b.ofLp 0 ^ 2 = 1 := by linarith [show b.ofLp 1 ^ 2 = b.ofLp 0 ^ 2 by rw [hb01]]
      have : (1 / √2) ^ 2 = 1 / 2 := by field_simp; linarith
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left; ext j; fin_cases j <;> simp [jointWitnessB, h, ← hb01]
    · right; ext j; fin_cases j <;> simp [jointWitnessB, h, ← hb01]
  rcases ha_pm with rfl | rfl <;> rcases hb_pm with rfl | rfl <;> simp [fourSignOrbit_iff]

private theorem jointWitness_hasFullRankZ :
    HasFullRankZ jointWitnessOmega jointWitnessA jointWitnessB jointWitnessC := by
  rw [hasFullRankZ_iff]
  intro u v hz hu hv
  have h2 : √2 ≠ 0 := by positivity
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, jointWitnessA,
    jointWitnessB, Matrix.cons_val_zero, Matrix.cons_val_one] at hu hv
  have hu01 : u.ofLp 0 + u.ofLp 1 = 0 := by
    apply mul_left_cancel₀ (inv_ne_zero h2); linear_combination hu
  have hv01 : v.ofLp 0 + v.ofLp 1 = 0 := by
    apply mul_left_cancel₀ (inv_ne_zero h2); linear_combination hv
  have hz1 := hz 0 ((0, 0), (1, 0))
    (mem_sliceOrderedPairs_iff.mpr ⟨mem_slicePairs_iff.mpr (Finset.mem_univ _),
      mem_slicePairs_iff.mpr (Finset.mem_univ _), by decide⟩)
  have hz2 := hz 0 ((0, 0), (0, 1))
    (mem_sliceOrderedPairs_iff.mpr ⟨mem_slicePairs_iff.mpr (Finset.mem_univ _),
      mem_slicePairs_iff.mpr (Finset.mem_univ _), by decide⟩)
  rw [inner_zVec_sumElim] at hz1 hz2
  simp only [jointWitnessA, jointWitnessB, jointWitnessC, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hz1 hz2
  have hc : √2 * (1 : ℝ) * ((1 / √2) * (1 / √2) * (1 / √2)) ≠ 0 := by positivity
  have hu_diff : u.ofLp 1 - u.ofLp 0 = 0 := by
    apply mul_left_cancel₀ hc; linear_combination hz1
  have hv_diff : v.ofLp 1 - v.ofLp 0 = 0 := by
    apply mul_left_cancel₀ hc; linear_combination hz2
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp <;> linarith
  · ext j; fin_cases j <;> simp <;> linarith

/-- Intended-domain joint satisfiability witness for Theorems 3.1 and 3.4: there exist
dimensions `n₁ = n₂ = n₃ = 2`, an observed index set `Ω`, and unit factors `(â, b̂)` with nonzero
slice weights `ĉ` satisfying `‖â‖ = 1`, `‖b̂‖ = 1`, `HasFullRankZ Ω â b̂ ĉ`,
`IsUniqueCommonZeroPhiOnSphere Ω (rankOneTensor â b̂ ĉ) â b̂`, `IsNonsingularPair Ω â b̂`, and
`∀ k, ĉ_k ≠ 0` simultaneously. -/
theorem exists_joint_satisfiability_witness_theorems :
    ∃ (n₁ n₂ n₃ : ℕ) (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
      (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
      (cHat : EuclideanSpace ℝ (Fin n₃)),
      ‖aHat‖ = 1 ∧
      ‖bHat‖ = 1 ∧
      HasFullRankZ Ω aHat bHat cHat ∧
      IsUniqueCommonZeroPhiOnSphere Ω (rankOneTensor aHat bHat cHat) aHat bHat ∧
      IsNonsingularPair Ω aHat bHat ∧
      ∀ k : Fin n₃, cHat.ofLp k ≠ 0 := by
  refine ⟨2, 2, 2, jointWitnessOmega, jointWitnessA, jointWitnessB, jointWitnessC,
    norm_jointWitnessA, norm_jointWitnessB, jointWitness_hasFullRankZ,
    jointWitness_isUniqueCommonZero, ?_, fun k ↦ by fin_cases k <;> simp [jointWitnessC]⟩
  refine ⟨fun h ↦ by have := norm_jointWitnessA; simp [h] at this,
    fun h ↦ by have := norm_jointWitnessB; simp [h] at this,
    fun k ↦ ⟨(0, 0), mem_slicePairs_iff.mpr (Finset.mem_univ _), ?_⟩⟩
  simp only [jointWitnessA, jointWitnessB, Matrix.cons_val_zero]
  positivity

end JointSatisfiabilityWitness

end Papers.arxiv_2504_00398
