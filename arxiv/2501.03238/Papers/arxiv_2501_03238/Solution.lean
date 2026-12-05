module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Otero, "A Probability Puzzle",
   arXiv:2501.03238 (v1), https://arxiv.org/abs/2501.03238v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_03238.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Conditional Probability Solution to the Urn Puzzle

This module formalizes the summation identities and main conditional probability computation of
Daniel Otero (`arXiv:2501.03238v1`, Section 2): using the triangular and square pyramidal number
formulas, it evaluates `P(r₁ ∩ r₂) = 1 / 3` and `P(r₁) = 1 / 2`, deduces `P(r₂ | r₁) = 2 / 3`
and `P(g₂ | r₁) = 1 / 3`, and concludes `P(g₂ | r₁) < P(r₂ | r₁)`.

## Main declarations

* `sum_id_Icc`, `sum_sq_Icc`: triangular and square pyramidal summation formulas over
  `{1, …, n}`.
* `urnMeasure_eventR1_inter_eventR2`, `urnMeasure_eventR1`: unconditional probabilities
  `P(r₁ ∩ r₂) = 1 / 3` and `P(r₁) = 1 / 2`.
* `cond_eventR2_given_eventR1_ratio`: rational evaluation `(1 / 99) * ((∑_{r=2}^{100} r² -
  ∑_{r=2}^{100} r) / ∑_{r=1}^{100} r) = 2 / 3`.
* `cond_eventR2_given_eventR1_eq_div`: conditional probability identity
  `P(r₂ | r₁) = P(r₁ ∩ r₂) / P(r₁)`.
* `cond_eventR2_given_eventR1`, `cond_eventG2_given_eventR1`: conditional probabilities
  `P(r₂ | r₁) = 2 / 3` and `P(g₂ | r₁) = 1 / 3`.
* `cond_eventG2_lt_cond_eventR2`: strict inequality `P(g₂ | r₁) < P(r₂ | r₁)` resolving the
  puzzle.

## Source correspondence

* `main.tex`, Section 2 (lines 94–121).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03238

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Triangular number summation identity: `∑_{i=1}^n i = n (n + 1) / 2`. -/
theorem sum_id_Icc (n : ℕ) :
    (∑ i ∈ Finset.Icc (1 : ℕ) n, (i : ℚ)) = (n : ℚ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (k + 1) = insert (k + 1) (Finset.Icc (1 : ℕ) k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc (1 : ℕ) k := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-- Square pyramidal number summation identity: `∑_{i=1}^n i² = n (n + 1) (2 n + 1) / 6`. -/
theorem sum_sq_Icc (n : ℕ) :
    (∑ i ∈ Finset.Icc (1 : ℕ) n, (i : ℚ) ^ 2) = (n : ℚ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (k + 1) = insert (k + 1) (Finset.Icc (1 : ℕ) k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc (1 : ℕ) k := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-- Evaluation `∑_{r=1}^{100} r = 100 * 101 / 2`. -/
theorem sum_id_Icc_100 :
    (∑ r ∈ Finset.Icc (1 : ℕ) 100, (r : ℚ)) = 100 * 101 / 2 := by
  rw [sum_id_Icc 100]
  norm_num

/-- Evaluation `∑_{r=1}^{100} r² = 100 * 101 * 201 / 6`. -/
theorem sum_sq_Icc_100 :
    (∑ r ∈ Finset.Icc (1 : ℕ) 100, (r : ℚ) ^ 2) = 100 * 101 * 201 / 6 := by
  rw [sum_sq_Icc 100]
  norm_num

/-- Evaluation `∑_{r=2}^{100} r = 100 * 101 / 2 - 1`. -/
theorem sum_id_Icc_2_100 :
    (∑ r ∈ Finset.Icc (2 : ℕ) 100, (r : ℚ)) = 100 * 101 / 2 - 1 := by
  have hsplit : Finset.Icc (1 : ℕ) 100 = insert 1 (Finset.Icc (2 : ℕ) 100) := by decide
  have h1 := sum_id_Icc_100
  rw [hsplit, Finset.sum_insert (by decide)] at h1
  push_cast at h1
  linarith

/-- Evaluation `∑_{r=2}^{100} r² = 100 * 101 * 201 / 6 - 1`. -/
theorem sum_sq_Icc_2_100 :
    (∑ r ∈ Finset.Icc (2 : ℕ) 100, (r : ℚ) ^ 2) = 100 * 101 * 201 / 6 - 1 := by
  have hsplit : Finset.Icc (1 : ℕ) 100 = insert 1 (Finset.Icc (2 : ℕ) 100) := by decide
  have h1 := sum_sq_Icc_100
  rw [hsplit, Finset.sum_insert (by decide)] at h1
  push_cast at h1
  linarith

/-- Rational ratio step from the derivation:
`(1 / 99) * ((∑_{r=2}^{100} r² - ∑_{r=2}^{100} r) / ∑_{r=1}^{100} r) = 2 / 3`. -/
theorem cond_eventR2_given_eventR1_ratio :
    (1 / 99 : ℚ) *
      (((∑ r ∈ Finset.Icc (2 : ℕ) 100, (r : ℚ) ^ 2) - (∑ r ∈ Finset.Icc (2 : ℕ) 100, (r : ℚ))) /
        (∑ r ∈ Finset.Icc (1 : ℕ) 100, (r : ℚ))) = 2 / 3 := by
  rw [sum_sq_Icc_2_100, sum_id_Icc_2_100, sum_id_Icc_100]
  norm_num

private lemma rat_to_nnreal_eq {q : ℚ} {x : ℝ≥0} (hx : (x : ℝ) = (q : ℝ)) :
    (x : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
  rw [← hx, ENNReal.ofReal_coe_nnreal]

private lemma coe_nnreal_div (a b : ℝ≥0) (hb : b ≠ 0) :
    (((a / b : ℝ≥0) : ℝ≥0∞)) = (a : ℝ≥0∞) / (b : ℝ≥0∞) :=
  ENNReal.coe_div hb

/-- Unconditional probability `P(r₁ ∩ r₂) = 1 / 3` that both drawn balls are red. -/
theorem urnMeasure_eventR1_inter_eventR2 :
    urnMeasure (eventR1 ∩ eventR2) = (3 : ℝ≥0∞)⁻¹ := by
  rw [urnMeasure_eventR1_inter_eventR2_total]
  have hterm :
      (∑ r ∈ Finset.Icc (2 : ℕ) 100,
        urnMeasure[eventR1 ∩ eventR2 | eventReq (Fin.ofNat 101 r)] *
          urnMeasure (eventReq (Fin.ofNat 101 r))) =
      ((∑ r ∈ Finset.Icc (2 : ℕ) 100,
          (((r : ℝ≥0) / 100) * (((r - 1 : ℕ) : ℝ≥0) / 99) * (101 : ℝ≥0)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_Icc] at hr
    rw [cond_eventR1_inter_eventR2_given_eventReq, urnMeasure_eventReq]
    have hval : (Fin.ofNat 101 r).val = r := Nat.mod_eq_of_lt (by omega)
    rw [hval, ← ENNReal.coe_mul]
    push_cast
    rfl
  rw [hterm]
  have hreal :
      ((∑ r ∈ Finset.Icc (2 : ℕ) 100,
          (((r : ℝ≥0) / 100) * (((r - 1 : ℕ) : ℝ≥0) / 99) * (101 : ℝ≥0)⁻¹) : ℝ≥0) : ℝ) =
        ((1 / 3 : ℚ) : ℝ) := by
    have hq :
        (∑ r ∈ Finset.Icc (2 : ℕ) 100,
          ((r : ℚ) / 100) * (((r - 1 : ℕ) : ℚ) / 99) * (101 : ℚ)⁻¹) = 1 / 3 := by
      have hsub :
          (∑ r ∈ Finset.Icc (2 : ℕ) 100,
            ((r : ℚ) / 100) * (((r - 1 : ℕ) : ℚ) / 99) * (101 : ℚ)⁻¹) =
          ((∑ r ∈ Finset.Icc (2 : ℕ) 100, (r : ℚ) ^ 2) -
              (∑ r ∈ Finset.Icc (2 : ℕ) 100, (r : ℚ))) /
            (100 * 99 * 101) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Finset.mem_Icc] at hr
        have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
        rw [hcast]
        ring
      rw [hsub, sum_sq_Icc_2_100, sum_id_Icc_2_100]
      norm_num
    have hq_real := congrArg (fun q : ℚ ↦ (q : ℝ)) hq
    rw [← hq_real]
    simp only [NNReal.coe_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_Icc] at hr
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    rw [NNReal.coe_sub (by exact_mod_cast (by omega : 1 ≤ r))]
    push_cast
    rfl
  rw [rat_to_nnreal_eq hreal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- Unconditional probability `P(r₁) = 1 / 2` that the first drawn ball is red. -/
theorem urnMeasure_eventR1 :
    urnMeasure eventR1 = (2 : ℝ≥0∞)⁻¹ := by
  rw [urnMeasure_eventR1_total]
  have hterm :
      (∑ r ∈ Finset.Icc (1 : ℕ) 100,
        urnMeasure[eventR1 | eventReq (Fin.ofNat 101 r)] *
          urnMeasure (eventReq (Fin.ofNat 101 r))) =
      ((∑ r ∈ Finset.Icc (1 : ℕ) 100,
          (((r : ℝ≥0) / 100) * (101 : ℝ≥0)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_Icc] at hr
    rw [cond_eventR1_given_eventReq, urnMeasure_eventReq]
    have hval : (Fin.ofNat 101 r).val = r := Nat.mod_eq_of_lt (by omega)
    rw [hval, ← ENNReal.coe_mul]
  rw [hterm]
  have hreal :
      ((∑ r ∈ Finset.Icc (1 : ℕ) 100,
          (((r : ℝ≥0) / 100) * (101 : ℝ≥0)⁻¹) : ℝ≥0) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by
    have hq :
        (∑ r ∈ Finset.Icc (1 : ℕ) 100, ((r : ℚ) / 100) * (101 : ℚ)⁻¹) = 1 / 2 := by
      have hfac :
          (∑ r ∈ Finset.Icc (1 : ℕ) 100, ((r : ℚ) / 100) * (101 : ℚ)⁻¹) =
          (∑ r ∈ Finset.Icc (1 : ℕ) 100, (r : ℚ)) / (100 * 101) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [hfac, sum_id_Icc_100]
      norm_num
    have hcast : ((1 / 2 : ℚ) : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
    have hq_real := congrArg (fun q : ℚ ↦ (q : ℝ)) hq
    rw [hcast]
    push_cast at hq_real ⊢
    exact hq_real
  rw [rat_to_nnreal_eq hreal, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- Conditional probability definition `P(r₂ | r₁) = P(r₁ ∩ r₂) / P(r₁)`. -/
theorem cond_eventR2_given_eventR1_eq_div :
    urnMeasure[eventR2 | eventR1] =
      (urnMeasure eventR1)⁻¹ * urnMeasure (eventR1 ∩ eventR2) :=
  ProbabilityTheory.cond_apply measurableSet_eventR1 urnMeasure eventR2

/-- Main result: given that the first ball drawn is red, the conditional probability that the
second ball drawn is also red is `P(r₂ | r₁) = 2 / 3`. -/
theorem cond_eventR2_given_eventR1 :
    urnMeasure[eventR2 | eventR1] = 2 / 3 := by
  rw [cond_eventR2_given_eventR1_eq_div, urnMeasure_eventR1, urnMeasure_eventR1_inter_eventR2,
    inv_inv, div_eq_mul_inv]

/-- Real-valued version of the main result: `(P(r₂ | r₁)).toReal = 2 / 3`. -/
theorem cond_eventR2_given_eventR1_toReal :
    (urnMeasure[eventR2 | eventR1]).toReal = 2 / 3 := by
  rw [cond_eventR2_given_eventR1]
  norm_num

/-- Given that the first ball drawn is red, the conditional probability that the second ball drawn
is green is `P(g₂ | r₁) = 1 / 3`. -/
theorem cond_eventG2_given_eventR1 :
    urnMeasure[eventG2 | eventR1] = (3 : ℝ≥0∞)⁻¹ := by
  have hne : urnMeasure eventR1 ≠ 0 := by
    rw [urnMeasure_eventR1]
    norm_num
  have hprob : IsProbabilityMeasure urnMeasure[|eventR1] :=
    ProbabilityTheory.cond_isProbabilityMeasure hne
  have hcompl : urnMeasure[eventG2 | eventR1] = 1 - urnMeasure[eventR2 | eventR1] := by
    rw [eventG2_eq_compl]
    exact prob_compl_eq_one_sub measurableSet_eventR2
  rw [hcompl, cond_eventR2_given_eventR1]
  have h23 : (2 : ℝ≥0∞) / 3 = (((2 / 3 : ℝ≥0) : ℝ≥0∞)) :=
    (coe_nnreal_div 2 3 (by norm_num)).symm
  have h3 : (3 : ℝ≥0∞)⁻¹ = (((3 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (by norm_num)).symm
  rw [← ENNReal.coe_one, h23, h3, ← ENNReal.coe_sub]
  refine ENNReal.coe_inj.mpr ?_
  apply NNReal.coe_injective
  rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
  push_cast
  norm_num

/-- Real-valued version of the complementary conditional probability:
`(P(g₂ | r₁)).toReal = 1 / 3`. -/
theorem cond_eventG2_given_eventR1_toReal :
    (urnMeasure[eventG2 | eventR1]).toReal = 1 / 3 := by
  rw [cond_eventG2_given_eventR1]
  norm_num

/-- Final answer to the puzzle: given that the first ball drawn is red, drawing a red ball on the
second draw is strictly more likely than drawing a green ball (`P(g₂ | r₁) < P(r₂ | r₁)`). -/
theorem cond_eventG2_lt_cond_eventR2 :
    urnMeasure[eventG2 | eventR1] < urnMeasure[eventR2 | eventR1] := by
  rw [cond_eventG2_given_eventR1, cond_eventR2_given_eventR1]
  have h3 : (3 : ℝ≥0∞)⁻¹ = (((3 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv (by norm_num)).symm
  have h23 : (2 : ℝ≥0∞) / 3 = (((2 / 3 : ℝ≥0) : ℝ≥0∞)) :=
    (coe_nnreal_div 2 3 (by norm_num)).symm
  rw [h3, h23]
  exact ENNReal.coe_lt_coe.mpr (by norm_num)

/-- Real-valued version of the comparison: `(P(g₂ | r₁)).toReal < (P(r₂ | r₁)).toReal`. -/
theorem cond_eventG2_lt_cond_eventR2_toReal :
    (urnMeasure[eventG2 | eventR1]).toReal < (urnMeasure[eventR2 | eventR1]).toReal := by
  rw [cond_eventG2_given_eventR1_toReal, cond_eventR2_given_eventR1_toReal]
  norm_num

end Papers.arxiv_2501_03238

end
