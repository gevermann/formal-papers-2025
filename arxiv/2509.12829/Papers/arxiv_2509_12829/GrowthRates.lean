module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Additional Constructions of
   Sequences of Alternating Sum and Difference Dominated Sets", arXiv:2509.12829 (v1),
   https://arxiv.org/abs/2509.12829v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12829.MethodOne
public import Papers.arxiv_2509_12829.MethodTwo
public import Papers.arxiv_2509_12829.MethodThree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth Rates, Limiting Densities, and Minimal-Method Comparison

This module formalizes under standard Lean axioms the diameter, rational density, and benchmark
table identities of Non-Filling-In Method 3 together with the cross-method growth-rate comparison of
Section 3 from Herrmann, Hill, Phillips, Flores, Miller, and Senger, *Additional Constructions of
Sequences of Alternating Sum and Difference Dominated Sets* (`arXiv:2509.12829v1`).

1. **Method 3 diameters, period-2 MSTD diameter increments, rational densities, and table**:
   exact diameters `10k + 56`, `10k + 60`, `10k + 64`, `10k + 65` for `A_{4k+1}, …, A_{4k+4}`,
   consecutive-MSTD diameter increments alternating between `8` and `2` (two-step sum `10`, average
   `5`), rational density identities around `2 / 5`, verification of all nine rows `A₁, …, A₉` of
   the Method 3 sequence table, and MSTD verification of the 9-element set
   `{0, 1, 2, 4, 5, 9, 12, 13, 14}` noted in the closing remark of Subsection 2.3.
2. **Method 1 consecutive-MSTD growth, modulus minimality on Conway's set, and limiting density**:
   consecutive-MSTD cardinality increment `#A₁` and diameter increment `n` for `methodOneSeq`,
   proof that `n = 15` and `n = 16` fail the fringe inequality on `conwaySet` (so `n = 17` is the
   minimal valid Method 1 modulus above `max conwaySet = 14`), and exact rational density residual
   around `8 / 17`.
3. **Cross-method minimal growth comparison**:
   unified verification of the initial cardinalities, initial diameters, consecutive-MSTD
   cardinality growth rates (`8`, `2`, `2`), and consecutive-MSTD diameter growth rates (`17`, `8`,
   and two-step `10` / average `5`) across Methods 1, 2, and 3.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_12829`:

* `setDiameter_methodThreeSeq_four_mul_add_one`, `setDiameter_methodThreeSeq_four_mul_add_two`,
  `setDiameter_methodThreeSeq_four_mul_add_three`, `setDiameter_methodThreeSeq_four_mul_add_four`,
  `setDiameter_methodThreeSeq_mstd_step_even`, `setDiameter_methodThreeSeq_mstd_step_odd`,
  `setDiameter_methodThreeSeq_mstd_two_step`, `setDensity_methodThreeSeq_period`,
  `methodThree_table_values`, `remarkNineElemSet`, `remarkNineElemSet_eq_nathansonSet`,
  `remarkNineElemSet_stats`: Method 3 diameters, densities, 9-row table, and remark MSTD set.
* `card_methodOneSeq_mstd_step`, `setDiameter_methodOneSeq_mstd_step`,
  `conway_methodOne_modulus_15_16_invalid`, `conway_methodOne_minimal_modulus_17`,
  `setDensity_conway_methodOne_odd_sub_limit`: Method 1 consecutive-MSTD growth, minimal modulus
  `17` for `conwaySet`, and `8 / 17` limiting density formula.
* `minimal_method_growth_summary`: unified comparison of the minimal-instance growth rates of
  Methods 1, 2, and 3.

## Source correspondence

Corresponds to `AdditionalConstructionsOfAlternatingSequences.tex`,
Subsection 2.1 (lines 336–340), Subsection 2.3 (lines 1208–1245), and Section 3 (lines 1335–1370):

* Subsection 2.1 limiting density `8 / 17` and linear MSTD growth (lines 336–340):
  `card_methodOneSeq_mstd_step`, `setDiameter_methodOneSeq_mstd_step`,
  `setDensity_conway_methodOne_odd_sub_limit`.
* Subsection 2.3 Table `\label{NFM3.1Table}` and diameter/density analysis (lines 1208–1234):
  `setDiameter_methodThreeSeq_four_mul_add_one`, `setDiameter_methodThreeSeq_four_mul_add_two`,
  `setDiameter_methodThreeSeq_four_mul_add_three`, `setDiameter_methodThreeSeq_four_mul_add_four`,
  `setDiameter_methodThreeSeq_mstd_step_even`, `setDiameter_methodThreeSeq_mstd_step_odd`,
  `setDiameter_methodThreeSeq_mstd_two_step`, `setDensity_methodThreeSeq_period`,
  `methodThree_table_values`.
* Subsection 2.3 closing remark on `{0, 1, 2, 4, 5, 9, 12, 13, 14}` (lines 1243–1245):
  `remarkNineElemSet`, `remarkNineElemSet_eq_nathansonSet`, `remarkNineElemSet_stats`.
* Section 3 (`Growth Rates`, Table `\label{tab:method1}`, lines 1335–1370):
  `conway_methodOne_modulus_15_16_invalid`, `conway_methodOne_minimal_modulus_17`,
  `minimal_method_growth_summary`.

## Formalization Notes

* In Section 3, Table `\label{tab:method1}` (`arXiv:2509.12829v1`, line 1358, row `Method 2`), the
  columns `|A₁|` and `A₁ Diam.` list `8` and `14`, which are the cardinality and diameter of the
  input Nathanson MSTD set `A = conwaySet = nathansonSet 4 1 3` to which Method 2 is applied,
  whereas the initial set `A₁ = A ∪ {-1, 15} = methodTwoSeq 4 1 3 1` of the generated alternating
  chain has cardinality `10` and diameter `16` (as recorded in Table `\label{NFIM3Tabler}`, line
  909, and explained in the remark at lines 924–927). Both pairs `(8, 14)` for `conwaySet` and
  `(10, 16)` for `methodTwoSeq 4 1 3 1` are recorded in `minimal_method_growth_summary`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2509_12829

/-! ### Method 3 Diameters, Densities, Benchmark Table, and Closing Remark -/

private lemma setDiameter_congr {A B : Finset ℤ} (hAB : A = B) (hA : A.Nonempty)
    (hB : B.Nonempty) : setDiameter A hA = setDiameter B hB := by
  subst hAB
  rfl

/-- Exact diameter `10k + 56` of `methodThreeSeq (4 * k + 1)`. -/
theorem setDiameter_methodThreeSeq_four_mul_add_one (k : ℕ)
    (h : (methodThreeSeq (4 * k + 1)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDiameter (methodThreeSeq (4 * k + 1)) h = 10 * (k : ℤ) + 56 := by
  obtain ⟨hmin, hmax⟩ := min_max_methodThreeSeq_four_mul_add_one k h
  rw [setDiameter_def, hmax, hmin]
  ring

/-- Exact diameter `10k + 60` of `methodThreeSeq (4 * k + 2)`. -/
theorem setDiameter_methodThreeSeq_four_mul_add_two (k : ℕ)
    (h : (methodThreeSeq (4 * k + 2)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDiameter (methodThreeSeq (4 * k + 2)) h = 10 * (k : ℤ) + 60 := by
  obtain ⟨hmin, hmax⟩ := min_max_methodThreeSeq_four_mul_add_two k h
  rw [setDiameter_def, hmax, hmin]
  ring

/-- Exact diameter `10k + 64` of `methodThreeSeq (4 * k + 3)`. -/
theorem setDiameter_methodThreeSeq_four_mul_add_three (k : ℕ)
    (h : (methodThreeSeq (4 * k + 3)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDiameter (methodThreeSeq (4 * k + 3)) h = 10 * (k : ℤ) + 64 := by
  obtain ⟨hmin, hmax⟩ := min_max_methodThreeSeq_four_mul_add_three k h
  rw [setDiameter_def, hmax, hmin]
  ring

/-- Exact diameter `10k + 65` of `methodThreeSeq (4 * k + 4)`. -/
theorem setDiameter_methodThreeSeq_four_mul_add_four (k : ℕ)
    (h : (methodThreeSeq (4 * k + 4)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDiameter (methodThreeSeq (4 * k + 4)) h = 10 * (k : ℤ) + 65 := by
  obtain ⟨hmin, hmax⟩ := min_max_methodThreeSeq_four_mul_add_four k h
  rw [setDiameter_def, hmax, hmin]
  ring

/-- Between consecutive MSTD terms `A_{4k+1}` and `A_{4k+3}` in Method 3, the diameter grows by
`8`. -/
theorem setDiameter_methodThreeSeq_mstd_step_even (k : ℕ)
    (h₁ : (methodThreeSeq (4 * k + 1)).Nonempty := methodThreeSeq_nonempty (by omega))
    (h₃ : (methodThreeSeq (4 * k + 3)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDiameter (methodThreeSeq (4 * k + 3)) h₃ =
      setDiameter (methodThreeSeq (4 * k + 1)) h₁ + 8 := by
  rw [setDiameter_methodThreeSeq_four_mul_add_three, setDiameter_methodThreeSeq_four_mul_add_one]
  ring

/-- Between consecutive MSTD terms `A_{4k+3}` and `A_{4k+5}` in Method 3, the diameter grows by
`2`. -/
theorem setDiameter_methodThreeSeq_mstd_step_odd (k : ℕ)
    (h₃ : (methodThreeSeq (4 * k + 3)).Nonempty := methodThreeSeq_nonempty (by omega))
    (h₅ : (methodThreeSeq (4 * k + 5)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDiameter (methodThreeSeq (4 * k + 5)) h₅ =
      setDiameter (methodThreeSeq (4 * k + 3)) h₃ + 2 := by
  have hd5 : setDiameter (methodThreeSeq (4 * k + 5)) h₅ = 10 * (k : ℤ) + 66 := by
    rw [setDiameter_congr (congrArg methodThreeSeq (show 4 * k + 5 = 4 * (k + 1) + 1 by omega)) h₅
      (methodThreeSeq_nonempty (by omega)),
      setDiameter_methodThreeSeq_four_mul_add_one (k + 1), Nat.cast_add, Nat.cast_one]
    ring
  rw [hd5, setDiameter_methodThreeSeq_four_mul_add_three]
  ring

/-- Across any two consecutive MSTD steps (`A_{2r+1}` to `A_{2r+5}`) in Method 3, the diameter
grows by `10`, giving an average diameter growth rate of `5` per MSTD step. -/
theorem setDiameter_methodThreeSeq_mstd_two_step (r : ℕ)
    (h₁ : (methodThreeSeq (2 * r + 1)).Nonempty := methodThreeSeq_nonempty (by omega))
    (h₅ : (methodThreeSeq (2 * r + 5)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDiameter (methodThreeSeq (2 * r + 5)) h₅ =
      setDiameter (methodThreeSeq (2 * r + 1)) h₁ + 10 := by
  let k := r / 2
  rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
  · have hd1 : setDiameter (methodThreeSeq (2 * r + 1)) h₁ = 10 * (k : ℤ) + 56 := by
      rw [setDiameter_congr (congrArg methodThreeSeq (show 2 * r + 1 = 4 * k + 1 by omega)) h₁
        (methodThreeSeq_nonempty (by omega))]
      exact setDiameter_methodThreeSeq_four_mul_add_one k
    have hd5 : setDiameter (methodThreeSeq (2 * r + 5)) h₅ = 10 * (k : ℤ) + 66 := by
      rw [setDiameter_congr (congrArg methodThreeSeq (show 2 * r + 5 = 4 * (k + 1) + 1 by omega))
        h₅ (methodThreeSeq_nonempty (by omega)),
        setDiameter_methodThreeSeq_four_mul_add_one (k + 1), Nat.cast_add, Nat.cast_one]
      ring
    rw [hd5, hd1]
    ring
  · have hd1 : setDiameter (methodThreeSeq (2 * r + 1)) h₁ = 10 * (k : ℤ) + 64 := by
      rw [setDiameter_congr (congrArg methodThreeSeq (show 2 * r + 1 = 4 * k + 3 by omega)) h₁
        (methodThreeSeq_nonempty (by omega))]
      exact setDiameter_methodThreeSeq_four_mul_add_three k
    have hd5 : setDiameter (methodThreeSeq (2 * r + 5)) h₅ = 10 * (k : ℤ) + 74 := by
      rw [setDiameter_congr (congrArg methodThreeSeq (show 2 * r + 5 = 4 * (k + 1) + 3 by omega))
        h₅ (methodThreeSeq_nonempty (by omega)),
        setDiameter_methodThreeSeq_four_mul_add_three (k + 1), Nat.cast_add, Nat.cast_one]
      ring
    rw [hd5, hd1]
    ring

/-- Exact rational density identities for `A_{4k+1}`, `A_{4k+2}`, `A_{4k+3}`, and `A_{4k+4}` in
Method 3, quantifying convergence of MSTD densities to `2 / 5` and exact equality `2 / 5` on all
MDTS terms. -/
theorem setDensity_methodThreeSeq_period (k : ℕ)
    (h₁ : (methodThreeSeq (4 * k + 1)).Nonempty := methodThreeSeq_nonempty (by omega))
    (h₂ : (methodThreeSeq (4 * k + 2)).Nonempty := methodThreeSeq_nonempty (by omega))
    (h₃ : (methodThreeSeq (4 * k + 3)).Nonempty := methodThreeSeq_nonempty (by omega))
    (h₄ : (methodThreeSeq (4 * k + 4)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    setDensity (methodThreeSeq (4 * k + 1)) h₁ - 2 / 5 =
        3 / (5 * (10 * (k : ℚ) + 56)) ∧
      setDensity (methodThreeSeq (4 * k + 2)) h₂ = 2 / 5 ∧
      setDensity (methodThreeSeq (4 * k + 3)) h₃ - 2 / 5 =
        -3 / (5 * (10 * (k : ℚ) + 64)) ∧
      setDensity (methodThreeSeq (4 * k + 4)) h₄ = 2 / 5 := by
  have hk56 : (10 * (k : ℚ) + 56) ≠ 0 := by positivity
  have hk60 : (10 * (k : ℚ) + 60) ≠ 0 := by positivity
  have hk64 : (10 * (k : ℚ) + 64) ≠ 0 := by positivity
  have hk65 : (10 * (k : ℚ) + 65) ≠ 0 := by positivity
  rw [setDensity_def, setDensity_def, setDensity_def, setDensity_def,
    card_methodThreeSeq (by omega), card_methodThreeSeq (by omega),
    card_methodThreeSeq (by omega), card_methodThreeSeq (by omega),
    setDiameter_methodThreeSeq_four_mul_add_one, setDiameter_methodThreeSeq_four_mul_add_two,
    setDiameter_methodThreeSeq_four_mul_add_three, setDiameter_methodThreeSeq_four_mul_add_four]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Exact sumset cardinalities, difference-set cardinalities, set cardinalities, and integer
diameters for the first nine terms `A₁, …, A₉` of `methodThreeSeq`. -/
theorem methodThree_table_values :
    let row (i : ℕ) (h : (methodThreeSeq i).Nonempty) :=
      (#(methodThreeSeq i + methodThreeSeq i), #(methodThreeSeq i - methodThreeSeq i),
        #(methodThreeSeq i), setDiameter (methodThreeSeq i) h)
    row 1 (methodThreeSeq_nonempty (by omega)) = (98, 97, 23, 56) ∧
      row 2 (methodThreeSeq_nonempty (by omega)) = (102, 103, 24, 60) ∧
      row 3 (methodThreeSeq_nonempty (by omega)) = (106, 105, 25, 64) ∧
      row 4 (methodThreeSeq_nonempty (by omega)) = (110, 111, 26, 65) ∧
      row 5 (methodThreeSeq_nonempty (by omega)) = (114, 113, 27, 66) ∧
      row 6 (methodThreeSeq_nonempty (by omega)) = (118, 119, 28, 70) ∧
      row 7 (methodThreeSeq_nonempty (by omega)) = (122, 121, 29, 74) ∧
      row 8 (methodThreeSeq_nonempty (by omega)) = (126, 127, 30, 75) ∧
      row 9 (methodThreeSeq_nonempty (by omega)) = (130, 129, 31, 76) := by
  have mkOdd (r : ℕ) (hr : 1 ≤ r) {d : ℤ}
      (hd : setDiameter (methodThreeSeq (2 * r - 1))
        (methodThreeSeq_nonempty (by omega)) = d) :
      (#(methodThreeSeq (2 * r - 1) + methodThreeSeq (2 * r - 1)),
        #(methodThreeSeq (2 * r - 1) - methodThreeSeq (2 * r - 1)),
        #(methodThreeSeq (2 * r - 1)),
        setDiameter (methodThreeSeq (2 * r - 1)) (methodThreeSeq_nonempty (by omega))) =
        (4 * (2 * r - 1) + 94, 8 * r + 89, (2 * r - 1) + 22, d) := by
    rw [card_add_self_methodThreeSeq (by omega), card_sub_self_methodThreeSeq_two_mul_sub_one hr,
      card_methodThreeSeq (by omega), hd]
  have mkEven (r : ℕ) (hr : 1 ≤ r) {d : ℤ}
      (hd : setDiameter (methodThreeSeq (2 * r)) (methodThreeSeq_nonempty (by omega)) = d) :
      (#(methodThreeSeq (2 * r) + methodThreeSeq (2 * r)),
        #(methodThreeSeq (2 * r) - methodThreeSeq (2 * r)),
        #(methodThreeSeq (2 * r)),
        setDiameter (methodThreeSeq (2 * r)) (methodThreeSeq_nonempty (by omega))) =
        (4 * (2 * r) + 94, 8 * r + 95, 2 * r + 22, d) := by
    rw [card_add_self_methodThreeSeq (by omega), card_sub_self_methodThreeSeq_two_mul hr,
      card_methodThreeSeq (by omega), hd]
  exact ⟨mkOdd 1 le_rfl (by simpa using setDiameter_methodThreeSeq_four_mul_add_one 0),
    mkEven 1 le_rfl (by simpa using setDiameter_methodThreeSeq_four_mul_add_two 0),
    mkOdd 2 (by omega) (by simpa using setDiameter_methodThreeSeq_four_mul_add_three 0),
    mkEven 2 (by omega) (by simpa using setDiameter_methodThreeSeq_four_mul_add_four 0),
    mkOdd 3 (by omega) (by simpa using setDiameter_methodThreeSeq_four_mul_add_one 1),
    mkEven 3 (by omega) (by simpa using setDiameter_methodThreeSeq_four_mul_add_two 1),
    mkOdd 4 (by omega) (by simpa using setDiameter_methodThreeSeq_four_mul_add_three 1),
    mkEven 4 (by omega) (by simpa using setDiameter_methodThreeSeq_four_mul_add_four 1),
    mkOdd 5 (by omega) (by simpa using setDiameter_methodThreeSeq_four_mul_add_one 2)⟩

/-- The 9-element MSTD set `{0, 1, 2, 4, 5, 9, 12, 13, 14}` discussed in the closing remark of the
third non-filling-in construction. -/
def remarkNineElemSet : Finset ℤ :=
  {0, 1, 2, 4, 5, 9, 12, 13, 14}

/-- `remarkNineElemSet` coincides with Nathanson's MSTD set `nathansonSet 4 3 4`. -/
theorem remarkNineElemSet_eq_nathansonSet : remarkNineElemSet = nathansonSet 4 3 4 :=
  nathansonSet_four_three_four_eq.symm

/-- `remarkNineElemSet` is MSTD with cardinality `9`, diameter `14`, `28` sums, and `27`
differences. -/
theorem remarkNineElemSet_stats :
    let hne : remarkNineElemSet.Nonempty := ⟨0, by simp [remarkNineElemSet]⟩
    IsMSTD remarkNineElemSet ∧
      #remarkNineElemSet = 9 ∧
      setDiameter remarkNineElemSet hne = 14 ∧
      #(remarkNineElemSet + remarkNineElemSet) = 28 ∧
      #(remarkNineElemSet - remarkNineElemSet) = 27 := by
  intro hne
  have hmstd : IsMSTD remarkNineElemSet :=
    remarkNineElemSet_eq_nathansonSet ▸ isMSTD_nathansonSet_four_three_four
  have hc : #remarkNineElemSet = 9 := by decide
  have hd : setDiameter remarkNineElemSet hne = 14 := by
    rw [setDiameter_def]
    have hmin : remarkNineElemSet.min' hne = 0 :=
      le_antisymm (min'_le _ 0 (by simp [remarkNineElemSet])) (le_min' _ _ _ (by decide))
    have hmax : remarkNineElemSet.max' hne = 14 :=
      le_antisymm (max'_le _ _ _ (by decide)) (le_max' _ 14 (by simp [remarkNineElemSet]))
    rw [hmin, hmax]
    norm_num
  have hsum_eq : remarkNineElemSet + remarkNineElemSet = (Icc (0 : ℤ) 28).erase 20 := by
    have hbd : ∀ x ∈ remarkNineElemSet, ∀ y ∈ remarkNineElemSet,
        0 ≤ x + y ∧ x + y ≤ 28 ∧ x + y ≠ 20 := by decide
    have hlo : ∀ z ∈ Icc (0 : ℤ) 14, ∃ x ∈ remarkNineElemSet, z - x ∈ remarkNineElemSet := by
      decide
    have hhi : ∀ z ∈ Icc (15 : ℤ) 28, z ≠ 20 →
        ∃ x ∈ remarkNineElemSet, z - x ∈ remarkNineElemSet := by decide
    ext z
    simp only [mem_add, mem_erase, mem_Icc]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have := hbd x hx y hy
      omega
    · rintro ⟨hz20, hz0, hz28⟩
      by_cases h14 : z ≤ 14
      · obtain ⟨x, hx, hzx⟩ := hlo z (mem_Icc.mpr ⟨hz0, h14⟩)
        exact ⟨x, hx, z - x, hzx, by omega⟩
      · obtain ⟨x, hx, hzx⟩ := hhi z (mem_Icc.mpr ⟨by omega, hz28⟩) hz20
        exact ⟨x, hx, z - x, hzx, by omega⟩
  have hdiff_eq : remarkNineElemSet - remarkNineElemSet =
      ((Icc (-14 : ℤ) 14).erase (-6)).erase 6 := by
    have hbd : ∀ x ∈ remarkNineElemSet, ∀ y ∈ remarkNineElemSet,
        -14 ≤ x - y ∧ x - y ≤ 14 ∧ x - y ≠ -6 ∧ x - y ≠ 6 := by decide
    have hnn : ∀ z ∈ Icc (0 : ℤ) 14, z ≠ 6 →
        ∃ x ∈ remarkNineElemSet, x - z ∈ remarkNineElemSet := by decide
    ext z
    simp only [mem_erase, mem_Icc]
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
      have := hbd x hx y hy
      omega
    · rintro ⟨hz6, hzn6, hlo, hhi⟩
      by_cases hz0 : 0 ≤ z
      · obtain ⟨x, hx, hxz⟩ := hnn z (mem_Icc.mpr ⟨hz0, hhi⟩) hz6
        exact mem_sub.mpr ⟨x, hx, x - z, hxz, by omega⟩
      · rw [← neg_mem_sub_self]
        obtain ⟨x, hx, hxz⟩ := hnn (-z) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
        exact mem_sub.mpr ⟨x, hx, x - (-z), hxz, by omega⟩
  have hcI1 : (#(Icc (0 : ℤ) 28) : ℤ) = 29 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; norm_num
  have hcI2 : (#(Icc (-14 : ℤ) 14) : ℤ) = 29 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; norm_num
  have hsum : #(remarkNineElemSet + remarkNineElemSet) = 28 := by
    rw [hsum_eq, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
    omega
  have hdiff : #(remarkNineElemSet - remarkNineElemSet) = 27 := by
    rw [hdiff_eq,
      card_erase_of_mem (mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩),
      card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
    omega
  exact ⟨hmstd, hc, hd, hsum, hdiff⟩

/-! ### Method 1 Consecutive-MSTD Growth, Minimal Modulus, and Limiting Density -/

/-- Consecutive MSTD terms `A_{2l+1}` and `A_{2l+3}` in Method 1 grow in cardinality by `#A₁`. -/
theorem card_methodOneSeq_mstd_step {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ) :
    #(methodOneSeq A₁ n (2 * l + 3)) = #(methodOneSeq A₁ n (2 * l + 1)) + #A₁ := by
  rw [show 2 * l + 3 = 2 * (l + 1) + 1 by omega, card_methodOneSeq_odd h0 hnonneg hn (l + 1),
    card_methodOneSeq_odd h0 hnonneg hn l]
  ring

/-- Consecutive MSTD terms `A_{2l+1}` and `A_{2l+3}` in Method 1 grow in diameter by `n`. -/
theorem setDiameter_methodOneSeq_mstd_step {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ)
    (h₁ : (methodOneSeq A₁ n (2 * l + 1)).Nonempty := methodOneSeq_nonempty h0 (by omega))
    (h₃ : (methodOneSeq A₁ n (2 * l + 3)).Nonempty := methodOneSeq_nonempty h0 (by omega)) :
    setDiameter (methodOneSeq A₁ n (2 * l + 3)) h₃ =
      setDiameter (methodOneSeq A₁ n (2 * l + 1)) h₁ + n := by
  have heq : 2 * l + 3 = 2 * (l + 1) + 1 := by omega
  rw [setDiameter_congr (congrArg (methodOneSeq A₁ n) heq) h₃
      (methodOneSeq_nonempty h0 (by omega)),
    setDiameter_methodOneSeq_odd h0 hnonneg hn (l + 1) ⟨0, h0⟩,
    setDiameter_methodOneSeq_odd h0 hnonneg hn l ⟨0, h0⟩, Nat.cast_add, Nat.cast_one]
  ring

private lemma conway_max'_eq_14 : conwaySet.max' ⟨0, zero_mem_conwaySet⟩ = 14 :=
  le_antisymm (max'_le _ _ _ (by decide)) (le_max' _ 14 (by decide))

private lemma conway_add_mem_iff (z : ℤ) :
    z ∈ conwaySet + conwaySet ↔ 0 ≤ z ∧ z ≤ 28 ∧ z ≠ 1 ∧ z ≠ 20 ∧ z ≠ 27 := by
  have hbd : ∀ x ∈ conwaySet, ∀ y ∈ conwaySet,
      0 ≤ x + y ∧ x + y ≤ 28 ∧ x + y ≠ 1 ∧ x + y ≠ 20 ∧ x + y ≠ 27 := by decide
  have hlo : ∀ w ∈ Icc (0 : ℤ) 14, w ≠ 1 → ∃ x ∈ conwaySet, w - x ∈ conwaySet := by decide
  have hhi : ∀ w ∈ Icc (15 : ℤ) 28, w ≠ 20 → w ≠ 27 →
      ∃ x ∈ conwaySet, w - x ∈ conwaySet := by decide
  rw [mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact hbd x hx y hy
  · rintro ⟨hz0, hz28, hz1, hz20, hz27⟩
    by_cases h14 : z ≤ 14
    · obtain ⟨x, hx, hzx⟩ := hlo z (mem_Icc.mpr ⟨hz0, h14⟩) hz1
      exact ⟨x, hx, z - x, hzx, by omega⟩
    · obtain ⟨x, hx, hzx⟩ := hhi z (mem_Icc.mpr ⟨by omega, hz28⟩) hz20 hz27
      exact ⟨x, hx, z - x, hzx, by omega⟩

private lemma conway_sub_mem_iff (z : ℤ) :
    z ∈ conwaySet - conwaySet ↔
      -14 ≤ z ∧ z ≤ 14 ∧ z ≠ -13 ∧ z ≠ -6 ∧ z ≠ 6 ∧ z ≠ 13 := by
  have hbd : ∀ x ∈ conwaySet, ∀ y ∈ conwaySet,
      -14 ≤ x - y ∧ x - y ≤ 14 ∧ x - y ≠ -13 ∧ x - y ≠ -6 ∧ x - y ≠ 6 ∧ x - y ≠ 13 := by decide
  have hnn : ∀ w ∈ Icc (0 : ℤ) 14, w ≠ 6 → w ≠ 13 →
      ∃ x ∈ conwaySet, x - w ∈ conwaySet := by decide
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
    exact hbd x hx y hy
  · rintro ⟨hlo, hhi, hzn13, hzn6, hz6, hz13⟩
    by_cases hz0 : 0 ≤ z
    · obtain ⟨x, hx, hxz⟩ := hnn z (mem_Icc.mpr ⟨hz0, hhi⟩) hz6 hz13
      exact mem_sub.mpr ⟨x, hx, x - z, hxz, by omega⟩
    · rw [← neg_mem_sub_self]
      obtain ⟨x, hx, hxz⟩ := hnn (-z) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega)
      exact mem_sub.mpr ⟨x, hx, x - (-z), hxz, by omega⟩

/-- On `conwaySet`, neither `n = 15` nor `n = 16` satisfies the Method 1 fringe inequality
`|A₁ + A₁| - |A₁ - A₁| < 2 * y - x - 1` (`2 * y - x - 1 = 1` at `n = 15`, and `0` at `n = 16`,
against `|A₁ + A₁| - |A₁ - A₁| = 1`), and in neither case is `A₂ = conwaySet ∪ {n}` MDTS. -/
theorem conway_methodOne_modulus_15_16_invalid :
    methodOneNewSums conwaySet 15 = 2 ∧
      methodOneNewDiffs conwaySet 15 = 2 ∧
      ¬ ((#(conwaySet + conwaySet) : ℤ) - #(conwaySet - conwaySet) <
        2 * (methodOneNewDiffs conwaySet 15 : ℤ) - (methodOneNewSums conwaySet 15 : ℤ) - 1) ∧
      ¬ IsMDTS (methodOneSeq conwaySet 15 2) ∧
      methodOneNewSums conwaySet 16 = 3 ∧
      methodOneNewDiffs conwaySet 16 = 2 ∧
      ¬ ((#(conwaySet + conwaySet) : ℤ) - #(conwaySet - conwaySet) <
        2 * (methodOneNewDiffs conwaySet 16 : ℤ) - (methodOneNewSums conwaySet 16 : ℤ) - 1) ∧
      ¬ IsMDTS (methodOneSeq conwaySet 16 2) := by
  have hmem : ∀ a : ℤ, a ∈ conwaySet ↔
      a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 7 ∨ a = 11 ∨ a = 12 ∨ a = 14 := by
    have hf : ∀ a ∈ conwaySet,
        a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 7 ∨ a = 11 ∨ a = 12 ∨ a = 14 := by decide
    have hb : (0 : ℤ) ∈ conwaySet ∧ (2 : ℤ) ∈ conwaySet ∧ (3 : ℤ) ∈ conwaySet ∧
        (4 : ℤ) ∈ conwaySet ∧ (7 : ℤ) ∈ conwaySet ∧ (11 : ℤ) ∈ conwaySet ∧
        (12 : ℤ) ∈ conwaySet ∧ (14 : ℤ) ∈ conwaySet := by decide
    refine fun a ↦ ⟨hf a, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]
  have hx15 : methodOneNewSums conwaySet 15 = 2 := by
    have hf : {a ∈ conwaySet | 15 + a ∉ conwaySet + conwaySet} = {12, 14} := by
      ext a; simp only [mem_filter, hmem, conway_add_mem_iff, mem_insert, mem_singleton]; omega
    rw [methodOneNewSums_def, hf]; decide
  have hy15 : methodOneNewDiffs conwaySet 15 = 2 := by
    have hf : {b ∈ conwaySet | 15 - b ∉ conwaySet - conwaySet} = {0, 2} := by
      ext b; simp only [mem_filter, hmem, conway_sub_mem_iff, mem_insert, mem_singleton]; omega
    rw [methodOneNewDiffs_def, hf]; decide
  have hx16 : methodOneNewSums conwaySet 16 = 3 := by
    have hf : {a ∈ conwaySet | 16 + a ∉ conwaySet + conwaySet} = {4, 11, 14} := by
      ext a; simp only [mem_filter, hmem, conway_add_mem_iff, mem_insert, mem_singleton]; omega
    rw [methodOneNewSums_def, hf]; decide
  have hy16 : methodOneNewDiffs conwaySet 16 = 2 := by
    have hf : {b ∈ conwaySet | 16 - b ∉ conwaySet - conwaySet} = {0, 3} := by
      ext b; simp only [mem_filter, hmem, conway_sub_mem_iff, mem_insert, mem_singleton]; omega
    rw [methodOneNewDiffs_def, hf]; decide
  have h15_seq : methodOneSeq conwaySet 15 2 = conwaySet ∪ {15} := by
    simpa using methodOneSeq_two_mul conwaySet 15 (l := 1) le_rfl
  have hnot15 : ¬ IsMDTS (methodOneSeq conwaySet 15 2) :=
    h15_seq ▸ isSumDiffBalanced_conwaySet_union_fifteen.2.2.2
  have hnonneg : ∀ a ∈ conwaySet, 0 ≤ a := by decide
  have hn16 : conwaySet.max' ⟨0, zero_mem_conwaySet⟩ < 16 := by rw [conway_max'_eq_14]; norm_num
  have hnot16 : ¬ IsMDTS (methodOneSeq conwaySet 16 2) := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, isMDTS_iff,
      card_add_self_methodOneSeq_even zero_mem_conwaySet hnonneg hn16 le_rfl,
      card_sub_self_methodOneSeq_even zero_mem_conwaySet hnonneg hn16 le_rfl,
      show 2 * 1 - 1 = 1 by rfl, methodOneSeq_one,
      card_add_self_conwaySet, card_sub_self_conwaySet, hx16, hy16]
    omega
  refine ⟨hx15, hy15, ?_, hnot15, hx16, hy16, ?_, hnot16⟩
  · rw [card_add_self_conwaySet, card_sub_self_conwaySet, hx15, hy15]; norm_num
  · rw [card_add_self_conwaySet, card_sub_self_conwaySet, hx16, hy16]; norm_num

/-- `n = 17` is the smallest integer `n > max conwaySet` satisfying both Method 1 conditions on
`conwaySet`. -/
theorem conway_methodOne_minimal_modulus_17 :
    (∀ n : ℤ, conwaySet.max' ⟨0, zero_mem_conwaySet⟩ < n →
      modUniqueCount (conwaySet + conwaySet) n = modUniqueCount (conwaySet - conwaySet) n →
      (#(conwaySet + conwaySet) : ℤ) - #(conwaySet - conwaySet) <
        2 * (methodOneNewDiffs conwaySet n : ℤ) - (methodOneNewSums conwaySet n : ℤ) - 1 →
      17 ≤ n) ∧
    modUniqueCount (conwaySet + conwaySet) 17 = modUniqueCount (conwaySet - conwaySet) 17 ∧
    (#(conwaySet + conwaySet) : ℤ) - #(conwaySet - conwaySet) <
      2 * (methodOneNewDiffs conwaySet 17 : ℤ) - (methodOneNewSums conwaySet 17 : ℤ) - 1 := by
  obtain ⟨_, _, hnot15, _, _, _, hnot16, _⟩ := conway_methodOne_modulus_15_16_invalid
  obtain ⟨hm1, hm2, hx17, hy17⟩ := conway_methodOne_params_17
  refine ⟨fun n hn _ himb ↦ ?_, hm1.trans hm2.symm, ?_⟩
  · rw [conway_max'_eq_14] at hn
    by_contra hlt
    rcases (by omega : n = 15 ∨ n = 16) with rfl | rfl
    · exact hnot15 himb
    · exact hnot16 himb
  · rw [card_add_self_conwaySet, card_sub_self_conwaySet, hx17, hy17]
    norm_num

/-- Exact rational density residual for odd-indexed terms of `methodOneSeq conwaySet 17` around
the limiting MSTD density `8 / 17`. -/
theorem setDensity_conway_methodOne_odd_sub_limit (l : ℕ)
    (hne : (methodOneSeq conwaySet 17 (2 * l + 1)).Nonempty :=
      methodOneSeq_nonempty zero_mem_conwaySet (by omega)) :
    setDensity (methodOneSeq conwaySet 17 (2 * l + 1)) hne - 8 / 17 =
      24 / (17 * (14 + 17 * (l : ℚ))) := by
  have hnonneg : ∀ a ∈ conwaySet, 0 ≤ a := by decide
  have hn17 : conwaySet.max' ⟨0, zero_mem_conwaySet⟩ < 17 := by rw [conway_max'_eq_14]; norm_num
  rw [setDensity_methodOneSeq_odd zero_mem_conwaySet hnonneg hn17 l conwaySet_nonempty hne,
    card_conwaySet, setDiameter_conwaySet]
  have hden : (14 + 17 * (l : ℚ)) ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

/-! ### Unified Minimal-Method Growth Comparison -/

/-- Unified verification of the minimal-instance growth characteristics across Non-Filling-In
Methods 1, 2, and 3:
1. **Method 1** on `conwaySet` with minimal modulus `n = 17`: `#A₁ = 8`, `setDiameter A₁ = 14`,
   consecutive-MSTD cardinality growth `+8`, and consecutive-MSTD diameter growth `+17`.
2. **Method 2** on `(m, d, k) = (4, 1, 3)` (`nathansonSet 4 1 3 = conwaySet` has `# = 8` and
   `setDiameter = 14`, while chain initial set `methodTwoSeq 4 1 3 1` has `# = 10` and
   `setDiameter = 16`): consecutive-MSTD cardinality growth `+2` and consecutive-MSTD diameter
   growth `+8`.
3. **Method 3** (`methodThreeSeq`): `#A₁ = 23`, `setDiameter A₁ = 56`, consecutive-MSTD
   cardinality growth `+2`, and two-step consecutive-MSTD diameter growth `+10` (alternating `+8`
   and `+2`, average `5`). -/
theorem minimal_method_growth_summary :
    -- Method 1 (`conwaySet`, `n = 17`)
    (#(methodOneSeq conwaySet 17 1) = 8 ∧
      setDiameter (methodOneSeq conwaySet 17 1)
        (methodOneSeq_nonempty zero_mem_conwaySet le_rfl) = 14 ∧
      (∀ l : ℕ,
        #(methodOneSeq conwaySet 17 (2 * l + 3)) =
          #(methodOneSeq conwaySet 17 (2 * l + 1)) + 8) ∧
      (∀ l : ℕ,
        setDiameter (methodOneSeq conwaySet 17 (2 * l + 3))
          (methodOneSeq_nonempty zero_mem_conwaySet (by omega)) =
          setDiameter (methodOneSeq conwaySet 17 (2 * l + 1))
            (methodOneSeq_nonempty zero_mem_conwaySet (by omega)) + 17)) ∧
    -- Method 2 (`(m, d, k) = (4, 1, 3)`)
    (#(nathansonSet 4 1 3) = 8 ∧
      setDiameter (nathansonSet 4 1 3) (conwaySet_eq_nathansonSet ▸ conwaySet_nonempty) = 14 ∧
      #(methodTwoSeq 4 1 3 1) = 10 ∧
      setDiameter (methodTwoSeq 4 1 3 1) (methodTwoSeq_nonempty 4 1 3 le_rfl) = 16 ∧
      (∀ {r : ℕ}, 1 ≤ r →
        #(methodTwoSeq 4 1 3 (2 * r + 1)) = #(methodTwoSeq 4 1 3 (2 * r - 1)) + 2) ∧
      (∀ {r : ℕ} (hr : 1 ≤ r),
        setDiameter (methodTwoSeq 4 1 3 (2 * r + 1)) (methodTwoSeq_nonempty 4 1 3 (by omega)) =
          setDiameter (methodTwoSeq 4 1 3 (2 * r - 1))
            (methodTwoSeq_nonempty 4 1 3 (by omega)) + 8)) ∧
    -- Method 3 (`methodThreeSeq`)
    (#(methodThreeSeq 1) = 23 ∧
      setDiameter (methodThreeSeq 1) (methodThreeSeq_nonempty le_rfl) = 56 ∧
      (∀ r : ℕ, #(methodThreeSeq (2 * r + 3)) = #(methodThreeSeq (2 * r + 1)) + 2) ∧
      (∀ r : ℕ,
        setDiameter (methodThreeSeq (2 * r + 5)) (methodThreeSeq_nonempty (by omega)) =
          setDiameter (methodThreeSeq (2 * r + 1)) (methodThreeSeq_nonempty (by omega)) + 10)) := by
  have hnonneg : ∀ a ∈ conwaySet, 0 ≤ a := by decide
  have hn17 : conwaySet.max' ⟨0, zero_mem_conwaySet⟩ < 17 := by rw [conway_max'_eq_14]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using card_conwaySet
  · rw [setDiameter_congr (methodOneSeq_one conwaySet 17) _ conwaySet_nonempty]
    exact setDiameter_conwaySet
  · intro l
    rw [card_methodOneSeq_mstd_step zero_mem_conwaySet hnonneg hn17 l, card_conwaySet]
  · intro l
    exact setDiameter_methodOneSeq_mstd_step zero_mem_conwaySet hnonneg hn17 l
  · rw [← conwaySet_eq_nathansonSet]
    exact card_conwaySet
  · rw [setDiameter_congr conwaySet_eq_nathansonSet.symm _ conwaySet_nonempty]
    exact setDiameter_conwaySet
  · rw [conway_methodTwo_one_eq]
    decide
  · simpa using setDiameter_methodTwoSeq_eq le_rfl (dvd_refl 4) (Or.inl rfl)
      ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩ le_rfl (methodTwoSeq_nonempty 4 1 3 le_rfl)
  · intro r hr
    exact card_methodTwoSeq_mstd_step le_rfl (dvd_refl 4) (Or.inl rfl)
      ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩ hr
  · intro r hr
    simpa using setDiameter_methodTwoSeq_mstd_step le_rfl (dvd_refl 4) (Or.inl rfl)
      ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩ hr
  · exact card_methodThreeSeq le_rfl
  · simpa using setDiameter_methodThreeSeq_four_mul_add_one 0
  · exact card_methodThreeSeq_mstd_step
  · intro r
    exact setDiameter_methodThreeSeq_mstd_two_step r

end Papers.arxiv_2509_12829
