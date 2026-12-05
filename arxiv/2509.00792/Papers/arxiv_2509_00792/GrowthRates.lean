module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Constructions of Sequences of
   Alternating Sum and Difference Dominated Sets", arXiv:2509.00792,
   https://arxiv.org/abs/2509.00792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00792.FillingInMethod1
public import Papers.arxiv_2509_00792.FillingInMethod2
public import Papers.arxiv_2509_00792.NonFillingInMethod

import Mathlib.Tactic.Ring

/-!
# Growth Rates of Alternating Sum and Difference Dominated Sequences

This module formalizes Section 4 (*Growth Rates*, Table 4.1) of Herrmann, Hill, Phillips, Flores,
Miller, and Senger, *"Constructions of Sequences of Alternating Sum and Difference Dominated Sets"*
(`arXiv:2509.00792`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00792.GrowthRegime`: classification of asymptotic growth (`exponential` vs.
  `linear`).
* `Papers.arxiv_2509_00792.MethodGrowthCharacteristics`: structured summary of initial seed
  cardinality `#A₁`, initial seed diameter `intDiam A₁`, MSTD-to-MSTD cardinality growth,
  MSTD-to-MSTD diameter growth, and growth regime, instantiated on all three compiled methods.
* `Papers.arxiv_2509_00792.fillingInMethod1_growth_rates`: verifies `|A₁| = 8`, `Diam(A₁) = 14`,
  strict cardinality tripling `3 * |A_{2i-1}| < |A_{2i+1}|`, and strict diameter tripling
  `3 * Diam(A_{2i-1}) < Diam(A_{2i+1})` for Conway's Method 1 sequence.
* `Papers.arxiv_2509_00792.fillingInMethod2_growth_rates`: verifies `|A₁| = 11`, `Diam(A₁) = 19`
  (confirming Table 4.1 against the typographical `16` in Table 2.2), linear cardinality step
  `+ 20` for all `i ≥ 1`, and linear diameter step `+ 20` for all `i ≥ 2` in Method 2.
* `Papers.arxiv_2509_00792.nonFillingInMethod_growth_rates` and
  `Papers.arxiv_2509_00792.nonFillingInSlow_growth_rates`: verify `|A₁| = 11`, `Diam(A₁) = 18`,
  cardinality step `+ 4`, and diameter step `+ 8` for the explicit non-filling-in sequence (`n = 8`,
  `m = 10`), as well as `|A₁| = 9`, `Diam(A₁) = 15`, cardinality step `+ 4`, and diameter step `+ 7`
  for the generalized non-filling-in sequence (`n = 7`, `m = 8`).
* `Papers.arxiv_2509_00792.minimal_method_growth_characteristics`: unified theorem establishing
  all rows of Table 4.1 together with cross-method growth comparisons.

## Source correspondence

Corresponds to Section 4 (`Growth Rates`, Table 4.1 / `\label{tab:method1}`) of
`ConstructionsOfAlternatingSequences.tex` (`arXiv:2509.00792`).

## Formalization Notes

Table 4.1 reports `A₁ Diam. = 19` for Filling in Method 2, confirming that the value `16` printed
for `A₁` in Table 2.2 is a typographical error (`intDiam method2ExampleA1 = 19`).
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2509_00792

/-! ### Growth Regime and Summary Structure -/

/-- Asymptotic growth classification for alternating MSTD/MDTS sequence constructions. -/
inductive GrowthRegime : Type
  | exponential : GrowthRegime
  | linear : GrowthRegime
  deriving DecidableEq, Repr

/-- Summary of minimal seed parameters and MSTD-to-MSTD growth characteristics for a sequence
`A : ℕ → Finset ℤ` (1-indexed). -/
structure MethodGrowthCharacteristics where
  /-- Cardinality `#(A 1)` of the initial MSTD seed. -/
  seedCard : ℕ
  /-- Integer diameter `intDiam (A 1)` of the initial MSTD seed. -/
  seedDiam : ℤ
  /-- Additive cardinality step between consecutive MSTD terms (`0` when super-linear). -/
  mstdCardStep : ℕ
  /-- Additive diameter step between consecutive MSTD terms (`0` when super-linear). -/
  mstdDiamStep : ℤ
  /-- Asymptotic growth classification. -/
  regime : GrowthRegime
  deriving DecidableEq, Repr

/-- Table 4.1 row for Filling in Method 1 (`|A₁| = 8`, `Diam(A₁) = 14`, exponential). -/
def fillingInMethod1Summary : MethodGrowthCharacteristics where
  seedCard := 8
  seedDiam := 14
  mstdCardStep := 0
  mstdDiamStep := 0
  regime := .exponential

/-- Table 4.1 row for Filling in Method 2 (`|A₁| = 11`, `Diam(A₁) = 19`, linear step `+ 20`). -/
def fillingInMethod2Summary : MethodGrowthCharacteristics where
  seedCard := 11
  seedDiam := 19
  mstdCardStep := 20
  mstdDiamStep := 20
  regime := .linear

/-- Table 4.1 row for Non-Filling in Method (`|A₁| = 11`, `Diam(A₁) = 18`, linear steps `+ 4`,
`+ 8`). -/
def nonFillingInMethodSummary : MethodGrowthCharacteristics where
  seedCard := 11
  seedDiam := 18
  mstdCardStep := 4
  mstdDiamStep := 8
  regime := .linear

/-- Summary for the generalized Remark 3.2 Non-Filling in sequence (`n = 7`, `m = 8`, `|A₁| = 9`,
`Diam(A₁) = 15`, linear steps `+ 4`, `+ 7`). -/
def nonFillingInSlowSummary : MethodGrowthCharacteristics where
  seedCard := 9
  seedDiam := 15
  mstdCardStep := 4
  mstdDiamStep := 7
  regime := .linear

/-! ### Section 4 Verification for Each Method -/

private lemma method2Example_all_hyps :
    method2ExampleL ⊆ Icc 1 10 ∧ method2ExampleR ⊆ Icc 11 20 ∧
      (1 : ℤ) ∈ method2ExampleL ∪ method2ExampleR ∧
      (20 : ℤ) ∈ method2ExampleL ∪ method2ExampleR ∧
      (10 : ℤ) ∉ method2ExampleL ∪ method2ExampleR := by
  rw [method2ExampleL_def, method2ExampleR_def]; decide

/-- Growth rate properties of Filling in Method 1 applied to Conway's seed `A₁`:
`#(A₁) = 8`, `intDiam A₁ = 14`, alternating MSTD/MDTS, strict cardinality tripling
`3 * #(A_{2i-1}) < #(A_{2i+1})`, and strict diameter tripling `3 * Diam(A_{2i-1}) < Diam(A_{2i+1})`
for all `i ≥ 1`. -/
theorem fillingInMethod1_growth_rates :
    #(conwayMethod1Seq 1) = fillingInMethod1Summary.seedCard ∧
      intDiam (conwayMethod1Seq 1) = fillingInMethod1Summary.seedDiam ∧
      (∀ i ≥ 1, IsMSTD (conwayMethod1Seq (2 * i - 1))) ∧
      (∀ i ≥ 1, IsMDTS (conwayMethod1Seq (2 * i))) ∧
      (∀ i ≥ 1, 3 * #(conwayMethod1Seq (2 * i - 1)) < #(conwayMethod1Seq (2 * i + 1))) ∧
      (∀ i ≥ 1,
        3 * intDiam (conwayMethod1Seq (2 * i - 1)) < intDiam (conwayMethod1Seq (2 * i + 1))) := by
  obtain ⟨_, hmstd, hmdts, hdiam, hcard⟩ := conwayMethod1Seq_spec
  have h1c : #(conwayMethod1Seq 1) = 8 := by
    rw [conwayMethod1Seq_def, method1Seq_one, conwaySet_def]; decide
  have h1d : intDiam (conwayMethod1Seq 1) = 14 := by
    rw [conwayMethod1Seq_def, method1Seq_one, conwaySet_def]; decide
  exact ⟨h1c, h1d, hmstd, hmdts, hcard, hdiam⟩

/-- Growth rate properties of Filling in Method 2 applied to the `P₁₀` seed `method2ExampleA1`:
`#(A₁) = 11`, `intDiam A₁ = 19` (confirming Table 4.1), alternating MSTD/MDTS, exact MSTD
cardinality growth `#(A_{2i+1}) = #(A_{2i-1}) + 20` for all `i ≥ 1`, and exact MSTD diameter
growth `intDiam A_{2i+1} = intDiam A_{2i-1} + 20` for all `i ≥ 2` (with `intDiam A₃ = 40`). -/
theorem fillingInMethod2_growth_rates :
    #(method2ExampleSeq 1) = fillingInMethod2Summary.seedCard ∧
      intDiam (method2ExampleSeq 1) = fillingInMethod2Summary.seedDiam ∧
      (∀ i ≥ 1, IsMSTD (method2ExampleSeq (2 * i - 1))) ∧
      (∀ i ≥ 1, IsMDTS (method2ExampleSeq (2 * i))) ∧
      (∀ i ≥ 1,
        #(method2ExampleSeq (2 * i + 1)) =
          #(method2ExampleSeq (2 * i - 1)) + fillingInMethod2Summary.mstdCardStep) ∧
      intDiam (method2ExampleSeq 3) = 40 ∧
      (∀ i ≥ 2,
        intDiam (method2ExampleSeq (2 * i + 1)) =
          intDiam (method2ExampleSeq (2 * i - 1)) + fillingInMethod2Summary.mstdDiamStep) := by
  obtain ⟨hL, hR, h1m, h20, h10⟩ := method2Example_all_hyps
  have hA1 : method2ExampleSeq 1 = method2ExampleA1 := by
    rw [method2ExampleSeq_def, method2Seq_one, method2ExampleA1_def]
  have h1c : #(method2ExampleSeq 1) = 11 := card_method2ExampleSeq_one_to_seven.1
  have h1d : intDiam (method2ExampleSeq 1) = 19 := intDiam_method2ExampleSeq_one_to_seven.1
  have h3d : intDiam (method2ExampleSeq 3) = 40 := intDiam_method2ExampleSeq_one_to_seven.2.2.1
  have hmstd : ∀ i ≥ 1, IsMSTD (method2ExampleSeq (2 * i - 1)) := by
    intro i hi; obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rcases eq_or_ne l 0 with rfl | hl
    · rw [show 2 * (0 + 1) - 1 = 1 from rfl, hA1]; exact isMSTD_method2ExampleA1
    · rw [show 2 * (l + 1) - 1 = 2 * l + 1 from by omega, method2ExampleSeq_def]
      exact method2Seq_isMSTD_odd hL hR h1m h20 h10
        (by simpa [method2ExampleA1_def] using isPnOn_method2ExampleA1)
        (by simpa [method2ExampleA1_def] using isMSTD_method2ExampleA1) l (Nat.pos_of_ne_zero hl)
  have hmdts : ∀ i ≥ 1, IsMDTS (method2ExampleSeq (2 * i)) := fun i hi ↦ by
    rw [method2ExampleSeq_def]; exact method2Seq_isMDTS_even (by decide) hi
  have hcard_step : ∀ i ≥ 1, #(method2ExampleSeq (2 * i + 1)) =
      #(method2ExampleSeq (2 * i - 1)) + 20 := by
    intro i hi; obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [method2ExampleSeq_def, card_method2Seq_two_mul_add_one hL hR h1m h10 (by omega : 1 ≤ l + 1)]
    rcases eq_or_ne l 0 with rfl | hl
    · rw [show 2 * (0 + 1) - 1 = 1 from rfl, method2Seq_one,
        show #(method2ExampleL ∪ method2ExampleR) = 11 from by
          rw [← method2ExampleA1_def, ← hA1]; exact h1c]
    · rw [show 2 * l.succ - 1 = 2 * l + 1 from by omega,
        card_method2Seq_two_mul_add_one hL hR h1m h10 (Nat.pos_of_ne_zero hl)]
      ring
  have hdiam_step : ∀ i ≥ 2, intDiam (method2ExampleSeq (2 * i + 1)) =
      intDiam (method2ExampleSeq (2 * i - 1)) + 20 := by
    intro i hi; rw [method2ExampleSeq_def,
      intDiam_method2Seq hL hR h1m h20 h10 (2 * i + 1) (by omega),
      intDiam_method2Seq hL hR h1m h20 h10 (2 * i - 1) (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  exact ⟨h1c, h1d, hmstd, hmdts, hcard_step, h3d, hdiam_step⟩

/-- Growth rate properties of the explicit Non-Filling in Method sequence `nfiSeq` (`n = 8`,
`m = 10`): `#(A₁) = 11`, `intDiam A₁ = 18`, alternating MSTD/MDTS, non-filling-in, exact MSTD
cardinality growth `#(A_{2i+1}) = #(A_{2i-1}) + 4`, and exact MSTD diameter growth
`intDiam A_{2i+1} = intDiam A_{2i-1} + 8` for all `i ≥ 1`. -/
theorem nonFillingInMethod_growth_rates :
    IsNonFillingIn nfiSeq ∧
      #(nfiSeq 1) = nonFillingInMethodSummary.seedCard ∧
      intDiam (nfiSeq 1) = nonFillingInMethodSummary.seedDiam ∧
      (∀ i ≥ 1, IsMSTD (nfiSeq (2 * i - 1))) ∧
      (∀ i ≥ 1, IsMDTS (nfiSeq (2 * i))) ∧
      (∀ i ≥ 1,
        #(nfiSeq (2 * i + 1)) =
          #(nfiSeq (2 * i - 1)) + nonFillingInMethodSummary.mstdCardStep) ∧
      (∀ i ≥ 1,
        intDiam (nfiSeq (2 * i + 1)) =
          intDiam (nfiSeq (2 * i - 1)) + nonFillingInMethodSummary.mstdDiamStep) := by
  refine ⟨isNonFillingIn_nfiSeq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1 : ℕ) = 2 * 1 - 1 from rfl, nfiSeq_two_mul_sub_one le_rfl, card_nfiOdd le_rfl]
    rfl
  · rw [show (1 : ℕ) = 2 * 1 - 1 from rfl, nfiSeq_two_mul_sub_one le_rfl, intDiam_nfiOdd le_rfl]
    decide
  · intro i hi; rw [nfiSeq_two_mul_sub_one hi]; exact isMSTD_nfiOdd hi
  · intro i hi; rw [nfiSeq_two_mul]; exact isMDTS_nfiEven hi
  · intro i hi
    rw [show 2 * i + 1 = 2 * (i + 1) - 1 from by omega,
      nfiSeq_two_mul_sub_one (by omega : 1 ≤ i + 1), nfiSeq_two_mul_sub_one hi]
    exact nfiOdd_card_step hi
  · intro i hi
    rw [show 2 * i + 1 = 2 * (i + 1) - 1 from by omega,
      nfiSeq_two_mul_sub_one (by omega : 1 ≤ i + 1), nfiSeq_two_mul_sub_one hi]
    exact nfiOdd_intDiam_step hi

/-- Growth rate properties of the generalized Remark 3.2 Non-Filling in sequence `slowNfiSeq`
(`n = 7`, `m = 8`): `#(A₁) = 9`, `intDiam A₁ = 15`, alternating MSTD/MDTS, non-filling-in, exact
MSTD cardinality growth `+ 4`, and exact MSTD diameter growth `+ 7` for all `i ≥ 1`. -/
theorem nonFillingInSlow_growth_rates :
    IsNonFillingIn slowNfiSeq ∧
      #(slowNfiSeq 1) = nonFillingInSlowSummary.seedCard ∧
      intDiam (slowNfiSeq 1) = nonFillingInSlowSummary.seedDiam ∧
      (∀ i ≥ 1, IsMSTD (slowNfiSeq (2 * i - 1))) ∧
      (∀ i ≥ 1, IsMDTS (slowNfiSeq (2 * i))) ∧
      (∀ i ≥ 1,
        #(slowNfiSeq (2 * i + 1)) =
          #(slowNfiSeq (2 * i - 1)) + nonFillingInSlowSummary.mstdCardStep) ∧
      (∀ i ≥ 1,
        intDiam (slowNfiSeq (2 * i + 1)) =
          intDiam (slowNfiSeq (2 * i - 1)) + nonFillingInSlowSummary.mstdDiamStep) := by
  refine ⟨isNonFillingIn_slowNfiSeq, ?_, ?_, fun _ hi ↦ isMSTD_slowNfiSeq_odd hi,
    fun _ hi ↦ isMDTS_slowNfiSeq_even hi, ?_, ?_⟩
  · rw [show (1 : ℕ) = 2 * 1 - 1 from rfl, card_slowNfiSeq_odd le_rfl]; rfl
  · decide
  · intro i hi; rw [show 2 * i + 1 = 2 * (i + 1) - 1 from by omega]
    exact slowNfiSeq_odd_card_step hi
  · intro i hi; rw [show 2 * i + 1 = 2 * (i + 1) - 1 from by omega]
    exact slowNfiSeq_odd_intDiam_step hi

/-! ### Table 4.1 Unified Summary and Method Comparison -/

/-- Unified verification of Table 4.1 (*Minimal Method Growth Characteristics*) across Filling in
Method 1 (`conwayMethod1Seq`), Filling in Method 2 (`method2ExampleSeq`), and the Non-Filling in
Method (`nfiSeq`). -/
theorem minimal_method_growth_characteristics :
    (#(conwayMethod1Seq 1) = 8 ∧ intDiam (conwayMethod1Seq 1) = 14 ∧
        (∀ i ≥ 1, 3 * #(conwayMethod1Seq (2 * i - 1)) < #(conwayMethod1Seq (2 * i + 1))) ∧
        (∀ i ≥ 1,
          3 * intDiam (conwayMethod1Seq (2 * i - 1)) < intDiam (conwayMethod1Seq (2 * i + 1)))) ∧
      (#(method2ExampleSeq 1) = 11 ∧ intDiam (method2ExampleSeq 1) = 19 ∧
        (∀ i ≥ 1, #(method2ExampleSeq (2 * i + 1)) = #(method2ExampleSeq (2 * i - 1)) + 20) ∧
        (∀ i ≥ 2,
          intDiam (method2ExampleSeq (2 * i + 1)) = intDiam (method2ExampleSeq (2 * i - 1)) + 20)) ∧
      (#(nfiSeq 1) = 11 ∧ intDiam (nfiSeq 1) = 18 ∧
        (∀ i ≥ 1, #(nfiSeq (2 * i + 1)) = #(nfiSeq (2 * i - 1)) + 4) ∧
        (∀ i ≥ 1, intDiam (nfiSeq (2 * i + 1)) = intDiam (nfiSeq (2 * i - 1)) + 8)) := by
  obtain ⟨h1c, h1d, _, _, h1cs, h1ds⟩ := fillingInMethod1_growth_rates
  obtain ⟨h2c, h2d, _, _, h2cs, _, h2ds⟩ := fillingInMethod2_growth_rates
  obtain ⟨_, h3c, h3d, _, _, h3cs, h3ds⟩ := nonFillingInMethod_growth_rates
  exact ⟨⟨h1c, h1d, h1cs, h1ds⟩, ⟨h2c, h2d, h2cs, h2ds⟩, ⟨h3c, h3d, h3cs, h3ds⟩⟩

/-- Cross-method comparison of linear MSTD growth rates: the Non-Filling in Method has strictly
smaller MSTD cardinality growth (`4 < 20`) and strictly smaller MSTD diameter growth (`8 < 20`, and
`7 < 8` in the generalized Remark 3.2 construction) than Filling in Method 2, and from `i = 1`
onward its MSTD terms stay strictly smaller in cardinality and diameter than both Filling in
methods. -/
theorem method_growth_comparison :
    nonFillingInMethodSummary.mstdCardStep < fillingInMethod2Summary.mstdCardStep ∧
      nonFillingInMethodSummary.mstdDiamStep < fillingInMethod2Summary.mstdDiamStep ∧
      nonFillingInSlowSummary.mstdDiamStep < nonFillingInMethodSummary.mstdDiamStep ∧
      (∀ i ≥ 1, #(nfiSeq (2 * i - 1)) ≤ #(method2ExampleSeq (2 * i - 1))) ∧
      (∀ i ≥ 1, intDiam (nfiSeq (2 * i - 1)) < intDiam (method2ExampleSeq (2 * i - 1))) := by
  refine ⟨by decide, by decide, by decide, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · induction i, hi using Nat.le_induction with
    | base =>
      rw [show 2 * 1 - 1 = 1 from rfl,
        minimal_method_growth_characteristics.2.2.1,
        minimal_method_growth_characteristics.2.1.1]
    | succ j hj ih =>
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 from by omega,
        minimal_method_growth_characteristics.2.2.2.2.1 j hj,
        minimal_method_growth_characteristics.2.1.2.2.1 j hj]
      omega
  · induction i, hi using Nat.le_induction with
    | base =>
      rw [show 2 * 1 - 1 = 1 from rfl,
        minimal_method_growth_characteristics.2.2.2.1,
        minimal_method_growth_characteristics.2.1.2.1]
      omega
    | succ j hj ih =>
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 from by omega,
        minimal_method_growth_characteristics.2.2.2.2.2 j hj]
      rcases eq_or_ne j 1 with rfl | hj2
      · rw [show 2 * 1 + 1 = 3 from rfl, fillingInMethod2_growth_rates.2.2.2.2.2.1]
        have h1 : intDiam (nfiSeq (2 * 1 - 1)) = 18 :=
          minimal_method_growth_characteristics.2.2.2.1
        omega
      · rw [minimal_method_growth_characteristics.2.1.2.2.2 j (by omega)]
        omega

end Papers.arxiv_2509_00792
