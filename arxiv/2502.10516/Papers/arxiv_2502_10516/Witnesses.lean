module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kasper Green Larsen,
   Sudarshan Shyam, "A new lower bound for multi-color discrepancy with applications to fair
   division", arXiv:2502.10516, https://arxiv.org/abs/2502.10516. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10516.Defs
public import Papers.arxiv_2502_10516.Discrepancy
public import Papers.arxiv_2502_10516.EnvyFree
public import Papers.arxiv_2502_10516.Proportionality
public import Papers.arxiv_2502_10516.ReverseChernoff

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity and Benchmark Witnesses

This module proves unconditional, non-degenerate intended-domain witnesses for the definitions
(`HasDiscrepancy`, `IsCD`, `IsEF`, `IsPROP`) and joint-hypothesis inhabitation for Lemma 1 and
Theorems 1–5 of Caragiannis–Larsen–Shyam (`arXiv:2502.10516`).

## Main results

- `Papers.arxiv_2502_10516.witness_hasDiscrepancy_sharp`: concrete `n = 2, m = 3, k = 2`
  set system and 2-coloring achieving discrepancy `1 / 2` and failing discrepancy `1 / 4`.
- `Papers.arxiv_2502_10516.witness_isCD_sharp`: concrete `n = 2, m = 3, k = 2` binary fair
  division instance admitting a `CD 1` allocation and failing `CD 0` on that allocation.
- `Papers.arxiv_2502_10516.witness_isEF_and_isPROP`: concrete `n = 3, m = 3, k = 2` group
  fair division instance with non-trivial valuations satisfying `IsEF 1` and `IsPROP 1`.
- `Papers.arxiv_2502_10516.reverseChernoff_hyps_inhabited`,
  `thm_discr_hyps_inhabited`, `thm_ef_hyps_inhabited`, `thm_prop_hyps_inhabited`,
  `thm_propnew_hyps_inhabited`: joint-hypothesis non-vacuity for Lemma 1 and Theorems 1–5.
-/

public section

namespace Papers.arxiv_2502_10516

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Non-degenerate small benchmarks for definitions -/

/-- Concrete `2`-set system over `3` elements: `S₀ = {0, 1, 2}`, `S₁ = {0, 1}`. -/
def benchSetSystem : SetSystem 2 3 where
  sets
    | ⟨0, _⟩ => Finset.univ
    | ⟨1, _⟩ => {⟨0, by decide⟩, ⟨1, by decide⟩}

/-- Concrete `2`-coloring of `Fin 3` mapping `0 ↦ 0, 1 ↦ 1, 2 ↦ 0`. -/
def benchColoring : Fin 3 → Fin 2
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

private lemma benchAlloc_bundle_zero :
    (BundleAllocation.ofAssignment benchColoring).bundle ⟨0, by decide⟩ =
      ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 3)) := by
  decide

private lemma benchAlloc_bundle_one :
    (BundleAllocation.ofAssignment benchColoring).bundle ⟨1, by decide⟩ =
      ({⟨1, by decide⟩} : Finset (Fin 3)) := by
  decide

/-- Sharpness benchmark for `HasDiscrepancy`: `benchColoring` has discrepancy `≤ 1 / 2` on
`benchSetSystem`, and does not have discrepancy `≤ 1 / 4`. -/
theorem witness_hasDiscrepancy_sharp :
    HasDiscrepancy (1 / 2) benchSetSystem benchColoring ∧
    ¬ HasDiscrepancy (1 / 4) benchSetSystem benchColoring := by
  constructor
  · rw [hasDiscrepancy_iff]
    intro h i
    rw [card_colorClass_inter]
    fin_cases h <;> fin_cases i
    · have hc : ((benchSetSystem.sets 0).filter fun j ↦ benchColoring j = 0).card = 2 := by decide
      have hs : (benchSetSystem.sets 0).card = 3 := by decide
      simp only [Fin.zero_eta, hc, hs]; norm_num
    · have hc : ((benchSetSystem.sets 1).filter fun j ↦ benchColoring j = 0).card = 1 := by decide
      have hs : (benchSetSystem.sets 1).card = 2 := by decide
      simp only [Fin.zero_eta, Fin.mk_one, hc, hs]; norm_num
    · have hc : ((benchSetSystem.sets 0).filter fun j ↦ benchColoring j = 1).card = 1 := by decide
      have hs : (benchSetSystem.sets 0).card = 3 := by decide
      simp only [Fin.zero_eta, Fin.mk_one, hc, hs]; norm_num
    · have hc : ((benchSetSystem.sets 1).filter fun j ↦ benchColoring j = 1).card = 1 := by decide
      have hs : (benchSetSystem.sets 1).card = 2 := by decide
      simp only [Fin.mk_one, hc, hs]; norm_num
  · intro hbad
    have h0 := hbad.bound 0 0
    rw [card_colorClass_inter] at h0
    have hc : ((benchSetSystem.sets 0).filter fun j ↦ benchColoring j = 0).card = 2 := by decide
    have hs : (benchSetSystem.sets 0).card = 3 := by decide
    rw [hc, hs] at h0
    norm_num at h0

/-- Concrete benchmark for `IsBalancedColoring`: `benchColoring` is balanced at `d = 1 / 2`. -/
theorem witness_isBalancedColoring :
    IsBalancedColoring 3 2 (1 / 2) benchColoring := by
  rw [isBalancedColoring_iff]
  intro h
  have hcard : (colorClass benchColoring h).card =
      ((Finset.univ : Finset (Fin 3)).filter fun j ↦ benchColoring j = h).card := by
    simpa only [Finset.inter_univ] using
      card_colorClass_inter benchColoring h (Finset.univ : Finset (Fin 3))
  rw [hcard]
  fin_cases h
  · have hc : ((Finset.univ : Finset (Fin 3)).filter fun j ↦ benchColoring j = 0).card = 2 := by
      decide
    simp only [Fin.zero_eta, hc]; norm_num
  · have hc : ((Finset.univ : Finset (Fin 3)).filter fun j ↦ benchColoring j = 1).card = 1 := by
      decide
    simp only [Fin.mk_one, hc]; norm_num

/-- Sharpness benchmark for `IsCD`: the `2`-allocation induced by `benchColoring` on
`benchSetSystem.toBinaryValuation` is `CD 1` and not `CD 0`. -/
theorem witness_isCD_sharp :
    let A := BundleAllocation.ofAssignment benchColoring
    IsCD 1 benchSetSystem.toBinaryValuation A ∧
    ¬ IsCD 0 benchSetSystem.toBinaryValuation A := by
  intro A
  constructor
  · rw [isCD_iff]
    refine ⟨BundleAllocation.isComplete_ofAssignment benchColoring, fun i h ℓ ↦ ?_⟩
    fin_cases i <;> fin_cases h <;> fin_cases ℓ
    · exact ⟨∅, Finset.empty_subset _, by norm_num, by simp⟩
    · refine ⟨∅, Finset.empty_subset _, by norm_num, ?_⟩
      simp only [Finset.sdiff_empty, SetSystem.toBinaryValuation_bundleVal, Fin.zero_eta,
        Fin.mk_one]
      have h1 : (A.bundle 1 ∩ benchSetSystem.sets 0).card = 1 := by decide
      have h2 : (A.bundle 0 ∩ benchSetSystem.sets 0).card = 2 := by decide
      rw [h1, h2]; norm_num
    · refine ⟨{0}, ?_, by norm_num, ?_⟩
      · decide
      · simp only [SetSystem.toBinaryValuation_bundleVal, Fin.zero_eta, Fin.mk_one]
        have h1 : ((A.bundle 0 \ {0}) ∩ benchSetSystem.sets 0).card = 1 := by decide
        have h2 : (A.bundle 1 ∩ benchSetSystem.sets 0).card = 1 := by decide
        rw [h1, h2]
    · exact ⟨∅, Finset.empty_subset _, by norm_num, by simp⟩
    · exact ⟨∅, Finset.empty_subset _, by norm_num, by simp⟩
    · refine ⟨∅, Finset.empty_subset _, by norm_num, ?_⟩
      simp only [Finset.sdiff_empty, SetSystem.toBinaryValuation_bundleVal, Fin.zero_eta,
        Fin.mk_one]
      have h1 : (A.bundle 1 ∩ benchSetSystem.sets 1).card = 1 := by decide
      have h2 : (A.bundle 0 ∩ benchSetSystem.sets 1).card = 1 := by decide
      rw [h1, h2]
    · refine ⟨∅, Finset.empty_subset _, by norm_num, ?_⟩
      simp only [Finset.sdiff_empty, SetSystem.toBinaryValuation_bundleVal, Fin.zero_eta,
        Fin.mk_one]
      have h1 : (A.bundle 0 ∩ benchSetSystem.sets 1).card = 1 := by decide
      have h2 : (A.bundle 1 ∩ benchSetSystem.sets 1).card = 1 := by decide
      rw [h1, h2]
    · exact ⟨∅, Finset.empty_subset _, by norm_num, by simp⟩
  · intro hcd0
    obtain ⟨B, -, hBcard, hBval⟩ := (isCD_iff.mp hcd0).2 0 1 0
    have hBempty : B = ∅ := by
      have : B.card = 0 := by
        have : (B.card : ℝ) ≤ 0 := hBcard
        have : B.card ≤ 0 := by exact_mod_cast this
        omega
      exact Finset.card_eq_zero.mp this
    rw [hBempty, Finset.sdiff_empty, SetSystem.toBinaryValuation_bundleVal,
      SetSystem.toBinaryValuation_bundleVal] at hBval
    have h1 : (A.bundle 0 ∩ benchSetSystem.sets 0).card = 2 := by decide
    have h2 : (A.bundle 1 ∩ benchSetSystem.sets 0).card = 1 := by decide
    rw [h1, h2] at hBval
    norm_num at hBval

/-- Concrete `3`-agent group partition into `2` non-empty groups (`g = ![0, 1, 0]`). -/
def benchGroup : Fin 3 → Fin 2
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

/-- Concrete `3`-agent additive valuation profile over `3` items (`v₀ = (1,1,1)`,
`v₁ = (1,1,0)`, `v₂ = (0,1,1)`). -/
def benchValuation : AdditiveValuation 3 3 ℝ where
  weight i j :=
    match i.val, j.val with
    | 0, _ => 1
    | 1, 2 => 0
    | 1, _ => 1
    | _, 0 => 0
    | _, _ => 1
  weight_nonneg i j := by
    fin_cases i <;> fin_cases j <;> norm_num

private lemma benchVal_0_b0 :
    benchValuation.bundleVal ⟨0, by decide⟩
      ((BundleAllocation.ofAssignment benchColoring).bundle ⟨0, by decide⟩) = 2 := by
  rw [benchAlloc_bundle_zero, AdditiveValuation.bundleVal]
  rw [Finset.sum_pair (by decide)]
  norm_num [benchValuation]

private lemma benchVal_0_b1 :
    benchValuation.bundleVal ⟨0, by decide⟩
      ((BundleAllocation.ofAssignment benchColoring).bundle ⟨1, by decide⟩) = 1 := by
  rw [benchAlloc_bundle_one, AdditiveValuation.bundleVal_singleton]
  norm_num [benchValuation]

private lemma benchVal_1_b0 :
    benchValuation.bundleVal ⟨1, by decide⟩
      ((BundleAllocation.ofAssignment benchColoring).bundle ⟨0, by decide⟩) = 1 := by
  rw [benchAlloc_bundle_zero, AdditiveValuation.bundleVal]
  rw [Finset.sum_pair (by decide)]
  norm_num [benchValuation]

private lemma benchVal_1_b1 :
    benchValuation.bundleVal ⟨1, by decide⟩
      ((BundleAllocation.ofAssignment benchColoring).bundle ⟨1, by decide⟩) = 1 := by
  rw [benchAlloc_bundle_one, AdditiveValuation.bundleVal_singleton]
  norm_num [benchValuation]

private lemma benchVal_2_b0 :
    benchValuation.bundleVal ⟨2, by decide⟩
      ((BundleAllocation.ofAssignment benchColoring).bundle ⟨0, by decide⟩) = 1 := by
  rw [benchAlloc_bundle_zero, AdditiveValuation.bundleVal]
  rw [Finset.sum_pair (by decide)]
  norm_num [benchValuation]

private lemma benchVal_2_b1 :
    benchValuation.bundleVal ⟨2, by decide⟩
      ((BundleAllocation.ofAssignment benchColoring).bundle ⟨1, by decide⟩) = 1 := by
  rw [benchAlloc_bundle_one, AdditiveValuation.bundleVal_singleton]
  norm_num [benchValuation]

private lemma benchVal_univ (i : Fin 3) :
    benchValuation.bundleVal i Finset.univ = if i.val = 0 then 3 else 2 := by
  fin_cases i <;>
    · simp only [AdditiveValuation.bundleVal, Fin.sum_univ_three, benchValuation]
      norm_num

/-- Non-degenerate benchmark for `IsEF` and `IsPROP`: on `benchGroup` and `benchValuation`,
the allocation induced by `benchColoring` satisfies both `IsEF 1` and `IsPROP 1`. -/
theorem witness_isEF_and_isPROP :
    let A := BundleAllocation.ofAssignment benchColoring
    Function.Surjective benchGroup ∧
    IsEF 1 benchGroup benchValuation A ∧
    IsPROP 1 benchGroup benchValuation A := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · intro h
    fin_cases h
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  · rw [isEF_iff]
    refine ⟨BundleAllocation.isComplete_ofAssignment benchColoring, fun i h ↦ ?_⟩
    fin_cases i <;> fin_cases h
    · exact ⟨∅, by norm_num, by dsimp [benchGroup]; simp⟩
    · refine ⟨∅, by norm_num, ?_⟩
      change benchValuation.bundleVal ⟨0, by decide⟩ (A.bundle ⟨1, by decide⟩ \ ∅) ≤
        benchValuation.bundleVal ⟨0, by decide⟩ (A.bundle ⟨0, by decide⟩)
      rw [Finset.sdiff_empty, benchVal_0_b1, benchVal_0_b0]; norm_num
    · refine ⟨∅, by norm_num, ?_⟩
      change benchValuation.bundleVal ⟨1, by decide⟩ (A.bundle ⟨0, by decide⟩ \ ∅) ≤
        benchValuation.bundleVal ⟨1, by decide⟩ (A.bundle ⟨1, by decide⟩)
      rw [Finset.sdiff_empty, benchVal_1_b0, benchVal_1_b1]
    · exact ⟨∅, by norm_num, by dsimp [benchGroup]; simp⟩
    · exact ⟨∅, by norm_num, by dsimp [benchGroup]; simp⟩
    · refine ⟨∅, by norm_num, ?_⟩
      change benchValuation.bundleVal ⟨2, by decide⟩ (A.bundle ⟨1, by decide⟩ \ ∅) ≤
        benchValuation.bundleVal ⟨2, by decide⟩ (A.bundle ⟨0, by decide⟩)
      rw [Finset.sdiff_empty, benchVal_2_b1, benchVal_2_b0]
  · rw [isPROP_iff]
    refine ⟨BundleAllocation.isComplete_ofAssignment benchColoring, fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨∅, Finset.empty_subset _, by norm_num, ?_⟩
      change (1 / (2 : ℝ)) * benchValuation.bundleVal ⟨0, by decide⟩ Finset.univ -
          benchValuation.bundleVal ⟨0, by decide⟩ ∅ ≤
        benchValuation.bundleVal ⟨0, by decide⟩ (A.bundle ⟨0, by decide⟩)
      rw [benchVal_univ, AdditiveValuation.bundleVal_empty, benchVal_0_b0]; norm_num
    · refine ⟨∅, Finset.empty_subset _, by norm_num, ?_⟩
      change (1 / (2 : ℝ)) * benchValuation.bundleVal ⟨1, by decide⟩ Finset.univ -
          benchValuation.bundleVal ⟨1, by decide⟩ ∅ ≤
        benchValuation.bundleVal ⟨1, by decide⟩ (A.bundle ⟨1, by decide⟩)
      rw [benchVal_univ, AdditiveValuation.bundleVal_empty, benchVal_1_b1]; norm_num
    · refine ⟨∅, Finset.empty_subset _, by norm_num, ?_⟩
      change (1 / (2 : ℝ)) * benchValuation.bundleVal ⟨2, by decide⟩ Finset.univ -
          benchValuation.bundleVal ⟨2, by decide⟩ ∅ ≤
        benchValuation.bundleVal ⟨2, by decide⟩ (A.bundle ⟨0, by decide⟩)
      rw [benchVal_univ, AdditiveValuation.bundleVal_empty, benchVal_2_b0]; norm_num

/-! ### Joint-hypothesis non-vacuity for Lemma 1 and Theorems 1–5 -/

/-- Joint-hypothesis non-vacuity for Lemma 1 (`lem:reverse-Chernoff`): `t = 100`, `ε = 1 / 4`. -/
theorem reverseChernoff_hyps_inhabited :
    ∃ (t : ℕ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 6 ≤ ε ^ 2 * (t : ℝ) :=
  ⟨100, 1 / 4, by norm_num, by norm_num, by norm_num⟩

/-- Joint-hypothesis non-vacuity for Theorems 1 and 2 (`thm:discr`, `thm:cd`). -/
theorem thm_discr_hyps_inhabited :
    ∃ (k n : ℕ),
      3 + 6 * Real.exp 48 ≤ (k : ℝ) ∧
      1 + 147 * Real.exp 48 * Real.log (k : ℝ) ≤ (n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (3 + 6 * Real.exp 48)
  obtain ⟨n, hn⟩ := exists_nat_ge (1 + 147 * Real.exp 48 * Real.log (k : ℝ))
  exact ⟨k, n, hk, hn⟩

/-- Joint-hypothesis non-vacuity for Theorem 3 (`thm:ef`). -/
theorem thm_ef_hyps_inhabited :
    ∃ (k n : ℕ) (g : Fin n → Fin k),
      2 ≤ k ∧
      (k : ℝ) + 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) ∧
      Function.Surjective g := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 : ℝ) + 242 * Real.exp 124 * 2 * Real.log 2)
  have hn2 : 2 ≤ n := by
    have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < 242 * Real.exp 124 * 2 * Real.log 2 := by positivity
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨2, n, fun i ↦ if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, le_rfl, ?_, ?_⟩
  · simpa using hn
  · intro h
    fin_cases h
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · exact ⟨⟨1, by omega⟩, by simp⟩

/-- Joint-hypothesis non-vacuity for Theorem 4 (`thm:prop`). -/
theorem thm_prop_hyps_inhabited :
    ∃ (k n : ℕ) (g : Fin n → Fin k),
      2 ≤ k ∧
      (k : ℝ) + 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) ∧
      Function.Surjective g := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 : ℝ) + 162 * Real.exp 77 * 2 * Real.log 2)
  have hn2 : 2 ≤ n := by
    have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < 162 * Real.exp 77 * 2 * Real.log 2 := by positivity
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨2, n, fun i ↦ if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, le_rfl, ?_, ?_⟩
  · simpa using hn
  · intro h
    fin_cases h
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · exact ⟨⟨1, by omega⟩, by simp⟩

/-- Joint-hypothesis non-vacuity for Theorem 5 (`thm:propnew`). -/
theorem thm_propnew_hyps_inhabited :
    ∃ (k n : ℕ) (_ : 4 ≤ k) (groupSize : Fin k → ℕ) (g : Fin n → Fin k),
      (∀ h : Fin k, 1 + 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤
        (groupSize h : ℝ)) ∧
      HasGroupSizes groupSize g := by
  obtain ⟨s, hs⟩ := exists_nat_ge (1 + 32 * Real.exp 96 * (4 : ℝ) ^ 2 * Real.log 4)
  let groupSize : Fin 4 → ℕ := fun _ ↦ s
  obtain ⟨g, hg⟩ := exists_groupAssignment_of_sizes groupSize
  refine ⟨4, ∑ h : Fin 4, groupSize h, le_rfl, groupSize, g, ?_, hg⟩
  intro h
  simpa [groupSize] using hs

end Papers.arxiv_2502_10516
