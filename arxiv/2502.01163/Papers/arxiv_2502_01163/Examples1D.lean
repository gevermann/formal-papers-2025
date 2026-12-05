module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Emmerich, "Minimum Riesz s-Energy
   Subset Selection in Ordered Point Sets via Dynamic Programming", arXiv:2502.01163,
   https://arxiv.org/abs/2502.01163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01163.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2502_01163.Theory

/-!
# Worked 1D Examples and Sharpness of `k ≤ 3` Optimality

This module formalizes Section 2.5 (`main.tex:137-224`) of Michael Emmerich, *"Minimum Riesz
s-Energy Subset Selection in Ordered Point Sets via Dynamic Programming"* (`arXiv:2502.01163`),
together with a 5-point 1D counterexample for `k = 4` showing that exact global optimality of
Algorithm 1 (`alg:dp1d`) is sharp at `k = 3`.

## Main definitions

* `ex1D1Points`: the 1D point set `x = [0, 1, 3, 6]` (`main.tex:139`).
* `ex1D2Points`: the 1D point set `x = [0, 2, 4, 7]` (`main.tex:183`).
* `counterEx1DPoints`: the 5-point 1D point set `x = [0, 4, 5, 10, 11]` exhibiting DP
  non-optimality already at `k = 4, s = 1`.

## Main results

* `ex1D1_bruteForce_uniqueOptimal`, `ex1D1_dpTable_two`, `ex1D1_dpTable_three`, `ex1D1_dp1D`:
  complete verification of Example 1 (`main.tex:139-182`), confirming both brute-force and DP
  select `{0, 3, 6}` with exact energy `5 / 6`.
* `ex1D2_bruteForce_uniqueOptimal`, `ex1D2_dpTable_two`, `ex1D2_dpTable_three`, `ex1D2_dp1D`:
  complete verification of Example 2 (`main.tex:183-224`), confirming both brute-force and DP
  select `{0, 4, 7}` with exact energy `61 / 84`.
* `dp1D_not_always_optimal_k_four`: concrete 1D counterexample at `n = 5, k = 4, s = 1` proving
  that Algorithm 1 (`alg:dp1d`) does not always find the global minimum for `k ≥ 4`.
-/

public section

namespace Papers.arxiv_2502_01163

/-! ### Auxiliary rational-evaluation helpers for 1D `s = 1` -/

private lemma rieszEnergy_1d_one_triple {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    rieszEnergy x 1 ({a, b, c} : Finset (Fin n)) =
      1 / (x b - x a) + 1 / (x c - x a) + 1 / (x c - x b) := by
  have hlt : ∀ p ∈ ({a, b} : Finset (Fin n)), p < c := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact lt_trans hab hbc
    · exact hbc
  have heq : ({a, b, c} : Finset (Fin n)) = insert c ({a, b} : Finset (Fin n)) := by
    ext u; simp [or_comm, or_left_comm]
  rw [heq, rieszEnergy_insert_of_lt x 1 hlt, rieszEnergy_pair x 1 hab,
    rieszDelta_1d_eq hx 1 hlt]
  have hab_pos : 0 < x b - x a := sub_pos.mpr (hx hab)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (le_of_lt hab_pos), Real.rpow_one,
    Finset.sum_pair (ne_of_lt hab)]
  simp only [Real.rpow_one]
  ring

private lemma rieszEnergy_1d_one_quad {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    rieszEnergy x 1 ({a, b, c, d} : Finset (Fin n)) =
      1 / (x b - x a) + 1 / (x c - x a) + 1 / (x c - x b) +
        (1 / (x d - x a) + 1 / (x d - x b) + 1 / (x d - x c)) := by
  have hlt : ∀ p ∈ ({a, b, c} : Finset (Fin n)), p < d := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact lt_trans hab (lt_trans hbc hcd)
    · exact lt_trans hbc hcd
    · exact hcd
  have heq : ({a, b, c, d} : Finset (Fin n)) = insert d ({a, b, c} : Finset (Fin n)) := by
    ext u; simp [or_comm, or_left_comm]
  have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by
    simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]
  rw [heq, rieszEnergy_insert_of_lt x 1 hlt, rieszEnergy_1d_one_triple hx hab hbc,
    rieszDelta_1d_eq hx 1 hlt, Finset.sum_insert ha_not, Finset.sum_pair (ne_of_lt hbc)]
  simp only [Real.rpow_one]
  ring

private lemma fin4_card_three_cases (T : Finset (Fin 4)) (hT : T.card = 3) :
    T = {0, 1, 2} ∨ T = {0, 1, 3} ∨ T = {0, 2, 3} ∨ T = {1, 2, 3} := by
  have hcompl : (Tᶜ : Finset (Fin 4)).card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hT]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcompl
  have hTeq : T = ({u} : Finset (Fin 4))ᶜ := by
    rw [← hu, compl_compl]
  rw [hTeq]
  fin_cases u
  · right; right; right; decide
  · right; right; left; decide
  · right; left; decide
  · left; decide

/-! ### 1D Example 1: `x = [0, 1, 3, 6]`, `k = 3`, `s = 1` (`main.tex:139-182`) -/

/-- The sorted 1D point set `x = [0, 1, 3, 6]` from Section 2.5, Example 1 (`main.tex:139`). -/
def ex1D1Points : Fin 4 → ℝ := ![0, 1, 3, 6]

/-- `ex1D1Points` is strictly increasing. -/
theorem ex1D1Points_strictMono : StrictMono ex1D1Points := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ex1D1Points]
  norm_num

/-- Exact Riesz `1`-energy of `{0, 1, 3}` in Example 1: `11 / 6` (`main.tex:146`). -/
theorem ex1D1_energy_012 :
    rieszEnergy ex1D1Points 1 ({0, 1, 2} : Finset (Fin 4)) = 11 / 6 := by
  rw [rieszEnergy_1d_one_triple ex1D1Points_strictMono (by decide) (by decide)]
  norm_num [ex1D1Points]

/-- Exact Riesz `1`-energy of `{0, 1, 6}` in Example 1: `41 / 30` (`main.tex:150`). -/
theorem ex1D1_energy_013 :
    rieszEnergy ex1D1Points 1 ({0, 1, 3} : Finset (Fin 4)) = 41 / 30 := by
  rw [rieszEnergy_1d_one_triple ex1D1Points_strictMono (by decide) (by decide)]
  norm_num [ex1D1Points]

/-- Exact Riesz `1`-energy of `{0, 3, 6}` in Example 1: `5 / 6` (`main.tex:154`). -/
theorem ex1D1_energy_023 :
    rieszEnergy ex1D1Points 1 ({0, 2, 3} : Finset (Fin 4)) = 5 / 6 := by
  rw [rieszEnergy_1d_one_triple ex1D1Points_strictMono (by decide) (by decide)]
  norm_num [ex1D1Points]

/-- Exact Riesz `1`-energy of `{1, 3, 6}` in Example 1: `31 / 30` (`main.tex:158`). -/
theorem ex1D1_energy_123 :
    rieszEnergy ex1D1Points 1 ({1, 2, 3} : Finset (Fin 4)) = 31 / 30 := by
  rw [rieszEnergy_1d_one_triple ex1D1Points_strictMono (by decide) (by decide)]
  norm_num [ex1D1Points]

/-- Brute-force verification of Example 1 (`main.tex:161`): `{0, 3, 6}` (indices `{0, 2, 3}`)
is the unique globally optimal 3-subset with exact energy `5 / 6`. -/
theorem ex1D1_bruteForce_uniqueOptimal :
    IsUniqueOptimalSubset ex1D1Points 1 3 ({0, 2, 3} : Finset (Fin 4)) := by
  rw [isUniqueOptimalSubset_iff]
  refine ⟨by decide, fun T hT hne ↦ ?_⟩
  rcases fin4_card_three_cases T hT with rfl | rfl | rfl | rfl
  · rw [ex1D1_energy_023, ex1D1_energy_012]; norm_num
  · rw [ex1D1_energy_023, ex1D1_energy_013]; norm_num
  · exact (hne rfl).elim
  · rw [ex1D1_energy_023, ex1D1_energy_123]; norm_num

private lemma ex1D_dist_mono_hyp {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (∀ ⦃i j : Fin n⦄, i < j → 0 < dist (x i) (x j)) ∧
      (∀ ⦃i j l : Fin n⦄, i < j → j < l → dist (x j) (x l) < dist (x i) (x l)) := by
  refine ⟨fun i j hij ↦ dist_pos.mpr (ne_of_lt (hx hij)), fun i j l hij hjl ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (x i),
    abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx hjl))),
    abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx (lt_trans hij hjl))))]
  linarith [hx hij]

/-- Exact row `r = 2` of the DP table for Example 1 (`main.tex:168-170`):
`DP(2,2) = 1`, `DP(3,2) = 1/3`, `DP(4,2) = 1/6`. -/
theorem ex1D1_dpTable_two :
    dpTable ex1D1Points 1 2 1 = some ⟨1, {0, 1}⟩ ∧
    dpTable ex1D1Points 1 2 2 = some ⟨1 / 3, {0, 2}⟩ ∧
    dpTable ex1D1Points 1 2 3 = some ⟨1 / 6, {0, 3}⟩ := by
  have ⟨hpos, hleft⟩ := ex1D_dist_mono_hyp ex1D1Points_strictMono
  have h1 := dpTable_two_eq_of_dist_mono ex1D1Points (by norm_num : (0 : ℝ) < 1) hpos hleft
    (p := (1 : Fin 4)) (by decide)
  have h2 := dpTable_two_eq_of_dist_mono ex1D1Points (by norm_num : (0 : ℝ) < 1) hpos hleft
    (p := (2 : Fin 4)) (by decide)
  have h3 := dpTable_two_eq_of_dist_mono ex1D1Points (by norm_num : (0 : ℝ) < 1) hpos hleft
    (p := (3 : Fin 4)) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · convert h1 using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, ex1D1Points]
  · convert h2 using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, ex1D1Points]
  · convert h3 using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, ex1D1Points]

/-- Exact row `r = 3` of the DP table for Example 1 (`main.tex:174-178`):
`DP(3,3) = 11/6` (`{0, 1, 3}`) and `DP(4,3) = 5/6` (`{0, 3, 6}`). -/
theorem ex1D1_dpTable_three :
    dpTable ex1D1Points 1 3 2 = some ⟨11 / 6, {0, 1, 2}⟩ ∧
    dpTable ex1D1Points 1 3 3 = some ⟨5 / 6, {0, 2, 3}⟩ := by
  obtain ⟨ht1, ht2, _⟩ := ex1D1_dpTable_two
  have hd12 : rieszDelta ex1D1Points 1 ({0, 1} : Finset (Fin 4)) 2 = 5 / 6 := by
    rw [rieszDelta_1d_eq ex1D1Points_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [ex1D1Points]
  have hd13 : rieszDelta ex1D1Points 1 ({0, 1} : Finset (Fin 4)) 3 = 11 / 30 := by
    rw [rieszDelta_1d_eq ex1D1Points_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [ex1D1Points]
  have hd23 : rieszDelta ex1D1Points 1 ({0, 2} : Finset (Fin 4)) 3 = 1 / 2 := by
    rw [rieszDelta_1d_eq ex1D1Points_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [ex1D1Points]
  let f : Fin 4 → DPEntry 4 := fun p ↦
    if p = 1 then ⟨1, {0, 1}⟩ else if p = 2 then ⟨1 / 3, {0, 2}⟩ else ⟨0, ∅⟩
  constructor
  · have hpred : dpPredIndices 4 1 2 = [1] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 4 1 2, dpTable ex1D1Points 1 2 p = some (f p) := by
      intro p hp; rw [hpred, List.mem_singleton] at hp; subst hp; simpa [f] using ht1
    rw [dpTable_succ_succ, dpStep_eq_foldl_map ex1D1Points 1 1 _ 2 f hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f,
      ↓reduceIte, hd12]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)
  · have hpred : dpPredIndices 4 1 3 = [1, 2] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 4 1 3, dpTable ex1D1Points 1 2 p = some (f p) := by
      intro p hp
      rw [hpred] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simpa [f] using ht1
      · simpa [f] using ht2
    rw [dpTable_succ_succ, dpStep_eq_foldl_map ex1D1Points 1 1 _ 3 f hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f,
      ↓reduceIte, show (2 : Fin 4) ≠ 1 by decide, hd13, hd23]
    rw [updateBest_some_of_lt (by norm_num)]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)

/-- Algorithm 1 (`alg:dp1d`) on Example 1 (`main.tex:181`): returns `{0, 3, 6}` with exact energy
`5 / 6`, matching the brute-force optimum. -/
theorem ex1D1_dp1D :
    dp1D ex1D1Points 1 3 = some ⟨5 / 6, {0, 2, 3}⟩ := by
  obtain ⟨ht2, ht3⟩ := ex1D1_dpTable_three
  have hend : dpEndIndices 4 2 = [2, 3] := by
    rw [dpEndIndices_eq_filter]; decide
  let f : Fin 4 → DPEntry 4 := fun i ↦
    if i = 2 then ⟨11 / 6, {0, 1, 2}⟩ else ⟨5 / 6, {0, 2, 3}⟩
  have hf : ∀ i ∈ dpEndIndices 4 2, dpTable ex1D1Points 1 3 i = some (f i) := by
    intro i hi
    rw [hend] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simpa [f] using ht2
    · simpa [f, show (3 : Fin 4) ≠ 2 by decide] using ht3
  change dpSelect ex1D1Points 1 3 = _
  rw [dpSelect_succ_eq_foldl_map ex1D1Points 1 2 f hf, hend]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f,
    ↓reduceIte, show (3 : Fin 4) ≠ 2 by decide]
  rw [updateBest_some_of_lt (by norm_num)]

/-! ### 1D Example 2: `x = [0, 2, 4, 7]`, `k = 3`, `s = 1` (`main.tex:183-224`) -/

/-- The sorted 1D point set `x = [0, 2, 4, 7]` from Section 2.5, Example 2 (`main.tex:183`). -/
def ex1D2Points : Fin 4 → ℝ := ![0, 2, 4, 7]

/-- `ex1D2Points` is strictly increasing. -/
theorem ex1D2Points_strictMono : StrictMono ex1D2Points := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ex1D2Points] <;> norm_num

/-- Exact Riesz `1`-energy of `{0, 2, 4}` in Example 2: `5 / 4` (`main.tex:189`). -/
theorem ex1D2_energy_012 :
    rieszEnergy ex1D2Points 1 ({0, 1, 2} : Finset (Fin 4)) = 5 / 4 := by
  rw [rieszEnergy_1d_one_triple ex1D2Points_strictMono (by decide) (by decide)]
  norm_num [ex1D2Points]

/-- Exact Riesz `1`-energy of `{0, 2, 7}` in Example 2: `59 / 70` (`main.tex:193`). -/
theorem ex1D2_energy_013 :
    rieszEnergy ex1D2Points 1 ({0, 1, 3} : Finset (Fin 4)) = 59 / 70 := by
  rw [rieszEnergy_1d_one_triple ex1D2Points_strictMono (by decide) (by decide)]
  norm_num [ex1D2Points]

/-- Exact Riesz `1`-energy of `{0, 4, 7}` in Example 2: `61 / 84` (`main.tex:197`). -/
theorem ex1D2_energy_023 :
    rieszEnergy ex1D2Points 1 ({0, 2, 3} : Finset (Fin 4)) = 61 / 84 := by
  rw [rieszEnergy_1d_one_triple ex1D2Points_strictMono (by decide) (by decide)]
  norm_num [ex1D2Points]

/-- Exact Riesz `1`-energy of `{2, 4, 7}` in Example 2: `31 / 30` (`main.tex:201`). -/
theorem ex1D2_energy_123 :
    rieszEnergy ex1D2Points 1 ({1, 2, 3} : Finset (Fin 4)) = 31 / 30 := by
  rw [rieszEnergy_1d_one_triple ex1D2Points_strictMono (by decide) (by decide)]
  norm_num [ex1D2Points]

/-- Brute-force verification of Example 2 (`main.tex:204`): `{0, 4, 7}` (indices `{0, 2, 3}`)
is the unique globally optimal 3-subset with exact energy `61 / 84`. -/
theorem ex1D2_bruteForce_uniqueOptimal :
    IsUniqueOptimalSubset ex1D2Points 1 3 ({0, 2, 3} : Finset (Fin 4)) := by
  rw [isUniqueOptimalSubset_iff]
  refine ⟨by decide, fun T hT hne ↦ ?_⟩
  rcases fin4_card_three_cases T hT with rfl | rfl | rfl | rfl
  · rw [ex1D2_energy_023, ex1D2_energy_012]; norm_num
  · rw [ex1D2_energy_023, ex1D2_energy_013]; norm_num
  · exact (hne rfl).elim
  · rw [ex1D2_energy_023, ex1D2_energy_123]; norm_num

/-- Exact row `r = 2` of the DP table for Example 2 (`main.tex:211-213`):
`DP(2,2) = 1/2`, `DP(3,2) = 1/4`, `DP(4,2) = 1/7`. -/
theorem ex1D2_dpTable_two :
    dpTable ex1D2Points 1 2 1 = some ⟨1 / 2, {0, 1}⟩ ∧
    dpTable ex1D2Points 1 2 2 = some ⟨1 / 4, {0, 2}⟩ ∧
    dpTable ex1D2Points 1 2 3 = some ⟨1 / 7, {0, 3}⟩ := by
  have ⟨hpos, hleft⟩ := ex1D_dist_mono_hyp ex1D2Points_strictMono
  have h1 := dpTable_two_eq_of_dist_mono ex1D2Points (by norm_num : (0 : ℝ) < 1) hpos hleft
    (p := (1 : Fin 4)) (by decide)
  have h2 := dpTable_two_eq_of_dist_mono ex1D2Points (by norm_num : (0 : ℝ) < 1) hpos hleft
    (p := (2 : Fin 4)) (by decide)
  have h3 := dpTable_two_eq_of_dist_mono ex1D2Points (by norm_num : (0 : ℝ) < 1) hpos hleft
    (p := (3 : Fin 4)) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · convert h1 using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, ex1D2Points]
  · convert h2 using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, ex1D2Points]
  · convert h3 using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, ex1D2Points]

/-- Exact row `r = 3` of the DP table for Example 2 (`main.tex:217-220`):
`DP(3,3) = 5/4` (`{0, 2, 4}`) and `DP(4,3) = 61/84` (`{0, 4, 7}`). -/
theorem ex1D2_dpTable_three :
    dpTable ex1D2Points 1 3 2 = some ⟨5 / 4, {0, 1, 2}⟩ ∧
    dpTable ex1D2Points 1 3 3 = some ⟨61 / 84, {0, 2, 3}⟩ := by
  obtain ⟨ht1, ht2, _⟩ := ex1D2_dpTable_two
  have hd12 : rieszDelta ex1D2Points 1 ({0, 1} : Finset (Fin 4)) 2 = 3 / 4 := by
    rw [rieszDelta_1d_eq ex1D2Points_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [ex1D2Points]
  have hd13 : rieszDelta ex1D2Points 1 ({0, 1} : Finset (Fin 4)) 3 = 12 / 35 := by
    rw [rieszDelta_1d_eq ex1D2Points_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [ex1D2Points]
  have hd23 : rieszDelta ex1D2Points 1 ({0, 2} : Finset (Fin 4)) 3 = 10 / 21 := by
    rw [rieszDelta_1d_eq ex1D2Points_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [ex1D2Points]
  let f : Fin 4 → DPEntry 4 := fun p ↦
    if p = 1 then ⟨1 / 2, {0, 1}⟩ else if p = 2 then ⟨1 / 4, {0, 2}⟩ else ⟨0, ∅⟩
  constructor
  · have hpred : dpPredIndices 4 1 2 = [1] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 4 1 2, dpTable ex1D2Points 1 2 p = some (f p) := by
      intro p hp; rw [hpred, List.mem_singleton] at hp; subst hp; simpa [f] using ht1
    rw [dpTable_succ_succ, dpStep_eq_foldl_map ex1D2Points 1 1 _ 2 f hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f,
      ↓reduceIte, hd12]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)
  · have hpred : dpPredIndices 4 1 3 = [1, 2] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 4 1 3, dpTable ex1D2Points 1 2 p = some (f p) := by
      intro p hp
      rw [hpred] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simpa [f] using ht1
      · simpa [f] using ht2
    rw [dpTable_succ_succ, dpStep_eq_foldl_map ex1D2Points 1 1 _ 3 f hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f,
      ↓reduceIte, show (2 : Fin 4) ≠ 1 by decide, hd13, hd23]
    rw [updateBest_some_of_lt (by norm_num)]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)

/-- Algorithm 1 (`alg:dp1d`) on Example 2 (`main.tex:223`): returns `{0, 4, 7}` with exact energy
`61 / 84`, matching the brute-force optimum. -/
theorem ex1D2_dp1D :
    dp1D ex1D2Points 1 3 = some ⟨61 / 84, {0, 2, 3}⟩ := by
  obtain ⟨ht2, ht3⟩ := ex1D2_dpTable_three
  have hend : dpEndIndices 4 2 = [2, 3] := by
    rw [dpEndIndices_eq_filter]; decide
  let f : Fin 4 → DPEntry 4 := fun i ↦
    if i = 2 then ⟨5 / 4, {0, 1, 2}⟩ else ⟨61 / 84, {0, 2, 3}⟩
  have hf : ∀ i ∈ dpEndIndices 4 2, dpTable ex1D2Points 1 3 i = some (f i) := by
    intro i hi
    rw [hend] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simpa [f] using ht2
    · simpa [f, show (3 : Fin 4) ≠ 2 by decide] using ht3
  change dpSelect ex1D2Points 1 3 = _
  rw [dpSelect_succ_eq_foldl_map ex1D2Points 1 2 f hf, hend]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f,
    ↓reduceIte, show (3 : Fin 4) ≠ 2 by decide]
  rw [updateBest_some_of_lt (by norm_num)]

/-! ### Sharpness of `k ≤ 3` optimality in 1D: 5-point counterexample for `k = 4` -/

/-- A 5-point strictly increasing 1D configuration `[0, 4, 5, 10, 11]` demonstrating that
Algorithm 1 (`alg:dp1d`) can miss the global minimum already at `k = 4, s = 1`. -/
def counterEx1DPoints : Fin 5 → ℝ := ![0, 4, 5, 10, 11]

/-- `counterEx1DPoints` is strictly increasing. -/
theorem counterEx1DPoints_strictMono : StrictMono counterEx1DPoints := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [counterEx1DPoints] <;> norm_num

/-- On `[0, 4, 5, 10, 11]` with `k = 4, s = 1`, Algorithm 1 (`alg:dp1d`) selects `{0, 5, 10, 11}`
with energy `58 / 33`, whereas `{0, 4, 10, 11}` has strictly lower energy `8087 / 4620`. Thus
exact global optimality of Algorithm 1 fails at `k = 4` (showing `dp1D_optimal_three` is sharp). -/
theorem dp1D_not_always_optimal_k_four :
    ∃ e : DPEntry 5,
      dp1D counterEx1DPoints 1 4 = some e ∧
      e.subset = {0, 2, 3, 4} ∧
      e.energy = 58 / 33 ∧
      rieszEnergy counterEx1DPoints 1 ({0, 1, 3, 4} : Finset (Fin 5)) = 8087 / 4620 ∧
      rieszEnergy counterEx1DPoints 1 ({0, 1, 3, 4} : Finset (Fin 5)) < e.energy ∧
      ¬ IsOptimalSubset counterEx1DPoints 1 4 e.subset := by
  have ⟨hpos, hleft⟩ := ex1D_dist_mono_hyp counterEx1DPoints_strictMono
  have ht21 : dpTable counterEx1DPoints 1 2 1 = some ⟨1 / 4, {0, 1}⟩ := by
    have h := dpTable_two_eq_of_dist_mono counterEx1DPoints (by norm_num : (0 : ℝ) < 1) hpos hleft
      (p := (1 : Fin 5)) (by decide)
    convert h using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, counterEx1DPoints]
  have ht22 : dpTable counterEx1DPoints 1 2 2 = some ⟨1 / 5, {0, 2}⟩ := by
    have h := dpTable_two_eq_of_dist_mono counterEx1DPoints (by norm_num : (0 : ℝ) < 1) hpos hleft
      (p := (2 : Fin 5)) (by decide)
    convert h using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, counterEx1DPoints]
  have ht23 : dpTable counterEx1DPoints 1 2 3 = some ⟨1 / 10, {0, 3}⟩ := by
    have h := dpTable_two_eq_of_dist_mono counterEx1DPoints (by norm_num : (0 : ℝ) < 1) hpos hleft
      (p := (3 : Fin 5)) (by decide)
    convert h using 2; refine DPEntry.ext ?_ rfl
    simp [Real.dist_eq, counterEx1DPoints]
  have hd12 : rieszDelta counterEx1DPoints 1 ({0, 1} : Finset (Fin 5)) 2 = 6 / 5 := by
    rw [rieszDelta_1d_eq counterEx1DPoints_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [counterEx1DPoints]
  have hd13 : rieszDelta counterEx1DPoints 1 ({0, 1} : Finset (Fin 5)) 3 = 4 / 15 := by
    rw [rieszDelta_1d_eq counterEx1DPoints_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [counterEx1DPoints]
  have hd23 : rieszDelta counterEx1DPoints 1 ({0, 2} : Finset (Fin 5)) 3 = 3 / 10 := by
    rw [rieszDelta_1d_eq counterEx1DPoints_strictMono 1 (by decide), Finset.sum_pair (by decide)]
    norm_num [counterEx1DPoints]
  let f2 : Fin 5 → DPEntry 5 := fun p ↦
    if p = 1 then ⟨1 / 4, {0, 1}⟩ else if p = 2 then ⟨1 / 5, {0, 2}⟩ else ⟨1 / 10, {0, 3}⟩
  have ht32 : dpTable counterEx1DPoints 1 3 2 = some ⟨29 / 20, {0, 1, 2}⟩ := by
    have hpred : dpPredIndices 5 1 2 = [1] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 5 1 2, dpTable counterEx1DPoints 1 2 p = some (f2 p) := by
      intro p hp; rw [hpred, List.mem_singleton] at hp; subst hp; simpa [f2] using ht21
    rw [dpTable_succ_succ, dpStep_eq_foldl_map counterEx1DPoints 1 1 _ 2 f2 hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f2,
      ↓reduceIte, hd12]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)
  have ht33 : dpTable counterEx1DPoints 1 3 3 = some ⟨1 / 2, {0, 2, 3}⟩ := by
    have hpred : dpPredIndices 5 1 3 = [1, 2] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 5 1 3, dpTable counterEx1DPoints 1 2 p = some (f2 p) := by
      intro p hp
      rw [hpred] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simpa [f2] using ht21
      · simpa [f2] using ht22
    rw [dpTable_succ_succ, dpStep_eq_foldl_map counterEx1DPoints 1 1 _ 3 f2 hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f2,
      ↓reduceIte, show (2 : Fin 5) ≠ 1 by decide, hd13, hd23]
    rw [updateBest_some_of_lt (by norm_num)]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)
  have hd012_3 : rieszDelta counterEx1DPoints 1 ({0, 1, 2} : Finset (Fin 5)) 3 = 7 / 15 := by
    rw [rieszDelta_1d_eq counterEx1DPoints_strictMono 1 (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [counterEx1DPoints]
  have hd012_4 : rieszDelta counterEx1DPoints 1 ({0, 1, 2} : Finset (Fin 5)) 4 = 185 / 462 := by
    rw [rieszDelta_1d_eq counterEx1DPoints_strictMono 1 (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [counterEx1DPoints]
  have hd023_4 : rieszDelta counterEx1DPoints 1 ({0, 2, 3} : Finset (Fin 5)) 4 = 83 / 66 := by
    rw [rieszDelta_1d_eq counterEx1DPoints_strictMono 1 (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [counterEx1DPoints]
  let f3 : Fin 5 → DPEntry 5 := fun p ↦
    if p = 2 then ⟨29 / 20, {0, 1, 2}⟩ else ⟨1 / 2, {0, 2, 3}⟩
  have ht43 : dpTable counterEx1DPoints 1 4 3 = some ⟨23 / 12, {0, 1, 2, 3}⟩ := by
    have hpred : dpPredIndices 5 2 3 = [2] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 5 2 3, dpTable counterEx1DPoints 1 3 p = some (f3 p) := by
      intro p hp; rw [hpred, List.mem_singleton] at hp; subst hp; simpa [f3] using ht32
    rw [dpTable_succ_succ, dpStep_eq_foldl_map counterEx1DPoints 1 2 _ 3 f3 hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f3,
      ↓reduceIte, hd012_3]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)
  have ht44 : dpTable counterEx1DPoints 1 4 4 = some ⟨58 / 33, {0, 2, 3, 4}⟩ := by
    have hpred : dpPredIndices 5 2 4 = [2, 3] := by
      rw [dpPredIndices_eq_filter]; decide
    have hf : ∀ p ∈ dpPredIndices 5 2 4, dpTable counterEx1DPoints 1 3 p = some (f3 p) := by
      intro p hp
      rw [hpred] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simpa [f3] using ht32
      · simpa [f3, show (3 : Fin 5) ≠ 2 by decide] using ht33
    rw [dpTable_succ_succ, dpStep_eq_foldl_map counterEx1DPoints 1 2 _ 4 f3 hf, hpred]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f3,
      ↓reduceIte, show (3 : Fin 5) ≠ 2 by decide, hd012_4, hd023_4]
    rw [updateBest_some_of_lt (by norm_num)]
    congr 1; refine DPEntry.ext (by norm_num) (by decide)
  have hdp4 : dp1D counterEx1DPoints 1 4 = some ⟨58 / 33, {0, 2, 3, 4}⟩ := by
    have hend : dpEndIndices 5 3 = [3, 4] := by
      rw [dpEndIndices_eq_filter]; decide
    let f4 : Fin 5 → DPEntry 5 := fun i ↦
      if i = 3 then ⟨23 / 12, {0, 1, 2, 3}⟩ else ⟨58 / 33, {0, 2, 3, 4}⟩
    have hf : ∀ i ∈ dpEndIndices 5 3, dpTable counterEx1DPoints 1 4 i = some (f4 i) := by
      intro i hi
      rw [hend] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simpa [f4] using ht43
      · simpa [f4, show (4 : Fin 5) ≠ 3 by decide] using ht44
    change dpSelect counterEx1DPoints 1 4 = _
    rw [dpSelect_succ_eq_foldl_map counterEx1DPoints 1 3 f4 hf, hend]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, updateBest_none, f4,
      ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide]
    rw [updateBest_some_of_lt (by norm_num)]
  have hbf : rieszEnergy counterEx1DPoints 1 ({0, 1, 3, 4} : Finset (Fin 5)) = 8087 / 4620 := by
    rw [rieszEnergy_1d_one_quad counterEx1DPoints_strictMono (by decide) (by decide) (by decide)]
    norm_num [counterEx1DPoints]
  have hdp_energy :
      rieszEnergy counterEx1DPoints 1 ({0, 2, 3, 4} : Finset (Fin 5)) = 58 / 33 := by
    rw [rieszEnergy_1d_one_quad counterEx1DPoints_strictMono (by decide) (by decide) (by decide)]
    norm_num [counterEx1DPoints]
  refine ⟨⟨58 / 33, {0, 2, 3, 4}⟩, hdp4, rfl, rfl, hbf, by rw [hbf]; norm_num, ?_⟩
  intro hopt
  have hle := ((isOptimalSubset_iff _ _ _ _).mp hopt).2 ({0, 1, 3, 4} : Finset (Fin 5)) (by decide)
  rw [hdp_energy, hbf] at hle
  norm_num at hle

end Papers.arxiv_2502_01163

end
