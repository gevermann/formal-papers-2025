module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Sierpiński Triangle", arXiv:2510.06493, https://arxiv.org/abs/2510.06493. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06493.Defs

import Mathlib.Tactic

/-!
# Upward Super-Tile Phase Intersections and Additivity

This module proves the eight pairwise phase intersection lemmas for upward-oriented subpattern
shapes (`upFull`, `upTop`, `upLower`, `upAll`) and derives the upward additivity formula
$$|P(\alpha, T, n)| + 6 = \sum_{(r, c) \in I} |P_{r,c}(\alpha, T, n)|.$$

## Main declarations

* `inter_upFull_even`, `inter_upFull_odd`: pairwise intersections for uncut upward patterns.
* `inter_upTop_even`, `inter_upTop_odd`: pairwise intersections for top-cut upward patterns.
* `inter_upLower_even`, `inter_upLower_odd`: pairwise intersections for lower-cut upward patterns.
* `inter_upAll_even`, `inter_upAll_odd`: pairwise intersections for all-corner-cut patterns.
* `additivity_upward`, `additivity_upward_int`: upward additivity theorem (Theorem 1).

## Source correspondence

* Section 3 (`SierpinskiComplexity.tex`, lines 488–502 and 696–905).
-/

public section

namespace Papers.arxiv_2510_06493

/-! ### Bitwise helpers and explicit phase witnesses -/

private lemma testBit_mul_two_pow_add_lt {k q r : ℕ} (hr : r < 2 ^ k) :
    (q * 2 ^ k + r).testBit k = decide (q % 2 = 1) := by
  induction k generalizing q r with
  | zero => cases r with | zero => simp | succ => omega
  | succ k ih =>
    rw [Nat.pow_succ'] at hr ⊢
    have hdiv : (q * (2 * 2 ^ k) + r) / 2 = q * 2 ^ k + r / 2 := by
      rw [show q * (2 * 2 ^ k) = (q * 2 ^ k) * 2 by ring]; omega
    rw [Nat.testBit_succ, hdiv]; exact ih (by omega)

private lemma testBit_eq_false_of_lt {x k : ℕ} (hx : x < 2 ^ k) : x.testBit k = false := by
  induction k generalizing x with
  | zero => cases x with | zero => rfl | succ => omega
  | succ k ih => rw [Nat.testBit_succ]; apply ih; rw [Nat.pow_succ'] at hx; omega

private lemma testBit_mul_two_pow_add_of_lt {k q r i : ℕ} (hi : i < k) :
    (q * 2 ^ k + r).testBit i = r.testBit i := by
  induction k generalizing q r i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.pow_succ']
      rw [show q * (2 * 2 ^ k) = 2 * (q * 2 ^ k) by ring, Nat.mul_add_mod]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.pow_succ',
        show (q * (2 * 2 ^ k) + r) / 2 = q * 2 ^ k + r / 2 by
          rw [show q * (2 * 2 ^ k) = (q * 2 ^ k) * 2 by ring]; omega]
      exact ih (by omega)

private lemma two_mul_pow_add_and_ne {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (2 * 2 ^ k + a) &&& (2 ^ k + b) ≠ 2 ^ k + b := by
  intro h; have hi := congrArg (fun x ↦ x.testBit k) h
  rw [Nat.testBit_and, testBit_mul_two_pow_add_lt ha,
    show 2 ^ k + b = 1 * 2 ^ k + b by ring, testBit_mul_two_pow_add_lt hb] at hi
  simp at hi

private lemma three_mul_pow_add_and_ne_of_lt {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (hab : a < b) : (3 * 2 ^ k + a) &&& (2 ^ k + b) ≠ 2 ^ k + b := by
  intro h
  have hand : a &&& b = b := by
    apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_and]
    by_cases ht : t < k
    · have hi := congrArg (fun x ↦ x.testBit t) h
      rw [Nat.testBit_and, show 2 ^ k + b = 1 * 2 ^ k + b by ring] at hi
      rwa [testBit_mul_two_pow_add_of_lt ht, testBit_mul_two_pow_add_of_lt ht] at hi
    · have hk : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [testBit_eq_false_of_lt (lt_of_lt_of_le ha hk),
        testBit_eq_false_of_lt (lt_of_lt_of_le hb hk)]
  have hle : b ≤ a := by rw [← hand]; exact Nat.and_le_left
  omega

private lemma land_two_pow_sub_one_add {k x : ℕ} (hx : x < 2 ^ k) : (2 ^ k - 1) &&& x = x := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi : i < k
  · simp [Nat.testBit_two_pow_sub_one, hi]
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [testBit_eq_false_of_lt (lt_of_lt_of_le hx hk)]

private lemma pow_three_facts (m : ℕ) :
    2 * m + 4 ≤ 2 ^ (m + 3) ∧ 2 ^ (m + 3) = 4 * 2 ^ (m + 1) ∧
      2 ^ (m + 5) = 4 * 2 ^ (m + 3) := by
  have hle : 2 * m + 4 ≤ 2 ^ (m + 3) := by
    induction m with | zero => norm_num | succ m ih => rw [Nat.pow_succ']; omega
  refine ⟨hle, ?_, ?_⟩ <;> [rw [show m + 3 = m + 1 + 2 by omega, Nat.pow_add];
    rw [show m + 5 = m + 3 + 2 by omega, Nat.pow_add]] <;> ring

private lemma triPattern_eq_of_mem {α : PatternShape} {m : ℕ} {p q : TriPattern α m}
    (h : ∀ i j, inShape α m i j → p.cell i j = q.cell i j) : p = q := by
  ext i j; by_cases hij : inShape α m i j
  · exact h i j hij
  · rw [p.cell_eq_false_of_not_mem i j hij, q.cell_eq_false_of_not_mem i j hij]

private lemma unfilledPattern_mem_phase {α : PatternShape} (hup : α.isUpward = true)
    (r c m : ℕ) (hc : c % 2 = 0) : unfilledPattern α m ∈ phasePatternSet r c α m := by
  rw [mem_phasePatternSet_upward hup]
  set N := 2 ^ (m + 3); obtain ⟨hN, hN4, _⟩ := pow_three_facts m
  refine ⟨2 * N + r % 2, 2 * N + c % 4,
    (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨by omega, by omega⟩, by omega, by omega, ?_⟩
  apply triPattern_eq_of_mem; intro i j hij
  rw [extractPattern_cell_of_upward hup hij, unfilledPattern_cell]
  have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  rw [sierpinskiTriangle_eq_bitwise, eq_comm, decide_eq_false_iff_not]
  rintro ⟨_, _, hland⟩
  rw [show 2 * N + r % 2 + i = 2 * 2 ^ (m + 3) + (r % 2 + i) by dsimp [N]; ring,
    show (2 * N + c % 4 + j) / 2 = 2 ^ (m + 3) + (c % 4 + j) / 2 by omega] at hland
  exact two_mul_pow_add_and_ne (by omega) (by omega) hland

private lemma topCorner_mem {α : PatternShape} (hup : α.isUpward = true)
    {m c₀ : ℕ} (hm : 1 ≤ m) (hc₀ : c₀ = 0 ∨ c₀ = 2) :
    topCornerPattern α m ∈ phasePatternSet 1 c₀ α m := by
  rw [mem_phasePatternSet_upward hup]; set K := m + 2; set N := 2 * 2 ^ K
  obtain ⟨hN, hN4, _⟩ := pow_three_facts m
  have hN_eq : N = 2 ^ (m + 3) := by
    dsimp [N, K]; rw [show m + 3 = m + 2 + 1 by omega, Nat.pow_add]; ring
  refine ⟨N - 1, N + c₀, (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨by omega, by omega⟩,
    by omega, by rcases hc₀ with rfl | rfl <;> omega, ?_⟩
  apply triPattern_eq_of_mem; intro i j hij
  rw [extractPattern_cell_of_upward hup hij, topCornerPattern_cell, ite_eq_left hij]
  have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  by_cases h0 : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [sierpinskiTriangle_eq_bitwise, show decide (0 = 0 ∧ 0 = 0) = true by decide,
      eq_comm, decide_eq_true_iff]
    refine ⟨by omega, by omega, ?_⟩
    rw [show (N + c₀ + 0) / 2 = 2 ^ K + c₀ / 2 by omega, hN_eq]
    exact land_two_pow_sub_one_add (by rw [← hN_eq]; omega)
  · rw [sierpinskiTriangle_eq_bitwise, decide_eq_decide]; simp only [h0, false_iff, not_and]
    intro _ _ hland
    rw [show N - 1 + i = 2 * 2 ^ K + (i - 1) by omega,
      show (N + c₀ + j) / 2 = 2 ^ K + (c₀ + j) / 2 by omega] at hland
    exact two_mul_pow_add_and_ne (by omega) (by omega) hland

private lemma topCutPair_mem {α : PatternShape} (hα : α = .upTop ∨ α = .upAll)
    {m c₀ : ℕ} (hm : 2 ≤ m) (hc₀ : c₀ = 0 ∨ c₀ = 2) :
    topCutPairPattern α m ∈ phasePatternSet 0 c₀ α m := by
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  rw [mem_phasePatternSet_upward hup]; set K := m + 2; set N := 2 * 2 ^ K
  obtain ⟨hN, hN4, _⟩ := pow_three_facts m
  have hN_eq : N = 2 ^ (m + 3) := by
    dsimp [N, K]; rw [show m + 3 = m + 2 + 1 by omega, Nat.pow_add]; ring
  refine ⟨N - 2, N + c₀, (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨by omega, by omega⟩,
    by omega, by rcases hc₀ with rfl | rfl <;> omega, ?_⟩
  apply triPattern_eq_of_mem; intro i j hij
  rw [extractPattern_cell_of_upward hup hij, topCutPairPattern_cell, ite_eq_left hij]
  have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  have hi1 : 1 ≤ i := by
    rcases hα with rfl | rfl <;> simp only [inShape_upTop, inShape_upAll] at hij <;> omega
  by_cases hp : i = 1 ∧ (j = 0 ∨ j = 2)
  · obtain ⟨rfl, hj⟩ := hp
    have ht : decide (1 = 1 ∧ (j = 0 ∨ j = 2)) = true := by rcases hj with rfl | rfl <;> decide
    rw [sierpinskiTriangle_eq_bitwise, ht, eq_comm, decide_eq_true_iff]
    refine ⟨by omega, by omega, ?_⟩
    rw [show N - 2 + 1 = 2 ^ (m + 3) - 1 by omega,
      show (N + c₀ + j) / 2 = 2 ^ K + (c₀ + j) / 2 by omega]
    exact land_two_pow_sub_one_add (by rw [← hN_eq]; omega)
  · rw [sierpinskiTriangle_eq_bitwise, decide_eq_decide]; simp only [hp, false_iff]
    by_cases hi2 : 2 ≤ i
    · intro ⟨_, _, hland⟩
      rw [show N - 2 + i = 2 * 2 ^ K + (i - 2) by omega,
        show (N + c₀ + j) / 2 = 2 ^ K + (c₀ + j) / 2 by omega] at hland
      exact two_mul_pow_add_and_ne (by omega) (by omega) hland
    · have hi_eq : i = 1 := by omega
      have hj_eq : j = 1 := by omega
      subst hi_eq; subst hj_eq; omega

private lemma three_mul_pow_add_and {k a : ℕ} (ha : a < 2 ^ k) :
    (3 * 2 ^ k + a) &&& (2 ^ k + a) = 2 ^ k + a := by
  apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_and]
  by_cases ht : t < k
  · rw [show 2 ^ k + a = 1 * 2 ^ k + a by ring,
      testBit_mul_two_pow_add_of_lt ht, testBit_mul_two_pow_add_of_lt ht, Bool.and_self]
  · by_cases htk : t = k
    · subst htk
      rw [show 2 ^ t + a = 1 * 2 ^ t + a by ring,
        testBit_mul_two_pow_add_lt ha, testBit_mul_two_pow_add_lt ha]; decide
    · have hk1 : 2 ^ (k + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt : 2 ^ k + a < 2 ^ t := by rw [Nat.pow_succ'] at hk1; omega
      simp [testBit_eq_false_of_lt hlt]

private lemma inShape_reflect {α : PatternShape} (hup : α.isUpward = true) {m i j : ℕ}
    (hij : inShape α m i j) : inShape α m i (2 * i - j) := by
  cases α
  · simp only [inShape_upFull] at hij ⊢; exact ⟨hij.1, by omega⟩
  · simp only [inShape_upTop] at hij ⊢; exact ⟨hij.1, by omega, fun ⟨hi0, _⟩ ↦ by omega⟩
  · simp only [inShape_upLower] at hij ⊢
    exact ⟨hij.1, by omega, fun ⟨him, hj⟩ ↦ hij.2.2 ⟨him, by omega⟩⟩
  · simp only [inShape_upAll] at hij ⊢
    exact ⟨hij.1, by omega, fun ⟨hi0, _⟩ ↦ by omega, fun ⟨him, hj⟩ ↦ hij.2.2.2 ⟨him, by omega⟩⟩
  · simp at hup

private lemma reflect_extractPattern {α : PatternShape} (hup : α.isUpward = true)
    {m R C : ℕ} {p : TriPattern α m} (hR : R + m ≤ 2 ^ (m + 5))
    (hCR : C + 2 * (m - 1) ≤ 2 * R) (hp : p = extractPattern sierpinskiTriangle α R C m) :
    (extractPattern sierpinskiTriangle α R (2 * R - C) m).cell =
      fun i j ↦ if inShape α m i j then p.cell i (2 * i - j) else false := by
  funext i j
  by_cases hij : inShape α m i j
  · have hij' := inShape_reflect hup hij
    have hi := inShape_lt_height hij
    have hle := ((inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)).2
    have hRi : R + i < 2 ^ (m + 5) := by omega
    rw [extractPattern_cell_of_upward hup hij, hp, extractPattern_cell_of_upward hup hij',
      ite_eq_left hij, sierpinskiTriangle_eq_superTile (m + 5) (R + i) _ hRi,
      sierpinskiTriangle_eq_superTile (m + 5) (R + i) _ hRi,
      show 2 * R - C + j = 2 * (R + i) - (C + (2 * i - j)) by omega]
    exact sierpinskiSuperTile_reflect (m + 5) (R + i) (C + (2 * i - j)) hRi (by omega)
  · rw [extractPattern_cell_of_not_mem hij, ite_eq_right hij]

private lemma reflect_mem_phasePatternSet {α : PatternShape} (hup : α.isUpward = true)
    {m R C r c : ℕ} {p q : TriPattern α m} (hpos : IsValidGridPos α R C m)
    (hRm : R + m ≤ 2 ^ (m + 5)) (hCR : C + 2 * (m - 1) ≤ 2 * R)
    (hp : p = extractPattern sierpinskiTriangle α R C m) (hr : R % 2 = r % 2)
    (hc : (2 * R - C) % 4 = c % 4)
    (hq : ∀ i j, inShape α m i j → q.cell i j = p.cell i (2 * i - j)) :
    q ∈ phasePatternSet r c α m := by
  rw [isValidGridPos_of_isUpward hup] at hpos
  have hcell := reflect_extractPattern hup hRm hCR hp
  rw [mem_phasePatternSet_upward hup]
  refine ⟨R, 2 * R - C, (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨by omega, by omega⟩,
    hr, hc, triPattern_eq_of_mem fun i j hij ↦ ?_⟩
  rw [congrFun (congrFun hcell i) j, ite_eq_left hij, hq i j hij]

private lemma bot_cell_false {m d off i j : ℕ} (hd : d = 0 ∨ d = 1) (ho : off ≤ m - 1)
    (hi : i < m) (hj : j ≤ 2 * i) (hj2 : j % 2 = 0) (hne : i < off + j / 2) :
    sierpinskiTriangle (3 * 2 ^ (m + 3) + d - off + i) (2 * 2 ^ (m + 3) + 2 * d + j) =
      false := by
  set N := 2 ^ (m + 3); obtain ⟨hN, _, _⟩ := pow_three_facts m
  rw [sierpinskiTriangle_eq_bitwise, decide_eq_false_iff_not]
  rintro ⟨_, _, hland⟩
  rw [show (2 * N + 2 * d + j) / 2 = 2 ^ (m + 3) + (d + j / 2) by omega] at hland
  by_cases hi1 : 3 * N ≤ 3 * N + d - off + i
  · rw [show 3 * N + d - off + i = 3 * 2 ^ (m + 3) + (3 * N + d - off + i - 3 * N) by omega]
      at hland
    exact three_mul_pow_add_and_ne_of_lt (by omega) (by omega) (by omega) hland
  · rw [show 3 * N + d - off + i = 2 * 2 ^ (m + 3) + (N + d + i - off) by omega] at hland
    exact two_mul_pow_add_and_ne (by omega) (by omega) hland

private lemma botLeftCorner_witness {α : PatternShape} (hup : α.isUpward = true)
    {m d : ℕ} (hm : 2 ≤ m) (hd : d = 0 ∨ d = 1) :
    ∃ R C, IsValidGridPos α R C m ∧ R + m ≤ 2 ^ (m + 5) ∧ C + 2 * (m - 1) ≤ 2 * R ∧
      R % 2 = (m + 1 + d) % 2 ∧ C % 4 = (2 * d) % 4 ∧
      botLeftCornerPattern α m = extractPattern sierpinskiTriangle α R C m := by
  set N := 2 ^ (m + 3); obtain ⟨hN, hN4, hpow5⟩ := pow_three_facts m
  refine ⟨3 * N + d - (m - 1), 2 * N + 2 * d,
    (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨by omega, by omega⟩,
    by omega, by omega, by omega, by omega, triPattern_eq_of_mem fun i j hij ↦ ?_⟩
  rw [extractPattern_cell_of_upward hup hij, botLeftCornerPattern_cell, ite_eq_left hij]
  have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  by_cases hp : i = m - 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hp
    rw [sierpinskiTriangle_eq_bitwise, show decide (m - 1 = m - 1 ∧ 0 = 0) = true by simp,
      eq_comm, decide_eq_true_iff]
    refine ⟨by omega, by omega, ?_⟩
    rw [show 3 * N + d - (m - 1) + (m - 1) = 3 * N + d by omega,
      show (2 * N + 2 * d + 0) / 2 = N + d by omega]
    exact three_mul_pow_add_and (by omega)
  · rw [decide_eq_false hp, eq_comm]
    by_cases hj2 : j % 2 = 1
    · exact sierpinskiTriangle_odd_col _ _ (by omega)
    · exact bot_cell_false hd (by omega) hij'.1 hij'.2 (by omega) (by omega)

private lemma botLeftCutPair_witness {α : PatternShape} (hα : α = .upLower ∨ α = .upAll)
    {m d : ℕ} (hm : 3 ≤ m) (hd : d = 0 ∨ d = 1) :
    ∃ R C, IsValidGridPos α R C m ∧ R + m ≤ 2 ^ (m + 5) ∧ C + 2 * (m - 1) ≤ 2 * R ∧
      R % 2 = (m + d) % 2 ∧ C % 4 = (2 * d) % 4 ∧
      botLeftCutPairPattern α m = extractPattern sierpinskiTriangle α R C m := by
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  set N := 2 ^ (m + 3); obtain ⟨hN, hN4, hpow5⟩ := pow_three_facts m
  refine ⟨3 * N + d - (m - 2), 2 * N + 2 * d,
    (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨by omega, by omega⟩,
    by omega, by omega, by omega, by omega, triPattern_eq_of_mem fun i j hij ↦ ?_⟩
  rw [extractPattern_cell_of_upward hup hij, botLeftCutPairPattern_cell, ite_eq_left hij]
  have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  have hne : ¬ (i = m - 1 ∧ j = 0) := by
    rcases hα with rfl | rfl <;> simp only [inShape_upLower, inShape_upAll] at hij <;> omega
  by_cases hp : (i = m - 2 ∧ j = 0) ∨ (i = m - 1 ∧ j = 2)
  · rw [decide_eq_true hp, sierpinskiTriangle_eq_bitwise, eq_comm, decide_eq_true_iff]
    refine ⟨by omega, by omega, ?_⟩
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show 3 * N + d - (m - 2) + (m - 2) = 3 * N + d by omega,
        show (2 * N + 2 * d + 0) / 2 = N + d by omega]
      exact three_mul_pow_add_and (by omega)
    · rw [show 3 * N + d - (m - 2) + (m - 1) = 3 * N + (d + 1) by omega,
        show (2 * N + 2 * d + 2) / 2 = N + (d + 1) by omega]
      exact three_mul_pow_add_and (by omega)
  · rw [decide_eq_false hp, eq_comm]
    by_cases hj2 : j % 2 = 1
    · exact sierpinskiTriangle_odd_col _ _ (by omega)
    · exact bot_cell_false hd (by omega) hij'.1 hij'.2 (by omega) (by omega)

private lemma botLeftCorner_mem {α : PatternShape} (hup : α.isUpward = true) {m r c : ℕ}
    (hm : 2 ≤ m) (hc : c % 4 = 2 * ((r + m + 1) % 2)) :
    botLeftCornerPattern α m ∈ phasePatternSet r c α m := by
  obtain ⟨R, C, hpos, _, _, hR, hC, hp⟩ :=
    botLeftCorner_witness hup hm (by omega : (r + m + 1) % 2 = 0 ∨ (r + m + 1) % 2 = 1)
  rw [mem_phasePatternSet_upward hup]; exact ⟨R, C, hpos, by omega, by omega, hp⟩

private lemma botRightCorner_mem {α : PatternShape} (hup : α.isUpward = true) {m r c : ℕ}
    (hm : 2 ≤ m) (hc : c % 4 = (2 * (m + 1)) % 4) :
    botRightCornerPattern α m ∈ phasePatternSet r c α m := by
  obtain ⟨R, C, hpos, hRm, hCR, hR, hC, hp⟩ :=
    botLeftCorner_witness hup hm (by omega : (r + m + 1) % 2 = 0 ∨ (r + m + 1) % 2 = 1)
  refine reflect_mem_phasePatternSet hup hpos hRm hCR hp (by omega) (by omega) fun i j hij ↦ ?_
  have hf := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  rw [botRightCornerPattern_cell, ite_eq_left hij, botLeftCornerPattern_cell,
    ite_eq_left (inShape_reflect hup hij)]
  congr 1; apply propext; omega

private lemma botLeftCutPair_mem {α : PatternShape} (hα : α = .upLower ∨ α = .upAll)
    {m r c : ℕ} (hm : 3 ≤ m) (hc : c % 4 = 2 * ((r + m) % 2)) :
    botLeftCutPairPattern α m ∈ phasePatternSet r c α m := by
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  obtain ⟨R, C, hpos, _, _, hR, hC, hp⟩ :=
    botLeftCutPair_witness hα hm (by omega : (r + m) % 2 = 0 ∨ (r + m) % 2 = 1)
  rw [mem_phasePatternSet_upward hup]; exact ⟨R, C, hpos, by omega, by omega, hp⟩

private lemma botRightCutPair_mem {α : PatternShape} (hα : α = .upLower ∨ α = .upAll)
    {m r c : ℕ} (hm : 3 ≤ m) (hc : c % 4 = (2 * m) % 4) :
    botRightCutPairPattern α m ∈ phasePatternSet r c α m := by
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  obtain ⟨R, C, hpos, hRm, hCR, hR, hC, hp⟩ :=
    botLeftCutPair_witness hα hm (by omega : (r + m) % 2 = 0 ∨ (r + m) % 2 = 1)
  refine reflect_mem_phasePatternSet hup hpos hRm hCR hp (by omega) (by omega) fun i j hij ↦ ?_
  have hf := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  rw [botRightCutPairPattern_cell, ite_eq_left hij, botLeftCutPairPattern_cell,
    ite_eq_left (inShape_reflect hup hij)]
  congr 1; apply propext; omega

/-! ### Single-phase super-tile propagation laws -/

private lemma inShape_of_interior {α : PatternShape} (hup : α.isUpward = true) (m i j : ℕ)
    (hi : i < m := by omega) (hj : j ≤ 2 * i := by omega)
    (h0 : ¬ (i = 0 ∧ j = 0) := by omega)
    (hm : ¬ (i = m - 1 ∧ (j = 0 ∨ j = 2 * (m - 1))) := by omega) : inShape α m i j := by
  cases α
  · rw [inShape_upFull]; exact ⟨hi, hj⟩
  · rw [inShape_upTop]; exact ⟨hi, hj, h0⟩
  · rw [inShape_upLower]; exact ⟨hi, hj, hm⟩
  · rw [inShape_upAll]; exact ⟨hi, hj, h0, hm⟩
  · simp at hup

private lemma inShape_not_mem_corner_iff {α : PatternShape} (hup : α.isUpward = true)
    {m i j : ℕ} (hi : i < m) (hj : j ≤ 2 * i) (h0 : ¬ (i = 0 ∧ j = 0))
    (hnot : ¬ inShape α m i j) : i = m - 1 ∧ (j = 0 ∨ j = 2 * (m - 1)) := by
  by_contra h; exact hnot (inShape_of_interior hup m i j hi hj h0 h)

private lemma phase_odd_col_false {r c m i j : ℕ} {α : PatternShape} (hup : α.isUpward = true)
    {u : TriPattern α m} (hu : u ∈ phasePatternSet r c α m) (hj : j % 2 = 1) :
    u.cell i j = false := by
  by_cases hij : inShape α m i j
  · rw [mem_phasePatternSet_upward hup] at hu; rcases hu with ⟨R, C, hpos, _, _, rfl⟩
    rw [isValidGridPos_of_isUpward hup] at hpos; rw [extractPattern_cell_of_upward hup hij]
    exact sierpinskiTriangle_odd_col (R + i) (C + j) (by omega)
  · exact u.cell_eq_false_of_not_mem i j hij

private lemma phase_kill_cell {r c m i j : ℕ} {α : PatternShape} (hup : α.isUpward = true)
    {u : TriPattern α m} (hu : u ∈ phasePatternSet r c α m) (hij : inShape α m i j)
    (hR : (r + i) % 2 = 0 := by omega) (hC : (c + j) % 4 = 2 := by omega) :
    u.cell i j = false := by
  rw [mem_phasePatternSet_upward hup] at hu; rcases hu with ⟨R, C, _, hR', hC', rfl⟩
  rw [extractPattern_cell_of_upward hup hij, show R + i = 2 * ((R + i) / 2) by omega,
    show C + j = 4 * ((C + j) / 4) + 2 by omega]
  exact sierpinskiTriangle_even_two_mod_four _ _

private lemma phase_val {r' c' : ℕ} (hc : c' % 2 = 0)
    (hbad : ¬ (r' % 2 = 0 ∧ c' % 4 = 2)) :
    sierpinskiTriangle r' c' = sierpinskiTriangle (r' / 2) (2 * (c' / 4)) := by
  rcases (by omega : (r' % 2 = 0 ∧ c' % 4 = 0) ∨ (r' % 2 = 1 ∧ c' % 4 = 0) ∨
    (r' % 2 = 1 ∧ c' % 4 = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · conv_lhs => rw [show r' = 2 * (r' / 2) by omega, show c' = 4 * (c' / 4) by omega]
    exact sierpinskiTriangle_even_four_mul _ _
  · conv_lhs => rw [show r' = 2 * (r' / 2) + 1 by omega, show c' = 4 * (c' / 4) by omega]
    exact sierpinskiTriangle_odd_four_mul _ _
  · conv_lhs => rw [show r' = 2 * (r' / 2) + 1 by omega, show c' = 4 * (c' / 4) + 2 by omega]
    exact sierpinskiTriangle_odd_four_mul_add_two _ _

private lemma phase_cell_eq {r c m i₁ j₁ i₂ j₂ : ℕ} {α : PatternShape}
    (hup : α.isUpward = true) {u : TriPattern α m} (hu : u ∈ phasePatternSet r c α m)
    (h1 : inShape α m i₁ j₁) (h2 : inShape α m i₂ j₂) (hc : c % 2 = 0 := by decide)
    (hj1 : j₁ % 2 = 0 := by omega) (hj2 : j₂ % 2 = 0 := by omega)
    (hb1 : ¬ ((r + i₁) % 2 = 0 ∧ (c + j₁) % 4 = 2) := by omega)
    (hb2 : ¬ ((r + i₂) % 2 = 0 ∧ (c + j₂) % 4 = 2) := by omega)
    (hi : (r % 2 + i₁) / 2 = (r % 2 + i₂) / 2 := by omega)
    (hj : (c % 4 + j₁) / 4 = (c % 4 + j₂) / 4 := by omega) :
    u.cell i₁ j₁ = u.cell i₂ j₂ := by
  rw [mem_phasePatternSet_upward hup] at hu; rcases hu with ⟨R, C, _, hR, hC, rfl⟩
  have hi1 : (R + i₁) / 2 = R / 2 + (r % 2 + i₁) / 2 := by omega
  have hi2 : (R + i₂) / 2 = R / 2 + (r % 2 + i₂) / 2 := by omega
  have hj1' : (C + j₁) / 4 = C / 4 + (c % 4 + j₁) / 4 := by omega
  have hj2' : (C + j₂) / 4 = C / 4 + (c % 4 + j₂) / 4 := by omega
  rw [extractPattern_cell_of_upward hup h1, extractPattern_cell_of_upward hup h2]
  conv_lhs => rw [phase_val (by omega) (by omega), hi1, hj1', hi, hj]
  conv_rhs => rw [phase_val (by omega) (by omega), hi2, hj2']

/-! ### Core pairwise grid-cell elimination lemmas -/

private lemma kill_00_10 {α : PatternShape} (hup : α.isUpward = true) {m : ℕ} (hm : 2 ≤ m)
    {u : TriPattern α m} (h00 : u ∈ phasePatternSet 0 0 α m)
    (h10 : u ∈ phasePatternSet 1 0 α m) :
    (∀ i j, inShape α m i j → (m % 2 = 1 → ¬ (i = m - 1 ∧ j = 2 * (m - 1))) →
      (m % 2 = 0 → ¬ ((i = m - 2 ∧ j = 2 * (m - 2)) ∨ (i = m - 1 ∧ j = 2 * (m - 2)))) →
      u.cell i j = false) ∧
    (m % 2 = 0 → inShape α m (m - 2) (2 * (m - 2)) → inShape α m (m - 1) (2 * (m - 2)) →
      u.cell (m - 2) (2 * (m - 2)) = u.cell (m - 1) (2 * (m - 2))) ∧
    (m % 2 = 0 → inShape α m (m - 1) (2 * (m - 1)) →
      u.cell (m - 1) (2 * (m - 2)) = false) := by
  refine ⟨?_, fun _ h1 h2 ↦ phase_cell_eq hup h00 h1 h2, fun _ hR ↦ ?_⟩
  · intro i j hij hodd heven
    have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
    by_cases hj2 : j % 2 = 1
    · exact phase_odd_col_false hup h00 hj2
    · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · by_cases him : i + 1 < m
          · by_cases hnext : inShape α m (i + 1) (j + 2)
            · rw [phase_cell_eq hup h00 hij hnext]; exact phase_kill_cell hup h10 hnext
            · have hbd := inShape_not_mem_corner_iff hup him (by omega) (by omega) hnext
              exfalso; apply heven (by omega); left; omega
          · by_cases hlt : j + 2 ≤ 2 * i
            · have hnext := inShape_of_interior hup m i (j + 2)
              rw [phase_cell_eq hup h10 hij hnext]; exact phase_kill_cell hup h00 hnext
            · exfalso; apply hodd (by omega); omega
        · by_cases hnext : inShape α m i (j + 2)
          · rw [phase_cell_eq hup h00 hij hnext]; exact phase_kill_cell hup h10 hnext
          · have hbd := inShape_not_mem_corner_iff hup hij'.1 (by omega) (by omega) hnext
            exfalso; apply heven (by omega); right; omega
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · exact phase_kill_cell hup h00 hij
        · exact phase_kill_cell hup h10 hij
  · by_cases h1 : inShape α m (m - 1) (2 * (m - 2))
    · rw [phase_cell_eq hup h00 h1 hR]; exact phase_kill_cell hup h10 hR
    · exact u.cell_eq_false_of_not_mem _ _ h1

private lemma kill_00_12 {α : PatternShape} (hup : α.isUpward = true) {m : ℕ} (hm : 2 ≤ m)
    {u : TriPattern α m} (h00 : u ∈ phasePatternSet 0 0 α m)
    (h12 : u ∈ phasePatternSet 1 2 α m) :
    (∀ i j, inShape α m i j → (m % 2 = 1 → ¬ (i = m - 1 ∧ j = 0)) →
      (m % 2 = 0 → ¬ ((i = m - 2 ∧ j = 0) ∨ (i = m - 1 ∧ j = 2))) →
      u.cell i j = false) ∧
    (m % 2 = 0 → inShape α m (m - 2) 0 → inShape α m (m - 1) 2 →
      u.cell (m - 2) 0 = u.cell (m - 1) 2) ∧
    (m % 2 = 0 → inShape α m (m - 1) 0 → u.cell (m - 1) 2 = false) := by
  refine ⟨?_, fun _ h1 h2 ↦ phase_cell_eq hup h00 h1 h2, fun _ hL ↦ ?_⟩
  · intro i j hij hodd heven
    have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
    by_cases hj2 : j % 2 = 1
    · exact phase_odd_col_false hup h00 hj2
    · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · by_cases him : i + 1 < m
          · by_cases hnext : inShape α m (i + 1) j
            · rw [phase_cell_eq hup h00 hij hnext]; exact phase_kill_cell hup h12 hnext
            · have hbd := inShape_not_mem_corner_iff hup him (by omega) (by omega) hnext
              exfalso; apply heven (by omega); left; omega
          · by_cases hj4 : 4 ≤ j
            · have hnext := inShape_of_interior hup m i (j - 2)
              rw [phase_cell_eq hup h12 hij hnext]; exact phase_kill_cell hup h00 hnext
            · exfalso; apply hodd (by omega); omega
        · exact phase_kill_cell hup h12 hij
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · exact phase_kill_cell hup h00 hij
        · by_cases hnext : inShape α m i (j - 2)
          · rw [phase_cell_eq hup h00 hij hnext]; exact phase_kill_cell hup h12 hnext
          · have hbd := inShape_not_mem_corner_iff hup hij'.1 (by omega) (by omega) hnext
            exfalso; apply heven (by omega); right; omega
  · by_cases h2 : inShape α m (m - 1) 2
    · rw [phase_cell_eq hup h00 h2 hL]; exact phase_kill_cell hup h12 hL
    · exact u.cell_eq_false_of_not_mem _ _ h2

private lemma kill_00_22 {α : PatternShape} (hup : α.isUpward = true) {m : ℕ} (hm : 2 ≤ m)
    {u : TriPattern α m} (h00 : u ∈ phasePatternSet 0 0 α m)
    (h22 : u ∈ phasePatternSet 2 2 α m) :
    (∀ i j, inShape α m i j → ¬ (i = 1 ∧ (j = 0 ∨ j = 2)) → u.cell i j = false) ∧
    (inShape α m 1 0 → inShape α m 1 2 → u.cell 1 0 = u.cell 1 2) ∧
    (inShape α m 0 0 → u.cell 1 0 = false) := by
  refine ⟨?_, fun h1 h2 ↦ phase_cell_eq hup h00 h1 h2, fun h0 ↦ ?_⟩
  · intro i j hij hnot
    have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
    by_cases hj2 : j % 2 = 1
    · exact phase_odd_col_false hup h00 hj2
    · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
      · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
        · exact phase_kill_cell hup h22 hij
        · exact phase_kill_cell hup h00 hij
      · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
        · by_cases hnext : inShape α m (i - 1) j
          · rw [phase_cell_eq hup h00 hij hnext]; exact phase_kill_cell hup h22 hnext
          · have h0 : i - 1 = 0 ∧ j = 0 := by
              by_contra h0'; exact hnext (inShape_of_interior hup m (i - 1) j (h0 := h0'))
            exfalso; apply hnot; omega
        · by_cases hle : j ≤ 2 * (i - 1)
          · have hnext := inShape_of_interior hup m (i - 1) j
            rw [phase_cell_eq hup h22 hij hnext]; exact phase_kill_cell hup h00 hnext
          · by_cases hi1_eq : i = 1
            · exfalso; apply hnot; omega
            · have hmid := inShape_of_interior hup m i (j - 2)
              have htop := inShape_of_interior hup m (i - 1) (j - 2)
              rw [phase_cell_eq hup h00 hij hmid, phase_cell_eq hup h00 hmid htop]
              exact phase_kill_cell hup h22 htop
  · by_cases h1 : inShape α m 1 0
    · rw [phase_cell_eq hup h00 h1 h0]; exact phase_kill_cell hup h22 h0
    · exact u.cell_eq_false_of_not_mem _ _ h1

private lemma kill_10_12 {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    {u : TriPattern α m} (h10 : u ∈ phasePatternSet 1 0 α m)
    (h12 : u ∈ phasePatternSet 1 2 α m) :
    ∀ i j, inShape α m i j → ¬ (i = 0 ∧ j = 0) → u.cell i j = false := by
  intro i j hij hnot
  have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
  by_cases hj2 : j % 2 = 1
  · exact phase_odd_col_false hup h10 hj2
  · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
    · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
      · by_cases hi_eq : i = 0
        · exfalso; apply hnot; omega
        · by_cases hlt : j < 2 * i
          · have hnext := inShape_of_interior hup m (i - 1) j
            rw [phase_cell_eq hup h10 hij hnext]; exact phase_kill_cell hup h12 hnext
          · have hnext := inShape_of_interior hup m (i - 1) (j - 2)
            rw [phase_cell_eq hup h12 hij hnext]; exact phase_kill_cell hup h10 hnext
      · have hnext := inShape_of_interior hup m (i - 1) j
        rw [phase_cell_eq hup h12 hij hnext]; exact phase_kill_cell hup h10 hnext
    · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
      · exact phase_kill_cell hup h12 hij
      · exact phase_kill_cell hup h10 hij

private lemma kill_10_22 {α : PatternShape} (hup : α.isUpward = true) {m : ℕ} (hm : 2 ≤ m)
    {u : TriPattern α m} (h10 : u ∈ phasePatternSet 1 0 α m)
    (h22 : u ∈ phasePatternSet 2 2 α m) :
    (∀ i j, inShape α m i j → (m % 2 = 0 → ¬ (i = m - 1 ∧ j = 0)) →
      (m % 2 = 1 → ¬ ((i = m - 2 ∧ j = 0) ∨ (i = m - 1 ∧ j = 2))) →
      u.cell i j = false) ∧
    (m % 2 = 1 → 3 ≤ m → inShape α m (m - 2) 0 → inShape α m (m - 1) 2 →
      u.cell (m - 2) 0 = u.cell (m - 1) 2) ∧
    (m % 2 = 1 → inShape α m (m - 1) 0 → u.cell (m - 1) 2 = false) := by
  refine ⟨?_, fun _ _ h1 h2 ↦ phase_cell_eq hup h10 h1 h2, fun _ hL ↦ ?_⟩
  · intro i j hij heven hodd
    have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
    by_cases hj2 : j % 2 = 1
    · exact phase_odd_col_false hup h10 hj2
    · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · exact phase_kill_cell hup h22 hij
        · by_cases him : i + 1 < m
          · by_cases hnext : inShape α m (i + 1) j
            · rw [phase_cell_eq hup h10 hij hnext]; exact phase_kill_cell hup h22 hnext
            · have hbd := inShape_not_mem_corner_iff hup him (by omega) (by omega) hnext
              exfalso; apply hodd (by omega); left; omega
          · by_cases hj4 : 4 ≤ j
            · have hnext := inShape_of_interior hup m i (j - 2)
              rw [phase_cell_eq hup h22 hij hnext]; exact phase_kill_cell hup h10 hnext
            · exfalso; apply heven (by omega); omega
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · by_cases him : i + 1 < m
          · have hnext := inShape_of_interior hup m (i + 1) j
            rw [phase_cell_eq hup h22 hij hnext]; exact phase_kill_cell hup h10 hnext
          · by_cases hj6 : 6 ≤ j
            · have hnext := inShape_of_interior hup m i (j - 2)
              rw [phase_cell_eq hup h10 hij hnext]; exact phase_kill_cell hup h22 hnext
            · rcases (by omega : j = 2) with rfl
              by_cases hL : inShape α m i 0
              · rw [phase_cell_eq hup h10 hij hL]; exact phase_kill_cell hup h22 hL
              · exfalso; apply hodd (by omega); right; omega
        · exact phase_kill_cell hup h10 hij
  · by_cases h2 : inShape α m (m - 1) 2
    · rw [phase_cell_eq hup h10 h2 hL]; exact phase_kill_cell hup h22 hL
    · exact u.cell_eq_false_of_not_mem _ _ h2

private lemma kill_12_22 {α : PatternShape} (hup : α.isUpward = true) {m : ℕ} (hm : 2 ≤ m)
    {u : TriPattern α m} (h12 : u ∈ phasePatternSet 1 2 α m)
    (h22 : u ∈ phasePatternSet 2 2 α m) :
    (∀ i j, inShape α m i j → (m % 2 = 0 → ¬ (i = m - 1 ∧ j = 2 * (m - 1))) →
      (m % 2 = 1 → ¬ ((i = m - 2 ∧ j = 2 * (m - 2)) ∨ (i = m - 1 ∧ j = 2 * (m - 2)))) →
      u.cell i j = false) ∧
    (m % 2 = 1 → 3 ≤ m → inShape α m (m - 2) (2 * (m - 2)) →
      inShape α m (m - 1) (2 * (m - 2)) →
      u.cell (m - 2) (2 * (m - 2)) = u.cell (m - 1) (2 * (m - 2))) ∧
    (m % 2 = 1 → inShape α m (m - 1) (2 * (m - 1)) →
      u.cell (m - 1) (2 * (m - 2)) = false) := by
  refine ⟨?_, fun _ _ h1 h2 ↦ phase_cell_eq hup h12 h1 h2, fun _ hR ↦ ?_⟩
  · intro i j hij heven hodd
    have hij' := (inShape_upFull m i j).mp (inShape_upFull_of_inShape hup hij)
    by_cases hj2 : j % 2 = 1
    · exact phase_odd_col_false hup h12 hj2
    · rcases (by omega : j % 4 = 0 ∨ j % 4 = 2) with hj0 | hj2'
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · exact phase_kill_cell hup h22 hij
        · exact phase_kill_cell hup h12 hij
      · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi0 | hi1
        · by_cases hnext : inShape α m i (j + 2)
          · rw [phase_cell_eq hup h12 hij hnext]; exact phase_kill_cell hup h22 hnext
          · have hbd := inShape_not_mem_corner_iff hup hij'.1 (by omega) (by omega) hnext
            exfalso; apply hodd (by omega); right; omega
        · by_cases him : i + 1 < m
          · by_cases hnext : inShape α m (i + 1) (j + 2)
            · rw [phase_cell_eq hup h12 hij hnext]; exact phase_kill_cell hup h22 hnext
            · have hbd := inShape_not_mem_corner_iff hup him (by omega) (by omega) hnext
              exfalso; apply hodd (by omega); left; omega
          · by_cases hlt : j + 2 ≤ 2 * i
            · have hnext := inShape_of_interior hup m i (j + 2)
              rw [phase_cell_eq hup h22 hij hnext]; exact phase_kill_cell hup h12 hnext
            · exfalso; apply heven (by omega); omega
  · by_cases h1 : inShape α m (m - 1) (2 * (m - 2))
    · rw [phase_cell_eq hup h12 h1 hR]; exact phase_kill_cell hup h22 hR
    · exact u.cell_eq_false_of_not_mem _ _ h1

/-! ### Pairwise intersection lemmas -/

private lemma inShape_upward_adj {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) :
    (inShape α m (m - 2) (2 * (m - 2)) → inShape α m (m - 1) (2 * (m - 1)) →
      inShape α m (m - 1) (2 * (m - 2))) ∧
    (inShape α m (m - 2) 0 → inShape α m (m - 1) 0 → inShape α m (m - 1) 2) ∧
    (inShape α m 0 0 → inShape α m 1 2 → inShape α m 1 0) := by
  cases α <;> [skip; skip; skip; skip; simp at hup] <;>
    refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩ <;> simp at h1 h2 ⊢ <;> omega

private lemma inter_eq_singleton_unfilled {α : PatternShape} (hup : α.isUpward = true)
    {m : ℕ} (r₁ c₁ r₂ c₂ : ℕ)
    (hk : ∀ u ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m,
      ∀ i j, inShape α m i j → u.cell i j = false)
    (hc₁ : c₁ % 2 = 0 := by decide) (hc₂ : c₂ % 2 = 0 := by decide) :
    phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m = {unfilledPattern α m} := by
  ext u; refine ⟨fun hu ↦ triPattern_eq_of_mem fun i j hij ↦ ?_, fun h ↦ ?_⟩
  · rw [hk u hu i j hij, unfilledPattern_cell]
  · rw [h]; exact ⟨unfilledPattern_mem_phase hup r₁ c₁ m hc₁,
      unfilledPattern_mem_phase hup r₂ c₂ m hc₂⟩

private lemma inter_eq_pair_one {α : PatternShape} (hup : α.isUpward = true)
    {m i₀ j₀ : ℕ} (r₁ c₁ r₂ c₂ : ℕ) {p : TriPattern α m}
    (hp : p ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m)
    (hcell : ∀ i j, inShape α m i j → p.cell i j = decide (i = i₀ ∧ j = j₀))
    (hk : ∀ u ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m,
      ∀ i j, inShape α m i j → ¬ (i = i₀ ∧ j = j₀) → u.cell i j = false)
    (hc₁ : c₁ % 2 = 0 := by decide) (hc₂ : c₂ % 2 = 0 := by decide) :
    phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m = {unfilledPattern α m, p} := by
  have he : unfilledPattern α m ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m :=
    ⟨unfilledPattern_mem_phase hup r₁ c₁ m hc₁, unfilledPattern_mem_phase hup r₂ c₂ m hc₂⟩
  ext u; refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
  cases h0 : u.cell i₀ j₀
  · left; refine triPattern_eq_of_mem fun i j hij ↦ ?_; rw [unfilledPattern_cell]
    by_cases hpt : i = i₀ ∧ j = j₀
    · exact (by obtain ⟨rfl, rfl⟩ := hpt; exact h0)
    · exact hk u hu i j hij hpt
  · right; refine triPattern_eq_of_mem fun i j hij ↦ ?_; rw [hcell i j hij]
    by_cases hpt : i = i₀ ∧ j = j₀
    · exact (by obtain ⟨rfl, rfl⟩ := hpt; simp [h0])
    · simp [hpt, hk u hu i j hij hpt]

private lemma inter_eq_pair_two {α : PatternShape} (hup : α.isUpward = true)
    {m i₁ j₁ i₂ j₂ : ℕ} (r₁ c₁ r₂ c₂ : ℕ) {p : TriPattern α m}
    (hp : p ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m)
    (hcell : ∀ i j, inShape α m i j →
      p.cell i j = decide ((i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)))
    (heq : ∀ u ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m,
      u.cell i₁ j₁ = u.cell i₂ j₂)
    (hk : ∀ u ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m,
      ∀ i j, inShape α m i j → ¬ ((i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)) → u.cell i j = false)
    (hc₁ : c₁ % 2 = 0 := by decide) (hc₂ : c₂ % 2 = 0 := by decide) :
    phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m = {unfilledPattern α m, p} := by
  have he : unfilledPattern α m ∈ phasePatternSet r₁ c₁ α m ∩ phasePatternSet r₂ c₂ α m :=
    ⟨unfilledPattern_mem_phase hup r₁ c₁ m hc₁, unfilledPattern_mem_phase hup r₂ c₂ m hc₂⟩
  ext u; refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
  cases h1 : u.cell i₁ j₁
  · left; refine triPattern_eq_of_mem fun i j hij ↦ ?_; rw [unfilledPattern_cell]
    by_cases hpt : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
    · rcases hpt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1; rw [← heq u hu, h1]]
    · exact hk u hu i j hij hpt
  · right; refine triPattern_eq_of_mem fun i j hij ↦ ?_; rw [hcell i j hij]
    by_cases hpt : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
    · rw [decide_eq_true hpt]; rcases hpt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact h1; rw [← heq u hu, h1]]
    · simp [hpt, hk u hu i j hij hpt]

private lemma pair_kill {α : PatternShape} {m i₁ j₁ i₂ j₂ : ℕ} {u : TriPattern α m}
    (hk : ∀ i j, inShape α m i j → ¬ ((i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)) →
      u.cell i j = false)
    (heq : inShape α m i₁ j₁ → u.cell i₁ j₁ = u.cell i₂ j₂) (hkill : u.cell i₂ j₂ = false) :
    ∀ i j, inShape α m i j → u.cell i j = false := by
  intro i j hij; by_cases hpt : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
  · rcases hpt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rw [heq hij, hkill]; exact hkill]
  · exact hk i j hij hpt

private lemma inter_00_10_unfilled {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (h0 : m % 2 = 0 → inShape α m (m - 1) (2 * (m - 1)))
    (h1 : m % 2 = 1 → ¬ inShape α m (m - 1) (2 * (m - 1))) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 1 0 α m = {unfilledPattern α m} :=
  inter_eq_singleton_unfilled hup 0 0 1 0 fun u ⟨hu0, hu1⟩ ↦ by
    obtain ⟨hk, heq, hkill⟩ := kill_00_10 hup hm hu0 hu1
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
    · exact pair_kill (fun i j hij h ↦ hk i j hij (by omega) fun _ ↦ h)
        (fun h ↦ heq hm0 h ((inShape_upward_adj hup hm).1 h (h0 hm0))) (hkill hm0 (h0 hm0))
    · exact fun i j hij ↦ hk i j hij (fun _ ⟨a, b⟩ ↦ h1 hm1 (by subst a; subst b; exact hij))
        (by omega)

private lemma inter_00_10_corner {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (hm1 : m % 2 = 1) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 1 0 α m =
      {unfilledPattern α m, botRightCornerPattern α m} :=
  inter_eq_pair_one hup (i₀ := m - 1) (j₀ := 2 * (m - 1)) 0 0 1 0
    ⟨botRightCorner_mem hup hm (by omega), botRightCorner_mem hup hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) fun u ⟨hu0, hu1⟩ i j hij hnot ↦
      (kill_00_10 hup hm hu0 hu1).1 i j hij (fun _ ↦ hnot) (by omega)

private lemma inter_00_10_cut {α : PatternShape} (hα : α = .upLower ∨ α = .upAll) {m : ℕ}
    (hm : 3 ≤ m) (hm0 : m % 2 = 0) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 1 0 α m =
      {unfilledPattern α m, botRightCutPairPattern α m} :=
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  inter_eq_pair_two hup (i₁ := m - 2) (j₁ := 2 * (m - 2)) (i₂ := m - 1) (j₂ := 2 * (m - 2))
    0 0 1 0 ⟨botRightCutPair_mem hα hm (by omega), botRightCutPair_mem hα hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) (fun u ⟨hu0, hu1⟩ ↦ (kill_00_10 hup (by omega) hu0 hu1).2.1
      hm0 (inShape_of_interior hup m _ _) (inShape_of_interior hup m _ _)) fun u ⟨hu0, hu1⟩ i j
      hij hnot ↦ (kill_00_10 hup (by omega) hu0 hu1).1 i j hij (by omega) (fun _ ↦ hnot)

private lemma inter_00_12_unfilled {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (h0 : m % 2 = 0 → inShape α m (m - 1) 0)
    (h1 : m % 2 = 1 → ¬ inShape α m (m - 1) 0) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 1 2 α m = {unfilledPattern α m} :=
  inter_eq_singleton_unfilled hup 0 0 1 2 fun u ⟨hu0, hu1⟩ ↦ by
    obtain ⟨hk, heq, hkill⟩ := kill_00_12 hup hm hu0 hu1
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
    · exact pair_kill (fun i j hij h ↦ hk i j hij (by omega) fun _ ↦ h)
        (fun h ↦ heq hm0 h ((inShape_upward_adj hup hm).2.1 h (h0 hm0))) (hkill hm0 (h0 hm0))
    · exact fun i j hij ↦ hk i j hij (fun _ ⟨a, b⟩ ↦ h1 hm1 (by subst a; subst b; exact hij))
        (by omega)

private lemma inter_00_12_corner {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (hm1 : m % 2 = 1) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 1 2 α m =
      {unfilledPattern α m, botLeftCornerPattern α m} :=
  inter_eq_pair_one hup (i₀ := m - 1) (j₀ := 0) 0 0 1 2
    ⟨botLeftCorner_mem hup hm (by omega), botLeftCorner_mem hup hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) fun u ⟨hu0, hu1⟩ i j hij hnot ↦
      (kill_00_12 hup hm hu0 hu1).1 i j hij (fun _ ↦ hnot) (by omega)

private lemma inter_00_12_cut {α : PatternShape} (hα : α = .upLower ∨ α = .upAll) {m : ℕ}
    (hm : 3 ≤ m) (hm0 : m % 2 = 0) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 1 2 α m =
      {unfilledPattern α m, botLeftCutPairPattern α m} :=
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  inter_eq_pair_two hup (i₁ := m - 2) (j₁ := 0) (i₂ := m - 1) (j₂ := 2) 0 0 1 2
    ⟨botLeftCutPair_mem hα hm (by omega), botLeftCutPair_mem hα hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) (fun u ⟨hu0, hu1⟩ ↦ (kill_00_12 hup (by omega) hu0 hu1).2.1
      hm0 (inShape_of_interior hup m _ _) (inShape_of_interior hup m _ _)) fun u ⟨hu0, hu1⟩ i j
      hij hnot ↦ (kill_00_12 hup (by omega) hu0 hu1).1 i j hij (by omega) (fun _ ↦ hnot)

private lemma inter_00_22_unfilled {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (h0 : inShape α m 0 0) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 2 2 α m = {unfilledPattern α m} :=
  inter_eq_singleton_unfilled hup 0 0 2 2 fun u ⟨hu0, hu2⟩ ↦
    pair_kill (fun i j hij h ↦ (kill_00_22 hup hm hu0 hu2).1 i j hij fun ⟨a, b⟩ ↦
        h (by rcases b with rfl | rfl <;> simp [a]))
      (fun h ↦ ((kill_00_22 hup hm hu0 hu2).2.1 ((inShape_upward_adj hup hm).2.2 h0 h) h).symm)
      ((kill_00_22 hup hm hu0 hu2).2.2 h0)

private lemma inter_00_22_cut {α : PatternShape} (hα : α = .upTop ∨ α = .upAll) {m : ℕ}
    (hm : 3 ≤ m ∨ (α = .upTop ∧ 2 ≤ m)) :
    phasePatternSet 0 0 α m ∩ phasePatternSet 2 2 α m =
      {unfilledPattern α m, topCutPairPattern α m} := by
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  have hm2 : 2 ≤ m := by omega
  exact inter_eq_pair_two hup (i₁ := 1) (j₁ := 0) (i₂ := 1) (j₂ := 2) 0 0 2 2
    ⟨topCutPair_mem hα (c₀ := 0) hm2 (Or.inl rfl), by
      have h02 := topCutPair_mem hα (c₀ := 2) hm2 (Or.inr rfl)
      rwa [mem_phasePatternSet_upward hup, show 0 % 2 = 2 % 2 by decide,
        ← mem_phasePatternSet_upward hup] at h02⟩
    (fun i j hij ↦ by rw [topCutPairPattern_cell, ite_eq_left hij, decide_eq_decide]; tauto)
    (fun u ⟨hu0, hu2⟩ ↦ (kill_00_22 hup hm2 hu0 hu2).2.1
      (by rcases hα with rfl | rfl <;> simp at hm ⊢ <;> omega)
      (by rcases hα with rfl | rfl <;> simp at hm ⊢ <;> omega))
    fun u ⟨hu0, hu2⟩ i j hij hnot ↦ (kill_00_22 hup hm2 hu0 hu2).1 i j hij fun ⟨hi, hj⟩ ↦
      hnot (by rcases hj with rfl | rfl <;> simp [hi])

private lemma inter_10_12_unfilled {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (h0 : ¬ inShape α m 0 0) :
    phasePatternSet 1 0 α m ∩ phasePatternSet 1 2 α m = {unfilledPattern α m} :=
  inter_eq_singleton_unfilled hup 1 0 1 2 fun u ⟨hu0, hu2⟩ i j hij ↦
    kill_10_12 hup hu0 hu2 i j hij fun ⟨hi, hj⟩ ↦ h0 (by subst hi; subst hj; exact hij)

private lemma inter_10_12_corner {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 1 ≤ m) :
    phasePatternSet 1 0 α m ∩ phasePatternSet 1 2 α m =
      {unfilledPattern α m, topCornerPattern α m} :=
  inter_eq_pair_one hup (i₀ := 0) (j₀ := 0) 1 0 1 2
    ⟨topCorner_mem hup hm (Or.inl rfl), topCorner_mem hup hm (Or.inr rfl)⟩
    (fun i j hij ↦ by simp [hij]) fun u ⟨hu0, hu2⟩ i j hij hnot ↦
      kill_10_12 hup hu0 hu2 i j hij hnot

private lemma inter_10_22_unfilled {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (h0 : m % 2 = 1 → inShape α m (m - 1) 0)
    (h1 : m % 2 = 0 → ¬ inShape α m (m - 1) 0) :
    phasePatternSet 1 0 α m ∩ phasePatternSet 2 2 α m = {unfilledPattern α m} :=
  inter_eq_singleton_unfilled hup 1 0 2 2 fun u ⟨hu0, hu2⟩ ↦ by
    obtain ⟨hk, heq, hkill⟩ := kill_10_22 hup hm hu0 hu2
    rcases (by omega : m % 2 = 1 ∨ m % 2 = 0) with hm1 | hm0
    · exact pair_kill (fun i j hij h ↦ hk i j hij (by omega) fun _ ↦ h)
        (fun h ↦ heq hm1 (by omega) h ((inShape_upward_adj hup hm).2.1 h (h0 hm1)))
        (hkill hm1 (h0 hm1))
    · exact fun i j hij ↦ hk i j hij (fun _ ⟨a, b⟩ ↦ h1 hm0 (by subst a; subst b; exact hij))
        (by omega)

private lemma inter_10_22_corner {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (hm0 : m % 2 = 0) :
    phasePatternSet 1 0 α m ∩ phasePatternSet 2 2 α m =
      {unfilledPattern α m, botLeftCornerPattern α m} :=
  inter_eq_pair_one hup (i₀ := m - 1) (j₀ := 0) 1 0 2 2
    ⟨botLeftCorner_mem hup hm (by omega), botLeftCorner_mem hup hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) fun u ⟨hu0, hu2⟩ i j hij hnot ↦
      (kill_10_22 hup hm hu0 hu2).1 i j hij (fun _ ↦ hnot) (by omega)

private lemma inter_10_22_cut {α : PatternShape} (hα : α = .upLower ∨ α = .upAll) {m : ℕ}
    (hm : 3 ≤ m) (hm1 : m % 2 = 1) :
    phasePatternSet 1 0 α m ∩ phasePatternSet 2 2 α m =
      {unfilledPattern α m, botLeftCutPairPattern α m} :=
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  inter_eq_pair_two hup (i₁ := m - 2) (j₁ := 0) (i₂ := m - 1) (j₂ := 2) 1 0 2 2
    ⟨botLeftCutPair_mem hα hm (by omega), botLeftCutPair_mem hα hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) (fun u ⟨hu0, hu2⟩ ↦ (kill_10_22 hup (by omega) hu0 hu2).2.1
      hm1 hm (inShape_of_interior hup m _ _) (inShape_of_interior hup m _ _)) fun u ⟨hu0, hu2⟩ i j
      hij hnot ↦ (kill_10_22 hup (by omega) hu0 hu2).1 i j hij (by omega) (fun _ ↦ hnot)

private lemma inter_12_22_unfilled {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (h0 : m % 2 = 1 → inShape α m (m - 1) (2 * (m - 1)))
    (h1 : m % 2 = 0 → ¬ inShape α m (m - 1) (2 * (m - 1))) :
    phasePatternSet 1 2 α m ∩ phasePatternSet 2 2 α m = {unfilledPattern α m} :=
  inter_eq_singleton_unfilled hup 1 2 2 2 fun u ⟨hu1, hu2⟩ ↦ by
    obtain ⟨hk, heq, hkill⟩ := kill_12_22 hup hm hu1 hu2
    rcases (by omega : m % 2 = 1 ∨ m % 2 = 0) with hm1 | hm0
    · exact pair_kill (fun i j hij h ↦ hk i j hij (by omega) fun _ ↦ h)
        (fun h ↦ heq hm1 (by omega) h ((inShape_upward_adj hup hm).1 h (h0 hm1)))
        (hkill hm1 (h0 hm1))
    · exact fun i j hij ↦ hk i j hij (fun _ ⟨a, b⟩ ↦ h1 hm0 (by subst a; subst b; exact hij))
        (by omega)

private lemma inter_12_22_corner {α : PatternShape} (hup : α.isUpward = true) {m : ℕ}
    (hm : 2 ≤ m) (hm0 : m % 2 = 0) :
    phasePatternSet 1 2 α m ∩ phasePatternSet 2 2 α m =
      {unfilledPattern α m, botRightCornerPattern α m} :=
  inter_eq_pair_one hup (i₀ := m - 1) (j₀ := 2 * (m - 1)) 1 2 2 2
    ⟨botRightCorner_mem hup hm (by omega), botRightCorner_mem hup hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) fun u ⟨hu1, hu2⟩ i j hij hnot ↦
      (kill_12_22 hup hm hu1 hu2).1 i j hij (fun _ ↦ hnot) (by omega)

private lemma inter_12_22_cut {α : PatternShape} (hα : α = .upLower ∨ α = .upAll) {m : ℕ}
    (hm : 3 ≤ m) (hm1 : m % 2 = 1) :
    phasePatternSet 1 2 α m ∩ phasePatternSet 2 2 α m =
      {unfilledPattern α m, botRightCutPairPattern α m} :=
  have hup : α.isUpward = true := by rcases hα with rfl | rfl <;> simp
  inter_eq_pair_two hup (i₁ := m - 2) (j₁ := 2 * (m - 2)) (i₂ := m - 1) (j₂ := 2 * (m - 2))
    1 2 2 2 ⟨botRightCutPair_mem hα hm (by omega), botRightCutPair_mem hα hm (by omega)⟩
    (fun i j hij ↦ by simp [hij]) (fun u ⟨hu1, hu2⟩ ↦ (kill_12_22 hup (by omega) hu1 hu2).2.1
      hm1 hm (inShape_of_interior hup m _ _) (inShape_of_interior hup m _ _)) fun u ⟨hu1, hu2⟩ i j
      hij hnot ↦ (kill_12_22 hup (by omega) hu1 hu2).1 i j hij (by omega) (fun _ ↦ hnot)

/-- Pairwise phase intersections for uncut upward patterns of even size `2 * n` (`n ≥ 1`). -/
theorem inter_upFull_even {n : ℕ} (hn : 1 ≤ n) :
    (phasePatternSet 0 0 .upFull (2 * n) ∩ phasePatternSet 1 0 .upFull (2 * n) =
      {unfilledPattern .upFull (2 * n)}) ∧
    (phasePatternSet 0 0 .upFull (2 * n) ∩ phasePatternSet 1 2 .upFull (2 * n) =
      {unfilledPattern .upFull (2 * n)}) ∧
    (phasePatternSet 0 0 .upFull (2 * n) ∩ phasePatternSet 2 2 .upFull (2 * n) =
      {unfilledPattern .upFull (2 * n)}) ∧
    (phasePatternSet 1 0 .upFull (2 * n) ∩ phasePatternSet 1 2 .upFull (2 * n) =
      {unfilledPattern .upFull (2 * n), topCornerPattern .upFull (2 * n)}) ∧
    (phasePatternSet 1 0 .upFull (2 * n) ∩ phasePatternSet 2 2 .upFull (2 * n) =
      {unfilledPattern .upFull (2 * n), botLeftCornerPattern .upFull (2 * n)}) ∧
    (phasePatternSet 1 2 .upFull (2 * n) ∩ phasePatternSet 2 2 .upFull (2 * n) =
      {unfilledPattern .upFull (2 * n), botRightCornerPattern .upFull (2 * n)}) :=
  ⟨inter_00_10_unfilled (by simp) (by omega) (fun _ ↦ by simp; omega) (by omega),
   inter_00_12_unfilled (by simp) (by omega) (fun _ ↦ by simp; omega) (by omega),
   inter_00_22_unfilled (by simp) (by omega) (by simp; omega),
   inter_10_12_corner (by simp) (by omega), inter_10_22_corner (by simp) (by omega) (by omega),
   inter_12_22_corner (by simp) (by omega) (by omega)⟩

/-- Pairwise phase intersections for uncut upward patterns of odd size `2 * n + 1` (`n ≥ 1`). -/
theorem inter_upFull_odd {n : ℕ} (hn : 1 ≤ n) :
    (phasePatternSet 0 0 .upFull (2 * n + 1) ∩ phasePatternSet 1 0 .upFull (2 * n + 1) =
      {unfilledPattern .upFull (2 * n + 1), botRightCornerPattern .upFull (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upFull (2 * n + 1) ∩ phasePatternSet 1 2 .upFull (2 * n + 1) =
      {unfilledPattern .upFull (2 * n + 1), botLeftCornerPattern .upFull (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upFull (2 * n + 1) ∩ phasePatternSet 2 2 .upFull (2 * n + 1) =
      {unfilledPattern .upFull (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upFull (2 * n + 1) ∩ phasePatternSet 1 2 .upFull (2 * n + 1) =
      {unfilledPattern .upFull (2 * n + 1), topCornerPattern .upFull (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upFull (2 * n + 1) ∩ phasePatternSet 2 2 .upFull (2 * n + 1) =
      {unfilledPattern .upFull (2 * n + 1)}) ∧
    (phasePatternSet 1 2 .upFull (2 * n + 1) ∩ phasePatternSet 2 2 .upFull (2 * n + 1) =
      {unfilledPattern .upFull (2 * n + 1)}) :=
  ⟨inter_00_10_corner (by simp) (by omega) (by omega),
   inter_00_12_corner (by simp) (by omega) (by omega),
   inter_00_22_unfilled (by simp) (by omega) (by simp), inter_10_12_corner (by simp) (by omega),
   inter_10_22_unfilled (by simp) (by omega) (fun _ ↦ by simp) (by omega),
   inter_12_22_unfilled (by simp) (by omega) (fun _ ↦ by simp) (by omega)⟩

/-- Pairwise phase intersections for top-cut upward patterns of even size `2 * n` (`n ≥ 1`). -/
theorem inter_upTop_even {n : ℕ} (hn : 1 ≤ n) :
    (phasePatternSet 0 0 .upTop (2 * n) ∩ phasePatternSet 1 0 .upTop (2 * n) =
      {unfilledPattern .upTop (2 * n)}) ∧
    (phasePatternSet 0 0 .upTop (2 * n) ∩ phasePatternSet 1 2 .upTop (2 * n) =
      {unfilledPattern .upTop (2 * n)}) ∧
    (phasePatternSet 0 0 .upTop (2 * n) ∩ phasePatternSet 2 2 .upTop (2 * n) =
      {unfilledPattern .upTop (2 * n), topCutPairPattern .upTop (2 * n)}) ∧
    (phasePatternSet 1 0 .upTop (2 * n) ∩ phasePatternSet 1 2 .upTop (2 * n) =
      {unfilledPattern .upTop (2 * n)}) ∧
    (phasePatternSet 1 0 .upTop (2 * n) ∩ phasePatternSet 2 2 .upTop (2 * n) =
      {unfilledPattern .upTop (2 * n), botLeftCornerPattern .upTop (2 * n)}) ∧
    (phasePatternSet 1 2 .upTop (2 * n) ∩ phasePatternSet 2 2 .upTop (2 * n) =
      {unfilledPattern .upTop (2 * n), botRightCornerPattern .upTop (2 * n)}) :=
  ⟨inter_00_10_unfilled (by simp) (by omega) (fun _ ↦ by simp; omega) (by omega),
   inter_00_12_unfilled (by simp) (by omega) (fun _ ↦ by simp; omega) (by omega),
   inter_00_22_cut (Or.inl rfl) (Or.inr ⟨rfl, by omega⟩),
   inter_10_12_unfilled (by simp) (by simp), inter_10_22_corner (by simp) (by omega) (by omega),
   inter_12_22_corner (by simp) (by omega) (by omega)⟩

/-- Pairwise phase intersections for top-cut upward patterns of odd size `2 * n + 1` (`n ≥ 1`). -/
theorem inter_upTop_odd {n : ℕ} (hn : 1 ≤ n) :
    (phasePatternSet 0 0 .upTop (2 * n + 1) ∩ phasePatternSet 1 0 .upTop (2 * n + 1) =
      {unfilledPattern .upTop (2 * n + 1), botRightCornerPattern .upTop (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upTop (2 * n + 1) ∩ phasePatternSet 1 2 .upTop (2 * n + 1) =
      {unfilledPattern .upTop (2 * n + 1), botLeftCornerPattern .upTop (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upTop (2 * n + 1) ∩ phasePatternSet 2 2 .upTop (2 * n + 1) =
      {unfilledPattern .upTop (2 * n + 1), topCutPairPattern .upTop (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upTop (2 * n + 1) ∩ phasePatternSet 1 2 .upTop (2 * n + 1) =
      {unfilledPattern .upTop (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upTop (2 * n + 1) ∩ phasePatternSet 2 2 .upTop (2 * n + 1) =
      {unfilledPattern .upTop (2 * n + 1)}) ∧
    (phasePatternSet 1 2 .upTop (2 * n + 1) ∩ phasePatternSet 2 2 .upTop (2 * n + 1) =
      {unfilledPattern .upTop (2 * n + 1)}) :=
  ⟨inter_00_10_corner (by simp) (by omega) (by omega),
   inter_00_12_corner (by simp) (by omega) (by omega),
   inter_00_22_cut (Or.inl rfl) (Or.inr ⟨rfl, by omega⟩),
   inter_10_12_unfilled (by simp) (by simp),
   inter_10_22_unfilled (by simp) (by omega) (fun _ ↦ by simp; omega) (by omega),
   inter_12_22_unfilled (by simp) (by omega) (fun _ ↦ by simp; omega) (by omega)⟩

/-- Pairwise phase intersections for lower-cut upward patterns of even size `2 * n` (`n ≥ 2`). -/
theorem inter_upLower_even {n : ℕ} (hn : 2 ≤ n) :
    (phasePatternSet 0 0 .upLower (2 * n) ∩ phasePatternSet 1 0 .upLower (2 * n) =
      {unfilledPattern .upLower (2 * n), botRightCutPairPattern .upLower (2 * n)}) ∧
    (phasePatternSet 0 0 .upLower (2 * n) ∩ phasePatternSet 1 2 .upLower (2 * n) =
      {unfilledPattern .upLower (2 * n), botLeftCutPairPattern .upLower (2 * n)}) ∧
    (phasePatternSet 0 0 .upLower (2 * n) ∩ phasePatternSet 2 2 .upLower (2 * n) =
      {unfilledPattern .upLower (2 * n)}) ∧
    (phasePatternSet 1 0 .upLower (2 * n) ∩ phasePatternSet 1 2 .upLower (2 * n) =
      {unfilledPattern .upLower (2 * n), topCornerPattern .upLower (2 * n)}) ∧
    (phasePatternSet 1 0 .upLower (2 * n) ∩ phasePatternSet 2 2 .upLower (2 * n) =
      {unfilledPattern .upLower (2 * n)}) ∧
    (phasePatternSet 1 2 .upLower (2 * n) ∩ phasePatternSet 2 2 .upLower (2 * n) =
      {unfilledPattern .upLower (2 * n)}) :=
  ⟨inter_00_10_cut (Or.inl rfl) (by omega) (by omega),
   inter_00_12_cut (Or.inl rfl) (by omega) (by omega),
   inter_00_22_unfilled (by simp) (by omega) (by simp; omega),
   inter_10_12_corner (by simp) (by omega),
   inter_10_22_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp),
   inter_12_22_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp)⟩

/-- Pairwise phase intersections for lower-cut upward patterns of odd size `2 * n + 1`
(`n ≥ 1`). -/
theorem inter_upLower_odd {n : ℕ} (hn : 1 ≤ n) :
    (phasePatternSet 0 0 .upLower (2 * n + 1) ∩ phasePatternSet 1 0 .upLower (2 * n + 1) =
      {unfilledPattern .upLower (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upLower (2 * n + 1) ∩ phasePatternSet 1 2 .upLower (2 * n + 1) =
      {unfilledPattern .upLower (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upLower (2 * n + 1) ∩ phasePatternSet 2 2 .upLower (2 * n + 1) =
      {unfilledPattern .upLower (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upLower (2 * n + 1) ∩ phasePatternSet 1 2 .upLower (2 * n + 1) =
      {unfilledPattern .upLower (2 * n + 1), topCornerPattern .upLower (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upLower (2 * n + 1) ∩ phasePatternSet 2 2 .upLower (2 * n + 1) =
      {unfilledPattern .upLower (2 * n + 1), botLeftCutPairPattern .upLower (2 * n + 1)}) ∧
    (phasePatternSet 1 2 .upLower (2 * n + 1) ∩ phasePatternSet 2 2 .upLower (2 * n + 1) =
      {unfilledPattern .upLower (2 * n + 1), botRightCutPairPattern .upLower (2 * n + 1)}) :=
  ⟨inter_00_10_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp),
   inter_00_12_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp),
   inter_00_22_unfilled (by simp) (by omega) (by simp; omega),
   inter_10_12_corner (by simp) (by omega),
   inter_10_22_cut (Or.inl rfl) (by omega) (by omega),
   inter_12_22_cut (Or.inl rfl) (by omega) (by omega)⟩

/-- Pairwise phase intersections for all-corner-cut upward patterns of even size `2 * n`
(`n ≥ 2`). -/
theorem inter_upAll_even {n : ℕ} (hn : 2 ≤ n) :
    (phasePatternSet 0 0 .upAll (2 * n) ∩ phasePatternSet 1 0 .upAll (2 * n) =
      {unfilledPattern .upAll (2 * n), botRightCutPairPattern .upAll (2 * n)}) ∧
    (phasePatternSet 0 0 .upAll (2 * n) ∩ phasePatternSet 1 2 .upAll (2 * n) =
      {unfilledPattern .upAll (2 * n), botLeftCutPairPattern .upAll (2 * n)}) ∧
    (phasePatternSet 0 0 .upAll (2 * n) ∩ phasePatternSet 2 2 .upAll (2 * n) =
      {unfilledPattern .upAll (2 * n), topCutPairPattern .upAll (2 * n)}) ∧
    (phasePatternSet 1 0 .upAll (2 * n) ∩ phasePatternSet 1 2 .upAll (2 * n) =
      {unfilledPattern .upAll (2 * n)}) ∧
    (phasePatternSet 1 0 .upAll (2 * n) ∩ phasePatternSet 2 2 .upAll (2 * n) =
      {unfilledPattern .upAll (2 * n)}) ∧
    (phasePatternSet 1 2 .upAll (2 * n) ∩ phasePatternSet 2 2 .upAll (2 * n) =
      {unfilledPattern .upAll (2 * n)}) :=
  ⟨inter_00_10_cut (Or.inr rfl) (by omega) (by omega),
   inter_00_12_cut (Or.inr rfl) (by omega) (by omega),
   inter_00_22_cut (Or.inr rfl) (Or.inl (by omega)), inter_10_12_unfilled (by simp) (by simp),
   inter_10_22_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp),
   inter_12_22_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp)⟩

/-- Pairwise phase intersections for all-corner-cut upward patterns of odd size `2 * n + 1`
(`n ≥ 1`). -/
theorem inter_upAll_odd {n : ℕ} (hn : 1 ≤ n) :
    (phasePatternSet 0 0 .upAll (2 * n + 1) ∩ phasePatternSet 1 0 .upAll (2 * n + 1) =
      {unfilledPattern .upAll (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upAll (2 * n + 1) ∩ phasePatternSet 1 2 .upAll (2 * n + 1) =
      {unfilledPattern .upAll (2 * n + 1)}) ∧
    (phasePatternSet 0 0 .upAll (2 * n + 1) ∩ phasePatternSet 2 2 .upAll (2 * n + 1) =
      {unfilledPattern .upAll (2 * n + 1), topCutPairPattern .upAll (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upAll (2 * n + 1) ∩ phasePatternSet 1 2 .upAll (2 * n + 1) =
      {unfilledPattern .upAll (2 * n + 1)}) ∧
    (phasePatternSet 1 0 .upAll (2 * n + 1) ∩ phasePatternSet 2 2 .upAll (2 * n + 1) =
      {unfilledPattern .upAll (2 * n + 1), botLeftCutPairPattern .upAll (2 * n + 1)}) ∧
    (phasePatternSet 1 2 .upAll (2 * n + 1) ∩ phasePatternSet 2 2 .upAll (2 * n + 1) =
      {unfilledPattern .upAll (2 * n + 1), botRightCutPairPattern .upAll (2 * n + 1)}) :=
  ⟨inter_00_10_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp),
   inter_00_12_unfilled (by simp) (by omega) (by omega) (fun _ ↦ by simp),
   inter_00_22_cut (Or.inr rfl) (Or.inl (by omega)), inter_10_12_unfilled (by simp) (by simp),
   inter_10_22_cut (Or.inr rfl) (by omega) (by omega),
   inter_12_22_cut (Or.inr rfl) (by omega) (by omega)⟩

/-! ### Upward additivity theorem -/

private lemma patternSet_eq_union_phasePatternSet_upward {α : PatternShape}
    (hup : α.isUpward = true) (n : ℕ) :
    patternSet α n =
      phasePatternSet 0 0 α n ∪ phasePatternSet 1 0 α n ∪
        phasePatternSet 1 2 α n ∪ phasePatternSet 2 2 α n := by
  apply Set.Subset.antisymm
  · intro u hu; rw [mem_patternSet] at hu; rcases hu with ⟨R, C, hpos, rfl⟩
    have hpos' := (isValidGridPos_of_isUpward hup R C n).mp hpos
    rcases (by omega : R % 2 = 0 ∨ R % 2 = 1) with hr | hr <;>
      rcases (by omega : C % 4 = 0 ∨ C % 4 = 2) with hc | hc
    · left; left; left; rw [mem_phasePatternSet_upward hup]; exact ⟨R, C, hpos, hr, hc, rfl⟩
    · right; rw [mem_phasePatternSet_upward hup]; exact ⟨R, C, hpos, by omega, by omega, rfl⟩
    · left; left; right; rw [mem_phasePatternSet_upward hup]; exact ⟨R, C, hpos, hr, hc, rfl⟩
    · left; right; rw [mem_phasePatternSet_upward hup]; exact ⟨R, C, hpos, hr, hc, rfl⟩
  · refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_ <;>
      exact phasePatternSet_subset_patternSet _ _ α n

private lemma ncard_union4_eq {β : Type*} [Finite β] {A B C D : Set β}
    (hsum : (A ∩ B).ncard + (C ∩ D).ncard + ((A ∪ B) ∩ (C ∪ D)).ncard = 6) :
    (A ∪ B ∪ C ∪ D).ncard + 6 = A.ncard + B.ncard + C.ncard + D.ncard := by
  have h1 := Set.ncard_union_add_ncard_inter A B (Set.toFinite A) (Set.toFinite B)
  have h2 := Set.ncard_union_add_ncard_inter C D (Set.toFinite C) (Set.toFinite D)
  have h3 := Set.ncard_union_add_ncard_inter (A ∪ B) (C ∪ D) (Set.toFinite _) (Set.toFinite _)
  rw [Set.union_assoc (A ∪ B) C D]; omega

private lemma cell_ne_true {α : PatternShape} {n : ℕ} {p : TriPattern α n} (i j : ℕ)
    (h : p.cell i j = true) : unfilledPattern α n ≠ p :=
  fun hpq ↦ Bool.false_ne_true (by rw [← unfilledPattern_cell α n i j, hpq, h])

private lemma cell_ne {α : PatternShape} {n : ℕ} {p q : TriPattern α n} (i j : ℕ)
    (h : p.cell i j ≠ q.cell i j) : p ≠ q := fun hpq ↦ h (congrArg (fun x ↦ x.cell i j) hpq)

private lemma additivity_upward_of_card {α : PatternShape} (hup : α.isUpward = true) {n : ℕ}
    (p₀ p₁ p₂ : TriPattern α n) (i₀ j₀ i₁ j₁ i₂ j₂ i₁₂ j₁₂ : ℕ)
    (h0123 : (phasePatternSet 0 0 α n ∩ phasePatternSet 1 0 α n = {unfilledPattern α n} ∧
        phasePatternSet 1 2 α n ∩ phasePatternSet 2 2 α n = {unfilledPattern α n, p₀}) ∨
      (phasePatternSet 0 0 α n ∩ phasePatternSet 1 0 α n = {unfilledPattern α n, p₀} ∧
        phasePatternSet 1 2 α n ∩ phasePatternSet 2 2 α n = {unfilledPattern α n}))
    (hmid : (phasePatternSet 0 0 α n ∩ phasePatternSet 1 2 α n ∪
        phasePatternSet 0 0 α n ∩ phasePatternSet 2 2 α n ∪
        (phasePatternSet 1 0 α n ∩ phasePatternSet 1 2 α n ∪
          phasePatternSet 1 0 α n ∩ phasePatternSet 2 2 α n)) =
        {unfilledPattern α n, p₁, p₂})
    (hc₀ : p₀.cell i₀ j₀ = true := by simp; try omega)
    (hc₁ : p₁.cell i₁ j₁ = true := by simp; try omega)
    (hc₂ : p₂.cell i₂ j₂ = true := by simp; try omega)
    (hc₁₂ : p₁.cell i₁₂ j₁₂ ≠ p₂.cell i₁₂ j₁₂ := by simp; try omega) :
    (patternSet α n).ncard + 6 =
      ∑ p ∈ phaseIndices, (phasePatternSet p.1 p.2 α n).ncard := by
  rw [patternSet_eq_union_phasePatternSet_upward hup n, phaseIndices_def,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only; rw [← add_assoc, ← add_assoc]; apply ncard_union4_eq
  have hmid' : ((phasePatternSet 0 0 α n ∪ phasePatternSet 1 0 α n) ∩
      (phasePatternSet 1 2 α n ∪ phasePatternSet 2 2 α n)) =
      {unfilledPattern α n, p₁, p₂} := by
    rw [Set.inter_union_distrib_left, Set.union_inter_distrib_right,
      Set.union_inter_distrib_right]; ext x; rw [← hmid]; simp; tauto
  rw [hmid', Set.ncard_insert_of_notMem
      (by simp [cell_ne_true i₁ j₁ hc₁, cell_ne_true i₂ j₂ hc₂]),
    Set.ncard_pair (cell_ne i₁₂ j₁₂ hc₁₂)]
  rcases h0123 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2, Set.ncard_singleton, Set.ncard_pair (cell_ne_true i₀ j₀ hc₀)]

/-- Upward additivity theorem (Theorem 1, part 1): for any upward pattern shape `α` and
`n ≥ 3` (or `n = 2` for `upFull` and `upTop`), `|P(α, T, n)| + 6 = ∑_{(r,c) ∈ I} |P_{r,c}|`. -/
theorem additivity_upward {α : PatternShape} (hup : α.isUpward = true) {n : ℕ}
    (hn : 3 ≤ n ∨ (n = 2 ∧ (α = .upFull ∨ α = .upTop))) :
    (patternSet α n).ncard + 6 = ∑ p ∈ phaseIndices, (phasePatternSet p.1 p.2 α n).ncard := by
  cases α
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upFull_even hk
      exact additivity_upward_of_card hup (botRightCornerPattern _ _) (topCornerPattern _ _)
        (botLeftCornerPattern _ _) (2 * k - 1) (2 * (2 * k - 1)) 0 0 (2 * k - 1) 0 0 0
        (Or.inl ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
    · have hk : 1 ≤ k := by omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upFull_odd hk
      exact additivity_upward_of_card hup (botRightCornerPattern _ _) (botLeftCornerPattern _ _)
        (topCornerPattern _ _) (2 * k) (2 * (2 * k)) (2 * k) 0 0 0 0 0
        (Or.inr ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upTop_even hk
      exact additivity_upward_of_card hup (botRightCornerPattern _ _) (topCutPairPattern _ _)
        (botLeftCornerPattern _ _) (2 * k - 1) (2 * (2 * k - 1)) 1 0 (2 * k - 1) 0 1 2
        (Or.inl ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
    · have hk : 1 ≤ k := by omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upTop_odd hk
      exact additivity_upward_of_card hup (botRightCornerPattern _ _) (botLeftCornerPattern _ _)
        (topCutPairPattern _ _) (2 * k) (2 * (2 * k)) (2 * k) 0 1 0 1 2
        (Or.inr ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 2 ≤ k := by simp at hn; omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upLower_even hk
      exact additivity_upward_of_card hup (botRightCutPairPattern _ _)
        (botLeftCutPairPattern _ _) (topCornerPattern _ _) (2 * k - 2) (2 * (2 * k - 2))
        (2 * k - 2) 0 0 0 0 0 (Or.inr ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
    · have hk : 1 ≤ k := by simp at hn; omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upLower_odd hk
      exact additivity_upward_of_card hup (botRightCutPairPattern _ _) (topCornerPattern _ _)
        (botLeftCutPairPattern _ _) (2 * k - 1) (2 * (2 * k - 1)) 0 0 (2 * k - 1) 0 0 0
        (Or.inl ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 2 ≤ k := by simp at hn; omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upAll_even hk
      exact additivity_upward_of_card hup (botRightCutPairPattern _ _)
        (botLeftCutPairPattern _ _) (topCutPairPattern _ _) (2 * k - 2) (2 * (2 * k - 2))
        (2 * k - 2) 0 1 0 1 2 (Or.inr ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
    · have hk : 1 ≤ k := by simp at hn; omega
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inter_upAll_odd hk
      exact additivity_upward_of_card hup (botRightCutPairPattern _ _) (topCutPairPattern _ _)
        (botLeftCutPairPattern _ _) (2 * k - 1) (2 * (2 * k - 1)) 1 0 (2 * k - 1) 0 1 2
        (Or.inl ⟨h01, h23⟩) (by rw [h02, h03, h12, h13]; ext x; simp; tauto)
  · simp at hup

/-- Integer form of upward additivity (`|P(α, T, n)| = -6 + ∑_{(r,c) ∈ I} |P_{r,c}|`). -/
theorem additivity_upward_int {α : PatternShape} (hup : α.isUpward = true) {n : ℕ}
    (hn : 3 ≤ n ∨ (n = 2 ∧ (α = .upFull ∨ α = .upTop))) :
    ((patternSet α n).ncard : ℤ) =
      -6 + ∑ p ∈ phaseIndices, ((phasePatternSet p.1 p.2 α n).ncard : ℤ) := by
  have hnat := congrArg (Nat.cast (R := ℤ)) (additivity_upward hup hn)
  push_cast at hnat; omega

end Papers.arxiv_2510_06493

end
