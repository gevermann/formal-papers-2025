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
# Downward Phase Intersections, Additivity, and `n = 2` Counterexamples

Proves the repaired even and odd downward phase-intersection lemmas (Section 3), the errata
counterexamples for the even downward intersection discrepancy, downward additivity
$A'_n + 6 = \sum_{(r,c) \in I} |P_{r,c}(\nabla, T, n)|$ for $n \ge 3$, and the three `n = 2`
counterexamples to Theorem 3.1 (`upLower`, `upAll`, `downFull`) under standard Lean axioms.

## Main declarations

* `inter_downFull_even`, `phasePatternSet_*_inter_*_downFull_even`: repaired even intersections.
* `inter_downFull_even_erratum_counterexample`, `inter_downFull_even_erratum_counterexample_two`:
  counterexamples for `P_{0,0} ∩ P_{2,2}` and `P_{1,0} ∩ P_{1,2}`.
* `inter_downFull_odd`, `phasePatternSet_*_inter_*_downFull_odd`: odd intersections (`n ≥ 1`).
* `additivity_downFull`, `additivity_downFull_int`: downward additivity for `n ≥ 3`.
* `additivity_counterexample_upLower_two`, `additivity_counterexample_upAll_two`,
  `additivity_counterexample_downFull_two`: Theorem 3.1 failures at `n = 2`.

## Source correspondence

* Theorem 3.1 (`tmm:additivity`, `SierpinskiComplexity.tex`, lines 495–502).
* Even and odd downward intersection lemmas (`lemma:instersectionOddDown`, lines 908–954).
-/

public section

namespace Papers.arxiv_2510_06493

/-! ### Bitwise and parity helpers -/

private lemma testBit_eq_of_land_eq_self {x y i : ℕ} (h : x &&& y = y)
    (hy : y.testBit i = true) : x.testBit i = true := by
  simpa [Nat.testBit_and, hy] using congrArg (·.testBit i) h

private lemma testBit_mul_two_pow_add {q k a : ℕ} (ha : a < 2 ^ k) :
    (q * 2 ^ k + a).testBit k = decide (q % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Nat.mul_comm q,
    Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.add_zero]
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> simp [hq]

private lemma land_eq_self_mod_le {x y k : ℕ} (h : x &&& y = y) : y % 2 ^ k ≤ x % 2 ^ k := by
  rw [← Nat.and_two_pow_sub_one_eq_mod x, ← Nat.and_two_pow_sub_one_eq_mod y, ← h,
    Nat.and_assoc, Nat.and_comm y, ← Nat.and_assoc]
  exact Nat.and_le_left

private lemma mul_two_pow_add_land_self {q k y : ℕ} (hy : y < 2 ^ k) :
    (q * 2 ^ k + y) &&& y = y := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm := congrArg (·.testBit i) (show (q * 2 ^ k + y) % 2 ^ k = y % 2 ^ k by
      rw [Nat.add_comm, Nat.mul_comm q, Nat.add_mul_mod_self_left])
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at hm
    rw [hm, Bool.and_self]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hy
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi))), Bool.and_false]

private lemma add_two_pow_land_two_pow {k a : ℕ} (ha : a < 2 ^ k) :
    (3 * 2 ^ k + a) &&& 2 ^ k = 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [testBit_mul_two_pow_add (q := 3) ha]
  · simp [hi]

private lemma two_mul_add_four_le_two_pow (m : ℕ) : 2 * m + 4 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.pow_succ']; omega

private lemma two_pow_add_three_mod_four (m : ℕ) : 2 ^ (m + 3) % 4 = 0 := by
  rw [Nat.pow_add]; omega

/-! ### Phase witness constructions for `.downFull` -/

private lemma downFull_mem_phase_of {r c m R C : ℕ} {p : TriPattern .downFull m}
    (P : ℕ → ℕ → Bool)
    (hcell : ∀ i j, inShape .downFull m i j → p.cell i j = if j % 2 = 1 then P i j else false)
    (hc : C % 2 = 1) (hrc : C + 2 * (m - 1) ≤ 2 * R) (hR : R % 2 = r % 2)
    (hC : C % 4 = (1 + 2 * r + c) % 4)
    (hodd : ∀ i j, inShape .downFull m i j → j % 2 = 1 →
      sierpinskiTriangle (R + i) (C + 2 * i + j) = P i j) :
    p ∈ phasePatternSet r c .downFull m := by
  rw [mem_phasePatternSet_downFull]
  refine ⟨R, C, (isValidGridPos_downFull R C m).mpr ⟨hc, hrc⟩, hR, hC, ?_⟩; ext i j
  by_cases hij : inShape .downFull m i j
  · rw [hcell i j hij, extractPattern_cell_downFull hij]
    by_cases hj : j % 2 = 0
    · rw [ite_eq_right (by omega)]
      exact (sierpinskiTriangle_odd_col (R + i) (C + 2 * i + j) (by omega)).symm
    · rw [ite_eq_left (by omega : j % 2 = 1), hodd i j hij (by omega)]
  · rw [p.cell_eq_false_of_not_mem i j hij, extractPattern_cell_of_not_mem hij]

private lemma unfilledPattern_mem_phasePatternSet_downFull {r c m : ℕ} (hc : c % 2 = 0) :
    unfilledPattern .downFull m ∈ phasePatternSet r c .downFull m := by
  let N := 2 ^ (m + 3); have hbound := two_mul_add_four_le_two_pow m
  have hN4 := two_pow_add_three_mod_four m
  let R := 2 * N + r % 2; let C := 2 * N + (1 + 2 * r + c) % 4
  refine downFull_mem_phase_of (R := R) (C := C) (fun _ _ ↦ false) (fun _ _ _ ↦ by simp)
    (by dsimp [C]; omega) (by dsimp [R, C]; omega) (by dsimp [R]; omega)
    (by dsimp [C]; omega) fun i j hij hj ↦ ?_
  rw [inShape_downFull] at hij; rw [sierpinskiTriangle_eq_bitwise, decide_eq_false_iff_not]
  rintro ⟨_, _, hland⟩
  have hx := testBit_eq_of_land_eq_self hland (by
    rw [show (C + 2 * i + j) / 2 = 1 * 2 ^ (m + 3) + ((1 + 2 * r + c) % 4 + 2 * i + j) / 2
      by dsimp [C]; omega, testBit_mul_two_pow_add (by change _ < N; omega)]; decide)
  rw [show R + i = 2 * 2 ^ (m + 3) + (r % 2 + i) by dsimp [R, N]; ring,
    testBit_mul_two_pow_add (by change r % 2 + i < N; omega)] at hx; simp at hx

private lemma downTopEdgePattern_mem {r c m : ℕ} (hm : 1 ≤ m) (hr : r % 2 = 1)
    (hc : c % 2 = 0) : downTopEdgePattern m ∈ phasePatternSet r c .downFull m := by
  let N := 2 ^ (m + 3); let N2 := 2 ^ (m + 2); let δ := (1 + 2 * r + c) % 4
  have hbound := two_mul_add_four_le_two_pow m; have hN4 := two_pow_add_three_mod_four m
  have hhalf : N = 2 * N2 := by dsimp [N, N2]; rw [Nat.pow_succ']
  let R := N - 1; let C := N + δ; have hδ : δ = 1 ∨ δ = 3 := by dsimp [δ]; omega
  refine downFull_mem_phase_of (R := R) (C := C) (fun i _ ↦ decide (i = 0))
    (fun i j hij ↦ by
      rw [downTopEdgePattern_cell, ite_eq_left hij]; split_ifs with hj <;> simp [hj])
    (by dsimp [C]; omega) (by dsimp [R, C]; omega) (by dsimp [R]; omega)
    (by dsimp [C, δ]; omega) fun i j hij hj ↦ ?_
  rw [inShape_downFull] at hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [decide_eq_true rfl, sierpinskiTriangle_eq_bitwise, decide_eq_true_iff]
    refine ⟨by dsimp [R, C]; omega, by dsimp [C]; omega, ?_⟩
    rw [show R + 0 = 2 ^ (m + 3) - 1 from rfl, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by change _ < N; dsimp [C]; omega)]
  · rw [decide_eq_false (by omega), sierpinskiTriangle_eq_bitwise, decide_eq_false_iff_not]
    rintro ⟨_, _, hland⟩
    have hx := testBit_eq_of_land_eq_self hland (by
      rw [show (C + 2 * i + j) / 2 = 1 * 2 ^ (m + 2) + (δ + 2 * i + j) / 2 by
        change (N + δ + 2 * i + j) / 2 = 1 * N2 + _; omega,
        testBit_mul_two_pow_add (by change _ < N2; omega)]; decide)
    rw [show R + i = 2 * 2 ^ (m + 2) + (i - 1) by change N - 1 + i = 2 * N2 + (i - 1); omega,
      testBit_mul_two_pow_add (by change i - 1 < N2; omega)] at hx; simp at hx

private lemma downLeftEdgePattern_mem {r c m b : ℕ} (hm : 1 ≤ m) (hr : r % 2 = b)
    (hc : (1 + 2 * r + c) % 4 = (3 + 2 * b) % 4) :
    downLeftEdgePattern m ∈ phasePatternSet r c .downFull m := by
  let N := 2 ^ (m + 3); let R := 3 * N + b; let C := 2 * N - 1 + 2 * b
  have hbound := two_mul_add_four_le_two_pow m; have hb : b ≤ 1 := by omega
  have hN4 := two_pow_add_three_mod_four m
  refine downFull_mem_phase_of (R := R) (C := C) (fun _ j ↦ decide (j = 1))
    (fun i j hij ↦ by
      rw [downLeftEdgePattern_cell, ite_eq_left hij]; by_cases hj1 : j = 1 <;> simp [hj1])
    (by dsimp [C]; omega) (by dsimp [R, C]; omega) (by dsimp [R]; omega)
    (by dsimp [C]; omega) fun i j hij hj ↦ ?_
  rw [inShape_downFull] at hij
  by_cases hj1 : j = 1
  · subst hj1; rw [decide_eq_true rfl, sierpinskiTriangle_eq_bitwise, decide_eq_true_iff]
    refine ⟨by dsimp [R, C]; omega, by dsimp [C]; omega, ?_⟩
    rw [show R + i = 1 * 2 ^ (m + 3 + 1) + (N + i + b) by
        rw [Nat.pow_succ']; dsimp [R]; change 3 * N + b + i = 1 * (2 * N) + (N + i + b); omega,
      show (C + 2 * i + 1) / 2 = N + i + b by dsimp [C]; omega]
    exact mul_two_pow_add_land_self (by rw [Nat.pow_succ']; change N + i + b < 2 * N; omega)
  · rw [decide_eq_false hj1, sierpinskiTriangle_eq_bitwise, decide_eq_false_iff_not]
    rintro ⟨_, _, hland⟩; have hle := land_eq_self_mod_le (k := m + 3) hland
    have hRx : (R + i) % N = i + b := by rw [show R + i = (i + b) + N * 3 by dsimp [R]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hCy : ((C + 2 * i + j) / 2) % N = i + b + (j - 1) / 2 := by
      rw [show (C + 2 * i + j) / 2 = (i + b + (j - 1) / 2) + N * 1 by dsimp [C]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hRx, hCy] at hle; omega

private lemma downRightEdgePattern_mem {r c m b : ℕ} (hm : 1 ≤ m) (hr : r % 2 = b)
    (hc : (1 + 2 * r + c + 2 * m) % 4 = 3) :
    downRightEdgePattern m ∈ phasePatternSet r c .downFull m := by
  let N := 2 ^ (m + 3); let R := 3 * N + b; let C := 2 * N + 3 - 2 * m
  have hbound := two_mul_add_four_le_two_pow m; have hb : b ≤ 1 := by omega
  have hN4 := two_pow_add_three_mod_four m
  refine downFull_mem_phase_of (R := R) (C := C) (fun i j ↦ decide (j + 1 = 2 * (m - 1 - i)))
    (fun i j hij ↦ by
      rw [downRightEdgePattern_cell, ite_eq_left hij]; split_ifs with hj
      · rfl
      · simp only [decide_eq_false_iff_not]; omega)
    (by dsimp [C]; omega) (by dsimp [R, C]; omega) (by dsimp [R]; omega)
    (by dsimp [C]; omega) fun i j hij hj ↦ ?_
  rw [inShape_downFull] at hij
  by_cases hre : j + 1 = 2 * (m - 1 - i)
  · rw [decide_eq_true hre, sierpinskiTriangle_eq_bitwise, decide_eq_true_iff]
    refine ⟨by dsimp [R, C]; omega, by dsimp [C]; omega, ?_⟩
    rw [show (C + 2 * i + j) / 2 = 2 ^ (m + 3) by dsimp [C]; change _ = N; omega,
      show R + i = 3 * 2 ^ (m + 3) + (b + i) by dsimp [R, N]; ring]
    exact add_two_pow_land_two_pow (by change b + i < N; omega)
  · rw [decide_eq_false hre, sierpinskiTriangle_eq_bitwise, decide_eq_false_iff_not]
    rintro ⟨_, _, hland⟩; have hle := land_eq_self_mod_le (k := m + 3) hland
    let d := (2 * (m - 1 - i) - (j + 1)) / 2; have hd_lt : d < m := by dsimp [d]; omega
    have hRx : (R + i) % N = b + i := by rw [show R + i = (b + i) + N * 3 by dsimp [R]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hCy : ((C + 2 * i + j) / 2) % N = N - d := by
      rw [show (C + 2 * i + j) / 2 = N - d by dsimp [C, d]; omega, Nat.mod_eq_of_lt (by omega)]
    rw [hRx, hCy] at hle; dsimp [d] at hle; omega

/-! ### Unified local $2 \times 2$ block rules on `.downFull` -/

private lemma downFull_even_col_false {m : ℕ} {u : TriPattern .downFull m}
    (hu : u ∈ patternSet .downFull m) {i j : ℕ} (hj : j % 2 = 0) : u.cell i j = false := by
  by_cases hij : inShape .downFull m i j
  · rcases (mem_patternSet).mp hu with ⟨R, C, hpos, rfl⟩
    rw [isValidGridPos_downFull] at hpos; rw [extractPattern_cell_downFull hij]
    exact sierpinskiTriangle_odd_col (R + i) (C + 2 * i + j) (by omega)
  · exact u.cell_eq_false_of_not_mem i j hij

private lemma phase_cell_false_of_even_two_mod_four {r c m : ℕ} {u : TriPattern .downFull m}
    (hu : u ∈ phasePatternSet r c .downFull m) {i j : ℕ} (hij : inShape .downFull m i j)
    (hR : (r + i) % 2 = 0) (hC : (1 + 2 * r + c + 2 * i + j) % 4 = 2) :
    u.cell i j = false := by
  rcases (mem_phasePatternSet_downFull).mp hu with ⟨R, C, _, hR', hC', rfl⟩
  rw [extractPattern_cell_downFull hij, show R + i = 2 * ((R + i) / 2) by omega,
    show C + 2 * i + j = 4 * ((C + 2 * i + j) / 4) + 2 by omega]
  exact sierpinskiTriangle_even_two_mod_four _ _

private lemma sierpinskiTriangle_block_eq {r₁ c₁ r₂ c₂ : ℕ}
    (hr : r₁ / 2 = r₂ / 2) (hc : c₁ / 4 = c₂ / 4) (he1 : c₁ % 2 = 0) (he2 : c₂ % 2 = 0)
    (h1 : r₁ % 2 = 1 ∨ c₁ % 4 = 0) (h2 : r₂ % 2 = 1 ∨ c₂ % 4 = 0) :
    sierpinskiTriangle r₁ c₁ = sierpinskiTriangle r₂ c₂ := by
  have eval : ∀ r c, c % 2 = 0 → (r % 2 = 1 ∨ c % 4 = 0) →
      sierpinskiTriangle r c = sierpinskiTriangle (r / 2) (2 * (c / 4)) := by
    intro r c hce hok
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
    · rw [← sierpinskiTriangle_even_four_mul (r / 2) (c / 4), show 2 * (r / 2) = r by omega,
        show 4 * (c / 4) = c by rcases hok with h | h <;> omega]
    · rcases (by omega : c % 4 = 0 ∨ c % 4 = 2) with hc4 | hc4
      · rw [← sierpinskiTriangle_odd_four_mul (r / 2) (c / 4), show 2 * (r / 2) + 1 = r by omega,
          show 4 * (c / 4) = c by omega]
      · rw [← sierpinskiTriangle_odd_four_mul_add_two (r / 2) (c / 4),
          show 2 * (r / 2) + 1 = r by omega, show 4 * (c / 4) + 2 = c by omega]
  rw [eval r₁ c₁ he1 h1, eval r₂ c₂ he2 h2, hr, hc]

private lemma phase_cell_eq_step {r c m : ℕ} {u : TriPattern .downFull m}
    (hu : u ∈ phasePatternSet r c .downFull m) {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : inShape .downFull m i₁ j₁) (h2 : inShape .downFull m i₂ j₂)
    (he1 : (1 + 2 * r + c + 2 * i₁ + j₁) % 2 = 0)
    (he2 : (1 + 2 * r + c + 2 * i₂ + j₂) % 2 = 0)
    (hdR : i₁ + (r + i₂) % 2 = i₂ + (r + i₁) % 2)
    (hdC : 2 * i₁ + j₁ + (1 + 2 * r + c + 2 * i₂ + j₂) % 4 =
      2 * i₂ + j₂ + (1 + 2 * r + c + 2 * i₁ + j₁) % 4)
    (hlive1 : (r + i₁) % 2 = 1 ∨ (1 + 2 * r + c + 2 * i₁ + j₁) % 4 = 0)
    (hlive2 : (r + i₂) % 2 = 1 ∨ (1 + 2 * r + c + 2 * i₂ + j₂) % 4 = 0) :
    u.cell i₁ j₁ = u.cell i₂ j₂ := by
  rcases (mem_phasePatternSet_downFull).mp hu with ⟨R, C, _, hR, hC, rfl⟩
  rw [extractPattern_cell_downFull h1, extractPattern_cell_downFull h2]
  exact sierpinskiTriangle_block_eq (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

private lemma phase_cell_eq_left {r c m : ℕ} {u : TriPattern .downFull m}
    (hu : u ∈ phasePatternSet r c .downFull m) {i j : ℕ} (hij : inShape .downFull m i j)
    (hj3 : 3 ≤ j) (hR : (r + i) % 2 = 1) (hC : (1 + 2 * r + c + 2 * i + j) % 4 = 2) :
    u.cell i j = u.cell i (j - 2) :=
  phase_cell_eq_step hu hij (by rw [inShape_downFull] at hij ⊢; omega) (by omega) (by omega)
    rfl (by omega) (Or.inl hR) (Or.inl hR)

private lemma phase_cell_eq_up {r c m : ℕ} {u : TriPattern .downFull m}
    (hu : u ∈ phasePatternSet r c .downFull m) {i j : ℕ} (hij : inShape .downFull m i j)
    (hi1 : 1 ≤ i) (hR : (r + i) % 2 = 1) (hC : (1 + 2 * r + c + 2 * i + j) % 4 = 2) :
    u.cell i j = u.cell (i - 1) j :=
  phase_cell_eq_step hu hij (by rw [inShape_downFull] at hij ⊢; omega) (by omega) (by omega)
    (by omega) (by omega) (Or.inl hR) (Or.inr (by omega))

private lemma phase_cell_eq_upRight {r c m : ℕ} {u : TriPattern .downFull m}
    (hu : u ∈ phasePatternSet r c .downFull m) {i j : ℕ} (hij : inShape .downFull m i j)
    (hi1 : 1 ≤ i) (hR : (r + i) % 2 = 1) (hC : (1 + 2 * r + c + 2 * i + j) % 4 = 0) :
    u.cell i j = u.cell (i - 1) (j + 2) :=
  phase_cell_eq_step hu hij (by rw [inShape_downFull] at hij ⊢; omega) (by omega) (by omega)
    (by omega) (by omega) (Or.inl hR) (Or.inr (by omega))

private lemma eq_unfilled_of_odd_false {m : ℕ} {u : TriPattern .downFull m}
    (hu : u ∈ patternSet .downFull m)
    (hodd : ∀ i j, inShape .downFull m i j → j % 2 = 1 → u.cell i j = false) :
    u = unfilledPattern .downFull m := by
  ext i j; rw [unfilledPattern_cell]
  by_cases hij : inShape .downFull m i j
  · by_cases hj : j % 2 = 0
    · exact downFull_even_col_false hu hj
    · exact hodd i j hij (by omega)
  · exact u.cell_eq_false_of_not_mem i j hij

private lemma eq_unfilled_or_pattern_of_downFull {m : ℕ} {u target : TriPattern .downFull m}
    {P : ℕ → ℕ → Bool} {i₀ j₀ : ℕ} (hu : u ∈ patternSet .downFull m)
    (htarg : ∀ i j, inShape .downFull m i j →
      target.cell i j = if j % 2 = 1 then P i j else false)
    (hT : ∀ i j, inShape .downFull m i j → j % 2 = 1 → P i j = true → u.cell i j = u.cell i₀ j₀)
    (hF : ∀ i j, inShape .downFull m i j → j % 2 = 1 → P i j = false → u.cell i j = false) :
    u = unfilledPattern .downFull m ∨ u = target := by
  cases h0 : u.cell i₀ j₀
  · left; refine eq_unfilled_of_odd_false hu fun i j hij hj ↦ ?_
    cases hP : P i j; exacts [hF i j hij hj hP, (hT i j hij hj hP).trans h0]
  · right; ext i j
    by_cases hij : inShape .downFull m i j
    · rw [htarg i j hij]
      by_cases hj : j % 2 = 0
      · rw [ite_eq_right (by omega)]; exact downFull_even_col_false hu hj
      · have hj1 : j % 2 = 1 := by omega
        rw [ite_eq_left hj1]
        cases hP : P i j; exacts [hF i j hij hj1 hP, (hT i j hij hj1 hP).trans h0]
    · rw [u.cell_eq_false_of_not_mem i j hij, target.cell_eq_false_of_not_mem i j hij]

/-! ### General intersection proofs -/

private lemma inter_eq_unfilled_of {r₀ c₀ r₁ c₁ m : ℕ} (hc0 : c₀ % 2 = 0) (hc1 : c₁ % 2 = 0)
    (hodd : ∀ u, u ∈ phasePatternSet r₀ c₀ .downFull m → u ∈ phasePatternSet r₁ c₁ .downFull m →
      ∀ i j, inShape .downFull m i j → j % 2 = 1 → u.cell i j = false) :
    phasePatternSet r₀ c₀ .downFull m ∩ phasePatternSet r₁ c₁ .downFull m =
      {unfilledPattern .downFull m} := by
  ext u; rw [Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ eq_unfilled_of_odd_false
      (phasePatternSet_subset_patternSet _ _ _ _ h0) (hodd u h0 h1),
    fun h ↦ h ▸ ⟨unfilledPattern_mem_phasePatternSet_downFull hc0,
      unfilledPattern_mem_phasePatternSet_downFull hc1⟩⟩

private lemma inter_pair_of_downFull {r₀ c₀ r₁ c₁ m : ℕ} {target : TriPattern .downFull m}
    {P : ℕ → ℕ → Bool} {i₀ j₀ : ℕ} (hc0 : c₀ % 2 = 0) (hc1 : c₁ % 2 = 0)
    (hm0 : target ∈ phasePatternSet r₀ c₀ .downFull m)
    (hm1 : target ∈ phasePatternSet r₁ c₁ .downFull m)
    (ht : ∀ i j, inShape .downFull m i j →
      target.cell i j = if j % 2 = 1 then P i j else false)
    (hT : ∀ u ∈ phasePatternSet r₀ c₀ .downFull m, u ∈ phasePatternSet r₁ c₁ .downFull m →
      ∀ i j, inShape .downFull m i j → j % 2 = 1 → P i j = true → u.cell i j = u.cell i₀ j₀)
    (hF : ∀ u ∈ phasePatternSet r₀ c₀ .downFull m, u ∈ phasePatternSet r₁ c₁ .downFull m →
      ∀ i j, inShape .downFull m i j → j % 2 = 1 → P i j = false → u.cell i j = false) :
    phasePatternSet r₀ c₀ .downFull m ∩ phasePatternSet r₁ c₁ .downFull m =
      {unfilledPattern .downFull m, target} := by
  ext u; rw [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ eq_unfilled_or_pattern_of_downFull
      (phasePatternSet_subset_patternSet _ _ _ _ h0) ht (hT u h0 h1) (hF u h0 h1), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨unfilledPattern_mem_phasePatternSet_downFull hc0,
      unfilledPattern_mem_phasePatternSet_downFull hc1⟩
  · exact ⟨hm0, hm1⟩

private lemma inter_00_10_downFull_all (m : ℕ) :
    phasePatternSet 0 0 .downFull m ∩ phasePatternSet 1 0 .downFull m =
      {unfilledPattern .downFull m} := by
  refine inter_eq_unfilled_of rfl rfl fun u hu00 hu10 i j hij hj ↦ ?_
  have hij2 : inShape .downFull m i (j - 2) := by rw [inShape_downFull] at hij ⊢; omega
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi <;>
    rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4 | hj4
  · exact phase_cell_false_of_even_two_mod_four hu00 hij (by omega) (by omega)
  · rw [phase_cell_eq_left hu10 hij (by omega) (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu00 hij2 (by omega) (by omega)
  · exact phase_cell_false_of_even_two_mod_four hu10 hij (by omega) (by omega)
  · rw [phase_cell_eq_left hu00 hij (by omega) (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu10 hij2 (by omega) (by omega)

private lemma inter_00_22_downFull_all (m : ℕ) :
    phasePatternSet 0 0 .downFull m ∩ phasePatternSet 2 2 .downFull m =
      {unfilledPattern .downFull m} := by
  refine inter_eq_unfilled_of rfl rfl fun u hu00 hu22 i j hij hj ↦ ?_
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi <;>
    rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4 | hj4
  · exact phase_cell_false_of_even_two_mod_four hu00 hij (by omega) (by omega)
  · exact phase_cell_false_of_even_two_mod_four hu22 hij (by omega) (by omega)
  · have hij2 : inShape .downFull m (i - 1) (j + 2) := by rw [inShape_downFull] at hij ⊢; omega
    rw [phase_cell_eq_upRight hu00 hij (by omega) (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu22 hij2 (by omega) (by omega)
  · have hij2 : inShape .downFull m (i - 1) j := by rw [inShape_downFull] at hij ⊢; omega
    rw [phase_cell_eq_up hu00 hij (by omega) (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu22 hij2 (by omega) (by omega)

private lemma inter_10_12_downFull_all {m : ℕ} (hm : 1 ≤ m) :
    phasePatternSet 1 0 .downFull m ∩ phasePatternSet 1 2 .downFull m =
      {unfilledPattern .downFull m, downTopEdgePattern m} := by
  refine inter_pair_of_downFull (P := fun i _ ↦ decide (i = 0)) (i₀ := 0) (j₀ := 1) rfl rfl
    (downTopEdgePattern_mem hm rfl rfl) (downTopEdgePattern_mem hm rfl rfl) (fun i j hij ↦ by
      rw [downTopEdgePattern_cell, ite_eq_left hij]; split_ifs with hj <;> simp [hj])
    (fun u hu10 hu12 i j hij hj hdec ↦ ?_) (fun u hu10 hu12 i j hij hj hdec ↦ ?_)
  · obtain rfl : i = 0 := of_decide_eq_true hdec; clear hdec
    induction j using Nat.strongRecOn with | ind j ih =>
      rcases (by omega : j = 1 ∨ 3 ≤ j) with rfl | hj3
      · rfl
      · have hij2 : inShape .downFull m 0 (j - 2) := by rw [inShape_downFull] at hij ⊢; omega
        rw [show u.cell 0 j = u.cell 0 (j - 2) by
          rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4 | hj4
          · exact phase_cell_eq_left hu12 hij hj3 (by omega) (by omega)
          · exact phase_cell_eq_left hu10 hij hj3 (by omega) (by omega),
          ih (j - 2) (by omega) (by omega) hij2]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero (of_decide_eq_false hdec)
    have hij2 : inShape .downFull m (i - 1) j := by rw [inShape_downFull] at hij ⊢; omega
    rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi <;>
      rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4 | hj4
    · rw [phase_cell_eq_up hu12 hij hi1 (by omega) (by omega)]
      exact phase_cell_false_of_even_two_mod_four hu10 hij2 (by omega) (by omega)
    · rw [phase_cell_eq_up hu10 hij hi1 (by omega) (by omega)]
      exact phase_cell_false_of_even_two_mod_four hu12 hij2 (by omega) (by omega)
    · exact phase_cell_false_of_even_two_mod_four hu10 hij (by omega) (by omega)
    · exact phase_cell_false_of_even_two_mod_four hu12 hij (by omega) (by omega)

private lemma inter_12_22_downFull_all {m : ℕ} (hm : 1 ≤ m) :
    phasePatternSet 1 2 .downFull m ∩ phasePatternSet 2 2 .downFull m =
      {unfilledPattern .downFull m, downLeftEdgePattern m} := by
  refine inter_pair_of_downFull (P := fun _ j ↦ decide (j = 1)) (i₀ := 0) (j₀ := 1) rfl rfl
    (downLeftEdgePattern_mem hm (b := 1) rfl rfl)
    (downLeftEdgePattern_mem hm (b := 0) rfl rfl) (fun i j hij ↦ by
      rw [downLeftEdgePattern_cell, ite_eq_left hij]; by_cases hj1 : j = 1 <;> simp [hj1])
    (fun u hu12 hu22 i j hij _ hdec ↦ ?_) (fun u hu12 hu22 i j hij hj hdec ↦ ?_)
  · obtain rfl : j = 1 := of_decide_eq_true hdec; clear hdec
    induction i with
    | zero => rfl
    | succ i ih =>
      have hij2 : inShape .downFull m i 1 := by rw [inShape_downFull] at hij ⊢; omega
      rw [show u.cell (i + 1) 1 = u.cell i 1 by
        rcases (by omega : (i + 1) % 2 = 0 ∨ (i + 1) % 2 = 1) with hi2 | hi2
        · exact phase_cell_eq_up hu12 hij (by omega) (by omega) (by omega)
        · exact phase_cell_eq_up hu22 hij (by omega) (by omega) (by omega), ih hij2]
  · have hj3 : 3 ≤ j := by have : j ≠ 1 := of_decide_eq_false hdec; omega
    have hij2 : inShape .downFull m i (j - 2) := by rw [inShape_downFull] at hij ⊢; omega
    rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi <;>
      rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4 | hj4
    · rw [phase_cell_eq_left hu12 hij hj3 (by omega) (by omega)]
      exact phase_cell_false_of_even_two_mod_four hu22 hij2 (by omega) (by omega)
    · exact phase_cell_false_of_even_two_mod_four hu22 hij (by omega) (by omega)
    · rw [phase_cell_eq_left hu22 hij hj3 (by omega) (by omega)]
      exact phase_cell_false_of_even_two_mod_four hu12 hij2 (by omega) (by omega)
    · exact phase_cell_false_of_even_two_mod_four hu12 hij (by omega) (by omega)

private lemma inter_10_22_interior_false {m : ℕ} {u : TriPattern .downFull m}
    (hu10 : u ∈ phasePatternSet 1 0 .downFull m) (hu22 : u ∈ phasePatternSet 2 2 .downFull m)
    {i j : ℕ} (hij : inShape .downFull m i j) (hj : j % 2 = 1)
    (hright : j + 2 ≤ 2 * (m - 1 - i)) : u.cell i j = false := by
  have hij2 : inShape .downFull m (i + 1) j := by rw [inShape_downFull] at hij ⊢; omega
  have hstep : ∀ {r c}, u ∈ phasePatternSet r c .downFull m → (r + i) % 2 = 0 →
      (1 + 2 * r + c + 2 * i + j) % 4 = 0 → u.cell i j = u.cell (i + 1) j := fun hu _ hC ↦
    phase_cell_eq_step hu hij hij2 (by omega) (by omega) (by omega) (by omega) (Or.inr hC)
      (Or.inl (by omega))
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi <;>
    rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4 | hj4
  · rw [hstep hu22 (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu10 hij2 (by omega) (by omega)
  · exact phase_cell_false_of_even_two_mod_four hu22 hij (by omega) (by omega)
  · exact phase_cell_false_of_even_two_mod_four hu10 hij (by omega) (by omega)
  · rw [hstep hu10 (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu22 hij2 (by omega) (by omega)

private lemma inter_00_12_interior_false {m : ℕ} {u : TriPattern .downFull m}
    (hu00 : u ∈ phasePatternSet 0 0 .downFull m) (hu12 : u ∈ phasePatternSet 1 2 .downFull m)
    {i j : ℕ} (hij : inShape .downFull m i j) (hj : j % 2 = 1)
    (hright : j + 2 ≤ 2 * (m - 1 - i)) : u.cell i j = false := by
  have hij2 : inShape .downFull m i (j + 2) := by
    rw [inShape_downFull] at hij ⊢; exact ⟨hij.1, hright⟩
  have hstep : ∀ {r c}, u ∈ phasePatternSet r c .downFull m → (r + i) % 2 = 1 →
      (1 + 2 * r + c + 2 * i + j) % 4 = 0 → u.cell i j = u.cell i (j + 2) := fun hu hR _ ↦
    phase_cell_eq_step hu hij hij2 (by omega) (by omega) rfl (by omega) (Or.inl hR) (Or.inl hR)
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi <;>
    rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj4 | hj4
  · exact phase_cell_false_of_even_two_mod_four hu00 hij (by omega) (by omega)
  · rw [hstep hu12 (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu00 hij2 (by omega) (by omega)
  · rw [hstep hu00 (by omega) (by omega)]
    exact phase_cell_false_of_even_two_mod_four hu12 hij2 (by omega) (by omega)
  · exact phase_cell_false_of_even_two_mod_four hu12 hij (by omega) (by omega)

private lemma inter_rightEdge_downFull_eq {r₀ c₀ r₁ c₁ m : ℕ} (hm : 1 ≤ m)
    (hc0_even : c₀ % 2 = 0) (hc1_even : c₁ % 2 = 0) (hr : (r₀ + r₁) % 2 = 1)
    (hc0 : (1 + 2 * r₀ + c₀ + 2 * m + 1) % 4 = 0)
    (hc1 : (1 + 2 * r₁ + c₁ + 2 * m + 1) % 4 = 0)
    (hmem0 : downRightEdgePattern m ∈ phasePatternSet r₀ c₀ .downFull m)
    (hmem1 : downRightEdgePattern m ∈ phasePatternSet r₁ c₁ .downFull m)
    (hint : ∀ u, u ∈ phasePatternSet r₀ c₀ .downFull m →
      u ∈ phasePatternSet r₁ c₁ .downFull m → ∀ i j, inShape .downFull m i j →
      j % 2 = 1 → j + 2 ≤ 2 * (m - 1 - i) → u.cell i j = false) :
    phasePatternSet r₀ c₀ .downFull m ∩ phasePatternSet r₁ c₁ .downFull m =
      {unfilledPattern .downFull m, downRightEdgePattern m} := by
  refine inter_pair_of_downFull (P := fun i j ↦ decide (j + 1 = 2 * (m - 1 - i)))
    (i₀ := 0) (j₀ := 2 * m - 3) hc0_even hc1_even hmem0 hmem1 (fun i j hij ↦ by
      rw [downRightEdgePattern_cell, ite_eq_left hij]
      split_ifs with hj
      · rfl
      · simp only [decide_eq_false_iff_not]; omega)
    (fun u hu0 hu1 i j hij _ hdec ↦ ?_) (fun u hu0 hu1 i j hij hj hdec ↦ ?_)
  · have h := of_decide_eq_true hdec; clear hdec
    induction i generalizing j with
    | zero => rw [show j = 2 * m - 3 by omega]
    | succ i ih =>
      have hij2 : inShape .downFull m i (j + 2) := by rw [inShape_downFull] at hij ⊢; omega
      have hij' := hij; rw [inShape_downFull] at hij'
      rw [show u.cell (i + 1) j = u.cell i (j + 2) by
        rcases (by omega : (r₀ + (i + 1)) % 2 = 1 ∨ (r₁ + (i + 1)) % 2 = 1) with h0 | h1
        · exact phase_cell_eq_upRight hu0 hij (by omega) h0 (by omega)
        · exact phase_cell_eq_upRight hu1 hij (by omega) h1 (by omega),
        ih (j + 2) hij2 (by omega) (by omega)]
  · have hij' := hij; rw [inShape_downFull] at hij'
    exact hint u hu0 hu1 i j hij hj (by have := of_decide_eq_false hdec; omega)

/-! ### Even and odd downward intersection lemmas -/

/-- Pairwise intersection `P_{0,0} ∩ P_{1,0}` for downward patterns of even size `2 * n`. -/
theorem phasePatternSet_00_inter_10_downFull_even (n : ℕ) :
    phasePatternSet 0 0 .downFull (2 * n) ∩ phasePatternSet 1 0 .downFull (2 * n) =
      {unfilledPattern .downFull (2 * n)} :=
  inter_00_10_downFull_all (2 * n)

/-- Pairwise intersection `P_{0,0} ∩ P_{1,2}` for downward patterns of even size `2 * n`. -/
theorem phasePatternSet_00_inter_12_downFull_even (n : ℕ) :
    phasePatternSet 0 0 .downFull (2 * n) ∩ phasePatternSet 1 2 .downFull (2 * n) =
      {unfilledPattern .downFull (2 * n)} := by
  refine inter_eq_unfilled_of rfl rfl fun u hu00 hu12 i j hij hj ↦ ?_
  have hij' := hij; rw [inShape_downFull] at hij'
  by_cases hright : j + 2 ≤ 2 * (2 * n - 1 - i)
  · exact inter_00_12_interior_false hu00 hu12 hij hj hright
  · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi
    · exact phase_cell_false_of_even_two_mod_four hu00 hij (by omega) (by omega)
    · exact phase_cell_false_of_even_two_mod_four hu12 hij (by omega) (by omega)

/-- Pairwise intersection `P_{0,0} ∩ P_{2,2}` for downward patterns of even size `2 * n`
(repaired from the source paper's false inclusion of `downTopEdgePattern`). -/
theorem phasePatternSet_00_inter_22_downFull_even (n : ℕ) :
    phasePatternSet 0 0 .downFull (2 * n) ∩ phasePatternSet 2 2 .downFull (2 * n) =
      {unfilledPattern .downFull (2 * n)} :=
  inter_00_22_downFull_all (2 * n)

/-- Pairwise intersection `P_{1,0} ∩ P_{1,2}` for downward patterns of even size `2 * n`
(`n ≥ 1`, repaired to include `downTopEdgePattern`). -/
theorem phasePatternSet_10_inter_12_downFull_even {n : ℕ} (hn : 1 ≤ n) :
    phasePatternSet 1 0 .downFull (2 * n) ∩ phasePatternSet 1 2 .downFull (2 * n) =
      {unfilledPattern .downFull (2 * n), downTopEdgePattern (2 * n)} :=
  inter_10_12_downFull_all (by omega)

/-- Pairwise intersection `P_{1,0} ∩ P_{2,2}` for downward patterns of even size `2 * n`. -/
theorem phasePatternSet_10_inter_22_downFull_even {n : ℕ} (hn : 1 ≤ n) :
    phasePatternSet 1 0 .downFull (2 * n) ∩ phasePatternSet 2 2 .downFull (2 * n) =
      {unfilledPattern .downFull (2 * n), downRightEdgePattern (2 * n)} :=
  inter_rightEdge_downFull_eq (by omega) rfl rfl rfl (by omega) (by omega)
    (downRightEdgePattern_mem (by omega) rfl (by omega))
    (downRightEdgePattern_mem (by omega) rfl (by omega))
    fun _ h0 h1 _ _ hij hj hr ↦ inter_10_22_interior_false h0 h1 hij hj hr

/-- Pairwise intersection `P_{1,2} ∩ P_{2,2}` for downward patterns of even size `2 * n`. -/
theorem phasePatternSet_12_inter_22_downFull_even {n : ℕ} (hn : 1 ≤ n) :
    phasePatternSet 1 2 .downFull (2 * n) ∩ phasePatternSet 2 2 .downFull (2 * n) =
      {unfilledPattern .downFull (2 * n), downLeftEdgePattern (2 * n)} :=
  inter_12_22_downFull_all (by omega)

/-- Repaired even downward intersection lemma for `n ≥ 2` (`SierpinskiComplexity.tex`,
lines 908–929). -/
theorem inter_downFull_even {n : ℕ} (hn : 2 ≤ n) :
    phasePatternSet 0 0 .downFull (2 * n) ∩ phasePatternSet 1 0 .downFull (2 * n) =
        {unfilledPattern .downFull (2 * n)} ∧
      phasePatternSet 0 0 .downFull (2 * n) ∩ phasePatternSet 1 2 .downFull (2 * n) =
        {unfilledPattern .downFull (2 * n)} ∧
      phasePatternSet 0 0 .downFull (2 * n) ∩ phasePatternSet 2 2 .downFull (2 * n) =
        {unfilledPattern .downFull (2 * n)} ∧
      phasePatternSet 1 0 .downFull (2 * n) ∩ phasePatternSet 1 2 .downFull (2 * n) =
        {unfilledPattern .downFull (2 * n), downTopEdgePattern (2 * n)} ∧
      phasePatternSet 1 0 .downFull (2 * n) ∩ phasePatternSet 2 2 .downFull (2 * n) =
        {unfilledPattern .downFull (2 * n), downRightEdgePattern (2 * n)} ∧
      phasePatternSet 1 2 .downFull (2 * n) ∩ phasePatternSet 2 2 .downFull (2 * n) =
        {unfilledPattern .downFull (2 * n), downLeftEdgePattern (2 * n)} :=
  ⟨phasePatternSet_00_inter_10_downFull_even n, phasePatternSet_00_inter_12_downFull_even n,
   phasePatternSet_00_inter_22_downFull_even n,
   phasePatternSet_10_inter_12_downFull_even (by omega),
   phasePatternSet_10_inter_22_downFull_even (by omega),
   phasePatternSet_12_inter_22_downFull_even (by omega)⟩

/-- Counterexample showing the source paper's even downward intersection claims swap
`P_{0,0} ∩ P_{2,2}` and `P_{1,0} ∩ P_{1,2}`: `downTopEdgePattern (2 * n)` is absent from
`P_{0,0} ∩ P_{2,2}` and present in `P_{1,0} ∩ P_{1,2}` (and distinct from `unfilledPattern`). -/
theorem inter_downFull_even_erratum_counterexample {n : ℕ} (hn : 1 ≤ n) :
    downTopEdgePattern (2 * n) ∉
        phasePatternSet 0 0 .downFull (2 * n) ∩ phasePatternSet 2 2 .downFull (2 * n) ∧
      downTopEdgePattern (2 * n) ∈
        phasePatternSet 1 0 .downFull (2 * n) ∩ phasePatternSet 1 2 .downFull (2 * n) ∧
      downTopEdgePattern (2 * n) ≠ unfilledPattern .downFull (2 * n) := by
  have hij : inShape .downFull (2 * n) 0 1 := by rw [inShape_downFull]; omega
  have hne : downTopEdgePattern (2 * n) ≠ unfilledPattern .downFull (2 * n) := fun h ↦ by
    simpa [hij] using congrArg (fun p : TriPattern .downFull (2 * n) ↦ p.cell 0 1) h
  exact ⟨by rw [phasePatternSet_00_inter_22_downFull_even n, Set.mem_singleton_iff]; exact hne,
    by rw [phasePatternSet_10_inter_12_downFull_even hn]; simp, hne⟩

/-- Concrete `n = 2` (`m = 4`) instance of the even downward intersection erratum. -/
theorem inter_downFull_even_erratum_counterexample_two :
    downTopEdgePattern 4 ∉ phasePatternSet 0 0 .downFull 4 ∩ phasePatternSet 2 2 .downFull 4 ∧
      downTopEdgePattern 4 ∈ phasePatternSet 1 0 .downFull 4 ∩ phasePatternSet 1 2 .downFull 4 ∧
      downTopEdgePattern 4 ≠ unfilledPattern .downFull 4 :=
  inter_downFull_even_erratum_counterexample (n := 2) (by omega)

/-- Pairwise intersection `P_{0,0} ∩ P_{1,0}` for downward patterns of odd size `2 * n + 1`. -/
theorem phasePatternSet_00_inter_10_downFull_odd (n : ℕ) :
    phasePatternSet 0 0 .downFull (2 * n + 1) ∩ phasePatternSet 1 0 .downFull (2 * n + 1) =
      {unfilledPattern .downFull (2 * n + 1)} :=
  inter_00_10_downFull_all (2 * n + 1)

/-- Pairwise intersection `P_{0,0} ∩ P_{1,2}` for downward patterns of odd size `2 * n + 1`. -/
theorem phasePatternSet_00_inter_12_downFull_odd {n : ℕ} (hn : 1 ≤ n) :
    phasePatternSet 0 0 .downFull (2 * n + 1) ∩ phasePatternSet 1 2 .downFull (2 * n + 1) =
      {unfilledPattern .downFull (2 * n + 1), downRightEdgePattern (2 * n + 1)} :=
  inter_rightEdge_downFull_eq (by omega) rfl rfl rfl (by omega) (by omega)
    (downRightEdgePattern_mem (by omega) rfl (by omega))
    (downRightEdgePattern_mem (by omega) rfl (by omega))
    fun _ h0 h1 _ _ hij hj hr ↦ inter_00_12_interior_false h0 h1 hij hj hr

/-- Pairwise intersection `P_{0,0} ∩ P_{2,2}` for downward patterns of odd size `2 * n + 1`. -/
theorem phasePatternSet_00_inter_22_downFull_odd (n : ℕ) :
    phasePatternSet 0 0 .downFull (2 * n + 1) ∩ phasePatternSet 2 2 .downFull (2 * n + 1) =
      {unfilledPattern .downFull (2 * n + 1)} :=
  inter_00_22_downFull_all (2 * n + 1)

/-- Pairwise intersection `P_{1,0} ∩ P_{1,2}` for downward patterns of odd size `2 * n + 1`. -/
theorem phasePatternSet_10_inter_12_downFull_odd (n : ℕ) :
    phasePatternSet 1 0 .downFull (2 * n + 1) ∩ phasePatternSet 1 2 .downFull (2 * n + 1) =
      {unfilledPattern .downFull (2 * n + 1), downTopEdgePattern (2 * n + 1)} :=
  inter_10_12_downFull_all (by omega)

/-- Pairwise intersection `P_{1,0} ∩ P_{2,2}` for downward patterns of odd size `2 * n + 1`. -/
theorem phasePatternSet_10_inter_22_downFull_odd (n : ℕ) :
    phasePatternSet 1 0 .downFull (2 * n + 1) ∩ phasePatternSet 2 2 .downFull (2 * n + 1) =
      {unfilledPattern .downFull (2 * n + 1)} := by
  refine inter_eq_unfilled_of rfl rfl fun u hu10 hu22 i j hij hj ↦ ?_
  have hij' := hij; rw [inShape_downFull] at hij'
  by_cases hright : j + 2 ≤ 2 * (2 * n + 1 - 1 - i)
  · exact inter_10_22_interior_false hu10 hu22 hij hj hright
  · rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi | hi
    · exact phase_cell_false_of_even_two_mod_four hu22 hij (by omega) (by omega)
    · exact phase_cell_false_of_even_two_mod_four hu10 hij (by omega) (by omega)

/-- Pairwise intersection `P_{1,2} ∩ P_{2,2}` for downward patterns of odd size `2 * n + 1`. -/
theorem phasePatternSet_12_inter_22_downFull_odd (n : ℕ) :
    phasePatternSet 1 2 .downFull (2 * n + 1) ∩ phasePatternSet 2 2 .downFull (2 * n + 1) =
      {unfilledPattern .downFull (2 * n + 1), downLeftEdgePattern (2 * n + 1)} :=
  inter_12_22_downFull_all (by omega)

/-- Odd downward intersection lemma (`lemma:instersectionOddDown`, `SierpinskiComplexity.tex`,
lines 932–954), generalized to all `n ≥ 1`. -/
theorem inter_downFull_odd {n : ℕ} (hn : 1 ≤ n) :
    phasePatternSet 0 0 .downFull (2 * n + 1) ∩ phasePatternSet 1 0 .downFull (2 * n + 1) =
        {unfilledPattern .downFull (2 * n + 1)} ∧
      phasePatternSet 0 0 .downFull (2 * n + 1) ∩ phasePatternSet 1 2 .downFull (2 * n + 1) =
        {unfilledPattern .downFull (2 * n + 1), downRightEdgePattern (2 * n + 1)} ∧
      phasePatternSet 0 0 .downFull (2 * n + 1) ∩ phasePatternSet 2 2 .downFull (2 * n + 1) =
        {unfilledPattern .downFull (2 * n + 1)} ∧
      phasePatternSet 1 0 .downFull (2 * n + 1) ∩ phasePatternSet 1 2 .downFull (2 * n + 1) =
        {unfilledPattern .downFull (2 * n + 1), downTopEdgePattern (2 * n + 1)} ∧
      phasePatternSet 1 0 .downFull (2 * n + 1) ∩ phasePatternSet 2 2 .downFull (2 * n + 1) =
        {unfilledPattern .downFull (2 * n + 1)} ∧
      phasePatternSet 1 2 .downFull (2 * n + 1) ∩ phasePatternSet 2 2 .downFull (2 * n + 1) =
        {unfilledPattern .downFull (2 * n + 1), downLeftEdgePattern (2 * n + 1)} :=
  ⟨phasePatternSet_00_inter_10_downFull_odd n, phasePatternSet_00_inter_12_downFull_odd hn,
   phasePatternSet_00_inter_22_downFull_odd n, phasePatternSet_10_inter_12_downFull_odd n,
   phasePatternSet_10_inter_22_downFull_odd n, phasePatternSet_12_inter_22_downFull_odd n⟩

/-! ### Downward additivity for `n ≥ 3` -/

private lemma sum_phaseIndices_ncard {α : PatternShape} (m : ℕ) :
    (∑ p ∈ phaseIndices, (phasePatternSet p.1 p.2 α m).ncard) =
      (phasePatternSet 0 0 α m).ncard + (phasePatternSet 1 0 α m).ncard +
        (phasePatternSet 1 2 α m).ncard + (phasePatternSet 2 2 α m).ncard := by
  rw [phaseIndices_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; dsimp only; omega

private lemma sum_phaseIndices_ncard_int {α : PatternShape} (m : ℕ) :
    (∑ p ∈ phaseIndices, ((phasePatternSet p.1 p.2 α m).ncard : ℤ)) =
      ((phasePatternSet 0 0 α m).ncard : ℤ) + ((phasePatternSet 1 0 α m).ncard : ℤ) +
        ((phasePatternSet 1 2 α m).ncard : ℤ) + ((phasePatternSet 2 2 α m).ncard : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (sum_phaseIndices_ncard (α := α) m)
  push_cast at h; exact h

private lemma toFinset_inter_eq_pair {β : Type*} [DecidableEq β]
    {A B : Set β} [Fintype A] [Fintype B] {x y : β} (h : A ∩ B = {x, y}) :
    A.toFinset ∩ B.toFinset = {x, y} := by
  ext z; simp only [Finset.mem_inter, Set.mem_toFinset, ← Set.mem_inter_iff, h,
    Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

private lemma toFinset_inter_eq_singleton {β : Type*} [DecidableEq β]
    {A B : Set β} [Fintype A] [Fintype B] {x : β} (h : A ∩ B = {x}) :
    A.toFinset ∩ B.toFinset = {x} := by
  simpa using toFinset_inter_eq_pair (h.trans (Set.pair_eq_singleton x).symm)

private lemma finset_card_union4_eq {β : Type*} [DecidableEq β] (S₀ S₁ S₂ S₃ : Finset β)
    {c01 c12 c23 : ℕ} (h01 : (S₀ ∩ S₁).card = c01)
    (h12 : ((S₀ ∪ S₁) ∩ S₂).card = c12) (h23 : ((S₀ ∪ S₁ ∪ S₂) ∩ S₃).card = c23)
    (hsum : c01 + c12 + c23 = 6) :
    (S₀ ∪ S₁ ∪ S₂ ∪ S₃).card + 6 = S₀.card + S₁.card + S₂.card + S₃.card := by
  have u1 := Finset.card_union_add_card_inter S₀ S₁
  have u2 := Finset.card_union_add_card_inter (S₀ ∪ S₁) S₂
  have u3 := Finset.card_union_add_card_inter (S₀ ∪ S₁ ∪ S₂) S₃; omega

/-- Downward additivity (`tmm:additivity` for `.downFull`, `SierpinskiComplexity.tex`,
lines 495–502) for all `n ≥ 3`. -/
theorem additivity_downFull {n : ℕ} (hn : 3 ≤ n) :
    (patternSet .downFull n).ncard + 6 =
      ∑ p ∈ phaseIndices, (phasePatternSet p.1 p.2 .downFull n).ncard := by
  classical
  rw [sum_phaseIndices_ncard]
  let f (r c : ℕ) := (phasePatternSet r c .downFull n).toFinset
  have hunion : (patternSet .downFull n).toFinset = f 0 0 ∪ f 1 0 ∪ f 1 2 ∪ f 2 2 := by
    ext u; simp only [Set.mem_toFinset, Finset.mem_union, f]; constructor
    · intro hu; rcases (mem_patternSet).mp hu with ⟨R, C, hpos, rfl⟩
      have hpos' := (isValidGridPos_downFull R C n).mp hpos
      have ins : ∀ r c, R % 2 = r % 2 → C % 4 = (1 + 2 * r + c) % 4 →
          extractPattern sierpinskiTriangle .downFull R C n ∈ phasePatternSet r c .downFull n :=
        fun r c hr hc ↦ (mem_phasePatternSet_downFull).mpr ⟨R, C, hpos, hr, hc, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one R with hR | hR <;>
        rcases (by omega : C % 4 = 1 ∨ C % 4 = 3) with hC | hC
      exacts [Or.inl <| Or.inl <| Or.inl <| ins 0 0 hR hC, Or.inr <| ins 2 2 hR hC,
        Or.inl <| Or.inr <| ins 1 2 hR hC, Or.inl <| Or.inl <| Or.inr <| ins 1 0 hR hC]
    · rintro (((h | h) | h) | h) <;> exact phasePatternSet_subset_patternSet _ _ _ _ h
  rw [Set.ncard_eq_toFinset_card' _, hunion, Set.ncard_eq_toFinset_card' _,
    Set.ncard_eq_toFinset_card' _, Set.ncard_eq_toFinset_card' _, Set.ncard_eq_toFinset_card' _]
  have h01 : inShape .downFull n 0 1 := by rw [inShape_downFull]; omega
  have hre : inShape .downFull n 0 (2 * (n - 1) - 1) := by rw [inShape_downFull]; omega
  have ne01 : ∀ {u v : TriPattern .downFull n}, u.cell 0 1 = false → v.cell 0 1 = true → u ≠ v :=
    fun h0 h1 he ↦ by subst he; cases h0.symm.trans h1
  have hre01 : (downRightEdgePattern n).cell 0 1 = false := by simp [h01]; omega
  have hne_ur : unfilledPattern .downFull n ≠ downRightEdgePattern n := fun h ↦ by
    have hc := congrArg (·.cell 0 (2 * (n - 1) - 1)) h
    simp only [unfilledPattern_cell, downRightEdgePattern_cell, ite_eq_left hre] at hc
    rw [decide_eq_true (by omega)] at hc; cases hc
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : n = 2 * k := by omega
    subst hk2; have hi := inter_downFull_even (n := k) (by omega)
    have i12 : (f 0 0 ∪ f 1 0) ∩ f 1 2 = {unfilledPattern .downFull (2 * k),
        downTopEdgePattern (2 * k)} := by
      rw [Finset.union_inter_distrib_right, toFinset_inter_eq_singleton hi.2.1,
        toFinset_inter_eq_pair hi.2.2.2.1]; ext x; simp
    have i23 : (f 0 0 ∪ f 1 0 ∪ f 1 2) ∩ f 2 2 = {unfilledPattern .downFull (2 * k),
        downRightEdgePattern (2 * k), downLeftEdgePattern (2 * k)} := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        toFinset_inter_eq_singleton hi.2.2.1, toFinset_inter_eq_pair hi.2.2.2.2.1,
        toFinset_inter_eq_pair hi.2.2.2.2.2]; ext x; simp
    refine finset_card_union4_eq (f 0 0) (f 1 0) (f 1 2) (f 2 2) (c01 := 1) (c12 := 2) (c23 := 3)
      (by rw [toFinset_inter_eq_singleton hi.1, Finset.card_singleton])
      (by rw [i12, Finset.card_pair (ne01 (by simp) (by simp [h01]))]) ?_ rfl
    rw [i23, Finset.card_insert_of_notMem, Finset.card_pair (ne01 hre01 (by simp [h01]))]
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h); exacts [hne_ur h, ne01 (by simp) (by simp [h01]) h]
  · subst hk; have hi := inter_downFull_odd (n := k) (by omega)
    have i12 : (f 0 0 ∪ f 1 0) ∩ f 1 2 = {unfilledPattern .downFull (2 * k + 1),
        downRightEdgePattern (2 * k + 1), downTopEdgePattern (2 * k + 1)} := by
      rw [Finset.union_inter_distrib_right, toFinset_inter_eq_pair hi.2.1,
        toFinset_inter_eq_pair hi.2.2.2.1]; ext x; simp
    have i23 : (f 0 0 ∪ f 1 0 ∪ f 1 2) ∩ f 2 2 = {unfilledPattern .downFull (2 * k + 1),
        downLeftEdgePattern (2 * k + 1)} := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        toFinset_inter_eq_singleton hi.2.2.1, toFinset_inter_eq_singleton hi.2.2.2.2.1,
        toFinset_inter_eq_pair hi.2.2.2.2.2]; ext x; simp
    refine finset_card_union4_eq (f 0 0) (f 1 0) (f 1 2) (f 2 2) (c01 := 1) (c12 := 3) (c23 := 2)
      (by rw [toFinset_inter_eq_singleton hi.1, Finset.card_singleton]) ?_
      (by rw [i23, Finset.card_pair (ne01 (by simp) (by simp [h01]))]) rfl
    rw [i12, Finset.card_insert_of_notMem, Finset.card_pair (ne01 hre01 (by simp [h01]))]
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h); exacts [hne_ur h, ne01 (by simp) (by simp [h01]) h]

/-- Integer form of downward additivity (`tmm:additivity` for `.downFull`, `n ≥ 3`). -/
theorem additivity_downFull_int {n : ℕ} (hn : 3 ≤ n) :
    ((patternSet .downFull n).ncard : ℤ) =
      -6 + ∑ p ∈ phaseIndices, ((phasePatternSet p.1 p.2 .downFull n).ncard : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (additivity_downFull hn); push_cast at h; omega

/-! ### Theorem 3.1 `n = 2` counterexamples -/

private lemma extract_upLower_two {R C : ℕ} (hpos : IsValidGridPos .upLower R C 2) :
    extractPattern sierpinskiTriangle .upLower R C 2 =
      if sierpinskiTriangle R C = true then topCornerPattern .upLower 2
      else unfilledPattern .upLower 2 := by
  have hup := PatternShape.isUpward_upLower; rw [isValidGridPos_of_isUpward hup] at hpos
  have h11 : sierpinskiTriangle (R + 1) (C + 1) = false :=
    sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)
  ext i j
  by_cases hij : inShape .upLower 2 i j
  · have hij' := hij; rw [inShape_upLower] at hij'; rw [extractPattern_cell_of_upward hup hij]
    rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split_ifs with h00 <;> simp [hij, h00]
    · split_ifs <;> simp [hij, h11]
  · split_ifs <;> simp [hij]

/-- Counterexample showing Theorem 3.1 fails at `n = 2` for `upLower` (`2 ≠ -6 + 7 = 1`). -/
theorem additivity_counterexample_upLower_two :
    ((patternSet .upLower 2).ncard : ℤ) ≠
      -6 + ∑ p ∈ phaseIndices, ((phasePatternSet p.1 p.2 .upLower 2).ncard : ℤ) := by
  have hup := PatternShape.isUpward_upLower
  have hne : unfilledPattern .upLower 2 ≠ topCornerPattern .upLower 2 := fun h ↦ by
    have hij : inShape .upLower 2 0 0 := by rw [inShape_upLower]; omega
    simpa [hij] using congrArg (·.cell 0 0) h
  have mk_pair : ∀ r c, c ≤ 2 * r → c % 2 = 0 → sierpinskiTriangle (r + 4) (c + 4) = false →
      sierpinskiTriangle r c = true → phasePatternSet r c .upLower 2 =
        {unfilledPattern .upLower 2, topCornerPattern .upLower 2} := by
    intro r c hc hc2 hf ht; ext u; rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, ?_⟩
    · rcases (mem_phasePatternSet_upward hup).mp hu with ⟨R, C, hpos, _, _, rfl⟩
      rw [extract_upLower_two hpos]; split_ifs <;> simp
    · have hp0 := (isValidGridPos_of_isUpward hup (r + 4) (c + 4) 2).mpr ⟨by omega, by omega⟩
      have hp1 := (isValidGridPos_of_isUpward hup r c 2).mpr ⟨hc2, hc⟩
      rintro (rfl | rfl)
      · exact (mem_phasePatternSet_upward hup).mpr
          ⟨r + 4, c + 4, hp0, by omega, by omega, by rw [extract_upLower_two hp0, hf]; simp⟩
      · exact (mem_phasePatternSet_upward hup).mpr
          ⟨r, c, hp1, rfl, rfl, by rw [extract_upLower_two hp1, ht]; simp⟩
  have st_eq : ∀ r c b, decide (c ≤ 2 * r ∧ c % 2 = 0 ∧ r &&& (c / 2) = c / 2) = b →
      sierpinskiTriangle r c = b := fun r c b h ↦ by rw [sierpinskiTriangle_eq_bitwise]; exact h
  have h00 := mk_pair 0 0 (by omega) rfl (st_eq _ _ _ (by decide)) (st_eq _ _ _ (by decide))
  have h10 := mk_pair 1 0 (by omega) rfl (st_eq _ _ _ (by decide)) (st_eq _ _ _ (by decide))
  have h12 := mk_pair 1 2 (by omega) rfl (st_eq _ _ _ (by decide)) (st_eq _ _ _ (by decide))
  have h22 : phasePatternSet 2 2 .upLower 2 = {unfilledPattern .upLower 2} := by
    ext u; rw [Set.mem_singleton_iff]; constructor
    · intro hu; rcases (mem_phasePatternSet_upward hup).mp hu with ⟨R, C, hpos, hR, hC, rfl⟩
      rw [extract_upLower_two hpos, show R = 2 * (R / 2) by omega,
        show C = 4 * (C / 4) + 2 by omega, sierpinskiTriangle_even_two_mod_four]; simp
    · rintro rfl; have hp2 := (isValidGridPos_of_isUpward hup 2 2 2).mpr (by omega)
      refine (mem_phasePatternSet_upward hup).mpr ⟨2, 2, hp2, rfl, rfl, ?_⟩
      rw [extract_upLower_two hp2, sierpinskiTriangle_even_two_mod_four 1 0]; simp
  have hP : patternSet .upLower 2 =
      {unfilledPattern .upLower 2, topCornerPattern .upLower 2} := by
    ext u; rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun h ↦ phasePatternSet_subset_patternSet 0 0 .upLower 2 (h00 ▸ h)⟩
    rcases (mem_patternSet).mp hu with ⟨R, C, hpos, rfl⟩
    rw [extract_upLower_two hpos]; split_ifs <;> simp
  rw [hP, sum_phaseIndices_ncard_int, h00, h10, h12, h22, Set.ncard_pair hne, Set.ncard_singleton]
  norm_num

/-- Counterexample showing Theorem 3.1 fails at `n = 2` for `upAll` (`1 ≠ -6 + 4 = -2`). -/
theorem additivity_counterexample_upAll_two :
    ((patternSet .upAll 2).ncard : ℤ) ≠
      -6 + ∑ p ∈ phaseIndices, ((phasePatternSet p.1 p.2 .upAll 2).ncard : ℤ) := by
  have hup := PatternShape.isUpward_upAll
  have hsub : ∀ {u : TriPattern .upAll 2}, u ∈ patternSet .upAll 2 →
      u = unfilledPattern .upAll 2 := fun hu ↦ by
    rcases (mem_patternSet).mp hu with ⟨R, C, hpos, rfl⟩
    rw [isValidGridPos_of_isUpward hup] at hpos; ext i j; rw [unfilledPattern_cell]
    by_cases hij : inShape .upAll 2 i j
    · rw [extractPattern_cell_of_upward hup hij]; rw [inShape_upAll] at hij
      rcases (by omega : i = 1 ∧ j = 1) with ⟨rfl, rfl⟩
      exact sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)
    · exact extractPattern_cell_of_not_mem hij
  have hphase : ∀ r c, (r, c) ∈ phaseIndices →
      phasePatternSet r c .upAll 2 = {unfilledPattern .upAll 2} := by
    intro r c hrc; ext u; rw [Set.mem_singleton_iff]
    refine ⟨fun hu ↦ hsub (phasePatternSet_subset_patternSet _ _ _ _ hu), fun h ↦ ?_⟩
    subst h; have hpos := (isValidGridPos_of_isUpward hup (r + 4) c 2).mpr
      ⟨by simp [mem_phaseIndices] at hrc; omega, by simp [mem_phaseIndices] at hrc; omega⟩
    exact (mem_phasePatternSet_upward hup).mpr ⟨r + 4, c, hpos, by omega, by omega,
      (hsub ((mem_patternSet).mpr ⟨r + 4, c, hpos, rfl⟩)).symm⟩
  have hP : patternSet .upAll 2 = {unfilledPattern .upAll 2} := by
    ext u; rw [Set.mem_singleton_iff]
    exact ⟨hsub, fun h ↦ h ▸ phasePatternSet_subset_patternSet 0 0 .upAll 2
      (by rw [hphase 0 0 (by simp)]; simp)⟩
  rw [hP, sum_phaseIndices_ncard_int, hphase 0 0 (by simp), hphase 1 0 (by simp),
    hphase 1 2 (by simp), hphase 2 2 (by simp), Set.ncard_singleton]; norm_num

/-- Counterexample showing Theorem 3.1 fails at `n = 2` for `downFull` (`2 ≠ -6 + 7 = 1`). -/
theorem additivity_counterexample_downFull_two :
    ((patternSet .downFull 2).ncard : ℤ) ≠
      -6 + ∑ p ∈ phaseIndices, ((phasePatternSet p.1 p.2 .downFull 2).ncard : ℤ) := by
  have h01 : inShape .downFull 2 0 1 := by rw [inShape_downFull]; omega
  have hne : unfilledPattern .downFull 2 ≠ downTopEdgePattern 2 := fun h ↦ by
    simpa [h01] using congrArg (·.cell 0 1) h
  have htop_left : downTopEdgePattern 2 = downLeftEdgePattern 2 := by
    ext i j; rw [downTopEdgePattern_cell, downLeftEdgePattern_cell]
    by_cases hij : inShape .downFull 2 i j
    · rw [ite_eq_left hij, ite_eq_left hij]; rw [inShape_downFull] at hij
      rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0))
        with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · simp [hij]
  have h00 : phasePatternSet 0 0 .downFull 2 = {unfilledPattern .downFull 2} := by
    ext u; rw [Set.mem_singleton_iff]
    refine ⟨fun hu ↦ eq_unfilled_of_odd_false (phasePatternSet_subset_patternSet _ _ _ _ hu)
        fun i j hij _ ↦ ?_, fun h ↦ h ▸ unfilledPattern_mem_phasePatternSet_downFull rfl⟩
    rw [inShape_downFull] at hij; rcases (by omega : i = 0 ∧ j = 1) with ⟨rfl, rfl⟩
    exact phase_cell_false_of_even_two_mod_four hu h01 rfl rfl
  have hsub : ∀ {u : TriPattern .downFull 2}, u ∈ patternSet .downFull 2 →
      u = unfilledPattern .downFull 2 ∨ u = downTopEdgePattern 2 := fun hu ↦
    eq_unfilled_or_pattern_of_downFull (P := fun i _ ↦ decide (i = 0)) (i₀ := 0) (j₀ := 1) hu
      (fun i j hij ↦ by
        rw [downTopEdgePattern_cell, ite_eq_left hij]; split_ifs with hj <;> simp [hj])
      (fun i j hij _ _ ↦ by
        rw [inShape_downFull] at hij; rcases (by omega : i = 0 ∧ j = 1) with ⟨rfl, rfl⟩; rfl)
      (fun i j hij _ hdec ↦ by
        rw [inShape_downFull] at hij; exact absurd (decide_eq_true (by omega : i = 0))
          (by simp [hdec]))
  have mk_pair : ∀ r c, c % 2 = 0 → downTopEdgePattern 2 ∈ phasePatternSet r c .downFull 2 →
      phasePatternSet r c .downFull 2 = {unfilledPattern .downFull 2, downTopEdgePattern 2} := by
    intro r c hc hm; ext u; rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ hsub (phasePatternSet_subset_patternSet _ _ _ _ hu),
      by rintro (rfl | rfl); exacts [unfilledPattern_mem_phasePatternSet_downFull hc, hm]⟩
  have h10 := mk_pair 1 0 rfl (downTopEdgePattern_mem (by omega) rfl rfl)
  have h12 := mk_pair 1 2 rfl (downTopEdgePattern_mem (by omega) rfl rfl)
  have h22 := mk_pair 2 2 rfl (htop_left ▸ downLeftEdgePattern_mem (by omega) rfl rfl)
  have hP : patternSet .downFull 2 = {unfilledPattern .downFull 2, downTopEdgePattern 2} := by
    ext u; rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨hsub, fun h ↦ phasePatternSet_subset_patternSet 1 0 .downFull 2 (h10 ▸ h)⟩
  rw [hP, sum_phaseIndices_ncard_int, h00, h10, h12, h22, Set.ncard_pair hne, Set.ncard_singleton]
  norm_num

end Papers.arxiv_2510_06493

end
