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
# Preliminaries on Super-Tile Inclusion, Plateau Stability, and Phase Decomposition

This module formalizes the preliminary structural results of Johan Nilsson's paper
"The Pattern Complexity of the Sierpiński Triangle" (`arXiv:2510.06493`), covering:

* Recursive 4-quadrant block decomposition of $T_{n+1}$ (`eq:DefTnBlock`).
* Lemma 2.1 (`lemma:inclusion`): $T_n \in P(\Delta, T_{n+1}, 2^n)$ and monotonicity of
  $P(\alpha, T_k, m)$ toward $P(\alpha, T, m)$.
* Lemma 2.2 (`lemma:uniqueplateau`): upward covering by $\mu$, sharp repair of the plateau
  stabilization theorem for $m \ge 2$ (and $m = 1, n \ge 1$), plus an explicit counterexample
  for $m = 1, n = 0$.
* Example 2.3 (`ex:patterncount`, $m = 2$ part): characterization of the 8 upward patterns of
  size $2$ in $T_3$ and $T$, plus the counterexample $|P(\Delta, T_2, 2)| = 4 \ne 8$.
* Section 3 preamble (`eq:defofPrcExtension`, `eq:PequalsPrc`, `eq:defofPrc`): periodicity of
  $P_{r,c}(\alpha, T, m)$, partition
  $P(\alpha, T, m) = \bigcup_{(r,c) \in I} P_{r,c}(\alpha, T, m)$,
  and image description under $\mu$ for upward patterns of size $m \ge 2$.
-/

public section

namespace Papers.arxiv_2510_06493

/-! ## Section 1: Recursive block decomposition of `T_{n+1}` (`eq:DefTnBlock`) -/

private lemma testBit_two_pow_add_of_lt {n r i : ℕ} (hr : r < 2 ^ n) (hi : i < n) :
    (2 ^ n + r).testBit i = r.testBit i := by
  have hmod : (2 ^ n + r) % 2 ^ n = r := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have htb := congrArg (fun x ↦ x.testBit i) hmod
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at htb
  exact htb

private lemma two_pow_add_land_of_lt {n r k : ℕ} (hr : r < 2 ^ n) (hk : k < 2 ^ n) :
    (2 ^ n + r) &&& k = r &&& k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  by_cases hi : i < n
  · rw [testBit_two_pow_add_of_lt hr hi]
  · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hki : k.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hk h2)
    simp [hki]

private lemma two_pow_add_land_two_pow_add_iff {n r k : ℕ} (hr : r < 2 ^ n) (hk : k < 2 ^ n) :
    ((2 ^ n + r) &&& (2 ^ n + k) = 2 ^ n + k) ↔ (r &&& k = k) := by
  have h1 : ∀ i, i < n →
      ((((2 ^ n + r) &&& (2 ^ n + k)).testBit i = (2 ^ n + k).testBit i) ↔
        ((r &&& k).testBit i = k.testBit i)) := by
    intro i hi
    simp only [Nat.testBit_and, testBit_two_pow_add_of_lt hr hi,
      testBit_two_pow_add_of_lt hk hi]
  have h2r : (2 ^ n + r).testBit n = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ n + r) / 2 ^ n = 1 := by
      rw [Nat.add_div_left r (Nat.two_pow_pos n), Nat.div_eq_of_lt hr]
    simp [hdiv]
  have h2k : (2 ^ n + k).testBit n = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ n + k) / 2 ^ n = 1 := by
      rw [Nat.add_div_left k (Nat.two_pow_pos n), Nat.div_eq_of_lt hk]
    simp [hdiv]
  have hgt : ∀ i, n < i → (2 ^ n + r).testBit i = false ∧ (2 ^ n + k).testBit i = false := by
    intro i hi
    have h2 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    exact ⟨Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)⟩
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact (h1 i hi).mp (congrArg (fun x ↦ x.testBit i) h)
    · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hri : r.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr h2)
      have hki : k.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hk h2)
      simp [Nat.testBit_and, hri, hki]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rcases lt_trichotomy i n with hi | rfl | hi
    · exact (h1 i hi).mpr (congrArg (fun x ↦ x.testBit i) h)
    · simp [Nat.testBit_and, h2r, h2k]
    · obtain ⟨hrf, hkf⟩ := hgt i hi
      simp [Nat.testBit_and, hrf, hkf]

private lemma le_of_land_eq_right {r k : ℕ} (h : r &&& k = k) : k ≤ r := by
  rw [← h]
  exact Nat.and_le_left

/-- Recursive 4-quadrant block decomposition of $T_{n+1}$ (`eq:DefTnBlock`). -/
theorem sierpinskiSuperTile_block (n r c : ℕ) :
    (sierpinskiSuperTile (n + 1)).cell r c =
      if r < 2 ^ n then (sierpinskiSuperTile n).cell r c
      else if 2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ c ≤ 2 * (r - 2 ^ n) then
        (sierpinskiSuperTile n).cell (r - 2 ^ n) c
      else if 2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ 2 * 2 ^ n ≤ c then
        (sierpinskiSuperTile n).cell (r - 2 ^ n) (c - 2 * 2 ^ n)
      else false := by
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  by_cases hr1 : r < 2 ^ n
  · rw [ite_eq_left hr1, sierpinskiSuperTile_cell, sierpinskiSuperTile_cell]
    have hr2 : r < 2 ^ (n + 1) := by omega
    simp [hr1, hr2]
  · rw [ite_eq_right hr1]
    have hrge : 2 ^ n ≤ r := Nat.le_of_not_lt hr1
    by_cases hr2 : r < 2 ^ (n + 1)
    · have hr'_lt : r - 2 ^ n < 2 ^ n := by omega
      have hr_eq : r = 2 ^ n + (r - 2 ^ n) := by omega
      by_cases hc1 : c ≤ 2 * (r - 2 ^ n)
      · have hcond : 2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ c ≤ 2 * (r - 2 ^ n) := ⟨hrge, hr2, hc1⟩
        rw [ite_eq_left hcond, sierpinskiSuperTile_cell, sierpinskiSuperTile_cell,
          decide_eq_decide]
        have hc2r : c ≤ 2 * r := by omega
        have hk_lt : c / 2 < 2 ^ n := by omega
        have hland : (r &&& (c / 2) = c / 2) ↔ ((r - 2 ^ n) &&& (c / 2) = c / 2) := by
          conv_lhs => rw [hr_eq, two_pow_add_land_of_lt hr'_lt hk_lt]
        simp [hr2, hr'_lt, hc1, hc2r, hland]
      · have hcond : ¬ (2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ c ≤ 2 * (r - 2 ^ n)) := by omega
        rw [ite_eq_right hcond]
        by_cases hc2 : 2 * 2 ^ n ≤ c
        · have hcond2 : 2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ 2 * 2 ^ n ≤ c := ⟨hrge, hr2, hc2⟩
          rw [ite_eq_left hcond2, sierpinskiSuperTile_cell, sierpinskiSuperTile_cell,
            decide_eq_decide]
          by_cases hcr : c ≤ 2 * r
          · have hc'_le : c - 2 * 2 ^ n ≤ 2 * (r - 2 ^ n) := by omega
            have hc'_lt : (c - 2 * 2 ^ n) / 2 < 2 ^ n := by omega
            have hmod : c % 2 = (c - 2 * 2 ^ n) % 2 := by omega
            have hdiv : c / 2 = 2 ^ n + (c - 2 * 2 ^ n) / 2 := by omega
            have hland : (r &&& (c / 2) = c / 2) ↔
                ((r - 2 ^ n) &&& ((c - 2 * 2 ^ n) / 2) = (c - 2 * 2 ^ n) / 2) := by
              rw [hdiv]
              conv_lhs => rw [hr_eq]
              exact two_pow_add_land_two_pow_add_iff hr'_lt hc'_lt
            simp [hr2, hr'_lt, hcr, hc'_le, hmod, hland]
          · have hcr' : ¬ c - 2 * 2 ^ n ≤ 2 * (r - 2 ^ n) := by omega
            simp [hcr, hcr']
        · have hcond2 : ¬ (2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ 2 * 2 ^ n ≤ c) := by omega
          rw [ite_eq_right hcond2, sierpinskiSuperTile_cell, decide_eq_false]
          rintro ⟨_, _, hc0, hland⟩
          have hk_lt : c / 2 < 2 ^ n := by omega
          have hland' : (r - 2 ^ n) &&& (c / 2) = c / 2 := by
            rw [← two_pow_add_land_of_lt hr'_lt hk_lt, ← hr_eq]
            exact hland
          have hle := le_of_land_eq_right hland'
          omega
    · have hcond1 : ¬ (2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ c ≤ 2 * (r - 2 ^ n)) := by omega
      have hcond2 : ¬ (2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ 2 * 2 ^ n ≤ c) := by omega
      rw [ite_eq_right hcond1, ite_eq_right hcond2, sierpinskiSuperTile_cell, decide_eq_false]
      omega

/-- The top block of $T_{n+1}$ equals $T_n$. -/
theorem extractPattern_sierpinskiSuperTile_top (n : ℕ) :
    extractPattern (sierpinskiSuperTile (n + 1)).cell .upFull 0 0 (2 ^ n) =
      sierpinskiSuperTile n := by
  ext i j
  by_cases hij : inShape .upFull (2 ^ n) i j
  · have hi : i < 2 ^ n := inShape_lt_height hij
    rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij, Nat.zero_add,
      Nat.zero_add, sierpinskiSuperTile_block, ite_eq_left hi]
  · rw [extractPattern_cell_of_not_mem hij,
      (sierpinskiSuperTile n).cell_eq_false_of_not_mem i j hij]

/-- The bottom-left block of $T_{n+1}$ equals $T_n$. -/
theorem extractPattern_sierpinskiSuperTile_botLeft (n : ℕ) :
    extractPattern (sierpinskiSuperTile (n + 1)).cell .upFull (2 ^ n) 0 (2 ^ n) =
      sierpinskiSuperTile n := by
  ext i j
  by_cases hij : inShape .upFull (2 ^ n) i j
  · have hij' := hij
    rw [inShape_upFull] at hij'
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hnot : ¬ 2 ^ n + i < 2 ^ n := by omega
    have hcond : 2 ^ n ≤ 2 ^ n + i ∧ 2 ^ n + i < 2 ^ (n + 1) ∧
        0 + j ≤ 2 * ((2 ^ n + i) - 2 ^ n) := by omega
    rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
      sierpinskiSuperTile_block, ite_eq_right hnot, ite_eq_left hcond]
    simp
  · rw [extractPattern_cell_of_not_mem hij,
      (sierpinskiSuperTile n).cell_eq_false_of_not_mem i j hij]

/-- The bottom-right block of $T_{n+1}$ equals $T_n$. -/
theorem extractPattern_sierpinskiSuperTile_botRight (n : ℕ) :
    extractPattern (sierpinskiSuperTile (n + 1)).cell .upFull (2 ^ n) (2 * 2 ^ n) (2 ^ n) =
      sierpinskiSuperTile n := by
  ext i j
  by_cases hij : inShape .upFull (2 ^ n) i j
  · have hij' := hij
    rw [inShape_upFull] at hij'
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hnot1 : ¬ 2 ^ n + i < 2 ^ n := by omega
    have hnot2 : ¬ (2 ^ n ≤ 2 ^ n + i ∧ 2 ^ n + i < 2 ^ (n + 1) ∧
        2 * 2 ^ n + j ≤ 2 * ((2 ^ n + i) - 2 ^ n)) := by omega
    have hcond : 2 ^ n ≤ 2 ^ n + i ∧ 2 ^ n + i < 2 ^ (n + 1) ∧
        2 * 2 ^ n ≤ 2 * 2 ^ n + j := by omega
    rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
      sierpinskiSuperTile_block, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hcond]
    simp
  · rw [extractPattern_cell_of_not_mem hij,
      (sierpinskiSuperTile n).cell_eq_false_of_not_mem i j hij]

/-- All cells in the central inverted triangle of $T_{n+1}$ are unfilled. -/
theorem sierpinskiSuperTile_center_unfilled {n r c : ℕ} (hr1 : 2 ^ n ≤ r)
    (hc1 : 2 * (r - 2 ^ n) < c) (hc2 : c < 2 * 2 ^ n) :
    (sierpinskiSuperTile (n + 1)).cell r c = false := by
  have h1 : ¬ r < 2 ^ n := by omega
  have h2 : ¬ (2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ c ≤ 2 * (r - 2 ^ n)) := by omega
  have h3 : ¬ (2 ^ n ≤ r ∧ r < 2 ^ (n + 1) ∧ 2 * 2 ^ n ≤ c) := by omega
  rw [sierpinskiSuperTile_block, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-! ## Section 2: Lemma 2.1 (`lemma:inclusion`) -/

/-- Lemma 2.1 (`lemma:inclusion`): $T_n \in P(\Delta, T_{n+1}, 2^n)$. -/
theorem lemma_inclusion (n : ℕ) :
    sierpinskiSuperTile n ∈ patternSetInSuperTile .upFull (n + 1) (2 ^ n) := by
  rw [mem_patternSetInSuperTile]
  refine ⟨0, 0, ?_, (extractPattern_sierpinskiSuperTile_top n).symm⟩
  rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  rw [hpow]
  exact ⟨⟨rfl, Nat.zero_le _⟩, by rw [Nat.zero_add]; exact Nat.le_add_right _ _⟩

/-- Monotonicity of $P(\alpha, T_k, m)$ in $k$ by one step. -/
theorem patternSetInSuperTile_mono_succ (α : PatternShape) (k m : ℕ) :
    patternSetInSuperTile α k m ⊆ patternSetInSuperTile α (k + 1) m := by
  intro u hu
  rw [mem_patternSetInSuperTile] at hu ⊢
  rcases hu with ⟨R, C, hpos, rfl⟩
  have hpos' : IsValidSuperTilePos α (2 ^ (k + 1)) R C m := by
    rw [isValidSuperTilePos_iff] at hpos ⊢
    have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    exact ⟨hpos.1, hpos.2.trans hle⟩
  refine ⟨R, C, hpos', ?_⟩
  ext i j
  by_cases hij : inShape α m i j
  · have hi : i < m := inShape_lt_height hij
    have hRm : R + m ≤ 2 ^ k := by rw [isValidSuperTilePos_iff] at hpos; exact hpos.2
    have hRi : R + i < 2 ^ k := by omega
    cases hup : α.isUpward
    · have hd : α = .downFull := by cases α <;> simp_all
      subst hd
      rw [extractPattern_cell_downFull hij, extractPattern_cell_downFull hij,
        sierpinskiSuperTile_block, ite_eq_left hRi]
    · rw [extractPattern_cell_of_upward hup hij, extractPattern_cell_of_upward hup hij,
        sierpinskiSuperTile_block, ite_eq_left hRi]
  · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

/-- Monotonicity of $P(\alpha, T_k, m)$ for any $k_1 \le k_2$. -/
theorem patternSetInSuperTile_mono (α : PatternShape) {k₁ k₂ m : ℕ} (h : k₁ ≤ k₂) :
    patternSetInSuperTile α k₁ m ⊆ patternSetInSuperTile α k₂ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih => exact Set.Subset.trans ih (patternSetInSuperTile_mono_succ α (k₁ + d) m)

/-- Every pattern occurring in $T_k$ occurs in $T$. -/
theorem patternSetInSuperTile_subset_patternSet (α : PatternShape) (k m : ℕ) :
    patternSetInSuperTile α k m ⊆ patternSet α m := by
  intro u hu
  rw [mem_patternSetInSuperTile] at hu
  rw [mem_patternSet]
  rcases hu with ⟨R, C, hpos, rfl⟩
  rw [isValidSuperTilePos_iff] at hpos
  refine ⟨R, C, hpos.1, ?_⟩
  ext i j
  by_cases hij : inShape α m i j
  · have hi : i < m := inShape_lt_height hij
    have hRi : R + i < 2 ^ k := lt_of_lt_of_le (by omega) hpos.2
    cases hup : α.isUpward
    · have hd : α = .downFull := by cases α <;> simp_all
      subst hd
      rw [extractPattern_cell_downFull hij, extractPattern_cell_downFull hij,
        sierpinskiTriangle_eq_superTile k (R + i) (C + 2 * i + j) hRi]
    · rw [extractPattern_cell_of_upward hup hij, extractPattern_cell_of_upward hup hij,
        sierpinskiTriangle_eq_superTile k (R + i) (C + j) hRi]
  · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

/-- Every pattern occurring in $T$ already occurs in some finite super-tile $T_k$. -/
theorem exists_superTile_of_mem_patternSet {α : PatternShape} {m : ℕ} {u : TriPattern α m}
    (hu : u ∈ patternSet α m) : ∃ k, u ∈ patternSetInSuperTile α k m := by
  rw [mem_patternSet] at hu
  rcases hu with ⟨R, C, hpos, rfl⟩
  refine ⟨R + m, ?_⟩
  rw [mem_patternSetInSuperTile]
  have hlt : R + m < 2 ^ (R + m) := Nat.lt_pow_self (by norm_num : 1 < 2)
  refine ⟨R, C, ?_, ?_⟩
  · rw [isValidSuperTilePos_iff]
    exact ⟨hpos, le_of_lt hlt⟩
  · ext i j
    by_cases hij : inShape α m i j
    · have hi : i < m := inShape_lt_height hij
      have hRi : R + i < 2 ^ (R + m) := by omega
      cases hup : α.isUpward
      · have hd : α = .downFull := by cases α <;> simp_all
        subst hd
        rw [extractPattern_cell_downFull hij, extractPattern_cell_downFull hij,
          sierpinskiTriangle_eq_superTile (R + m) (R + i) (C + 2 * i + j) hRi]
      · rw [extractPattern_cell_of_upward hup hij, extractPattern_cell_of_upward hup hij,
          sierpinskiTriangle_eq_superTile (R + m) (R + i) (C + j) hRi]
    · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

/-- $P(\alpha, T, m) = \bigcup_{k \ge 0} P(\alpha, T_k, m)$. -/
theorem patternSet_eq_iUnion_patternSetInSuperTile (α : PatternShape) (m : ℕ) :
    patternSet α m = ⋃ k, patternSetInSuperTile α k m := by
  apply Set.Subset.antisymm
  · intro u hu
    obtain ⟨k, hk⟩ := exists_superTile_of_mem_patternSet hu
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  · exact Set.iUnion_subset (fun k ↦ patternSetInSuperTile_subset_patternSet α k m)

/-! ## Section 3: Lemma 2.2 (`lemma:uniqueplateau`) — Counterexample and Sharp Repair -/

private lemma extractPattern_substUp_extractPattern (g : ℕ → ℕ → Bool)
    {R'' C'' R₀ C₀ m : ℕ} (hC'' : C'' % 2 = 0)
    (hpos : IsValidSuperTilePos .upFull (2 * m) R₀ C₀ m) :
    extractPattern (substUp (extractPattern g .upFull R'' C'' m)).cell .upFull R₀ C₀ m =
      extractPattern (substUpGrid g) .upFull (2 * R'' + R₀) (2 * C'' + C₀) m := by
  rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
  rcases hpos with ⟨⟨_, hC₀⟩, hR₀⟩
  ext i j
  by_cases hij : inShape .upFull m i j
  · have hij' := hij
    rw [inShape_upFull] at hij'
    have hin2m : inShape .upFull (2 * m) (R₀ + i) (C₀ + j) := by
      rw [inShape_upFull]
      omega
    rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
      extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
      substUp_cell_of_mem _ hin2m, substUpGrid_def, substUpGrid_def]
    have hmodc : (2 * C'' + C₀ + j) % 2 = (C₀ + j) % 2 := by omega
    have hmodr : (2 * R'' + R₀ + i) % 2 = (R₀ + i) % 2 := by omega
    have hmodc2 : ((2 * C'' + C₀ + j) / 2) % 2 = ((C₀ + j) / 2) % 2 := by omega
    rw [hmodc, hmodr, hmodc2]
    split_ifs with hc1 hrc
    · rfl
    · rfl
    · have hp : (2 * R'' + R₀ + i) / 2 = R'' + (R₀ + i) / 2 := by omega
      have hq : 2 * (((2 * C'' + C₀ + j) / 2) / 2) =
          C'' + 2 * (((C₀ + j) / 2) / 2) := by omega
      have hinm : inShape .upFull m ((R₀ + i) / 2) (2 * (((C₀ + j) / 2) / 2)) := by
        rw [inShape_upFull]
        omega
      rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hinm, hp, hq]
  · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

/-- Upward covering lemma: for $m \ge 2$, every size-$m$ pattern in $T_{k+1}$ is a subpattern of
$\mu(b)$ for some size-$m$ pattern $b$ in $T_k$ (when $P(\Delta, T_k, m)$ is nonempty). -/
theorem substUp_cover_superTile {k m : ℕ} (hm : 2 ≤ m)
    (hne : (patternSetInSuperTile .upFull k m).Nonempty)
    {a : TriPattern .upFull m} (ha : a ∈ patternSetInSuperTile .upFull (k + 1) m) :
    ∃ b ∈ patternSetInSuperTile .upFull k m,
      ∃ R₀ C₀, IsValidSuperTilePos .upFull (2 * m) R₀ C₀ m ∧
        a = extractPattern (substUp b).cell .upFull R₀ C₀ m := by
  have hm_le : m ≤ 2 ^ k := by
    rcases hne with ⟨u, hu⟩
    rw [mem_patternSetInSuperTile] at hu
    rcases hu with ⟨R1, _, hpos1, _⟩
    rw [isValidSuperTilePos_iff] at hpos1
    omega
  rw [mem_patternSetInSuperTile] at ha
  rcases ha with ⟨R, C, hpos, rfl⟩
  rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
  rcases hpos with ⟨⟨hC_even, hC_le⟩, hR_le⟩
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  let R' : ℕ := if C % 4 = 2 ∧ R % 2 = 0 then R / 2 - 1 else R / 2
  let C' : ℕ := 2 * (C / 4)
  let R'' : ℕ := if R' + m ≤ 2 ^ k then R' else 2 ^ k - m
  let C'' : ℕ := if R' + m ≤ 2 ^ k then C' else min (2 * R'') C'
  let R₀ : ℕ := R - 2 * R''
  let C₀ : ℕ := C - 2 * C''
  have hR'C'_le : C' ≤ 2 * R' := by
    dsimp only [R', C']
    split_ifs <;> omega
  have h2R'' : 2 * R'' ≤ R := by
    dsimp only [R'', R']
    split_ifs <;> omega
  have h2C'' : 2 * C'' ≤ C := by
    dsimp only [C'', C']
    split_ifs
    · omega
    · exact le_trans (Nat.mul_le_mul_left 2 (min_le_right _ _)) (by omega)
  have hpos'' : IsValidSuperTilePos .upFull (2 ^ k) R'' C'' m := by
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [C'', C']
      split_ifs
      · omega
      · rcases min_cases (2 * R'') C' with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> omega
    · dsimp only [R'', C'']
      split_ifs
      · exact hR'C'_le
      · exact min_le_left _ _
    · dsimp only [R'']
      split_ifs with hfit
      · exact hfit
      · omega
  have hpos₀ : IsValidSuperTilePos .upFull (2 * m) R₀ C₀ m := by
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [C₀, C'', C']
      have hC''_even : C'' % 2 = 0 := by
        rw [isValidSuperTilePos_iff,
          isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos''
        exact hpos''.1.1
      omega
    · dsimp only [R₀, C₀, R'', C'']
      split_ifs with hfit
      · dsimp only [R', C'] at *
        split_ifs <;> omega
      · rcases min_cases (2 * (2 ^ k - m)) C' with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]
          omega
        · rw [hmin]
          have hR'_gt : 2 ^ k - m < R' := by omega
          have hR_ge : 2 * (2 ^ k - m) + 2 ≤ R := by
            dsimp only [R'] at hR'_gt
            split_ifs at hR'_gt <;> omega
          dsimp only [C']
          omega
    · dsimp only [R₀, R'']
      split_ifs with hfit
      · dsimp only [R'] at hfit ⊢
        split_ifs <;> omega
      · omega
  have hC''_even : C'' % 2 = 0 := by
    rw [isValidSuperTilePos_iff,
      isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos''
    exact hpos''.1.1
  refine ⟨extractPattern (sierpinskiSuperTile k).cell .upFull R'' C'' m, ?_, R₀, C₀, hpos₀, ?_⟩
  · rw [mem_patternSetInSuperTile]
    exact ⟨R'', C'', hpos'', rfl⟩
  · rw [extractPattern_substUp_extractPattern (sierpinskiSuperTile k).cell hC''_even hpos₀]
    have hR_eq : 2 * R'' + R₀ = R := by dsimp only [R₀]; omega
    have hC_eq : 2 * C'' + C₀ = C := by dsimp only [C₀]; omega
    rw [hR_eq, hC_eq]
    ext i j
    by_cases hij : inShape .upFull m i j
    · have hij' := hij
      rw [inShape_upFull] at hij'
      have hin : inShape .upFull (2 * 2 ^ k) (R + i) (C + j) := by
        rw [inShape_upFull]
        omega
      rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
        extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
        sierpinskiSuperTile_succ_cell, substUp_cell_of_mem _ hin]
    · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

/-- Converse of the upward covering lemma: every size-$m$ subpattern of $\mu(b)$ for
$b \in P(\Delta, T_k, m)$ lies in $P(\Delta, T_{k+1}, m)$. -/
theorem extractPattern_substUp_mem_superTile {k m R₀ C₀ : ℕ} {b : TriPattern .upFull m}
    (hb : b ∈ patternSetInSuperTile .upFull k m)
    (hpos : IsValidSuperTilePos .upFull (2 * m) R₀ C₀ m) :
    extractPattern (substUp b).cell .upFull R₀ C₀ m ∈
      patternSetInSuperTile .upFull (k + 1) m := by
  rw [mem_patternSetInSuperTile] at hb ⊢
  rcases hb with ⟨R'', C'', hpos'', rfl⟩
  have hpos''_copy := hpos''
  have hpos₀_copy := hpos
  rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
    at hpos'' hpos
  rcases hpos'' with ⟨⟨hC''_even, hC''_le⟩, hR''_le⟩
  rcases hpos with ⟨⟨hC₀_even, hC₀_le⟩, hR₀_le⟩
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpos_big : IsValidSuperTilePos .upFull (2 ^ (k + 1)) (2 * R'' + R₀) (2 * C'' + C₀) m := by
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  refine ⟨2 * R'' + R₀, 2 * C'' + C₀, hpos_big, ?_⟩
  rw [extractPattern_substUp_extractPattern (sierpinskiSuperTile k).cell hC''_even hpos₀_copy]
  ext i j
  by_cases hij : inShape .upFull m i j
  · have hij' := hij
    rw [inShape_upFull] at hij'
    have hin : inShape .upFull (2 * 2 ^ k) (2 * R'' + R₀ + i) (2 * C'' + C₀ + j) := by
      rw [inShape_upFull]
      omega
    rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
      extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
      sierpinskiSuperTile_succ_cell, substUp_cell_of_mem _ hin]
  · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

/-- Repaired Lemma 2.2 (`lemma:uniqueplateau`) for $m \ge 2$: once $P(\Delta, T_n, m)$ is nonempty
and satisfies $P(\Delta, T_n, m) = P(\Delta, T_{n+1}, m)$, it equals $P(\Delta, T_{n+k}, m)$ for
all $k \ge 0$. -/
theorem lemma_uniqueplateau {m n : ℕ} (hm : 2 ≤ m)
    (hne : (patternSetInSuperTile .upFull n m).Nonempty)
    (hpl : patternSetInSuperTile .upFull n m = patternSetInSuperTile .upFull (n + 1) m)
    (k : ℕ) :
    patternSetInSuperTile .upFull n m = patternSetInSuperTile .upFull (n + k) m := by
  have hstep : ∀ d : ℕ,
      patternSetInSuperTile .upFull (n + d) m =
        patternSetInSuperTile .upFull (n + d + 1) m := by
    intro d
    induction d with
    | zero => exact hpl
    | succ d ih =>
      apply Set.Subset.antisymm
      · exact patternSetInSuperTile_mono_succ .upFull (n + d + 1) m
      · intro a ha
        have hne_d : (patternSetInSuperTile .upFull (n + d + 1) m).Nonempty := by
          obtain ⟨u, hu⟩ := hne
          exact ⟨u, patternSetInSuperTile_mono .upFull (by omega) hu⟩
        obtain ⟨b, hb, R₀, C₀, hpos₀, rfl⟩ := substUp_cover_superTile hm hne_d ha
        rw [← ih] at hb
        exact extractPattern_substUp_mem_superTile hb hpos₀
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (hstep k)

/-- Repaired Lemma 2.2 (`lemma:uniqueplateau`) concluding equality with $P(\Delta, T, m)$ for
$m \ge 2$. -/
theorem lemma_uniqueplateau_eq_patternSet {m n : ℕ} (hm : 2 ≤ m)
    (hne : (patternSetInSuperTile .upFull n m).Nonempty)
    (hpl : patternSetInSuperTile .upFull n m = patternSetInSuperTile .upFull (n + 1) m) :
    patternSetInSuperTile .upFull n m = patternSet .upFull m := by
  rw [patternSet_eq_iUnion_patternSetInSuperTile]
  apply Set.Subset.antisymm
  · exact Set.subset_iUnion (fun k ↦ patternSetInSuperTile .upFull k m) n
  · apply Set.iUnion_subset
    intro k
    rcases le_total k n with hkn | hnk
    · exact patternSetInSuperTile_mono .upFull hkn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
      rw [← lemma_uniqueplateau hm hne hpl d]

private lemma upOne_ext {p q : TriPattern .upFull 1} (h : p.cell 0 0 = q.cell 0 0) : p = q := by
  ext i j
  by_cases hij : inShape .upFull 1 i j
  · have hij' := hij
    rw [inShape_upFull] at hij'
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    exact h
  · rw [p.cell_eq_false_of_not_mem i j hij, q.cell_eq_false_of_not_mem i j hij]

private lemma mem_patternSetInSuperTile_one_eq_topCorner {n : ℕ} (hn : n ≤ 1)
    {u : TriPattern .upFull 1} (hu : u ∈ patternSetInSuperTile .upFull n 1) :
    u = topCornerPattern .upFull 1 := by
  rw [mem_patternSetInSuperTile] at hu
  rcases hu with ⟨R, C, hpos, rfl⟩
  rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
  rcases hpos with ⟨⟨hCe, hCle⟩, hR⟩
  have h2n : 2 ^ n ≤ 2 := by
    calc
      2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hn
      _ = 2 := by norm_num
  apply upOne_ext
  have hij : inShape .upFull 1 0 0 := by rw [inShape_upFull]; omega
  rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij, topCornerPattern_cell,
    ite_eq_left hij, sierpinskiSuperTile_cell]
  have hR01 : R = 0 ∨ R = 1 := by omega
  rcases hR01 with rfl | rfl
  · have hC0 : C = 0 := by omega
    subst hC0
    have h0n : 0 < 2 ^ n := Nat.two_pow_pos n
    simp [h0n]
  · have hC02 : C = 0 ∨ C = 2 := by omega
    have h1n : 1 < 2 ^ n := by omega
    rcases hC02 with rfl | rfl <;> simp [h1n]

private lemma patternSetInSuperTile_one_eq_univ {n : ℕ} (hn : 2 ≤ n) :
    patternSetInSuperTile .upFull n 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  have h2 : patternSetInSuperTile .upFull 2 1 ⊆ patternSetInSuperTile .upFull n 1 :=
    patternSetInSuperTile_mono .upFull hn
  apply h2
  rw [mem_patternSetInSuperTile]
  have hij : inShape .upFull 1 0 0 := by rw [inShape_upFull]; omega
  by_cases h00 : u.cell 0 0 = true
  · refine ⟨0, 0, ?_, upOne_ext ?_⟩
    · rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
      omega
    · rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
        sierpinskiSuperTile_cell]
      simp [h00]
  · refine ⟨2, 2, ?_, upOne_ext ?_⟩
    · rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
      omega
    · rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
        sierpinskiSuperTile_cell]
      have hfalse : u.cell 0 0 = false := Bool.eq_false_iff.mpr h00
      simp [hfalse]

/-- Sharp $m = 1, n \ge 1$ variant of Lemma 2.2 (`lemma:uniqueplateau`). -/
theorem lemma_uniqueplateau_one_of_pos {n : ℕ} (hn : 1 ≤ n)
    (hpl : patternSetInSuperTile .upFull n 1 = patternSetInSuperTile .upFull (n + 1) 1)
    (k : ℕ) :
    patternSetInSuperTile .upFull n 1 = patternSetInSuperTile .upFull (n + k) 1 := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hmem : unfilledPattern .upFull 1 ∈ patternSetInSuperTile .upFull 2 1 := by
      rw [patternSetInSuperTile_one_eq_univ (le_refl 2)]
      trivial
    rw [← hpl] at hmem
    have heq := mem_patternSetInSuperTile_one_eq_topCorner (le_refl 1) hmem
    have hc := congrArg (fun p : TriPattern .upFull 1 ↦ p.cell 0 0) heq
    rw [unfilledPattern_cell, topCornerPattern_cell,
      ite_eq_left (by rw [inShape_upFull]; omega)] at hc
    simp at hc
  rw [patternSetInSuperTile_one_eq_univ hn2, patternSetInSuperTile_one_eq_univ (by omega)]

/-- Sharp $m = 1, n \ge 1$ equality with $P(\Delta, T, 1)$. -/
theorem lemma_uniqueplateau_one_of_pos_eq_patternSet {n : ℕ} (hn : 1 ≤ n)
    (hpl : patternSetInSuperTile .upFull n 1 = patternSetInSuperTile .upFull (n + 1) 1) :
    patternSetInSuperTile .upFull n 1 = patternSet .upFull 1 := by
  rw [patternSet_eq_iUnion_patternSetInSuperTile]
  apply Set.Subset.antisymm
  · exact Set.subset_iUnion (fun k ↦ patternSetInSuperTile .upFull k 1) n
  · apply Set.iUnion_subset
    intro k
    rcases le_total k n with hkn | hnk
    · exact patternSetInSuperTile_mono .upFull hkn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
      rw [← lemma_uniqueplateau_one_of_pos hn hpl d]

/-- Counterexample to Lemma 2.2 (`lemma:uniqueplateau`) as stated for $m = 1, n = 0$:
$P(\Delta, T_0, 1)$ is nonempty and satisfies $P(\Delta, T_0, 1) = P(\Delta, T_1, 1)$, yet
$P(\Delta, T_0, 1) \ne P(\Delta, T_2, 1)$. -/
theorem lemma_uniqueplateau_counterexample :
    (patternSetInSuperTile .upFull 0 1).Nonempty ∧
      patternSetInSuperTile .upFull 0 1 = patternSetInSuperTile .upFull 1 1 ∧
      patternSetInSuperTile .upFull 0 1 ≠ patternSetInSuperTile .upFull 2 1 := by
  have h0_eq : patternSetInSuperTile .upFull 0 1 = {topCornerPattern .upFull 1} := by
    apply Set.Subset.antisymm
    · intro u hu
      exact mem_patternSetInSuperTile_one_eq_topCorner (Nat.zero_le 1) hu
    · intro u hu
      rw [Set.mem_singleton_iff] at hu
      subst hu
      rw [mem_patternSetInSuperTile]
      have hij : inShape .upFull 1 0 0 := by rw [inShape_upFull]; omega
      refine ⟨0, 0, ?_, upOne_ext ?_⟩
      · rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
        omega
      · rw [topCornerPattern_cell, ite_eq_left hij,
          extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
          sierpinskiSuperTile_cell]
        simp
  have h1_eq : patternSetInSuperTile .upFull 1 1 = {topCornerPattern .upFull 1} := by
    apply Set.Subset.antisymm
    · intro u hu
      exact mem_patternSetInSuperTile_one_eq_topCorner (le_refl 1) hu
    · rw [← h0_eq]
      exact patternSetInSuperTile_mono_succ .upFull 0 1
  refine ⟨⟨topCornerPattern .upFull 1, by rw [h0_eq]; rfl⟩, h0_eq.trans h1_eq.symm, ?_⟩
  intro heq
  have hmem : unfilledPattern .upFull 1 ∈ patternSetInSuperTile .upFull 2 1 := by
    rw [patternSetInSuperTile_one_eq_univ (le_refl 2)]
    trivial
  rw [← heq, h0_eq, Set.mem_singleton_iff] at hmem
  have hc := congrArg (fun p : TriPattern .upFull 1 ↦ p.cell 0 0) hmem
  rw [unfilledPattern_cell, topCornerPattern_cell,
    ite_eq_left (by rw [inShape_upFull]; omega)] at hc
  simp at hc

/-! ## Section 4: Example 2.3 (`ex:patterncount`, `m = 2`) — Counterexample and Repair -/

private def upTwo (a b c : Bool) : TriPattern .upFull 2 :=
  TriPattern.mkOf .upFull 2 fun i j ↦
    if i = 0 ∧ j = 0 then a
    else if i = 1 ∧ j = 0 then b
    else if i = 1 ∧ j = 2 then c
    else false

private lemma upTwo_cell_00 (a b c : Bool) : (upTwo a b c).cell 0 0 = a := by
  have hij : inShape .upFull 2 0 0 := by rw [inShape_upFull]; omega
  rw [upTwo, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma upTwo_cell_10 (a b c : Bool) : (upTwo a b c).cell 1 0 = b := by
  have hij : inShape .upFull 2 1 0 := by rw [inShape_upFull]; omega
  rw [upTwo, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma upTwo_cell_11 (a b c : Bool) : (upTwo a b c).cell 1 1 = false := by
  have hij : inShape .upFull 2 1 1 := by rw [inShape_upFull]; omega
  rw [upTwo, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma upTwo_cell_12 (a b c : Bool) : (upTwo a b c).cell 1 2 = c := by
  have hij : inShape .upFull 2 1 2 := by rw [inShape_upFull]; omega
  rw [upTwo, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma upTwo_injective :
    Function.Injective (fun p : Bool × Bool × Bool ↦ upTwo p.1 p.2.1 p.2.2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h00 := congrArg (fun u : TriPattern .upFull 2 ↦ u.cell 0 0) h
  have h10 := congrArg (fun u : TriPattern .upFull 2 ↦ u.cell 1 0) h
  have h12 := congrArg (fun u : TriPattern .upFull 2 ↦ u.cell 1 2) h
  simp only [upTwo_cell_00, upTwo_cell_10, upTwo_cell_12] at h00 h10 h12
  subst h00; subst h10; subst h12
  rfl

private lemma eq_upTwo_of_cell_11 {u : TriPattern .upFull 2} (h11 : u.cell 1 1 = false) :
    u = upTwo (u.cell 0 0) (u.cell 1 0) (u.cell 1 2) := by
  ext i j
  by_cases hij : inShape .upFull 2 i j
  · have hij' := hij
    rw [inShape_upFull] at hij'
    rcases (by omega :
        (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [upTwo_cell_00]
    · rw [upTwo_cell_10]
    · rw [upTwo_cell_11, h11]
    · rw [upTwo_cell_12]
  · rw [u.cell_eq_false_of_not_mem i j hij,
      (upTwo (u.cell 0 0) (u.cell 1 0) (u.cell 1 2)).cell_eq_false_of_not_mem i j hij]

private lemma extractPattern_superTile_three_two (R C : ℕ)
    (hpos : IsValidSuperTilePos .upFull (2 ^ 3) R C 2) :
    extractPattern (sierpinskiSuperTile 3).cell .upFull R C 2 =
      upTwo ((sierpinskiSuperTile 3).cell R C) ((sierpinskiSuperTile 3).cell (R + 1) C)
        ((sierpinskiSuperTile 3).cell (R + 1) (C + 2)) := by
  have hij11 : inShape .upFull 2 1 1 := by rw [inShape_upFull]; omega
  have h11 : (extractPattern (sierpinskiSuperTile 3).cell .upFull R C 2).cell 1 1 = false := by
    rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij11,
      sierpinskiSuperTile_cell]
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
    have hodd : (C + 1) % 2 = 1 := by omega
    simp [hodd]
  rw [eq_upTwo_of_cell_11 h11]
  have hij00 : inShape .upFull 2 0 0 := by rw [inShape_upFull]; omega
  have hij10 : inShape .upFull 2 1 0 := by rw [inShape_upFull]; omega
  have hij12 : inShape .upFull 2 1 2 := by rw [inShape_upFull]; omega
  simp only [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij00,
    extractPattern_cell_of_upward PatternShape.isUpward_upFull hij10,
    extractPattern_cell_of_upward PatternShape.isUpward_upFull hij12, Nat.add_zero]

private lemma upTwo_mem_superTile_three_two (a b c : Bool) :
    upTwo a b c ∈ patternSetInSuperTile .upFull 3 2 := by
  have checkPos : ∀ R C : ℕ, R + 2 ≤ 8 → C % 2 = 0 → C ≤ 2 * R →
      a = (sierpinskiSuperTile 3).cell R C →
      b = (sierpinskiSuperTile 3).cell (R + 1) C →
      c = (sierpinskiSuperTile 3).cell (R + 1) (C + 2) →
      upTwo a b c ∈ patternSetInSuperTile .upFull 3 2 := by
    intro R C hR hCe hCle ha hb hc
    rw [mem_patternSetInSuperTile]
    have hpos : IsValidSuperTilePos .upFull (2 ^ 3) R C 2 := by
      rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
      exact ⟨⟨hCe, hCle⟩, by rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; exact hR⟩
    refine ⟨R, C, hpos, ?_⟩
    rw [extractPattern_superTile_three_two R C hpos, ← ha, ← hb, ← hc]
  cases a <;> cases b <;> cases c
  · exact checkPos 4 4 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
  · exact checkPos 4 6 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
  · exact checkPos 4 2 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
  · exact checkPos 2 2 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
  · exact checkPos 3 2 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
  · exact checkPos 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
  · exact checkPos 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
  · exact checkPos 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)
      (by rw [sierpinskiSuperTile_cell]; decide)

/-- Explicit characterization of $P(\Delta, T, 2)$: it consists of all 8 upward patterns of size
2 whose middle downward triangle `(1, 1)` is unfilled. -/
theorem patternSet_upFull_two :
    patternSet .upFull 2 = { u : TriPattern .upFull 2 | u.cell 1 1 = false } := by
  apply Set.Subset.antisymm
  · intro u hu
    rw [mem_patternSet] at hu
    rcases hu with ⟨R, C, hpos, rfl⟩
    rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
    have hij : inShape .upFull 2 1 1 := by rw [inShape_upFull]; omega
    rw [Set.mem_ofPred_eq, extractPattern_cell_of_upward PatternShape.isUpward_upFull hij]
    exact sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)
  · intro u hu
    rw [Set.mem_ofPred_eq] at hu
    rw [eq_upTwo_of_cell_11 hu]
    exact patternSetInSuperTile_subset_patternSet .upFull 3 2
      (upTwo_mem_superTile_three_two _ _ _)

/-- Stabilization of size-2 upward patterns at $T_3$: $P(\Delta, T_3, 2) = P(\Delta, T, 2)$. -/
theorem patternSetInSuperTile_three_two_eq_patternSet :
    patternSetInSuperTile .upFull 3 2 = patternSet .upFull 2 := by
  apply Set.Subset.antisymm
  · exact patternSetInSuperTile_subset_patternSet .upFull 3 2
  · intro u hu
    rw [patternSet_upFull_two, Set.mem_ofPred_eq] at hu
    rw [eq_upTwo_of_cell_11 hu]
    exact upTwo_mem_superTile_three_two _ _ _

/-- Plateau equality at $n = 3, m = 2$: $P(\Delta, T_3, 2) = P(\Delta, T_4, 2)$. -/
theorem patternSetInSuperTile_three_two_eq_four_two :
    patternSetInSuperTile .upFull 3 2 = patternSetInSuperTile .upFull 4 2 := by
  apply Set.Subset.antisymm
  · exact patternSetInSuperTile_mono_succ .upFull 3 2
  · exact (patternSetInSuperTile_subset_patternSet .upFull 4 2).trans
      patternSetInSuperTile_three_two_eq_patternSet.symm.subset

private def upTwoAllFinset : Finset (TriPattern .upFull 2) :=
  (Finset.univ : Finset (Bool × Bool × Bool)).image (fun p ↦ upTwo p.1 p.2.1 p.2.2)

private lemma patternSet_upFull_two_eq_coe_finset :
    patternSet .upFull 2 = (upTwoAllFinset : Set (TriPattern .upFull 2)) := by
  rw [patternSet_upFull_two]
  ext u
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, upTwoAllFinset, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · intro h11
    exact ⟨u.cell 0 0, u.cell 1 0, u.cell 1 2, (eq_upTwo_of_cell_11 h11).symm⟩
  · rintro ⟨a, b, c, rfl⟩
    exact upTwo_cell_11 a b c

/-- $|P(\Delta, T, 2)| = 8$. -/
theorem patternSet_upFull_two_ncard : (patternSet .upFull 2).ncard = 8 := by
  rw [patternSet_upFull_two_eq_coe_finset, Set.ncard_coe_finset, upTwoAllFinset,
    Finset.card_image_of_injective _ upTwo_injective]
  decide

/-- $|P(\Delta, T_3, 2)| = 8$. -/
theorem patternSetInSuperTile_three_two_ncard :
    (patternSetInSuperTile .upFull 3 2).ncard = 8 := by
  rw [patternSetInSuperTile_three_two_eq_patternSet, patternSet_upFull_two_ncard]

/-- $A_2 = |P(\Delta, T, 2)| = 8$. -/
theorem countA_two : countA 2 = 8 := by
  rw [countA_eq, patternCount_def, patternSet_upFull_two_ncard]

private def upTwoT2Finset : Finset (TriPattern .upFull 2) :=
  ({(true, true, true), (true, true, false), (true, false, true),
    (false, true, true)} : Finset (Bool × Bool × Bool)).image
      (fun p ↦ upTwo p.1 p.2.1 p.2.2)

/-- Counterexample to the typo $|P(\Delta, T_2, 2)| = 8$ in Example 2.3 (`ex:patterncount`):
$|P(\Delta, T_2, 2)| = 4 \ne 8$. -/
theorem ex_patterncount_counterexample :
    (patternSetInSuperTile .upFull 2 2).ncard = 4 ∧
      (patternSetInSuperTile .upFull 2 2).ncard ≠ 8 := by
  have heq : patternSetInSuperTile .upFull 2 2 =
      (upTwoT2Finset : Set (TriPattern .upFull 2)) := by
    apply Set.Subset.antisymm
    · intro u hu
      rw [mem_patternSetInSuperTile] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
        at hpos
      rcases hpos with ⟨⟨hCe, hCle⟩, hRle⟩
      have h11 : (extractPattern (sierpinskiSuperTile 2).cell .upFull R C 2).cell 1 1 =
          false := by
        have hij : inShape .upFull 2 1 1 := by rw [inShape_upFull]; omega
        rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
          sierpinskiSuperTile_cell]
        have hodd : (C + 1) % 2 = 1 := by omega
        simp [hodd]
      rw [eq_upTwo_of_cell_11 h11]
      have hij00 : inShape .upFull 2 0 0 := by rw [inShape_upFull]; omega
      have hij10 : inShape .upFull 2 1 0 := by rw [inShape_upFull]; omega
      have hij12 : inShape .upFull 2 1 2 := by rw [inShape_upFull]; omega
      simp only [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij00,
        extractPattern_cell_of_upward PatternShape.isUpward_upFull hij10,
        extractPattern_cell_of_upward PatternShape.isUpward_upFull hij12,
        Nat.add_zero, Finset.mem_coe, upTwoT2Finset, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton, Prod.exists]
      have hcases : (R = 0 ∧ C = 0) ∨ (R = 1 ∧ C = 0) ∨ (R = 1 ∧ C = 2) ∨
          (R = 2 ∧ C = 0) ∨ (R = 2 ∧ C = 2) ∨ (R = 2 ∧ C = 4) := by omega
      rcases hcases with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨true, true, true, Or.inl rfl, ?_⟩
        congr 1 <;> (rw [sierpinskiSuperTile_cell]; decide)
      · refine ⟨true, true, false, Or.inr (Or.inl rfl), ?_⟩
        congr 1 <;> (rw [sierpinskiSuperTile_cell]; decide)
      · refine ⟨true, false, true, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        congr 1 <;> (rw [sierpinskiSuperTile_cell]; decide)
      · refine ⟨true, true, true, Or.inl rfl, ?_⟩
        congr 1 <;> (rw [sierpinskiSuperTile_cell]; decide)
      · refine ⟨false, true, true, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        congr 1 <;> (rw [sierpinskiSuperTile_cell]; decide)
      · refine ⟨true, true, true, Or.inl rfl, ?_⟩
        congr 1 <;> (rw [sierpinskiSuperTile_cell]; decide)
    · intro u hu
      simp only [Finset.mem_coe, upTwoT2Finset, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, Prod.exists] at hu
      rcases hu with ⟨a, b, c, hmem, rfl⟩
      have checkPos : ∀ R C : ℕ, R + 2 ≤ 4 → C % 2 = 0 → C ≤ 2 * R →
          a = (sierpinskiSuperTile 2).cell R C →
          b = (sierpinskiSuperTile 2).cell (R + 1) C →
          c = (sierpinskiSuperTile 2).cell (R + 1) (C + 2) →
          upTwo a b c ∈ patternSetInSuperTile .upFull 2 2 := by
        intro R C hR hCe hCle ha hb hc
        rw [mem_patternSetInSuperTile]
        refine ⟨R, C, ?_, ?_⟩
        · rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
          exact ⟨⟨hCe, hCle⟩, by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact hR⟩
        · have hij11 : inShape .upFull 2 1 1 := by rw [inShape_upFull]; omega
          have h11 : (extractPattern (sierpinskiSuperTile 2).cell .upFull R C 2).cell 1 1 =
              false := by
            rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij11,
              sierpinskiSuperTile_cell]
            have hodd : (C + 1) % 2 = 1 := by omega
            simp [hodd]
          rw [eq_upTwo_of_cell_11 h11]
          have hij00 : inShape .upFull 2 0 0 := by rw [inShape_upFull]; omega
          have hij10 : inShape .upFull 2 1 0 := by rw [inShape_upFull]; omega
          have hij12 : inShape .upFull 2 1 2 := by rw [inShape_upFull]; omega
          simp only [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij00,
            extractPattern_cell_of_upward PatternShape.isUpward_upFull hij10,
            extractPattern_cell_of_upward PatternShape.isUpward_upFull hij12, Nat.add_zero]
          rw [← ha, ← hb, ← hc]
      rcases hmem with h1 | h2 | h3 | h4
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        exact checkPos 0 0 (by norm_num) (by norm_num) (by norm_num)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
      · simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact checkPos 1 0 (by norm_num) (by norm_num) (by norm_num)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
      · simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl, rfl⟩ := h3
        exact checkPos 1 2 (by norm_num) (by norm_num) (by norm_num)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
      · simp only [Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl, rfl⟩ := h4
        exact checkPos 2 2 (by norm_num) (by norm_num) (by norm_num)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
          (by rw [sierpinskiSuperTile_cell]; decide)
  have hcard : (patternSetInSuperTile .upFull 2 2).ncard = 4 := by
    rw [heq, Set.ncard_coe_finset, upTwoT2Finset,
      Finset.card_image_of_injective _ upTwo_injective]
    decide
  exact ⟨hcard, by omega⟩

/-! ## Section 5: Section 3 Preamble (`eq:defofPrcExtension`, `eq:PequalsPrc`, `eq:defofPrc`) -/

/-- Periodicity of $P_{r,c}(\alpha, T, m)$ modulo $(2, 4)$ (`eq:defofPrcExtension`). -/
theorem phasePatternSet_add_two_mul_four_mul (r c s t : ℕ) (α : PatternShape) (m : ℕ) :
    phasePatternSet (r + 2 * s) (c + 4 * t) α m = phasePatternSet r c α m := by
  ext u
  cases hup : α.isUpward
  · have hd : α = .downFull := by cases α <;> simp_all
    subst hd
    simp only [mem_phasePatternSet_downFull]
    have hr : (r + 2 * s) % 2 = r % 2 := by omega
    have hc : (1 + 2 * (r + 2 * s) + (c + 4 * t)) % 4 = (1 + 2 * r + c) % 4 := by omega
    rw [hr, hc]
  · simp only [mem_phasePatternSet_upward hup]
    have hr : (r + 2 * s) % 2 = r % 2 := by omega
    have hc : (c + 4 * t) % 4 = c % 4 := by omega
    rw [hr, hc]

/-- Partition of $P(\alpha, T, m)$ over the four phase pairs in $I$ (`eq:PequalsPrc`). -/
theorem patternSet_eq_biUnion_phasePatternSet (α : PatternShape) (m : ℕ) :
    patternSet α m = ⋃ p ∈ phaseIndices, phasePatternSet p.1 p.2 α m := by
  apply Set.Subset.antisymm
  · intro u hu
    rw [mem_patternSet] at hu
    rcases hu with ⟨R, C, hpos, rfl⟩
    cases hup : α.isUpward
    · have hd : α = .downFull := by cases α <;> simp_all
      subst hd
      have hpos' := hpos
      rw [isValidGridPos_downFull] at hpos'
      have hCodd : C % 2 = 1 := hpos'.1
      rcases (by omega :
          (R % 2 = 0 ∧ C % 4 = 1) ∨ (R % 2 = 1 ∧ C % 4 = 3) ∨
            (R % 2 = 1 ∧ C % 4 = 1) ∨ (R % 2 = 0 ∧ C % 4 = 3)) with
        ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩
      · refine Set.mem_biUnion (x := (0, 0)) (by simp) ?_
        rw [mem_phasePatternSet_downFull]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
      · refine Set.mem_biUnion (x := (1, 0)) (by simp) ?_
        rw [mem_phasePatternSet_downFull]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
      · refine Set.mem_biUnion (x := (1, 2)) (by simp) ?_
        rw [mem_phasePatternSet_downFull]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
      · refine Set.mem_biUnion (x := (2, 2)) (by simp) ?_
        rw [mem_phasePatternSet_downFull]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
    · have hpos' := hpos
      rw [isValidGridPos_of_isUpward hup] at hpos'
      have hCeven : C % 2 = 0 := hpos'.1
      rcases (by omega :
          (R % 2 = 0 ∧ C % 4 = 0) ∨ (R % 2 = 1 ∧ C % 4 = 0) ∨
            (R % 2 = 1 ∧ C % 4 = 2) ∨ (R % 2 = 0 ∧ C % 4 = 2)) with
        ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩
      · refine Set.mem_biUnion (x := (0, 0)) (by simp) ?_
        rw [mem_phasePatternSet_upward hup]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
      · refine Set.mem_biUnion (x := (1, 0)) (by simp) ?_
        rw [mem_phasePatternSet_upward hup]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
      · refine Set.mem_biUnion (x := (1, 2)) (by simp) ?_
        rw [mem_phasePatternSet_upward hup]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
      · refine Set.mem_biUnion (x := (2, 2)) (by simp) ?_
        rw [mem_phasePatternSet_upward hup]
        exact ⟨R, C, hpos, by omega, by omega, rfl⟩
  · exact Set.iUnion₂_subset fun p _ ↦ phasePatternSet_subset_patternSet p.1 p.2 α m

/-- Connection between $P_{r,c}(\Delta, T, m)$ and equation `eq:defofPrc`: for $m \ge 2$ and
$(r, c) \in I$,
$P_{r,c}(\Delta, T, m) = \{ \mu(x)[\Delta, r, c, m] : x \in P(\Delta, T, m) \}$. -/
theorem phasePatternSet_eq_extract_substUp {r c m : ℕ} (hm : 2 ≤ m)
    (hp : (r, c) ∈ phaseIndices) {u : TriPattern .upFull m} :
    u ∈ phasePatternSet r c .upFull m ↔
      ∃ x ∈ patternSet .upFull m, u = extractPattern (substUp x).cell .upFull r c m := by
  have hpos₀ : IsValidSuperTilePos .upFull (2 * m) r c m := by
    rw [mem_phaseIndices] at hp
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
    rcases hp with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> omega
  constructor
  · intro hu
    rw [mem_phasePatternSet_upward PatternShape.isUpward_upFull] at hu
    rcases hu with ⟨R, C, hpos, hRmod, hCmod, rfl⟩
    rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
    rcases hpos with ⟨hC_even, hC_le⟩
    rw [mem_phaseIndices] at hp
    have hex : ∃ R'' C'', C'' % 2 = 0 ∧ C'' ≤ 2 * R'' ∧
        2 * R'' + r = R ∧ 2 * C'' + c = C := by
      rcases hp with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · exact ⟨R / 2, C / 2, by omega, by omega, by omega, by omega⟩
      · exact ⟨R / 2, C / 2, by omega, by omega, by omega, by omega⟩
      · exact ⟨R / 2, C / 2 - 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨R / 2 - 1, C / 2 - 1, by omega, by omega, by omega, by omega⟩
    rcases hex with ⟨R'', C'', hC''_even, hC''_le, hR_eq, hC_eq⟩
    refine ⟨extractPattern sierpinskiTriangle .upFull R'' C'' m, ?_, ?_⟩
    · rw [mem_patternSet]
      refine ⟨R'', C'', ?_, rfl⟩
      rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
      exact ⟨hC''_even, hC''_le⟩
    · rw [extractPattern_substUp_extractPattern sierpinskiTriangle hC''_even hpos₀, hR_eq, hC_eq]
      ext i j
      by_cases hij : inShape .upFull m i j
      · rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
          extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
          substUpGrid_sierpinskiTriangle]
      · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_patternSet] at hx
    rcases hx with ⟨R'', C'', hpos'', rfl⟩
    rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos''
    rcases hpos'' with ⟨hC''_even, hC''_le⟩
    rw [mem_phasePatternSet_upward PatternShape.isUpward_upFull]
    have hpos₀' := hpos₀
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
      at hpos₀'
    rcases hpos₀' with ⟨⟨hc_even, hc_le⟩, _⟩
    refine ⟨2 * R'' + r, 2 * C'' + c, ?_, by omega, by omega, ?_⟩
    · rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
      omega
    · rw [extractPattern_substUp_extractPattern sierpinskiTriangle hC''_even hpos₀]
      ext i j
      by_cases hij : inShape .upFull m i j
      · rw [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
          extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
          substUpGrid_sierpinskiTriangle]
      · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

end Papers.arxiv_2510_06493

end
