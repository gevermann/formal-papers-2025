module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2501_02246.Families
public import Papers.arxiv_2501_02246.Realizability

/-!
# Hansen Realizability, Family Nonemptiness, and Explicit `F₁` Construction

Proofs that every edge-count tuple in `InFamilyF1Counts`–`InFamilyF12Counts` and
`InAZagrebMaxCounts` satisfies the Hansen–Mélot realizability conditions `MeetsHansenConditions`,
nonemptiness witnesses `exists_mem_familyF1`–`exists_mem_familyF12` and
`exists_mem_aZagrebMaxFamily` for all valid chemical graph orders and sizes, and the explicit
cycle-plus-matching-plus-pendants construction `explicitF1Graph` for `F₁` proved directly from
vertex degrees without invoking Hansen conditions, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.meetsHansenConditions_of_inFamilyF1Counts`–`F12Counts`,
  `meetsHansenConditions_of_inAZagrebMaxCounts`.
- `Papers.arxiv_2501_02246.exists_inFamilyF1_of_inFamilyF1Counts`–`F12Counts`,
  `exists_aZagrebMaxFamily_of_inAZagrebMaxCounts`.
- `Papers.arxiv_2501_02246.exists_mem_familyF1`–`exists_mem_familyF12`,
  `exists_mem_aZagrebMaxFamily`.
- `Papers.arxiv_2501_02246.CyclePlusMatchingVert`,
  `Papers.arxiv_2501_02246.explicitF1Graph`, `explicitF1Graph_mem_familyF1`,
  `explicitF1Graph_ncard_edgeSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 3: Hansen–Mélot realizability of families `F₁`–`F₅`
  (`main.tex:343-395`) and the explicit cycle-plus-matching construction for `F₁` (`Even n`,
  `m ≥ n`, `main.tex:396-405`). Note that `main.tex:399` writes `1 < i ≤ m - n` as an
  illustrative indexing typo for `1 ≤ i ≤ m - n` (producing the stated `m - n` matching edges).
- Section 5: realizability of `F₆`–`F₁₂` (`main.tex:677`) and of the
  augmented Zagreb maximizer family of `\label{thm_F82}` (`main.tex:850-898`).

## Formalization Notes

None (the `1 < i ≤ m - n` indexing typo in `main.tex:399` is handled by using `1 ≤ i ≤ m - n`,
corresponding to `0 ≤ i < m - n` in `0`-based `Fin` indexing).
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_02246

/-! ### 1. Hansen Realizability of `InFamilyF1Counts`–`InFamilyF12Counts` and
`InAZagrebMaxCounts` -/

private lemma meetsHansen_of_nat {n m : ℕ} {x : EdgeCounts} (n1 n2 n3 : ℕ)
    (hn1 : n1 = x.x12 + x.x13 := by omega)
    (hn2 : 2 * n2 = x.x12 + 2 * x.x22 + x.x23 := by omega)
    (hn3 : 3 * n3 = x.x13 + x.x23 + 2 * x.x33 := by omega)
    (hnsum : n = n1 + n2 + n3 := by omega)
    (hmsum : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33 := by omega)
    (hc1a : n3 = 1 → x.x33 = 0 := by intro _; omega)
    (hc1b : n3 = 2 → x.x33 ≤ 1 := by intro _; omega)
    (hc1c : n3 = 3 → x.x33 ≤ 3 := by intro _; omega)
    (hc2a : n2 = 1 → x.x22 = 0 := by intro _; omega)
    (hc2b : n2 = 2 → x.x22 ≤ 1 := by intro _; omega)
    (hc3a : n2 = 1 → n3 = 1 → x.x23 ≤ 1 := by intro _ _; omega)
    (hc3b : n2 = 2 → n3 = 1 → x.x23 ≤ 2 := by intro _ _; omega)
    (hc4 : min n2 1 + min n3 1 ≤ x.x23 + 1 := by omega)
    (hc5 : n3 + min n2 1 ≤ x.x23 + x.x33 + 1 := by omega)
    (hc6 : n2 + min n3 1 ≤ x.x22 + x.x23 + 1 := by omega)
    (hc7 : n2 + n3 ≤ x.x22 + x.x23 + x.x33 + 1 := by omega) :
    MeetsHansenConditions n m x := by
  refine ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, ?_, ?_, ?_, ?_, ?_, ?_, hc7⟩
  · intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · simp [hc1a rfl]
    · have := hc1b rfl; omega
    · have := hc1c rfl; omega
  · intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · simp [hc2a rfl]
    · have := hc2b rfl; omega
  · rintro ⟨h2, rfl⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with rfl | rfl
    · simpa using hc3a rfl rfl
    · simpa using hc3b rfl rfl
  · simpa only [deltaIndicator_eq_min] using hc4
  · simpa only [deltaIndicator_eq_min] using hc5
  · simpa only [deltaIndicator_eq_min] using hc6

private lemma extract_toIntVec {x : EdgeCounts} {a12 a13 a22 a23 a33 : ℤ}
    (h : x.toIntVec = ⟨a12, a13, a22, a23, a33⟩) :
    (x.x12 : ℤ) = a12 ∧ (x.x13 : ℤ) = a13 ∧ (x.x22 : ℤ) = a22 ∧
      (x.x23 : ℤ) = a23 ∧ (x.x33 : ℤ) = a33 :=
  ⟨congrArg IntEdgeVec.a12 h, congrArg IntEdgeVec.a13 h, congrArg IntEdgeVec.a22 h,
    congrArg IntEdgeVec.a23 h, congrArg IntEdgeVec.a33 h⟩

private lemma meetsHansen_densePair {n m : ℕ} {x : EdgeCounts}
    (hn : 7 ≤ n) (hm2 : 2 * m + 3 ≤ 3 * n) (h65 : 6 * n ≤ 5 * m)
    (hvec : x.toIntVec = ⟨0, 0, 0, 6 * (n : ℤ) - 4 * (m : ℤ), 5 * (m : ℤ) - 6 * (n : ℤ)⟩) :
    MeetsHansenConditions n m x := by
  obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
  exact meetsHansen_of_nat 0 (3 * n - 2 * m) (2 * m - 2 * n)

/-- Every edge-count tuple in `InFamilyF1Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n` and `n - 1 ≤ m` (note `x.x13 : ℕ` already enforces `2 * m ≤ 3 * n`). -/
theorem meetsHansenConditions_of_inFamilyF1Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF1Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF1Counts_def] at hx
  split_ifs at hx with heven
  · obtain ⟨h13, h33, h12, h22, h23⟩ := hx
    exact meetsHansen_of_nat x.x13 0 (m - n / 2)
  · obtain ⟨h13, h33, h12, h22, h23⟩ := hx
    exact meetsHansen_of_nat x.x13 1 (m - (n + 1) / 2)

/-- Every edge-count tuple in `InFamilyF2Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n` and `n - 1 ≤ m`. -/
theorem meetsHansenConditions_of_inFamilyF2Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF2Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF2Counts_def] at hx
  rcases hx with ⟨hm, hvec⟩ | ⟨rfl, hvec⟩ | ⟨rfl, hvec⟩ | ⟨hmgt, hm2, hvec⟩
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 2 (x.x22 + 1) 0
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 0 m 0
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 0 (n - 2) 2
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 0 (3 * n - 2 * m) (2 * m - 2 * n)

/-- Every edge-count tuple in `InFamilyF3Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n` and `n - 1 ≤ m`. -/
theorem meetsHansenConditions_of_inFamilyF3Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF3Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF3Counts_def] at hx
  split_ifs at hx with heven
  · exact meetsHansenConditions_of_inFamilyF1Counts
      ((inFamilyF1Counts_def n m x).mpr (by split_ifs; exact hx)) hn hm1
  · obtain ⟨h13, h33, h12, h22, h23⟩ := hx
    exact meetsHansen_of_nat (1 + x.x13) 1 (m - (n + 1) / 2)

/-- Every edge-count tuple in `InFamilyF4Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n`, `n - 1 ≤ m`, and `2 * m + 3 ≤ 3 * n`. -/
theorem meetsHansenConditions_of_inFamilyF4Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF4Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF4Counts_def] at hx
  rcases hx with ⟨hm, hvec⟩ | ⟨hnm, h56, hvec⟩ | ⟨h65, _, hvec⟩
  · exact meetsHansenConditions_of_inFamilyF2Counts (Or.inl ⟨hm, hvec⟩) hn hm1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 0 (3 * n - 2 * m) (2 * m - 2 * n)
  · exact meetsHansen_densePair hn hm2 h65 hvec

/-- Every edge-count tuple in `InFamilyF5Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n` and `n - 1 ≤ m`. -/
theorem meetsHansenConditions_of_inFamilyF5Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF5Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF5Counts_def] at hx
  rcases hx with ⟨hm, hvec⟩ | ⟨rfl, hvec⟩ | ⟨rfl, hvec | hvec⟩ |
      ⟨hmgt, hm2, a, ha1, ha2, hvec⟩
  · exact meetsHansenConditions_of_inFamilyF2Counts (Or.inl ⟨hm, hvec⟩) hn hm1
  · exact meetsHansenConditions_of_inFamilyF2Counts (Or.inr (Or.inl ⟨rfl, hvec⟩)) hn hm1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 0 (n - 2) 2
  · exact meetsHansenConditions_of_inFamilyF2Counts
      (Or.inr (Or.inr (Or.inl ⟨rfl, hvec⟩))) hn hm1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 0 (3 * n - 2 * m) (2 * m - 2 * n)

/-- Every edge-count tuple in `InFamilyF6Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n` and `n - 1 ≤ m`. -/
theorem meetsHansenConditions_of_inFamilyF6Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF6Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF6Counts_iff_int] at hx
  obtain ⟨a, ha0, h65, h32, hvec⟩ := hx
  obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
  exact meetsHansen_of_nat a.toNat (3 * n - 2 * m - 2 * a.toNat) (2 * m + a.toNat - 2 * n)

/-- Every edge-count tuple in `InFamilyF7Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n` and `n - 1 ≤ m`. -/
theorem meetsHansenConditions_of_inFamilyF7Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF7Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF7Counts_def] at hx
  rcases hx with ⟨hm, hvec⟩ | ⟨rfl, hvec⟩ | ⟨rfl, hvec | hvec | ⟨hn8, hvec⟩⟩ |
      ⟨hmgt, hm2, hvec | hvec⟩
  · exact meetsHansenConditions_of_inFamilyF2Counts (Or.inl ⟨hm, hvec⟩) hn hm1
  · exact meetsHansenConditions_of_inFamilyF2Counts (Or.inr (Or.inl ⟨rfl, hvec⟩)) hn hm1
  · exact meetsHansenConditions_of_inFamilyF2Counts
      (Or.inr (Or.inr (Or.inl ⟨rfl, hvec⟩))) hn hm1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 1 (x.x22 + 2) 3
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 2 (x.x22 + 2) 4
  · exact meetsHansenConditions_of_inFamilyF2Counts
      (Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, hvec⟩))) hn hm1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 1 (3 * n - 2 * m - 2) (2 * m - 2 * n + 1)

/-- Every edge-count tuple in `InFamilyF8Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n`, `n - 1 ≤ m`, and `2 * m + 3 ≤ 3 * n`. -/
theorem meetsHansenConditions_of_inFamilyF8Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF8Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF8Counts_iff_int] at hx
  split_ifs at hx with h1 h2 h3
  · rcases hx with hvec | hvec
    · exact meetsHansenConditions_of_inFamilyF2Counts (Or.inl ⟨by omega, hvec⟩) hn hm1
    · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
      exact meetsHansen_of_nat 3 (x.x22 + 3) 1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hx
    exact meetsHansen_of_nat 2 (m - 4) 2
  · obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨h12, h13, h22, h23, h33⟩ :
        x.x12 = 1 ∧ x.x13 = 0 ∧ x.x22 = 1 ∧ x.x23 = 3 ∧ x.x33 = 3 := by
      rw [hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact meetsHansen_of_nat 1 3 3
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    have hq1 : 3 * (x.x12 : ℤ) + ((m % 3 : ℕ) : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) := by
      rw [h12]; omega
    have hq3 : 3 * (x.x33 : ℤ) + ((m % 3 : ℕ) : ℤ) = 7 * (m : ℤ) - 6 * (n : ℤ) := by
      rw [h33]; omega
    have hn3 : 3 * ((x.x23 + 2 * x.x33) / 3) = x.x13 + x.x23 + 2 * x.x33 := by omega
    exact meetsHansen_of_nat x.x12 (x.x12 + x.x22) ((x.x23 + 2 * x.x33) / 3) (hn3 := hn3)

/-- Every edge-count tuple in `InFamilyF9Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n`, `n - 1 ≤ m`, and `2 * m + 3 ≤ 3 * n`. -/
theorem meetsHansenConditions_of_inFamilyF9Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF9Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF9Counts_def] at hx
  rcases hx with ⟨_, _, h13, h23, h12, h22, h33⟩ | ⟨h65, _, hvec⟩
  · have hc5_aux : (m + x.x33) / 3 + min (x.x23 / 2) 1 ≤ x.x23 + x.x33 + 1 := by
      by_cases hm9 : m ≤ 9
      · interval_cases m <;> omega
      · omega
    exact meetsHansen_of_nat x.x13 (x.x23 / 2) ((m + x.x33) / 3) (hc5 := hc5_aux)
  · exact meetsHansen_densePair hn hm2 (by omega) hvec

/-- Every edge-count tuple in `InFamilyF10Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n`, `n - 1 ≤ m`, and `2 * m + 3 ≤ 3 * n`. -/
theorem meetsHansenConditions_of_inFamilyF10Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF10Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF10Counts_def] at hx
  rcases hx with ⟨_, h56, hm3, h13, h23, h12, h22, h33⟩ |
      ⟨_, h56, hm3, h13, h23, h12, h22, h33⟩ |
      ⟨_, h56, hm3, h13, h23, h12, h22, h33⟩ |
      ⟨h56, hvec⟩ | ⟨h65, _, hvec⟩
  · exact meetsHansenConditions_of_inFamilyF9Counts
      (Or.inl ⟨by omega, by omega, by dsimp; omega, by dsimp; omega, h12, h22, by omega⟩)
      hn hm1 hm2
  · exact meetsHansen_of_nat x.x13 (1 + x.x23 / 2) ((m - 1) / 3)
  · exact meetsHansenConditions_of_inFamilyF9Counts
      (Or.inl ⟨by omega, by omega, by dsimp; omega, by dsimp; omega, h12, h22, by omega⟩)
      hn hm1 hm2
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 0 ((m + 1) / 2) ((m - 1) / 3)
  · exact meetsHansen_densePair hn hm2 h65 hvec

/-- Every edge-count tuple in `InFamilyF11Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n`, `n - 1 ≤ m`, and `2 * m + 3 ≤ 3 * n`. -/
theorem meetsHansenConditions_of_inFamilyF11Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF11Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF11Counts_def] at hx
  rcases hx with h10 | ⟨_, h56, hm3, ⟨h13, h23, h12, h22, h33⟩ | ⟨h13, h23, h12, h22, h33⟩⟩ |
      ⟨h56, hvec⟩
  · exact meetsHansenConditions_of_inFamilyF10Counts h10 hn hm1 hm2
  · exact meetsHansen_of_nat (1 + x.x13) ((1 + x.x23) / 2) ((m - 1) / 3)
  · exact meetsHansen_of_nat x.x13 (x.x23 / 2) ((m + 2) / 3)
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 1 ((m - 3) / 2) ((m + 2) / 3)

/-- Every edge-count tuple in `InFamilyF12Counts` satisfies `MeetsHansenConditions` under
`7 ≤ n` and `n - 1 ≤ m`. -/
theorem meetsHansenConditions_of_inFamilyF12Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF12Counts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) :
    MeetsHansenConditions n m x := by
  rw [inFamilyF12Counts_def] at hx
  rcases hx with ⟨hm, hvec⟩ | ⟨rfl, hvec⟩ |
      ⟨rfl, ⟨hn8, hvec⟩ | hvec | hvec | hvec | hvec⟩ | ⟨hmgt, hm2, hvec | hvec⟩
  · exact meetsHansenConditions_of_inFamilyF7Counts (Or.inl ⟨hm, hvec⟩) hn hm1
  · exact meetsHansenConditions_of_inFamilyF7Counts (Or.inr (Or.inl ⟨rfl, hvec⟩)) hn hm1
  · exact meetsHansenConditions_of_inFamilyF7Counts
      (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hn8, hvec⟩)⟩))) hn hm1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 2 (n - 6) 4
  · exact meetsHansenConditions_of_inFamilyF7Counts
      (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl hvec)⟩))) hn hm1
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    exact meetsHansen_of_nat 1 (n - 4) 3
  · exact meetsHansenConditions_of_inFamilyF7Counts
      (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hvec⟩))) hn hm1
  · exact meetsHansenConditions_of_inFamilyF7Counts
      (Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, Or.inl hvec⟩))) hn hm1
  · exact meetsHansenConditions_of_inFamilyF7Counts
      (Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, Or.inr hvec⟩))) hn hm1

/-- Every edge-count tuple in `InAZagrebMaxCounts` satisfies `MeetsHansenConditions` under
`7 ≤ n`, `n - 1 ≤ m`, and `2 * m + 3 ≤ 3 * n`. -/
theorem meetsHansenConditions_of_inAZagrebMaxCounts {n m : ℕ} {x : EdgeCounts}
    (hx : InAZagrebMaxCounts n m x) (hn : 7 ≤ n) (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) :
    MeetsHansenConditions n m x := by
  rw [inAZagrebMaxCounts_def] at hx
  split_ifs at hx with h78 h88
  · obtain ⟨rfl, rfl⟩ := h78
    obtain ⟨h12, h13, h22, h23, h33⟩ :
        x.x12 = 1 ∧ x.x13 = 1 ∧ x.x22 = 0 ∧ x.x23 = 1 ∧ x.x33 = 5 := by
      rw [hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact meetsHansen_of_nat 2 1 4
  · obtain ⟨rfl, rfl⟩ := h88
    obtain ⟨h12, h13, h22, h23, h33⟩ :
        x.x12 = 2 ∧ x.x13 = 1 ∧ x.x22 = 0 ∧ x.x23 = 2 ∧ x.x33 = 3 := by
      rw [hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact meetsHansen_of_nat 3 2 3
  · exact meetsHansenConditions_of_inFamilyF8Counts hx hn hm1 hm2

/-! ### 2. Realization of Prescribed Count Tuples and Family Nonemptiness -/

/-- Any tuple in `InFamilyF1Counts` is realized by a chemical graph in `familyF1 V`. -/
theorem exists_inFamilyF1_of_inFamilyF1Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF1Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF1 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF1Counts hx hn hm1)
  exact ⟨G, (mem_familyF1_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF2Counts` is realized by a chemical graph in `familyF2 V`. -/
theorem exists_inFamilyF2_of_inFamilyF2Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF2Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF2 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF2Counts hx hn hm1)
  exact ⟨G, (mem_familyF2_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF3Counts` is realized by a chemical graph in `familyF3 V`. -/
theorem exists_inFamilyF3_of_inFamilyF3Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF3Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF3 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF3Counts hx hn hm1)
  exact ⟨G, (mem_familyF3_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF4Counts` is realized by a chemical graph in `familyF4 V`. -/
theorem exists_inFamilyF4_of_inFamilyF4Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF4Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF4 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF4Counts hx hn hm1 hm2)
  exact ⟨G, (mem_familyF4_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF5Counts` is realized by a chemical graph in `familyF5 V`. -/
theorem exists_inFamilyF5_of_inFamilyF5Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF5Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF5 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF5Counts hx hn hm1)
  exact ⟨G, (mem_familyF5_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF6Counts` is realized by a chemical graph in `familyF6 V`. -/
theorem exists_inFamilyF6_of_inFamilyF6Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF6Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF6 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF6Counts hx hn hm1)
  exact ⟨G, (mem_familyF6_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF7Counts` is realized by a chemical graph in `familyF7 V`. -/
theorem exists_inFamilyF7_of_inFamilyF7Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF7Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF7 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF7Counts hx hn hm1)
  exact ⟨G, (mem_familyF7_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF8Counts` is realized by a chemical graph in `familyF8 V`. -/
theorem exists_inFamilyF8_of_inFamilyF8Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF8Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF8 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF8Counts hx hn hm1 hm2)
  exact ⟨G, (mem_familyF8_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF9Counts` is realized by a chemical graph in `familyF9 V`. -/
theorem exists_inFamilyF9_of_inFamilyF9Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF9Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF9 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF9Counts hx hn hm1 hm2)
  exact ⟨G, (mem_familyF9_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF10Counts` is realized by a chemical graph in `familyF10 V`. -/
theorem exists_inFamilyF10_of_inFamilyF10Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF10Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF10 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF10Counts hx hn hm1 hm2)
  exact ⟨G, (mem_familyF10_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF11Counts` is realized by a chemical graph in `familyF11 V`. -/
theorem exists_inFamilyF11_of_inFamilyF11Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF11Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF11 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF11Counts hx hn hm1 hm2)
  exact ⟨G, (mem_familyF11_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InFamilyF12Counts` is realized by a chemical graph in `familyF12 V`. -/
theorem exists_inFamilyF12_of_inFamilyF12Counts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InFamilyF12Counts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ familyF12 V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inFamilyF12Counts hx hn hm1)
  exact ⟨G, (mem_familyF12_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Any tuple in `InAZagrebMaxCounts` is realized by a chemical graph in `aZagrebMaxFamily V`. -/
theorem exists_aZagrebMaxFamily_of_inAZagrebMaxCounts {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) {x : EdgeCounts}
    (hx : InAZagrebMaxCounts (Fintype.card V) m x) :
    ∃ G : SimpleGraph V, G ∈ aZagrebMaxFamily V ∧ G.edgeSet.ncard = m ∧ edgeCounts G = x := by
  obtain ⟨G, hG, hGm, hGx⟩ := (exists_chemicalGraph_iff_meetsHansenConditions hn hm2 x).mpr
    (meetsHansenConditions_of_inAZagrebMaxCounts hx hn hm1 hm2)
  exact ⟨G, (mem_aZagrebMaxFamily_iff G).mpr ⟨hG, hGm.symm ▸ hGx.symm ▸ hx⟩, hGm, hGx⟩

/-- Family `F_2` is contained in `F_5`. -/
theorem familyF2_subset_familyF5 (V : Type*) [Fintype V] : familyF2 V ⊆ familyF5 V := by
  intro G hG
  rw [mem_familyF2_iff] at hG; rw [mem_familyF5_iff]
  refine ⟨hG.1, ?_⟩
  have h2 := hG.2; rw [inFamilyF2Counts_def] at h2; rw [inFamilyF5Counts_def]
  rcases h2 with h | h | h | ⟨hmgt, hm2, hvec⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, Or.inr h.2⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨hmgt, hm2,
      3 * (Fintype.card V : ℤ) - 2 * (G.edgeSet.ncard : ℤ) - 1,
      by rw [max_le_iff]; omega, le_rfl, ?_⟩))
    rw [hvec]; ext <;> dsimp only <;> omega

/-- Family `F_2` is contained in `F_7`. -/
theorem familyF2_subset_familyF7 (V : Type*) [Fintype V] : familyF2 V ⊆ familyF7 V := by
  intro G hG
  rw [mem_familyF2_iff] at hG; rw [mem_familyF7_iff]
  refine ⟨hG.1, ?_⟩
  have h2 := hG.2; rw [inFamilyF2Counts_def] at h2; rw [inFamilyF7Counts_def]
  rcases h2 with h | h | h | ⟨hmgt, hm2, hvec⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, Or.inl h.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, Or.inl hvec⟩))

/-- Family `F_{10}` is contained in `F_{11}`. -/
theorem familyF10_subset_familyF11 (V : Type*) [Fintype V] : familyF10 V ⊆ familyF11 V := by
  intro G hG
  rw [mem_familyF10_iff] at hG; rw [mem_familyF11_iff]
  exact ⟨hG.1, Or.inl hG.2⟩

/-- Family `F_7` is contained in `F_{12}`. -/
theorem familyF7_subset_familyF12 (V : Type*) [Fintype V] : familyF7 V ⊆ familyF12 V := by
  intro G hG
  rw [mem_familyF7_iff] at hG; rw [mem_familyF12_iff]
  refine ⟨hG.1, ?_⟩
  have h7 := hG.2; rw [inFamilyF7Counts_def] at h7; rw [inFamilyF12Counts_def]
  rcases h7 with h | h | ⟨hm, h3 | h3 | h3⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr (Or.inr h3)))⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inl h3))⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hm, Or.inl h3⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Nonemptiness of `familyF1 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF1 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF1 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases heven : Even n
  · obtain ⟨k, hk⟩ := heven
    let x : EdgeCounts := ⟨0, (3 * n - 2 * m) / 2, 0, 0, (4 * m - 3 * n) / 2⟩
    have hx : InFamilyF1Counts n m x := by
      rw [inFamilyF1Counts_def]
      split_ifs with h'
      · exact ⟨by dsimp [x]; omega, by dsimp [x]; omega, rfl, rfl, rfl⟩
      · exact absurd ⟨k, hk⟩ h'
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF1_of_inFamilyF1Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    obtain ⟨k, hk⟩ := hodd
    let x : EdgeCounts := ⟨0, (3 * n - 2 * m - 1) / 2, 0, 2, (4 * m - 3 * n - 3) / 2⟩
    have hx : InFamilyF1Counts n m x := by
      rw [inFamilyF1Counts_def]
      split_ifs
      exact ⟨by dsimp [x]; omega, by dsimp [x]; omega, rfl, rfl, rfl⟩
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF1_of_inFamilyF1Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF2 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF2 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF2 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases h1 : m = n - 1
  · let x : EdgeCounts := ⟨2, 0, m - 2, 0, 0⟩
    have hx : InFamilyF2Counts n m x := by
      rw [inFamilyF2Counts_def]
      refine Or.inl ⟨by omega, ?_⟩
      ext <;> simp [x]; omega
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF2_of_inFamilyF2Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩
  · by_cases h2 : m = n
    · let x : EdgeCounts := ⟨0, 0, m, 0, 0⟩
      have hx : InFamilyF2Counts n m x := by
        rw [inFamilyF2Counts_def]
        exact Or.inr (Or.inl ⟨h2, by ext <;> simp [x]⟩)
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF2_of_inFamilyF2Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩
    · by_cases h3 : m = n + 1
      · let x : EdgeCounts := ⟨0, 0, m - 5, 4, 1⟩
        have hx : InFamilyF2Counts n m x := by
          rw [inFamilyF2Counts_def]
          refine Or.inr (Or.inr (Or.inl ⟨h3, ?_⟩))
          ext <;> simp [x]; omega
        obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF2_of_inFamilyF2Counts hn hm1 hm2 hx
        exact ⟨G, hG, hGm⟩
      · let x : EdgeCounts := ⟨0, 0, 3 * n - 2 * m - 1, 2, 3 * m - 3 * n - 1⟩
        have hx : InFamilyF2Counts n m x := by
          rw [inFamilyF2Counts_def]
          refine Or.inr (Or.inr (Or.inr ⟨by omega, hm2, ?_⟩))
          ext <;> simp [x] <;> omega
        obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF2_of_inFamilyF2Counts hn hm1 hm2 hx
        exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF3 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF3 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF3 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases heven : Even n
  · obtain ⟨k, hk⟩ := heven
    let x : EdgeCounts := ⟨0, (3 * n - 2 * m) / 2, 0, 0, (4 * m - 3 * n) / 2⟩
    have hx : InFamilyF3Counts n m x := by
      rw [inFamilyF3Counts_def]; split_ifs with h'
      · exact ⟨by dsimp [x]; omega, by dsimp [x]; omega, rfl, rfl, rfl⟩
      · exact absurd ⟨k, hk⟩ h'
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF3_of_inFamilyF3Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    obtain ⟨k, hk⟩ := hodd
    let x : EdgeCounts := ⟨1, (3 * n - 2 * m - 3) / 2, 0, 1, (4 * m - 3 * n - 1) / 2⟩
    have hx : InFamilyF3Counts n m x := by
      rw [inFamilyF3Counts_def]; split_ifs
      exact ⟨by dsimp [x]; omega, by dsimp [x]; omega, rfl, rfl, rfl⟩
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF3_of_inFamilyF3Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF4 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF4 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF4 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases h1 : m = n - 1
  · let x : EdgeCounts := ⟨2, 0, m - 2, 0, 0⟩
    have hx : InFamilyF4Counts n m x := by
      rw [inFamilyF4Counts_def]; refine Or.inl ⟨by omega, ?_⟩
      ext <;> simp [x]; omega
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF4_of_inFamilyF4Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩
  · by_cases h2 : 5 * m < 6 * n
    · let x : EdgeCounts := ⟨0, 0, 6 * n - 5 * m, 6 * m - 6 * n, 0⟩
      have hx : InFamilyF4Counts n m x := by
        rw [inFamilyF4Counts_def]; refine Or.inr (Or.inl ⟨by omega, h2, ?_⟩)
        ext <;> simp [x] <;> omega
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF4_of_inFamilyF4Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩
    · let x : EdgeCounts := ⟨0, 0, 0, 6 * n - 4 * m, 5 * m - 6 * n⟩
      have hx : InFamilyF4Counts n m x := by
        rw [inFamilyF4Counts_def]; refine Or.inr (Or.inr ⟨by omega, hm2, ?_⟩)
        ext <;> simp [x] <;> omega
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF4_of_inFamilyF4Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF5 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF5 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF5 V ∧ G.edgeSet.ncard = m := by
  obtain ⟨G, hG, hGm⟩ := exists_mem_familyF2 hn hm1 hm2
  exact ⟨G, familyF2_subset_familyF5 V hG, hGm⟩

/-- Nonemptiness of `familyF6 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF6 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF6 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  let a : ℤ := max 0 ((6 * (n : ℤ) - 5 * (m : ℤ) + 2) / 3)
  have ha0 : 0 ≤ a := le_max_left _ _
  have h65 : 6 * (n : ℤ) - 5 * (m : ℤ) ≤ 3 * a := by omega
  have h32 : 2 * a ≤ 3 * (n : ℤ) - 2 * (m : ℤ) := by
    by_cases hm : m = n - 1
    · subst hm; by_cases hn7 : n = 7 <;> omega
    · omega
  let x : EdgeCounts := ⟨0, a.toNat, 0, (6 * (n : ℤ) - 4 * (m : ℤ) - 4 * a).toNat,
    (5 * (m : ℤ) - 6 * (n : ℤ) + 3 * a).toNat⟩
  have hx : InFamilyF6Counts n m x := by
    rw [inFamilyF6Counts_iff_int]
    refine ⟨a, ha0, h65, h32, ?_⟩
    ext <;> simp [x] <;> omega
  obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF6_of_inFamilyF6Counts hn hm1 hm2 hx
  exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF7 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF7 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF7 V ∧ G.edgeSet.ncard = m := by
  obtain ⟨G, hG, hGm⟩ := exists_mem_familyF2 hn hm1 hm2
  exact ⟨G, familyF2_subset_familyF7 V hG, hGm⟩

/-- Nonemptiness of `familyF8 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF8 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF8 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases h1 : m + 1 = n ∧ n ∈ ({7, 8, 9} : Set ℕ)
  · let x : EdgeCounts := ⟨2, 0, m - 2, 0, 0⟩
    have hx : InFamilyF8Counts n m x := by
      rw [inFamilyF8Counts_iff_int]; split_ifs
      exact Or.inl (by ext <;> simp [x]; omega)
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩
  · by_cases h2 : m = n ∧ n ∈ ({7, 8} : Set ℕ)
    · let x : EdgeCounts := ⟨2, 0, m - 7, 4, 1⟩
      have hx : InFamilyF8Counts n m x := by
        rw [inFamilyF8Counts_iff_int]; split_ifs
        ext <;> simp [x]; omega
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩
    · by_cases h3 : n = 7 ∧ m = 8
      · let x : EdgeCounts := ⟨1, 0, 1, 3, 3⟩
        have hx : InFamilyF8Counts n m x := by
          rw [inFamilyF8Counts_iff_int]; split_ifs; rfl
        obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn hm1 hm2 hx
        exact ⟨G, hG, hGm⟩
      · have h1' := h1; have h2' := h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1' h2'
        let x : EdgeCounts := ⟨(3 * n - 2 * m) / 3, 0, m % 3,
          (3 * n - 2 * m) / 3, (7 * m - 6 * n) / 3⟩
        have hx : InFamilyF8Counts n m x := by
          rw [inFamilyF8Counts_iff_int]
          split_ifs
          ext <;> simp [x] <;> omega
        obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn hm1 hm2 hx
        exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF9 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF9 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF9 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases h56 : 5 * m ≤ 6 * n + 2
  · let r := (2 * m) % 3
    let x : EdgeCounts := ⟨0, ((6 * (n : ℤ) - 5 * (m : ℤ) + (r : ℤ)) / 3).toNat, 0,
      ((8 * (m : ℤ) - 6 * (n : ℤ) - 4 * (r : ℤ)) / 3).toNat, r⟩
    have hx : InFamilyF9Counts n m x := by
      rw [inFamilyF9Counts_def]
      refine Or.inl ⟨by omega, h56, ?_, ?_, rfl, rfl, rfl⟩
      · dsimp [x, r]; omega
      · dsimp [x, r]; omega
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF9_of_inFamilyF9Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩
  · let x : EdgeCounts := ⟨0, 0, 0, 6 * n - 4 * m, 5 * m - 6 * n⟩
    have hx : InFamilyF9Counts n m x := by
      rw [inFamilyF9Counts_def]
      refine Or.inr ⟨by omega, hm2, ?_⟩
      ext <;> simp [x] <;> omega
    obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF9_of_inFamilyF9Counts hn hm1 hm2 hx
    exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF10 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF10 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF10 V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases h56 : 5 * m + 2 ≤ 6 * n
  · rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm3 | hm3 | hm3
    · let x : EdgeCounts := ⟨0, (6 * n - 5 * m) / 3, 0, (8 * m - 6 * n) / 3, 0⟩
      have hx : InFamilyF10Counts n m x := by
        rw [inFamilyF10Counts_def]
        exact Or.inl ⟨by omega, h56, hm3, by dsimp [x]; omega, by dsimp [x]; omega, rfl, rfl, rfl⟩
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF10_of_inFamilyF10Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩
    · let x : EdgeCounts := ⟨0, (6 * n - 5 * m - 1) / 3, 1, (8 * m - 6 * n - 2) / 3, 0⟩
      have hx : InFamilyF10Counts n m x := by
        rw [inFamilyF10Counts_def]
        exact Or.inr (Or.inl ⟨by omega, h56, hm3,
          by dsimp [x]; omega, by dsimp [x]; omega, rfl, rfl, rfl⟩)
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF10_of_inFamilyF10Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩
    · let x : EdgeCounts := ⟨0, (6 * n - 5 * m + 1) / 3, 0, (8 * m - 6 * n - 4) / 3, 1⟩
      have hx : InFamilyF10Counts n m x := by
        rw [inFamilyF10Counts_def]
        exact Or.inr (Or.inr (Or.inl ⟨by omega, h56, hm3,
          by dsimp [x]; omega, by dsimp [x]; omega, rfl, rfl, rfl⟩))
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF10_of_inFamilyF10Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩
  · by_cases heq : 5 * m + 1 = 6 * n
    · let x : EdgeCounts := ⟨0, 0, 1, m - 1, 0⟩
      have hx : InFamilyF10Counts n m x := by
        rw [inFamilyF10Counts_def]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨heq, ?_⟩)))
        ext <;> simp [x]; omega
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF10_of_inFamilyF10Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩
    · let x : EdgeCounts := ⟨0, 0, 0, 6 * n - 4 * m, 5 * m - 6 * n⟩
      have hx : InFamilyF10Counts n m x := by
        rw [inFamilyF10Counts_def]
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hm2, ?_⟩)))
        ext <;> simp [x] <;> omega
      obtain ⟨G, hG, hGm, _⟩ := exists_inFamilyF10_of_inFamilyF10Counts hn hm1 hm2 hx
      exact ⟨G, hG, hGm⟩

/-- Nonemptiness of `familyF11 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF11 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF11 V ∧ G.edgeSet.ncard = m := by
  obtain ⟨G, hG, hGm⟩ := exists_mem_familyF10 hn hm1 hm2
  exact ⟨G, familyF10_subset_familyF11 V hG, hGm⟩

/-- Nonemptiness of `familyF12 V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_familyF12 {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ familyF12 V ∧ G.edgeSet.ncard = m := by
  obtain ⟨G, hG, hGm⟩ := exists_mem_familyF7 hn hm1 hm2
  exact ⟨G, familyF7_subset_familyF12 V hG, hGm⟩

/-- Nonemptiness of `aZagrebMaxFamily V` for every order `n ≥ 7` and valid chemical size `m`. -/
theorem exists_mem_aZagrebMaxFamily {V : Type*} [Fintype V] {m : ℕ}
    (hn : 7 ≤ Fintype.card V) (hm1 : Fintype.card V - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V) :
    ∃ G : SimpleGraph V, G ∈ aZagrebMaxFamily V ∧ G.edgeSet.ncard = m := by
  set n := Fintype.card V
  by_cases h78 : n = 7 ∧ m = 8
  · obtain ⟨G, hG, hGm, _⟩ := exists_aZagrebMaxFamily_of_inAZagrebMaxCounts hn hm1 hm2
      (x := ⟨1, 1, 0, 1, 5⟩) (by
        rw [inAZagrebMaxCounts_def]; split_ifs with ha
        · rfl
        · exfalso; exact ha h78)
    exact ⟨G, hG, hGm⟩
  · by_cases h88 : n = 8 ∧ m = 8
    · obtain ⟨G, hG, hGm, _⟩ := exists_aZagrebMaxFamily_of_inAZagrebMaxCounts hn hm1 hm2
        (x := ⟨2, 1, 0, 2, 3⟩) (by
          rw [inAZagrebMaxCounts_def]; split_ifs with ha
          · exfalso; exact h78 ha
          · rfl)
      exact ⟨G, hG, hGm⟩
    · obtain ⟨G, hG, hGm⟩ := exists_mem_familyF8 hn hm1 hm2
      rw [mem_familyF8_iff] at hG
      refine ⟨G, (mem_aZagrebMaxFamily_iff G).mpr ⟨hG.1, ?_⟩, hGm⟩
      rw [inAZagrebMaxCounts_def, hGm,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h78),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h88), ← hGm]
      exact hG.2

/-! ### 3. Explicit `F₁` Cycle-Plus-Matching Construction -/

/-- Vertex type `Fin (m - n / 2) ⊕ Fin ((3 * n - 2 * m) / 2)` for the explicit `F_1`
construction when `Even n`, `8 ≤ n`, `n ≤ m`, and `2 * m + 3 ≤ 3 * n`. -/
abbrev CyclePlusMatchingVert (n m : ℕ) : Type :=
  Fin (m - n / 2) ⊕ Fin ((3 * n - 2 * m) / 2)

/-- Target cycle index `v_i` receiving the `t`-th pendant vertex in `explicitF1Graph n m`. -/
def explicitF1PendantTarget (n m t : ℕ) : ℕ :=
  let k := m - n
  let s := (m - n / 2 + 1) / 2
  if t < s - k then k + t else k + s + (t - (s - k))

theorem explicitF1PendantTarget_def (n m t : ℕ) :
    explicitF1PendantTarget n m t =
      let k := m - n
      let s := (m - n / 2 + 1) / 2
      if t < s - k then k + t else k + s + (t - (s - k)) := by rfl

private def explicitF1PendantInv (n m i : ℕ) : ℕ :=
  let k := m - n
  let s := (m - n / 2 + 1) / 2
  if i < s then i - k else (s - k) + (i - (k + s))

private lemma explicitF1PendantTarget_lt {n m t : ℕ} (heven : Even n) (hm1 : n ≤ m)
    (ht : t < (3 * n - 2 * m) / 2) :
    explicitF1PendantTarget n m t < m - n / 2 := by
  obtain ⟨h, hh⟩ := heven
  dsimp only [explicitF1PendantTarget]
  split_ifs <;> omega

private lemma explicitF1PendantInv_lt {n m i : ℕ} (heven : Even n) (hm1 : n ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * n) (hi : i < m - n / 2) (h1 : ¬ i < m - n)
    (h2 : ¬ ((m - n / 2 + 1) / 2 ≤ i ∧ i < m - n + (m - n / 2 + 1) / 2)) :
    explicitF1PendantInv n m i < (3 * n - 2 * m) / 2 := by
  obtain ⟨h, hh⟩ := heven
  dsimp only [explicitF1PendantInv]
  split_ifs <;> omega

private lemma explicitF1PendantTarget_inv {n m i : ℕ} (h1 : ¬ i < m - n)
    (h2 : ¬ ((m - n / 2 + 1) / 2 ≤ i ∧ i < m - n + (m - n / 2 + 1) / 2)) :
    explicitF1PendantTarget n m (explicitF1PendantInv n m i) = i := by
  dsimp only [explicitF1PendantTarget, explicitF1PendantInv]
  split_ifs <;> omega

private lemma explicitF1PendantInv_target {n m t i : ℕ}
    (hi : i = explicitF1PendantTarget n m t) :
    ¬ i < m - n ∧
      ¬ ((m - n / 2 + 1) / 2 ≤ i ∧ i < m - n + (m - n / 2 + 1) / 2) ∧
      explicitF1PendantInv n m i = t := by
  subst hi
  dsimp only [explicitF1PendantTarget, explicitF1PendantInv]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- Explicit chemical graph in `familyF1` (for `Even n`, `8 ≤ n`, `n ≤ m`, `2 * m + 3 ≤ 3 * n`)
built from a cycle on `m - n / 2` vertices, a matching of `m - n` chords
`v_i v_{⌈(2m-n)/4⌉ + i}` (`1 ≤ i ≤ m - n` in `1`-based indexing, correcting the `1 < i ≤ m - n`
indexing typo in `main.tex`), and `(3 * n - 2 * m) / 2` pendant
vertices. -/
def explicitF1Graph (n m : ℕ) : SimpleGraph (CyclePlusMatchingVert n m) :=
  SimpleGraph.fromRel fun a b ↦ match a, b with
    | .inl i, .inl j =>
        (SimpleGraph.cycleGraph (m - n / 2)).Adj i j ∨
          (i.1 < m - n ∧ j.1 = i.1 + (m - n / 2 + 1) / 2)
    | .inl i, .inr t => i.1 = explicitF1PendantTarget n m t.1
    | _, _ => False

theorem explicitF1Graph_def (n m : ℕ) :
    explicitF1Graph n m = SimpleGraph.fromRel fun a b ↦ match a, b with
      | .inl i, .inl j =>
          (SimpleGraph.cycleGraph (m - n / 2)).Adj i j ∨
            (i.1 < m - n ∧ j.1 = i.1 + (m - n / 2 + 1) / 2)
      | .inl i, .inr t => i.1 = explicitF1PendantTarget n m t.1
      | _, _ => False := by rfl

@[simp] theorem explicitF1Graph_adj_inl_inl {n m : ℕ} (i j : Fin (m - n / 2)) :
    (explicitF1Graph n m).Adj (.inl i) (.inl j) ↔
      (SimpleGraph.cycleGraph (m - n / 2)).Adj i j ∨
        (i.1 < m - n ∧ j.1 = i.1 + (m - n / 2 + 1) / 2) ∨
        (j.1 < m - n ∧ i.1 = j.1 + (m - n / 2 + 1) / 2) := by
  rw [explicitF1Graph_def, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  · intro heq
    have hij : i = j := Sum.inl.inj heq
    subst hij
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact (SimpleGraph.cycleGraph (m - n / 2)).loopless.irrefl i h
    · have : 0 < m - n / 2 := i.pos; omega
    · have : 0 < m - n / 2 := i.pos; omega
  · rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

@[simp] theorem explicitF1Graph_adj_inl_inr {n m : ℕ} (i : Fin (m - n / 2))
    (t : Fin ((3 * n - 2 * m) / 2)) :
    (explicitF1Graph n m).Adj (.inl i) (.inr t) ↔
      i.1 = explicitF1PendantTarget n m t.1 := by
  simp [explicitF1Graph_def]

@[simp] theorem explicitF1Graph_adj_inr_inl {n m : ℕ} (t : Fin ((3 * n - 2 * m) / 2))
    (i : Fin (m - n / 2)) :
    (explicitF1Graph n m).Adj (.inr t) (.inl i) ↔
      i.1 = explicitF1PendantTarget n m t.1 := by
  rw [SimpleGraph.adj_comm, explicitF1Graph_adj_inl_inr]

@[simp] theorem explicitF1Graph_adj_inr_inr {n m : ℕ}
    (t₁ t₂ : Fin ((3 * n - 2 * m) / 2)) :
    ¬ (explicitF1Graph n m).Adj (.inr t₁) (.inr t₂) := by
  simp [explicitF1Graph_def]

private def finPred {c : ℕ} (i : Fin c) : Fin c :=
  ⟨(i.1 + (c - 1)) % c, Nat.mod_lt _ i.pos⟩

private lemma finPred_add_one {c : ℕ} [NeZero c] (hc : 2 ≤ c) (i : Fin c) :
    finPred i + 1 = i := by
  apply Fin.ext
  have hi : i.1 < c := i.isLt
  have h1 : (1 : Fin c).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1]
  dsimp only [finPred]
  rw [Nat.mod_add_mod]
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have heq : i.1 + (c - 1) + 1 = c + i.1 := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hi]

private lemma eq_finPred_iff_add_one_eq {c : ℕ} [NeZero c] (hc : 2 ≤ c) (i j : Fin c) :
    j = finPred i ↔ i = j + 1 := by
  refine ⟨fun h ↦ h ▸ (finPred_add_one hc i).symm, fun h ↦ ?_⟩
  apply Fin.ext
  have hj : j.1 < c := j.isLt
  have h1 : (1 : Fin c).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hv : i.1 = (j.1 + 1) % c := by rw [h, Fin.val_add, h1]
  dsimp only [finPred]
  rw [hv]
  by_cases hj1 : j.1 + 1 < c
  · rw [Nat.mod_eq_of_lt hj1]
    have heq : j.1 + 1 + (c - 1) = c + j.1 := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · have hjc : j.1 + 1 = c := by omega
    rw [hjc, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private lemma finPred_ne_add_one {c : ℕ} [NeZero c] (hc : 4 ≤ c) (i : Fin c) :
    finPred i ≠ i + 1 := by
  intro h
  have hi := i.isLt
  have h1 : (1 : Fin c).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hv : (i.1 + (c - 1)) % c = (i.1 + 1) % c := by
    have := congrArg Fin.val h
    rwa [Fin.val_add, h1] at this
  by_cases h0 : i.1 = 0 <;> by_cases htop : i.1 + 1 < c
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · omega
  · have heq : i.1 + (c - 1) = c + (i.1 - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt htop] at hv; omega
  · have hitop : i.1 + 1 = c := by omega
    have heq : i.1 + (c - 1) = c + (c - 2) := by omega
    rw [hitop, Nat.mod_self, heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma cycleGraph_adj_iff_finPred_or_add {c : ℕ} [NeZero c] (hc : 4 ≤ c) (i j : Fin c) :
    (SimpleGraph.cycleGraph c).Adj i j ↔ j = finPred i ∨ j = i + 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with hj | hi
    · exact Or.inr hj
    · exact Or.inl ((eq_finPred_iff_add_one_eq (by omega) i j).mpr hi)
  · rcases h with rfl | rfl
    · simpa [finPred_add_one (by omega) i] using
        (TauCeti.cycleGraph_adj_add_one (by omega) (finPred i)).symm
    · exact TauCeti.cycleGraph_adj_add_one (by omega) i

private lemma not_cycleGraph_adj_of_chord {c : ℕ} [NeZero c] (hc : 4 ≤ c) {i j : Fin c}
    (hdiff : i.1 + 2 ≤ j.1) (hhi : j.1 + 2 ≤ c) :
    ¬ (SimpleGraph.cycleGraph c).Adj i j := by
  intro hadj
  have h1 : (1 : Fin c).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hi
  · have hvj : (i + 1).1 = (i.1 + 1) % c := by rw [Fin.val_add, h1]
    rw [Nat.mod_eq_of_lt (by omega)] at hvj; omega
  · have hvi : i.1 = (j.1 + 1) % c := by rw [hi, Fin.val_add, h1]
    rw [Nat.mod_eq_of_lt (by omega)] at hvi; omega

private lemma explicitF1Graph_ncard_neighborSet_inr {n m : ℕ} (heven : Even n) (hm1 : n ≤ m)
    (t : Fin ((3 * n - 2 * m) / 2)) :
    ((explicitF1Graph n m).neighborSet (.inr t)).ncard = 1 := by
  have ht : explicitF1PendantTarget n m t.1 < m - n / 2 :=
    explicitF1PendantTarget_lt heven hm1 t.isLt
  have hset : (explicitF1Graph n m).neighborSet (.inr t) =
      {.inl ⟨explicitF1PendantTarget n m t.1, ht⟩} := by
    ext (i | u)
    · simp only [SimpleGraph.mem_neighborSet, explicitF1Graph_adj_inr_inl,
        Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
    · simp
  rw [hset, Set.ncard_singleton]

private lemma explicitF1Graph_ncard_neighborSet_inl {n m : ℕ} (heven : Even n) (hn : 8 ≤ n)
    (hm1 : n ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) (i : Fin (m - n / 2)) :
    ((explicitF1Graph n m).neighborSet (.inl i)).ncard = 3 := by
  obtain ⟨h, hh⟩ := heven
  have hev : Even n := ⟨h, hh⟩
  have hi_lt : i.1 < m - n / 2 := i.isLt
  have hc4 : 4 ≤ m - n / 2 := by omega
  have : NeZero (m - n / 2) := ⟨by omega⟩
  let s := (m - n / 2 + 1) / 2
  let third : CyclePlusMatchingVert n m :=
    if h1 : i.1 < m - n then .inl ⟨i.1 + s, by dsimp only [s]; omega⟩
    else if h2 : s ≤ i.1 ∧ i.1 < m - n + s then .inl ⟨i.1 - s, by dsimp only [s]; omega⟩
    else .inr ⟨explicitF1PendantInv n m i.1,
      explicitF1PendantInv_lt hev hm1 hm2 hi_lt h1 (by dsimp only [s] at h2; exact h2)⟩
  have hmem3 : third ∈ (explicitF1Graph n m).neighborSet (.inl i) := by
    rw [SimpleGraph.mem_neighborSet]; dsimp only [third]
    split_ifs with h1 h2
    · exact (explicitF1Graph_adj_inl_inl i _).mpr (Or.inr (Or.inl ⟨h1, rfl⟩))
    · exact (explicitF1Graph_adj_inl_inl i _).mpr
        (Or.inr (Or.inr ⟨by dsimp [s] at *; omega, by dsimp [s] at *; omega⟩))
    · rw [explicitF1Graph_adj_inl_inr]
      exact (explicitF1PendantTarget_inv h1 (by dsimp only [s] at h2; exact h2)).symm
  have hne12 : (Sum.inl (finPred i) : CyclePlusMatchingVert n m) ≠ .inl (i + 1) :=
    fun h' ↦ finPred_ne_add_one hc4 i (Sum.inl.inj h')
  have hne3 : third ≠ .inl (finPred i) ∧ third ≠ .inl (i + 1) := by
    dsimp only [third]
    split_ifs with h1 h2
    · have hnot : ¬ (SimpleGraph.cycleGraph (m - n / 2)).Adj i ⟨i.1 + s, by omega⟩ :=
        not_cycleGraph_adj_of_chord hc4 (by dsimp [s]; omega) (by dsimp [s]; omega)
      rw [cycleGraph_adj_iff_finPred_or_add hc4] at hnot
      exact ⟨fun heq ↦ hnot (Or.inl (Sum.inl.inj heq)),
        fun heq ↦ hnot (Or.inr (Sum.inl.inj heq))⟩
    · have hnot : ¬ (SimpleGraph.cycleGraph (m - n / 2)).Adj ⟨i.1 - s, by omega⟩ i :=
        not_cycleGraph_adj_of_chord hc4 (by dsimp [s]; omega) (by dsimp [s] at h2; omega)
      rw [SimpleGraph.adj_comm, cycleGraph_adj_iff_finPred_or_add hc4] at hnot
      exact ⟨fun heq ↦ hnot (Or.inl (Sum.inl.inj heq)),
        fun heq ↦ hnot (Or.inr (Sum.inl.inj heq))⟩
    · exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
  have hset : (explicitF1Graph n m).neighborSet (.inl i) =
      {.inl (finPred i), .inl (i + 1), third} := by
    ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rcases v with j | t
      · rw [SimpleGraph.mem_neighborSet, explicitF1Graph_adj_inl_inl] at hv
        rcases hv with hcyc | ⟨hi, hj⟩ | ⟨hj, hi⟩
        · rw [cycleGraph_adj_iff_finPred_or_add hc4] at hcyc
          rcases hcyc with rfl | rfl <;> simp
        · right; right; dsimp only [third]
          rw [dite_eq_left hi]
          exact congrArg Sum.inl (Fin.ext hj)
        · right; right; dsimp only [third]
          have hn1 : ¬ i.1 < m - n := by omega
          have h2 : s ≤ i.1 ∧ i.1 < m - n + s := by dsimp only [s]; omega
          rw [dite_eq_right hn1, dite_eq_left h2]
          exact congrArg Sum.inl (Fin.ext (by dsimp only [s]; omega))
      · rw [SimpleGraph.mem_neighborSet, explicitF1Graph_adj_inl_inr] at hv
        right; right; dsimp only [third]
        obtain ⟨hnot1, hnot2, hinv⟩ := explicitF1PendantInv_target hv
        have hnot2' : ¬ (s ≤ i.1 ∧ i.1 < m - n + s) := by dsimp only [s]; exact hnot2
        rw [dite_eq_right hnot1, dite_eq_right hnot2']
        exact congrArg Sum.inr (Fin.ext hinv.symm)
    · rcases hv with rfl | rfl | rfl
      · exact (explicitF1Graph_adj_inl_inl i (finPred i)).mpr
          (Or.inl ((cycleGraph_adj_iff_finPred_or_add hc4 i (finPred i)).mpr (Or.inl rfl)))
      · exact (explicitF1Graph_adj_inl_inl i (i + 1)).mpr
          (Or.inl ((cycleGraph_adj_iff_finPred_or_add hc4 i (i + 1)).mpr (Or.inr rfl)))
      · exact hmem3
  rw [hset, Set.ncard_insert_of_notMem (by simp [hne12, hne3.1.symm]),
    Set.ncard_insert_of_notMem (by simp [hne3.2.symm]), Set.ncard_singleton]

/-- Direct size proof for `explicitF1Graph n m` via vertex degrees (`3` on cycle vertices and `1`
on pendant vertices), without invoking Hansen realizability conditions. -/
theorem explicitF1Graph_ncard_edgeSet {n m : ℕ} (heven : Even n) (hn : 8 ≤ n) (hm1 : n ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * n) :
    (explicitF1Graph n m).edgeSet.ncard = m := by
  classical
  obtain ⟨h, hh⟩ := heven
  have hdeg_sum : ∑ v : CyclePlusMatchingVert n m, (explicitF1Graph n m).degree v = 2 * m := by
    rw [Fintype.sum_sum_type]
    have hl : ∑ i : Fin (m - n / 2), (explicitF1Graph n m).degree (.inl i) =
        3 * (m - n / 2) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 3) (fun i _ ↦ by
        rw [← (explicitF1Graph n m).card_neighborFinset_eq_degree,
          ← Set.ncard_coe_finset, (explicitF1Graph n m).coe_neighborFinset]
        exact explicitF1Graph_ncard_neighborSet_inl ⟨h, hh⟩ hn hm1 hm2 i)]
      simp [mul_comm]
    have hr : ∑ t : Fin ((3 * n - 2 * m) / 2), (explicitF1Graph n m).degree (.inr t) =
        (3 * n - 2 * m) / 2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) (fun t _ ↦ by
        rw [← (explicitF1Graph n m).card_neighborFinset_eq_degree,
          ← Set.ncard_coe_finset, (explicitF1Graph n m).coe_neighborFinset]
        exact explicitF1Graph_ncard_neighborSet_inr ⟨h, hh⟩ hm1 t)]
      simp
    rw [hl, hr]; omega
  have h2e := (explicitF1Graph n m).sum_degrees_eq_twice_card_edges
  rw [← Set.ncard_coe_finset, (explicitF1Graph n m).coe_edgeFinset] at h2e
  omega

/-- Direct membership proof `explicitF1Graph n m ∈ familyF1 _` from vertex degrees, without
invoking Hansen realizability conditions. -/
theorem explicitF1Graph_mem_familyF1 {n m : ℕ} (heven : Even n) (hn : 8 ≤ n) (hm1 : n ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * n) :
    explicitF1Graph n m ∈ familyF1 (CyclePlusMatchingVert n m) := by
  classical
  obtain ⟨h, hh⟩ := heven
  have hev : Even n := ⟨h, hh⟩
  have hcard : Fintype.card (CyclePlusMatchingVert n m) = n := by
    simp [CyclePlusMatchingVert]; omega
  have hconn : (explicitF1Graph n m).Connected := by
    have _ : Nonempty (CyclePlusMatchingVert n m) := ⟨.inl ⟨0, by omega⟩⟩
    have hreach_inl : ∀ i j : Fin (m - n / 2),
        (explicitF1Graph n m).Reachable (.inl i) (.inl j) := by
      have hc1 : m - n / 2 = (m - n / 2 - 1) + 1 := by omega
      have hcc : (SimpleGraph.cycleGraph (m - n / 2)).Connected := by
        rw [hc1]; exact SimpleGraph.connected_cycleGraph_add_one
      intro i j; obtain ⟨p⟩ := hcc i j
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b _ hab _ ih =>
        exact ((explicitF1Graph_adj_inl_inl a b).mpr (Or.inl hab)).reachable.trans ih
    have hto : ∀ v : CyclePlusMatchingVert n m,
        (explicitF1Graph n m).Reachable v (.inl ⟨0, by omega⟩) := by
      rintro (i | t)
      · exact hreach_inl i ⟨0, by omega⟩
      · have ht : explicitF1PendantTarget n m t.1 < m - n / 2 :=
          explicitF1PendantTarget_lt hev hm1 t.isLt
        have hadj : (explicitF1Graph n m).Adj (.inr t)
            (.inl ⟨explicitF1PendantTarget n m t.1, ht⟩) :=
          (explicitF1Graph_adj_inr_inl t _).mpr rfl
        exact hadj.reachable.trans (hreach_inl _ ⟨0, by omega⟩)
    exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩
  have hdeg_inl : ∀ i : Fin (m - n / 2), (explicitF1Graph n m).degree (.inl i) = 3 := fun i ↦ by
    rw [← (explicitF1Graph n m).card_neighborFinset_eq_degree,
      ← Set.ncard_coe_finset, (explicitF1Graph n m).coe_neighborFinset]
    exact explicitF1Graph_ncard_neighborSet_inl hev hn hm1 hm2 i
  have hdeg_inr : ∀ t : Fin ((3 * n - 2 * m) / 2),
      (explicitF1Graph n m).degree (.inr t) = 1 := fun t ↦ by
    rw [← (explicitF1Graph n m).card_neighborFinset_eq_degree,
      ← Set.ncard_coe_finset, (explicitF1Graph n m).coe_neighborFinset]
    exact explicitF1Graph_ncard_neighborSet_inr hev hm1 t
  have hdeg3 :
      ∀ v : CyclePlusMatchingVert n m, ((explicitF1Graph n m).neighborSet v).ncard ≤ 3 := by
    rintro (i | t)
    · rw [explicitF1Graph_ncard_neighborSet_inl hev hn hm1 hm2 i]
    · rw [explicitF1Graph_ncard_neighborSet_inr hev hm1 t]; omega
  have hm_eq : (explicitF1Graph n m).edgeSet.ncard = m :=
    explicitF1Graph_ncard_edgeSet hev hn hm1 hm2
  have hchem : IsChemicalGraph (explicitF1Graph n m) := by
    rw [isChemicalGraph_iff_nat, hcard, hm_eq]
    exact ⟨hconn, by omega, hm2, hdeg3⟩
  have hmax : (explicitF1Graph n m).maxDegree ≤ 3 :=
    (explicitF1Graph n m).maxDegree_le_of_forall_degree_le 3 fun v ↦ by
      rcases v with i | t
      · rw [hdeg_inl i]
      · rw [hdeg_inr t]; omega
  have hn2 : (explicitF1Graph n m).degreeCount 2 = 0 := by
    rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro (i | t) _
    · rw [hdeg_inl i]; omega
    · rw [hdeg_inr t]; omega
  have hn1 : (explicitF1Graph n m).degreeCount 1 = (3 * n - 2 * m) / 2 := by
    rw [SimpleGraph.degreeCount_def]
    have hf : (Finset.univ.filter fun v : CyclePlusMatchingVert n m ↦
        (explicitF1Graph n m).degree v = 1) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (i | t)
      · simp [hdeg_inl i]
      · simp [hdeg_inr t]
    rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h1 := degreeCount_one_eq hconn (by omega) hmax
  have h2 := two_mul_degreeCount_two_eq hconn (by omega) hmax
  have hsum := ncard_edgeSet_eq_sum hconn (by omega) hdeg3
  rw [hn2, mul_zero] at h2
  rw [hn1] at h1
  rw [hm_eq] at hsum
  refine (mem_familyF1_iff _).mpr ⟨hchem, ?_⟩
  rw [hcard, hm_eq, inFamilyF1Counts_def, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end Papers.arxiv_2501_02246
