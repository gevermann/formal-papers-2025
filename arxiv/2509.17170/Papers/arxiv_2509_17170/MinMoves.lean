module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2509_17170.Defs
public import Papers.arxiv_2509_17170.Basic
public import Papers.arxiv_2509_17170.Poset
public import Papers.arxiv_2509_17170.MinBounds
public import Papers.arxiv_2509_17170.RightLowering

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimum Number of Moves

Main characterizations and exact formula for the minimum number of Kohnert moves `mc(D)` needed to
reach a minimal diagram in `Min(D)` from a diagram `D`, algorithm optimality for `minPuzzleSeq`,
and the Section 4 worked examples of Koss, Mayers, and Moon.

## Main declarations

- **Highest minimal-diagram cells and maximum empty positions** (Proposition 4.5, Theorem 4.6):
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_max_minimalDiagrams`,
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_sSup_minimalDiagrams`,
  `Papers.arxiv_2509_17170.max_card_emptyPositions_minimalDiagrams`,
  `Papers.arxiv_2509_17170.max_card_emptyPositions_minimalDiagrams_le`.
- **Empty-position change under a Kohnert move** (Lemma 4.7):
  `Papers.arxiv_2509_17170.card_emptyPositions_kohnertMove_bounds`,
  `Papers.arxiv_2509_17170.card_emptyPositions_kohnertMove_add_one_of_topmost`,
  `Papers.arxiv_2509_17170.card_emptyPositions_kohnertMove_of_topmost`.
- **Minimum-moves formulas and algorithm optimality** (Theorem 4.8, Theorem 4.1):
  `Papers.arxiv_2509_17170.minKohnertMoves_eq_card_emptyPositions_sub_max`,
  `Papers.arxiv_2509_17170.minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow`,
  `Papers.arxiv_2509_17170.applyMoves_minPuzzleSeq_mem_minimalDiagrams`,
  `Papers.arxiv_2509_17170.length_minPuzzleSeq_eq_minKohnertMoves`.
- **Worked examples** (Example 4.3, Figure 6, Figure 7):
  `Papers.arxiv_2509_17170.exampleDiagramLower`,
  `Papers.arxiv_2509_17170.rightLowered_exampleDiagramLower_four`,
  `Papers.arxiv_2509_17170.rightLowered_exampleDiagramLower_three`,
  `Papers.arxiv_2509_17170.rightLowered_exampleDiagramLower_two`,
  `Papers.arxiv_2509_17170.rightLowered_exampleDiagramLower_one`,
  `Papers.arxiv_2509_17170.exampleDiagramMin`,
  `Papers.arxiv_2509_17170.minKohnertMoves_exampleDiagramMin`,
  `Papers.arxiv_2509_17170.minKohnertMoves_exampleDiagram₀_via_formula`.

## Source correspondence

- `Paper.tex` (Section `\label{sec:min}`):
  - Lowering example (`\label{ex:lower}`, Figure 6 `\label{fig:lower}`, lines 622–706):
    `exampleDiagramLower`, `rightLowered_exampleDiagramLower_four`–`one`.
  - Highest minimal-diagram cell (`\label{prop:highestcellmin}`, lines 754–771):
    `minMaxTopRow_eq_max_minimalDiagrams`, `minMaxTopRow_eq_sSup_minimalDiagrams`.
  - Maximum empty positions in `Min(D)` (`\label{thm:maxmin}`, lines 775–780):
    `max_card_emptyPositions_minimalDiagrams`.
  - Empty positions under a Kohnert move (`\label{lem:empty}`, lines 788–793):
    `card_emptyPositions_kohnertMove_bounds`,
    `card_emptyPositions_kohnertMove_add_one_of_topmost`,
    `card_emptyPositions_kohnertMove_of_topmost`.
  - Empty-position difference formula (`\label{thm:min}`, lines 795–803):
    `minKohnertMoves_eq_card_emptyPositions_sub_max`.
  - Main minimum-moves formula (`\label{thm:minmain}`, lines 597–599, 809–820):
    `minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow`.
  - Computation example (Figure 7 `\label{fig:mcex}`, lines 822–899): `exampleDiagramMin`,
    `minKohnertMoves_exampleDiagramMin`.
  - Minimum Kohnert move puzzle algorithm optimality (lines 903–919):
    `applyMoves_minPuzzleSeq_mem_minimalDiagrams`,
    `length_minPuzzleSeq_eq_minKohnertMoves`.

## Formalization notes

- In Example 4.3 (line 623), the prose states that `\widehat{D}_1` is formed from `\widehat{D}_2`
  by moves at rows `3` down to `1`, whereas the topmost cell of column `1` is at row `4` and
  Figure 6 depicts cell `(4, 1)` moving to `(2, 1)` (requiring moves at rows `4` down to `1`).
- In Theorem 4.6 (line 776), cardinality bars are omitted around `\mathrm{empty}(\tilde{D})`.
- In Theorem 4.1 (`minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow`), summing over
  `nonemptyCols D` agrees with summing over `1 ≤ j ≤ maxCol D` since empty columns contribute
  `0 - 0 = 0`.
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### Highest Minimal-Diagram Cells and Maximum Empty Positions -/

/-- For any nonempty column `c` of `D`, `minMaxTopRow D c` equals the maximum of `topRowNat D' c`
over all minimal diagrams `D' ∈ Min(D)`. -/
theorem minMaxTopRow_eq_max_minimalDiagrams (D : Diagram) (c : ℕ+) (hc : c ∈ nonemptyCols D) :
    minMaxTopRow D c = (minimalDiagrams D).sup (fun D' ↦ topRowNat D' c) := by
  apply le_antisymm
  · have hc₁ : (nonemptyCols D).min' ⟨c, hc⟩ ≤ c := Finset.min'_le _ _ hc
    have hSame : ∀ r : ℕ+, (r, c) ∈ rightLoweredAll D ↔ (r, c) ∈ rightLowered D c := by
      intro r
      rw [rightLoweredAll_eq_rightLowered_min ⟨c, hc⟩]
      exact mem_of_kohnertLe_rightLowered_iff_of_ge (kohnertLe_rightLowered_of_le hc₁) le_rfl
    have hTopEq : topRowNat (rightLoweredAll D) c = minMaxTopRow D c := by
      rw [← topRowNat_rightLowered_eq_minMaxTopRow D c]
      simp only [topRowNat_def]
      congr 1; ext r; rw [mem_colCells_iff, mem_colCells_iff]; exact hSame r
    rw [← hTopEq]
    exact Finset.le_sup (f := fun D' ↦ topRowNat D' c) (rightLoweredAll_mem_minimalDiagrams D)
  · rw [Finset.sup_le_iff]
    intro D' hD'
    have hleD := (mem_minimalDiagrams_iff.mp hD').1
    rw [minMaxTopRow_eq_min_maxColCountFrom]
    refine le_min (hleD.topRowNat_le c) ?_
    rw [topRowNat_le_iff]
    intro r hr
    exact le_maxColCountFrom_of_mem_minimalDiagrams hD' le_rfl hr

/-- For any nonempty column `c` of `D`, `minMaxTopRow D c` equals the supremum of row indices `r`
occupied in column `c` across all minimal diagrams `D' ∈ Min(D)`. -/
theorem minMaxTopRow_eq_sSup_minimalDiagrams (D : Diagram) (c : ℕ+) (hc : c ∈ nonemptyCols D) :
    minMaxTopRow D c =
      sSup { r : ℕ | ∃ (r' : ℕ+) (D' : Diagram),
        D' ∈ minimalDiagrams D ∧ (r', c) ∈ D' ∧ (r' : ℕ) = r } := by
  set S : Set ℕ := { r : ℕ | ∃ (r' : ℕ+) (D' : Diagram),
    D' ∈ minimalDiagrams D ∧ (r', c) ∈ D' ∧ (r' : ℕ) = r }
  have hMinMem := rightLoweredAll_mem_minimalDiagrams D
  have hcMin : c ∈ nonemptyCols (rightLoweredAll D) := by
    rw [(kohnertLe_rightLoweredAll D).nonemptyCols_eq]; exact hc
  obtain ⟨r', hr'Mem, hr'Eq⟩ := exists_mem_topRowNat_of_mem_nonemptyCols hcMin
  have hMemS : minMaxTopRow D c ∈ S :=
    ⟨r', rightLoweredAll D, hMinMem, hr'Mem,
      hr'Eq.trans (topRowNat_rightLoweredAll_eq_minMaxTopRow D c)⟩
  have hMemBdd : ∀ r ∈ S, r ≤ minMaxTopRow D c := by
    rintro r ⟨r', D', hD', hr'D', rfl⟩
    calc (r' : ℕ) ≤ topRowNat D' c := le_topRowNat_of_mem hr'D'
      _ ≤ (minimalDiagrams D).sup (fun E ↦ topRowNat E c) :=
        Finset.le_sup (f := fun E ↦ topRowNat E c) hD'
      _ = minMaxTopRow D c := (minMaxTopRow_eq_max_minimalDiagrams D c hc).symm
  exact le_antisymm (le_csSup ⟨minMaxTopRow D c, hMemBdd⟩ hMemS) (csSup_le ⟨_, hMemS⟩ hMemBdd)

/-- The maximum number of empty positions among minimal diagrams `D' ∈ Min(D)` equals
`∑ c ∈ nonemptyCols D, (minMaxTopRow D c - colCount D c)`. -/
theorem max_card_emptyPositions_minimalDiagrams (D : Diagram) :
    (minimalDiagrams D).sup (fun D' ↦ (emptyPositions D').card) =
      ∑ c ∈ nonemptyCols D, (minMaxTopRow D c - colCount D c) := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro D' hD'
    have hleD := (mem_minimalDiagrams_iff.mp hD').1
    rw [card_emptyPositions_eq_sum_nonemptyCols, hleD.nonemptyCols_eq]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    rw [hleD.colCount_eq]
    exact Nat.sub_le_sub_right
      (minMaxTopRow_eq_max_minimalDiagrams D c hc ▸
        Finset.le_sup (f := fun E ↦ topRowNat E c) hD') _
  · have hMinMem := rightLoweredAll_mem_minimalDiagrams D
    have hEq : (emptyPositions (rightLoweredAll D)).card =
        ∑ c ∈ nonemptyCols D, (minMaxTopRow D c - colCount D c) := by
      rw [card_emptyPositions_eq_sum_nonemptyCols,
        (kohnertLe_rightLoweredAll D).nonemptyCols_eq]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [topRowNat_rightLoweredAll_eq_minMaxTopRow,
        (kohnertLe_rightLoweredAll D).colCount_eq]
    exact hEq ▸ Finset.le_sup (f := fun E ↦ (emptyPositions E).card) hMinMem

/-! ### Empty-Position Change and Minimum Moves Formula -/

private theorem mem_image_succPNat_range_iff {m : ℕ} {r : ℕ+} :
    r ∈ (Finset.range m).image Nat.succPNat ↔ (r : ℕ) ≤ m := by
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨_, hk, hEq⟩ ↦ hEq ▸ hk, fun hr ↦ ⟨r.natPred, ?_, PNat.succPNat_natPred r⟩⟩
  have hpos := r.pos
  change (r : ℕ) - 1 < m
  omega

private theorem card_image_succPNat_range (m : ℕ) :
    ((Finset.range m).image Nat.succPNat).card = m := by
  rw [Finset.card_image_of_injective _ Nat.succPNat_strictMono.injective, Finset.card_range]

private theorem card_emptyPositions_kohnertMove_cases {D : Diagram} {r c r' : ℕ+}
    (hrm : IsRightmostInRow D r c) (htgt : IsKohnertTarget D r r' c)
    (hEq : kohnertMove D r = insert (r', c) (D.erase (r, c))) :
    ((r : ℕ) < topRowNat D c →
      (emptyPositions (kohnertMove D r)).card = (emptyPositions D).card) ∧
      ((r : ℕ) = topRowNat D c →
        (emptyPositions (kohnertMove D r)).card + 1 = (emptyPositions D).card) := by
  set D' := kohnertMove D r
  have hlt : (r : ℕ) ≤ topRowNat D c := le_topRowNat_of_mem hrm.mem
  have hcCol : c ∈ nonemptyCols D := mem_nonemptyCols_iff.mpr ⟨r, hrm.mem⟩
  have hOtherTop : ∀ c' : ℕ+, c' ≠ c → topRowNat D' c' = topRowNat D c' := by
    intro c' hne
    simp only [topRowNat_def]
    congr 1; ext s
    rw [mem_colCells_iff, mem_colCells_iff]
    rw [hEq, Finset.mem_insert, Finset.mem_erase]
    simp only [Prod.mk.injEq, hne, and_false, false_or, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro hltTop
    obtain ⟨rMax, hrMaxMem, hrMaxEq⟩ := exists_mem_topRowNat_of_mem_nonemptyCols hcCol
    have hrMaxNe : rMax ≠ r :=
      fun h ↦ absurd (hrMaxEq.symm.trans (congrArg PNat.val h)) (ne_of_gt hltTop)
    have hrMaxMem' : (rMax, c) ∈ D' := by
      rw [hEq, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨fun hPair ↦ hrMaxNe (Prod.mk.inj hPair).1, hrMaxMem⟩
    have hTopC : topRowNat D' c = topRowNat D c :=
      le_antisymm (topRowNat_kohnertMove_le D r c) (hrMaxEq ▸ le_topRowNat_of_mem hrMaxMem')
    rw [card_emptyPositions_eq_sum_nonemptyCols, card_emptyPositions_eq_sum_nonemptyCols,
      nonemptyCols_kohnertMove]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [colCount_kohnertMove]
    by_cases hc' : c' = c
    · subst hc'; rw [hTopC]
    · rw [hOtherTop c' hc']
  · intro hEqTop
    have hTopC : topRowNat D' c = topRowNat D c - 1 :=
      topRowNat_kohnertMove_eq_sub_one_of_topmost htgt hEq hEqTop
    have hCntLt : colCount D c < topRowNat D c := by
      have hSub : colCells D c ⊆ (Finset.range (r : ℕ)).image Nat.succPNat := fun s hs ↦
        mem_image_succPNat_range_iff.mpr (hEqTop ▸ le_topRowNat_of_mem (mem_colCells_iff.mp hs))
      have hNotIn : r' ∈ (Finset.range (r : ℕ)).image Nat.succPNat \ colCells D c := by
        rw [Finset.mem_sdiff, mem_image_succPNat_range_iff, mem_colCells_iff]
        exact ⟨le_of_lt ((PNat.coe_lt_coe _ _).mpr htgt.lt), htgt.notMem⟩
      have hStrict := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, fun hEqSet ↦ by
          have := hEqSet ▸ (Finset.mem_sdiff.mp hNotIn).1
          exact (Finset.mem_sdiff.mp hNotIn).2 this⟩)
      rw [card_image_succPNat_range, ← colCount_def, hEqTop] at hStrict
      exact hStrict
    rw [card_emptyPositions_eq_sum_nonemptyCols, card_emptyPositions_eq_sum_nonemptyCols,
      nonemptyCols_kohnertMove]
    rw [← Finset.add_sum_erase _ _ hcCol, ← Finset.add_sum_erase _ _ hcCol]
    have hSumRest :
        ∑ c' ∈ (nonemptyCols D).erase c, (topRowNat D' c' - colCount D' c') =
          ∑ c' ∈ (nonemptyCols D).erase c, (topRowNat D c' - colCount D c') := by
      refine Finset.sum_congr rfl fun c' hc' ↦ ?_
      rw [colCount_kohnertMove, hOtherTop c' (Finset.mem_erase.mp hc').1]
    rw [hSumRest, colCount_kohnertMove, hTopC]
    omega

/-- A single Kohnert move decreases the number of empty positions by at most `1` and never
increases it. -/
theorem card_emptyPositions_kohnertMove_bounds (D : Diagram) (r : ℕ+) :
    (emptyPositions D).card - 1 ≤ (emptyPositions (kohnertMove D r)).card ∧
      (emptyPositions (kohnertMove D r)).card ≤ (emptyPositions D).card := by
  by_cases hne : kohnertMove D r = D
  · rw [hne]; exact ⟨Nat.sub_le _ _, le_rfl⟩
  · obtain ⟨c, r', hrm, htgt, hEq⟩ :=
      exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
    have hCases := card_emptyPositions_kohnertMove_cases hrm htgt hEq
    rcases lt_or_eq_of_le (le_topRowNat_of_mem hrm.mem) with hlt | hEqTop
    · rw [hCases.1 hlt]; exact ⟨Nat.sub_le _ _, le_rfl⟩
    · have hAdd := hCases.2 hEqTop; omega

/-- When a nontrivial Kohnert move moves the topmost cell of a column, the number of empty
positions decreases by exactly `1` (in additive form). -/
theorem card_emptyPositions_kohnertMove_add_one_of_topmost (D : Diagram) (r c : ℕ+)
    (hrm : IsRightmostInRow D r c) (hmove : kohnertMove D r ≠ D)
    (htop : (r : ℕ) = topRowNat D c) :
    (emptyPositions (kohnertMove D r)).card + 1 = (emptyPositions D).card := by
  obtain ⟨c₀, r', hrm₀, htgt, hEq⟩ :=
    exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hmove
  have hcEq : c₀ = c := hrm₀.unique hrm
  rw [hcEq] at hrm₀ htgt hEq
  exact (card_emptyPositions_kohnertMove_cases hrm₀ htgt hEq).2 htop

/-- When a nontrivial Kohnert move moves the topmost cell of a column, the number of empty
positions decreases by exactly `1`. -/
theorem card_emptyPositions_kohnertMove_of_topmost (D : Diagram) (r c : ℕ+)
    (hrm : IsRightmostInRow D r c) (hmove : kohnertMove D r ≠ D)
    (htop : (r : ℕ) = topRowNat D c) :
    (emptyPositions (kohnertMove D r)).card = (emptyPositions D).card - 1 := by
  have hAdd := card_emptyPositions_kohnertMove_add_one_of_topmost D r c hrm hmove htop
  omega

private theorem card_emptyPositions_le_of_isValidKohnertSeq {D D' : Diagram} {seq : List ℕ+}
    (hseq : IsValidKohnertSeq D D' seq) :
    (emptyPositions D).card ≤ (emptyPositions D').card + seq.length := by
  induction seq generalizing D with
  | nil =>
    rw [isValidKohnertSeq_nil] at hseq
    subst hseq
    simp only [List.length_nil, Nat.add_zero, le_rfl]
  | cons r rs ih =>
    rw [isValidKohnertSeq_cons] at hseq
    have hBound := (card_emptyPositions_kohnertMove_bounds D r).1
    have hIh := ih hseq.2
    simp only [List.length_cons]
    omega

private theorem card_emptyPositions_add_length_of_isTopmostSeq {D : Diagram} {seq : List ℕ+}
    (h : IsTopmostSeq D seq) :
    (emptyPositions (applyMoves D seq)).card + seq.length = (emptyPositions D).card := by
  induction seq generalizing D with
  | nil => simp only [applyMoves_nil, List.length_nil, Nat.add_zero]
  | cons r rs ih =>
    rw [isTopmostSeq_cons] at h
    obtain ⟨⟨c, hrm, htop⟩, hmove, htail⟩ := h
    rw [applyMoves_cons, List.length_cons]
    have hStep := card_emptyPositions_kohnertMove_add_one_of_topmost D r c hrm hmove htop
    have hIh := ih htail
    omega

private theorem card_emptyPositions_rightLoweredAll_eq_sup (D : Diagram) :
    (emptyPositions (rightLoweredAll D)).card =
      (minimalDiagrams D).sup (fun D' ↦ (emptyPositions D').card) := by
  rw [max_card_emptyPositions_minimalDiagrams, card_emptyPositions_eq_sum_nonemptyCols,
    (kohnertLe_rightLoweredAll D).nonemptyCols_eq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [topRowNat_rightLoweredAll_eq_minMaxTopRow, (kohnertLe_rightLoweredAll D).colCount_eq]

/-- The maximum number of empty positions among minimal diagrams `Min(D)` never exceeds the
number of empty positions in `D`. -/
theorem max_card_emptyPositions_minimalDiagrams_le (D : Diagram) :
    (minimalDiagrams D).sup (fun D' ↦ (emptyPositions D').card) ≤ (emptyPositions D).card := by
  have hStep := card_emptyPositions_add_length_of_isTopmostSeq (isTopmostSeq_minPuzzleSeq D)
  rw [applyMoves_minPuzzleSeq, card_emptyPositions_rightLoweredAll_eq_sup] at hStep
  omega

/-- `minKohnertMoves D` (`mc(D)`) equals the number of empty positions in `D` minus the maximum
number of empty positions among diagrams in `Min(D)`. -/
theorem minKohnertMoves_eq_card_emptyPositions_sub_max (D : Diagram) :
    minKohnertMoves D =
      (emptyPositions D).card - (minimalDiagrams D).sup (fun D' ↦ (emptyPositions D').card) := by
  apply minKohnertMoves_eq_of_le_of_exists
  · intro D' hD' seq hseq
    have hBound := card_emptyPositions_le_of_isValidKohnertSeq hseq
    have hSup : (emptyPositions D').card ≤
        (minimalDiagrams D).sup (fun E ↦ (emptyPositions E).card) :=
      Finset.le_sup (f := fun E ↦ (emptyPositions E).card) hD'
    omega
  · refine ⟨rightLoweredAll D, rightLoweredAll_mem_minimalDiagrams D, minPuzzleSeq D,
      isValidKohnertSeq_minPuzzleSeq D, ?_⟩
    have hStep := card_emptyPositions_add_length_of_isTopmostSeq (isTopmostSeq_minPuzzleSeq D)
    rw [applyMoves_minPuzzleSeq, card_emptyPositions_rightLoweredAll_eq_sup] at hStep
    omega

/-- Main minimum-moves formula: `minKohnertMoves D` (`mc(D)`) equals
`∑ c ∈ nonemptyCols D, (topRowNat D c - minMaxTopRow D c)`. -/
theorem minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow (D : Diagram) :
    minKohnertMoves D = ∑ c ∈ nonemptyCols D, (topRowNat D c - minMaxTopRow D c) := by
  rw [minKohnertMoves_eq_card_emptyPositions_sub_max, max_card_emptyPositions_minimalDiagrams,
    card_emptyPositions_eq_sum_nonemptyCols]
  have hAdd : (∑ c ∈ nonemptyCols D, (topRowNat D c - minMaxTopRow D c)) +
      (∑ c ∈ nonemptyCols D, (minMaxTopRow D c - colCount D c)) =
      ∑ c ∈ nonemptyCols D, (topRowNat D c - colCount D c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h1 := colCount_le_minMaxTopRow D c
    have h2 := minMaxTopRow_le_topRowNat D c
    omega
  omega

/-- Applying `minPuzzleSeq D` to `D` produces a minimal diagram in `Min(D)`. -/
theorem applyMoves_minPuzzleSeq_mem_minimalDiagrams (D : Diagram) :
    applyMoves D (minPuzzleSeq D) ∈ minimalDiagrams D := by
  rw [applyMoves_minPuzzleSeq]
  exact rightLoweredAll_mem_minimalDiagrams D

/-- The algorithm sequence `minPuzzleSeq D` achieves the minimum number of nontrivial Kohnert
moves `mc(D)`. -/
theorem length_minPuzzleSeq_eq_minKohnertMoves (D : Diagram) :
    (minPuzzleSeq D).length = minKohnertMoves D := by
  rw [length_minPuzzleSeq, minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow]

/-! ### Worked Examples -/

/-- The 8-cell diagram used in the right-to-left lowering worked example. -/
@[expose] def exampleDiagramLower : Diagram :=
  {(3, 1), (4, 1), (2, 2), (2, 3), (3, 3), (4, 3), (2, 4), (4, 4)}

/-- Verification of `\widehat{D}_4` for `exampleDiagramLower`. -/
theorem rightLowered_exampleDiagramLower_four :
    rightLowered exampleDiagramLower 4 =
      {(3, 1), (4, 1), (2, 2), (2, 3), (3, 3), (4, 3), (1, 4), (2, 4)} := by
  rw [rightLowered_eq_lowerCol_of_no_gt (by decide) (by decide)]
  decide

/-- Verification of `\widehat{D}_3` for `exampleDiagramLower`. -/
theorem rightLowered_exampleDiagramLower_three :
    rightLowered exampleDiagramLower 3 =
      {(3, 1), (4, 1), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4)} := by
  rw [rightLowered_eq_lowerCol_of_next (c₂ := 4) (by decide) (by decide) (by decide),
    rightLowered_exampleDiagramLower_four]
  decide

/-- Verification of `\widehat{D}_2` for `exampleDiagramLower` (`\widehat{D}_2 = \widehat{D}_3`). -/
theorem rightLowered_exampleDiagramLower_two :
    rightLowered exampleDiagramLower 2 =
      {(3, 1), (4, 1), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4)} := by
  rw [rightLowered_eq_lowerCol_of_next (c₂ := 3) (by decide) (by decide) (by decide),
    rightLowered_exampleDiagramLower_three]
  decide

/-- Verification of `\widehat{D}_1` for `exampleDiagramLower`. -/
theorem rightLowered_exampleDiagramLower_one :
    rightLowered exampleDiagramLower 1 =
      {(2, 1), (3, 1), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4)} := by
  rw [rightLowered_eq_lowerCol_of_next (c₂ := 2) (by decide) (by decide) (by decide),
    rightLowered_exampleDiagramLower_two]
  decide

/-- The 17-cell diagram used in the minimum-moves worked example. -/
@[expose] def exampleDiagramMin : Diagram :=
  {(2, 1), (2, 2), (4, 2), (5, 2), (7, 2), (3, 3), (5, 3), (7, 3),
   (2, 4), (4, 4), (5, 4), (4, 5), (3, 6), (6, 6), (6, 7), (3, 8), (6, 8)}

/-- Computation of `mc(D) = 23` for `exampleDiagramMin` via the minimum-moves formula. -/
theorem minKohnertMoves_exampleDiagramMin : minKohnertMoves exampleDiagramMin = 23 := by
  rw [minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow]
  decide

/-- Computation of `mc(D₀) = 1` for `exampleDiagram₀` via the minimum-moves formula. -/
theorem minKohnertMoves_exampleDiagram₀_via_formula : minKohnertMoves exampleDiagram₀ = 1 := by
  rw [minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow]
  decide

end Papers.arxiv_2509_17170
