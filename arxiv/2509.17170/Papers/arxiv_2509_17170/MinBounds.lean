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

/-!
# Right-Column Maxima, Minimal-Diagram Bounds, and Right-to-Left Lowering

Foundational quantities, minimal-diagram column bounds, and right-to-left column lowering
constructions for the minimum Kohnert move puzzle of Koss, Mayers, and Moon: right-column cell
maxima, the bounding function `h(D, c)`, Lemma 4.2 bounding row indices of cells in `Min(D)`,
right-to-left column lowering `\widehat{D}_c`, and the optimal move sequence `minPuzzleSeq`.

## Main declarations

- **Right-column maxima and `h(D, c)`**: `Papers.arxiv_2509_17170.maxColCountFrom`,
  `Papers.arxiv_2509_17170.maxColCountRight`, `Papers.arxiv_2509_17170.minMaxTopRow`,
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_min_maxColCountFrom`,
  `Papers.arxiv_2509_17170.colCount_le_minMaxTopRow`,
  `Papers.arxiv_2509_17170.minMaxTopRow_le_topRowNat`,
  `Papers.arxiv_2509_17170.minMaxTopRow_le_maxColCountFrom`,
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_topRowNat_of_le`,
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_colCount_of_le`,
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_maxColCountRight_of_le`,
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_maxColCountRight_of_lt`.
- **Minimal-diagram row bounds**:
  `Papers.arxiv_2509_17170.le_maxColCountFrom_of_mem_minimalDiagrams`,
  `Papers.arxiv_2509_17170.exists_mem_col_ge_of_mem_minimalDiagrams`,
  `Papers.arxiv_2509_17170.minimalDiagrams_maxColCountFrom_spec`.
- **Right-to-left lowering and algorithm sequence**:
  `Papers.arxiv_2509_17170.descendingRowsFrom`,
  `Papers.arxiv_2509_17170.descendingRowsDownTo`,
  `Papers.arxiv_2509_17170.lowerCol`, `Papers.arxiv_2509_17170.colsFrom`,
  `Papers.arxiv_2509_17170.rightLoweredSeq`, `Papers.arxiv_2509_17170.rightLowered`,
  `Papers.arxiv_2509_17170.rightLoweredAll`, `Papers.arxiv_2509_17170.minPuzzleSeq`,
  `Papers.arxiv_2509_17170.kohnertLe_rightLowered`,
  `Papers.arxiv_2509_17170.kohnertLe_rightLoweredAll`,
  `Papers.arxiv_2509_17170.kohnertLe_rightLowered_of_le`,
  `Papers.arxiv_2509_17170.rightLoweredAll_eq_rightLowered_min`,
  `Papers.arxiv_2509_17170.rightLowered_eq_lowerCol_of_next`,
  `Papers.arxiv_2509_17170.rightLowered_eq_lowerCol_of_no_gt`.

## Source correspondence

- `Paper.tex` (Section `\label{sec:min}`):
  - Right-column maxima and `h(D, c)` (lines 586–595): `maxColCountFrom`, `maxColCountRight`,
    `minMaxTopRow`.
  - Minimal-diagram column bounds (`\label{lem:minprophelp}`, lines 607–618):
    `le_maxColCountFrom_of_mem_minimalDiagrams`, `exists_mem_col_ge_of_mem_minimalDiagrams`,
    `minimalDiagrams_maxColCountFrom_spec`.
  - Right-to-left lowering `\widehat{D}_c` (lines 620–621): `rightLowered`, `rightLoweredAll`.
  - Minimum Kohnert move puzzle algorithm (lines 903–907): `minPuzzleSeq`.

## Source notes

- In the piecewise display defining `h(D, c)` (lines 591–595), the boundary case `M = r > m_c`
  is omitted from the three strict/disjoint conditions `M > r`, `m_c ≥ M`, and `r > M > m_c`;
  Case 1 of Lemma 4.4 (line 737) uses `M ≥ r_{j-1}`, matching `min r (max m_c M)` where
  `h(D, c) = r = M` when `M = r > m_c`.
- In Lemma 4.2, our statements lift the restriction `1 ≤ j ≤ maxCol D` to all `j : ℕ+`
  (with `maxColCountFrom D j = 0` when `j > maxCol D`).
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### Right-Column Maxima and `h(D, c)` -/

private theorem colCount_eq_zero_of_notMem {D : Diagram} {c : ℕ+} (hc : c ∉ nonemptyCols D) :
    colCount D c = 0 := by
  have h := mt mem_nonemptyCols_iff_colCount_pos.mpr hc
  omega

/-- Maximum number of cells in any column `c' ≥ j` of `D`, or `0` if no nonempty column is
at or to the right of `j`. -/
@[expose] def maxColCountFrom (D : Diagram) (j : ℕ+) : ℕ :=
  ((nonemptyCols D).filter (j ≤ ·)).sup (colCount D)

theorem maxColCountFrom_def (D : Diagram) (j : ℕ+) :
    maxColCountFrom D j = ((nonemptyCols D).filter (j ≤ ·)).sup (colCount D) := rfl

/-- Every column `c ≥ j` has at most `maxColCountFrom D j` cells. -/
theorem colCount_le_maxColCountFrom {D : Diagram} {j c : ℕ+} (hjc : j ≤ c) :
    colCount D c ≤ maxColCountFrom D j := by
  by_cases hc : c ∈ nonemptyCols D
  · exact Finset.le_sup (f := colCount D) (Finset.mem_filter.mpr ⟨hc, hjc⟩)
  · rw [colCount_eq_zero_of_notMem hc]; exact Nat.zero_le _

theorem maxColCountFrom_le_iff {D : Diagram} {j : ℕ+} {m : ℕ} :
    maxColCountFrom D j ≤ m ↔ ∀ c : ℕ+, j ≤ c → colCount D c ≤ m := by
  simp only [maxColCountFrom_def, Finset.sup_le_iff, Finset.mem_filter]
  exact ⟨fun h c hjc ↦ by
      by_cases hc : c ∈ nonemptyCols D
      · exact h c ⟨hc, hjc⟩
      · rw [colCount_eq_zero_of_notMem hc]; exact Nat.zero_le _,
    fun h c ⟨_, hjc⟩ ↦ h c hjc⟩

/-- When `D` has at least one nonempty column at or to the right of `j`, some such column
attains `maxColCountFrom D j`. -/
theorem exists_colCount_eq_maxColCountFrom {D : Diagram} {j : ℕ+}
    (hne : ((nonemptyCols D).filter (j ≤ ·)).Nonempty) :
    ∃ c ∈ nonemptyCols D, j ≤ c ∧ colCount D c = maxColCountFrom D j := by
  obtain ⟨c, hc, hEq⟩ := Finset.exists_mem_eq_sup _ hne (colCount D)
  obtain ⟨hcD, hjc⟩ := Finset.mem_filter.mp hc
  exact ⟨c, hcD, hjc, hEq.symm⟩

theorem maxColCountFrom_pos_iff {D : Diagram} {j : ℕ+} :
    0 < maxColCountFrom D j ↔ ((nonemptyCols D).filter (j ≤ ·)).Nonempty := by
  constructor
  · intro hpos
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [maxColCountFrom_def, hne, Finset.sup_empty, Nat.bot_eq_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hne
    obtain ⟨c, hc, _, hEq⟩ := exists_colCount_eq_maxColCountFrom hne
    rw [← hEq]
    exact mem_nonemptyCols_iff_colCount_pos.mp hc

theorem maxColCountFrom_kohnertLe {D D' : Diagram} (h : KohnertLe D' D) (j : ℕ+) :
    maxColCountFrom D' j = maxColCountFrom D j := by
  simp only [maxColCountFrom_def, h.nonemptyCols_eq]
  exact Finset.sup_congr rfl fun c _ ↦ h.colCount_eq c

/-- Maximum number of cells in any column strictly to the right of `c` in `D`, or `0` if no
nonempty column lies strictly to the right of `c`. -/
@[expose] def maxColCountRight (D : Diagram) (c : ℕ+) : ℕ :=
  ((nonemptyCols D).filter (c < ·)).sup (colCount D)

theorem maxColCountRight_def (D : Diagram) (c : ℕ+) :
    maxColCountRight D c = ((nonemptyCols D).filter (c < ·)).sup (colCount D) := rfl

/-- Every column `c' > c` has at most `maxColCountRight D c` cells. -/
theorem colCount_le_maxColCountRight {D : Diagram} {c c' : ℕ+} (hcc' : c < c') :
    colCount D c' ≤ maxColCountRight D c := by
  by_cases hc' : c' ∈ nonemptyCols D
  · exact Finset.le_sup (f := colCount D) (Finset.mem_filter.mpr ⟨hc', hcc'⟩)
  · rw [colCount_eq_zero_of_notMem hc']; exact Nat.zero_le _

theorem maxColCountRight_le_iff {D : Diagram} {c : ℕ+} {m : ℕ} :
    maxColCountRight D c ≤ m ↔ ∀ c' : ℕ+, c < c' → colCount D c' ≤ m := by
  simp only [maxColCountRight_def, Finset.sup_le_iff, Finset.mem_filter]
  exact ⟨fun h c' hlt ↦ by
      by_cases hc' : c' ∈ nonemptyCols D
      · exact h c' ⟨hc', hlt⟩
      · rw [colCount_eq_zero_of_notMem hc']; exact Nat.zero_le _,
    fun h c' ⟨_, hlt⟩ ↦ h c' hlt⟩

/-- `maxColCountFrom D c` equals the maximum of `colCount D c` and `maxColCountRight D c`. -/
theorem maxColCountFrom_eq_max_colCount_maxColCountRight (D : Diagram) (c : ℕ+) :
    maxColCountFrom D c = max (colCount D c) (maxColCountRight D c) := by
  apply le_antisymm
  · rw [maxColCountFrom_le_iff]
    intro c' hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_max_left _ _
    · exact le_trans (colCount_le_maxColCountRight hlt) (le_max_right _ _)
  · exact max_le (colCount_le_maxColCountFrom le_rfl)
      (maxColCountRight_le_iff.mpr fun _ hlt ↦ colCount_le_maxColCountFrom (le_of_lt hlt))

theorem maxColCountRight_kohnertLe {D D' : Diagram} (h : KohnertLe D' D) (c : ℕ+) :
    maxColCountRight D' c = maxColCountRight D c := by
  simp only [maxColCountRight_def, h.nonemptyCols_eq]
  exact Finset.sup_congr rfl fun c' _ ↦ h.colCount_eq c'

/-- The quantity `h(D, c) = min (topRowNat D c) (max (colCount D c) (maxColCountRight D c))`,
characterizing the highest possible topmost row in column `c` among diagrams in `Min(D)`. -/
@[expose] def minMaxTopRow (D : Diagram) (c : ℕ+) : ℕ :=
  min (topRowNat D c) (max (colCount D c) (maxColCountRight D c))

theorem minMaxTopRow_def (D : Diagram) (c : ℕ+) :
    minMaxTopRow D c = min (topRowNat D c) (max (colCount D c) (maxColCountRight D c)) := rfl

/-- `minMaxTopRow D c` equals `min (topRowNat D c) (maxColCountFrom D c)`. -/
theorem minMaxTopRow_eq_min_maxColCountFrom (D : Diagram) (c : ℕ+) :
    minMaxTopRow D c = min (topRowNat D c) (maxColCountFrom D c) := by
  rw [minMaxTopRow_def, maxColCountFrom_eq_max_colCount_maxColCountRight]

/-- `colCount D c ≤ minMaxTopRow D c` for every diagram `D` and column `c`. -/
theorem colCount_le_minMaxTopRow (D : Diagram) (c : ℕ+) :
    colCount D c ≤ minMaxTopRow D c := by
  rw [minMaxTopRow_def]
  exact le_min (colCount_le_topRowNat D c) (le_max_left _ _)

/-- `minMaxTopRow D c ≤ topRowNat D c` for every diagram `D` and column `c`. -/
theorem minMaxTopRow_le_topRowNat (D : Diagram) (c : ℕ+) :
    minMaxTopRow D c ≤ topRowNat D c := by
  rw [minMaxTopRow_def]
  exact min_le_left _ _

/-- `minMaxTopRow D c ≤ maxColCountFrom D c` for every diagram `D` and column `c`. -/
theorem minMaxTopRow_le_maxColCountFrom (D : Diagram) (c : ℕ+) :
    minMaxTopRow D c ≤ maxColCountFrom D c := by
  rw [minMaxTopRow_eq_min_maxColCountFrom]
  exact min_le_right _ _

/-- When `topRowNat D c ≤ maxColCountRight D c` (covering `M ≥ r`), `minMaxTopRow D c` equals
`topRowNat D c`. -/
theorem minMaxTopRow_eq_topRowNat_of_le {D : Diagram} {c : ℕ+}
    (h : topRowNat D c ≤ maxColCountRight D c) : minMaxTopRow D c = topRowNat D c := by
  rw [minMaxTopRow_def]
  exact min_eq_left (le_trans h (le_max_right _ _))

/-- When `maxColCountRight D c ≤ colCount D c` (covering `m_c ≥ M`), `minMaxTopRow D c` equals
`colCount D c`. -/
theorem minMaxTopRow_eq_colCount_of_le {D : Diagram} {c : ℕ+}
    (h : maxColCountRight D c ≤ colCount D c) : minMaxTopRow D c = colCount D c := by
  rw [minMaxTopRow_def, max_eq_left h]
  exact min_eq_right (colCount_le_topRowNat D c)

/-- When `colCount D c ≤ maxColCountRight D c ≤ topRowNat D c`, `minMaxTopRow D c` equals
`maxColCountRight D c`. -/
theorem minMaxTopRow_eq_maxColCountRight_of_le {D : Diagram} {c : ℕ+}
    (h1 : colCount D c ≤ maxColCountRight D c) (h2 : maxColCountRight D c ≤ topRowNat D c) :
    minMaxTopRow D c = maxColCountRight D c := by
  rw [minMaxTopRow_def, max_eq_right h1]
  exact min_eq_right h2

/-- When `colCount D c < maxColCountRight D c < topRowNat D c`, `minMaxTopRow D c` equals
`maxColCountRight D c`. -/
theorem minMaxTopRow_eq_maxColCountRight_of_lt {D : Diagram} {c : ℕ+}
    (h1 : colCount D c < maxColCountRight D c) (h2 : maxColCountRight D c < topRowNat D c) :
    minMaxTopRow D c = maxColCountRight D c :=
  minMaxTopRow_eq_maxColCountRight_of_le (le_of_lt h1) (le_of_lt h2)

/-! ### Minimal-Diagram Column Bounds -/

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

/-- In any minimal diagram `D' ∈ Min(D)`, every cell `(r, c) ∈ D'` with `j ≤ c` lies weakly
below row `maxColCountFrom D j`. -/
theorem le_maxColCountFrom_of_mem_minimalDiagrams {D D' : Diagram}
    (hD' : D' ∈ minimalDiagrams D) {j c r : ℕ+} (hjc : j ≤ c) (hrc : (r, c) ∈ D') :
    (r : ℕ) ≤ maxColCountFrom D j := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hleD, hminD'⟩ := mem_minimalDiagrams_iff.mp hD'
  obtain ⟨c', hrm, _⟩ := existsUnique_isRightmostInRow_of_mem hrc
  have hcc' : c ≤ c' := hrm.le_of_mem hrc
  have hjc' : j ≤ c' := le_trans hjc hcc'
  have hcntLt : colCount D' c' < (r : ℕ) := by
    rw [hleD.colCount_eq]
    exact lt_of_le_of_lt (colCount_le_maxColCountFrom hjc') hlt
  have hSub : (Finset.range (r : ℕ)).image Nat.succPNat ⊆ colCells D' c' := by
    intro s hs
    rw [mem_image_succPNat_range_iff] at hs
    rw [mem_colCells_iff]
    rcases eq_or_lt_of_le hs with hsEq | hsLt
    · exact (PNat.eq hsEq) ▸ hrm.mem
    · exact kohnertMove_eq_self_iff_forall.mp (hminD' r) c' hrm s
        ((PNat.coe_lt_coe _ _).mp hsLt)
  have hCard := Finset.card_le_card hSub
  rw [card_image_succPNat_range, ← colCount_def] at hCard
  omega

/-- For any minimal diagram `D' ∈ Min(D)` and any row `r ≤ maxColCountFrom D j`, there is a
column `c ≥ j` containing a cell `(r, c) ∈ D'`. -/
theorem exists_mem_col_ge_of_mem_minimalDiagrams {D D' : Diagram}
    (hD' : D' ∈ minimalDiagrams D) {j r : ℕ+} (hr : (r : ℕ) ≤ maxColCountFrom D j) :
    ∃ c : ℕ+, j ≤ c ∧ (r, c) ∈ D' := by
  have hne : ((nonemptyCols D).filter (j ≤ ·)).Nonempty :=
    maxColCountFrom_pos_iff.mp (lt_of_lt_of_le r.pos hr)
  obtain ⟨c, _, hjc, hEq⟩ := exists_colCount_eq_maxColCountFrom hne
  obtain ⟨hleD, _⟩ := mem_minimalDiagrams_iff.mp hD'
  have hSub : colCells D' c ⊆ (Finset.range (maxColCountFrom D j)).image Nat.succPNat := by
    intro s hs
    rw [mem_image_succPNat_range_iff]
    exact le_maxColCountFrom_of_mem_minimalDiagrams hD' hjc (mem_colCells_iff.mp hs)
  have hCard : ((Finset.range (maxColCountFrom D j)).image Nat.succPNat).card ≤
      (colCells D' c).card := by
    rw [card_image_succPNat_range, ← colCount_def, hleD.colCount_eq, hEq]
  have hColEq : colCells D' c = (Finset.range (maxColCountFrom D j)).image Nat.succPNat :=
    Finset.eq_of_subset_of_card_le hSub hCard
  refine ⟨c, hjc, mem_colCells_iff.mp ?_⟩
  rw [hColEq, mem_image_succPNat_range_iff]
  exact hr

/-- Combined minimal-diagram row bound: for any `D' ∈ Min(D)` and any `j : ℕ+`, every cell of
`D'` in columns `c ≥ j` lies at or below row `maxColCountFrom D j`, and every row `r` with
`1 ≤ r ≤ maxColCountFrom D j` is occupied in at least one column `c ≥ j` of `D'`. -/
theorem minimalDiagrams_maxColCountFrom_spec {D D' : Diagram} (hD' : D' ∈ minimalDiagrams D)
    (j : ℕ+) :
    (∀ c r : ℕ+, j ≤ c → (r, c) ∈ D' → (r : ℕ) ≤ maxColCountFrom D j) ∧
      (∀ r : ℕ+, (r : ℕ) ≤ maxColCountFrom D j → ∃ c : ℕ+, j ≤ c ∧ (r, c) ∈ D') :=
  ⟨fun _ _ hjc hrc ↦ le_maxColCountFrom_of_mem_minimalDiagrams hD' hjc hrc,
    fun _ hr ↦ exists_mem_col_ge_of_mem_minimalDiagrams hD' hr⟩

/-! ### Right-to-Left Column Lowering and Minimum-Puzzle Sequence -/

/-- Descending list of positive rows `[n, n - 1, ..., 1]` (empty when `n = 0`). -/
@[expose] def descendingRowsFrom : ℕ → List ℕ+
  | 0 => []
  | n + 1 => n.succPNat :: descendingRowsFrom n

@[simp, grind =] theorem descendingRowsFrom_zero : descendingRowsFrom 0 = [] := rfl
@[simp, grind =] theorem descendingRowsFrom_succ (n : ℕ) :
    descendingRowsFrom (n + 1) = n.succPNat :: descendingRowsFrom n := rfl
@[simp, grind =] theorem length_descendingRowsFrom (n : ℕ) :
    (descendingRowsFrom n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [descendingRowsFrom_succ, List.length_cons, ih]

/-- Descending list of positive rows `[hi, hi - 1, ..., lo + 1]` (empty when `hi ≤ lo`). -/
@[expose] def descendingRowsDownTo (hi lo : ℕ) : List ℕ+ :=
  match hi with
  | 0 => []
  | n + 1 =>
    if lo ≤ n then n.succPNat :: descendingRowsDownTo n lo
    else []

@[simp, grind =] theorem descendingRowsDownTo_zero (lo : ℕ) :
    descendingRowsDownTo 0 lo = [] := rfl

theorem descendingRowsDownTo_succ_of_le {n lo : ℕ} (h : lo ≤ n) :
    descendingRowsDownTo (n + 1) lo =
      n.succPNat :: descendingRowsDownTo n lo := by
  simp only [descendingRowsDownTo, h, ↓reduceIte]

theorem descendingRowsDownTo_of_le {hi lo : ℕ} (h : hi ≤ lo) :
    descendingRowsDownTo hi lo = [] := by
  cases hi with
  | zero => rfl
  | succ n => simp only [descendingRowsDownTo, show ¬ (lo ≤ n) by omega, ↓reduceIte]

theorem descendingRowsDownTo_zero_right (hi : ℕ) :
    descendingRowsDownTo hi 0 = descendingRowsFrom hi := by
  induction hi with
  | zero => rfl
  | succ n ih =>
    rw [descendingRowsDownTo_succ_of_le (Nat.zero_le n), ih, descendingRowsFrom_succ]

@[simp, grind =] theorem length_descendingRowsDownTo (hi lo : ℕ) :
    (descendingRowsDownTo hi lo).length = hi - lo := by
  induction hi with
  | zero => simp only [descendingRowsDownTo_zero, List.length_nil, Nat.zero_sub]
  | succ n ih =>
    by_cases h : lo ≤ n
    · rw [descendingRowsDownTo_succ_of_le h, List.length_cons, ih]; omega
    · rw [descendingRowsDownTo_of_le (by omega), List.length_nil]; omega

theorem descendingRowsDownTo_append_descendingRowsFrom {hi lo : ℕ} (h : lo ≤ hi) :
    descendingRowsDownTo hi lo ++ descendingRowsFrom lo = descendingRowsFrom hi := by
  induction hi with
  | zero =>
    have h0 : lo = 0 := Nat.eq_zero_of_le_zero h
    subst h0; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [descendingRowsDownTo_of_le le_rfl, List.nil_append]
    · rw [descendingRowsDownTo_succ_of_le (Nat.lt_succ_iff.mp hlt), List.cons_append,
        ih (Nat.lt_succ_iff.mp hlt), descendingRowsFrom_succ]

/-- Applies Kohnert moves at rows `r` down to `1` in decreasing order to `D`. -/
@[expose] def lowerCol (D : Diagram) (r : ℕ) : Diagram :=
  applyMoves D (descendingRowsFrom r)

theorem lowerCol_def (D : Diagram) (r : ℕ) :
    lowerCol D r = applyMoves D (descendingRowsFrom r) := rfl

/-- Nonempty columns of `D` at or to the right of `c`, sorted in strictly decreasing order. -/
@[expose] def colsFrom (D : Diagram) (c : ℕ+) : List ℕ+ :=
  ((nonemptyCols D).filter (c ≤ ·)).sort (· ≥ ·)

theorem colsFrom_def (D : Diagram) (c : ℕ+) :
    colsFrom D c = ((nonemptyCols D).filter (c ≤ ·)).sort (· ≥ ·) := rfl

@[simp, grind =] theorem mem_colsFrom_iff {D : Diagram} {c c' : ℕ+} :
    c' ∈ colsFrom D c ↔ c' ∈ nonemptyCols D ∧ c ≤ c' := by
  simp only [colsFrom_def, Finset.mem_sort, Finset.mem_filter]

private theorem sort_ge_append_of_split {s₁ s₂ : Finset ℕ+}
    (hgt : ∀ a ∈ s₁, ∀ b ∈ s₂, b < a) :
    (s₁ ∪ s₂).sort (· ≥ ·) = s₁.sort (· ≥ ·) ++ s₂.sort (· ≥ ·) := by
  let l : List ℕ+ := s₁.sort (· ≥ ·) ++ s₂.sort (· ≥ ·)
  have hdisj : ∀ a ∈ s₁.sort (· ≥ ·), ∀ b ∈ s₂.sort (· ≥ ·), a ≠ b := by
    intro a ha b hb hEq
    rw [Finset.mem_sort] at ha hb
    exact ne_of_gt (hgt a ha b hb) hEq
  have hnodup : l.Nodup :=
    List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, hdisj⟩
  have hpw : l.Pairwise (· ≥ ·) := List.pairwise_append.mpr
    ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
      fun a ha b hb ↦ le_of_lt (hgt a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb))⟩
  have hfin : l.toFinset = s₁ ∪ s₂ := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_append, Finset.mem_sort, Finset.mem_union]
  rw [← hfin]
  exact (List.toFinset_sort (· ≥ ·) hnodup).mpr hpw

private theorem filter_le_split (D : Diagram) {a b : ℕ+} (hab : a ≤ b) :
    (nonemptyCols D).filter (a ≤ ·) =
      (nonemptyCols D).filter (b ≤ ·) ∪ (nonemptyCols D).filter (fun x ↦ a ≤ x ∧ x < b) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · intro ⟨hx, hax⟩
    by_cases hbx : b ≤ x
    · exact Or.inl ⟨hx, hbx⟩
    · exact Or.inr ⟨hx, hax, lt_of_not_ge hbx⟩
  · rintro (⟨hx, hbx⟩ | ⟨hx, hax, _⟩)
    · exact ⟨hx, le_trans hab hbx⟩
    · exact ⟨hx, hax⟩

private theorem colsFrom_split_le (D : Diagram) {a b : ℕ+} (hab : a ≤ b) :
    colsFrom D a =
      colsFrom D b ++ ((nonemptyCols D).filter (fun x ↦ a ≤ x ∧ x < b)).sort (· ≥ ·) := by
  rw [colsFrom_def, colsFrom_def, filter_le_split D hab]
  refine sort_ge_append_of_split fun x hx y hy ↦ ?_
  rw [Finset.mem_filter] at hx hy
  exact lt_of_lt_of_le hy.2.2 hx.2

/-- When `c ∈ nonemptyCols D`, `colsFrom D c` appends `[c]` after the strictly greater nonempty
columns. -/
theorem colsFrom_eq_gt_append_singleton {D : Diagram} {c : ℕ+}
    (hc : c ∈ nonemptyCols D) :
    colsFrom D c = ((nonemptyCols D).filter (c < ·)).sort (· ≥ ·) ++ [c] := by
  have hUnion : (nonemptyCols D).filter (c ≤ ·) = (nonemptyCols D).filter (c < ·) ∪ {c} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro ⟨hx, hcx⟩
      rcases eq_or_lt_of_le hcx with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hx, hlt⟩
    · rintro (⟨hx, hlt⟩ | rfl)
      · exact ⟨hx, le_of_lt hlt⟩
      · exact ⟨hc, le_rfl⟩
  rw [colsFrom_def, hUnion]
  have hSort := sort_ge_append_of_split (s₁ := (nonemptyCols D).filter (c < ·)) (s₂ := {c})
    fun x hx y hy ↦ by
      rw [Finset.mem_filter] at hx; rw [Finset.mem_singleton] at hy
      exact hy ▸ hx.2
  simpa only [Finset.sort_singleton] using hSort

/-- When `c ∉ nonemptyCols D`, `colsFrom D c` consists solely of nonempty columns strictly to
the right of `c`. -/
theorem colsFrom_eq_gt_of_notMem {D : Diagram} {c : ℕ+}
    (hc : c ∉ nonemptyCols D) :
    colsFrom D c = ((nonemptyCols D).filter (c < ·)).sort (· ≥ ·) := by
  rw [colsFrom_def]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, hcx⟩ ↦ ⟨hx, lt_of_le_of_ne hcx fun hEq ↦ hc (hEq ▸ hx)⟩,
    fun ⟨hx, hlt⟩ ↦ ⟨hx, le_of_lt hlt⟩⟩

/-- Move sequence used to construct the right-to-left lowered diagram `\widehat{D}_c`. -/
@[expose] def rightLoweredSeq (D : Diagram) (c : ℕ+) : List ℕ+ :=
  (colsFrom D c).flatMap (fun c' ↦ descendingRowsFrom (topRowNat D c'))

theorem rightLoweredSeq_def (D : Diagram) (c : ℕ+) :
    rightLoweredSeq D c =
      (colsFrom D c).flatMap (fun c' ↦ descendingRowsFrom (topRowNat D c')) := rfl

/-- The right-to-left lowered diagram `\widehat{D}_c` obtained by lowering columns at or to the
right of `c` in decreasing column order. -/
@[expose] def rightLowered (D : Diagram) (c : ℕ+) : Diagram :=
  applyMoves D (rightLoweredSeq D c)

theorem rightLowered_def (D : Diagram) (c : ℕ+) :
    rightLowered D c = applyMoves D (rightLoweredSeq D c) := rfl

/-- The completely lowered diagram `\widehat{D}_{c_1}` obtained by lowering all nonempty columns
of `D` from right to left. -/
@[expose] def rightLoweredAll (D : Diagram) : Diagram :=
  applyMoves D (((nonemptyCols D).sort (· ≥ ·)).flatMap
    (fun c' ↦ descendingRowsFrom (topRowNat D c')))

theorem rightLoweredAll_def (D : Diagram) :
    rightLoweredAll D =
      applyMoves D (((nonemptyCols D).sort (· ≥ ·)).flatMap
        (fun c' ↦ descendingRowsFrom (topRowNat D c'))) := rfl

/-- Optimal move sequence from `D` to `rightLoweredAll D`, visiting nonempty columns from right
to left and lowering each column's topmost row down to
`max (colCount D c) (maxColCountRight D c)`. -/
@[expose] def minPuzzleSeq (D : Diagram) : List ℕ+ :=
  ((nonemptyCols D).sort (· ≥ ·)).flatMap fun c ↦
    descendingRowsDownTo (topRowNat D c) (max (colCount D c) (maxColCountRight D c))

theorem minPuzzleSeq_def (D : Diagram) :
    minPuzzleSeq D =
      ((nonemptyCols D).sort (· ≥ ·)).flatMap fun c ↦
        descendingRowsDownTo (topRowNat D c) (max (colCount D c) (maxColCountRight D c)) := rfl

/-- `rightLowered D c` is reachable from `D` via Kohnert moves. -/
theorem kohnertLe_rightLowered (D : Diagram) (c : ℕ+) :
    KohnertLe (rightLowered D c) D :=
  kohnertLe_applyMoves D (rightLoweredSeq D c)

/-- `rightLoweredAll D` is reachable from `D` via Kohnert moves. -/
theorem kohnertLe_rightLoweredAll (D : Diagram) :
    KohnertLe (rightLoweredAll D) D :=
  kohnertLe_applyMoves D _

/-- For `a ≤ b`, `rightLowered D a` is reachable from `rightLowered D b`. -/
theorem kohnertLe_rightLowered_of_le {D : Diagram} {a b : ℕ+} (hab : a ≤ b) :
    KohnertLe (rightLowered D a) (rightLowered D b) := by
  rw [rightLowered_def, rightLowered_def, rightLoweredSeq_def, rightLoweredSeq_def,
    colsFrom_split_le D hab, List.flatMap_append, applyMoves_append]
  exact kohnertLe_applyMoves _ _

/-- When `D` is nonempty with smallest nonempty column `c₁`, `rightLoweredAll D` equals
`rightLowered D c₁`. -/
theorem rightLoweredAll_eq_rightLowered_min {D : Diagram} (hne : (nonemptyCols D).Nonempty) :
    rightLoweredAll D = rightLowered D ((nonemptyCols D).min' hne) := by
  have hFilt : (nonemptyCols D).filter ((nonemptyCols D).min' hne ≤ ·) = nonemptyCols D := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hx ↦ Finset.min'_le _ _ hx
  rw [rightLoweredAll_def, rightLowered_def, rightLoweredSeq_def, colsFrom_def, hFilt]

/-- When `c₁ < c₂` and no nonempty column of `D` lies strictly between `c₁` and `c₂`, and
`c₁ ∈ nonemptyCols D`, `rightLowered D c₁` is obtained from `rightLowered D c₂` by applying
`lowerCol` at `topRowNat D c₁`. -/
theorem rightLowered_eq_lowerCol_of_next {D : Diagram} {c₁ c₂ : ℕ+}
    (hc₁ : c₁ ∈ nonemptyCols D) (hlt : c₁ < c₂)
    (hnext : ∀ c' ∈ nonemptyCols D, c₁ < c' → c₂ ≤ c') :
    rightLowered D c₁ = lowerCol (rightLowered D c₂) (topRowNat D c₁) := by
  have hFilt : (nonemptyCols D).filter (c₁ < ·) = (nonemptyCols D).filter (c₂ ≤ ·) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, hnext x hx h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, lt_of_lt_of_le hlt h⟩⟩
  rw [rightLowered_def, rightLoweredSeq_def, colsFrom_eq_gt_append_singleton hc₁, hFilt,
    ← colsFrom_def, List.flatMap_append, List.flatMap_singleton, applyMoves_append,
    ← rightLoweredSeq_def, ← rightLowered_def, ← lowerCol_def]

/-- When `D` has no nonempty columns strictly to the right of `c ∈ nonemptyCols D`,
`rightLowered D c = lowerCol D (topRowNat D c)`. -/
theorem rightLowered_eq_lowerCol_of_no_gt {D : Diagram} {c : ℕ+}
    (hc : c ∈ nonemptyCols D) (hgt : (nonemptyCols D).filter (c < ·) = ∅) :
    rightLowered D c = lowerCol D (topRowNat D c) := by
  rw [rightLowered_def, rightLoweredSeq_def, colsFrom_eq_gt_append_singleton hc, hgt,
    Finset.sort_empty, List.nil_append, List.flatMap_singleton, ← lowerCol_def]

end Papers.arxiv_2509_17170
