module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2509_17170.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Basic Properties of Kohnert Moves, Reachability, and Move-Count Extrema

Basic lemmas for diagram slices, weights, empty positions, Kohnert moves, Kohnert steps, the
Kohnert partial order `KohnertLe`, the sets `kohnertDiagrams` (`KD(D)`) and `minimalDiagrams`
(`Min(D)`), valid Kohnert move sequences (`IsValidKohnertSeq`), and the move-count extrema
`maxKohnertMoves` (`MC(D)`) and `minKohnertMoves` (`mc(D)`).

## Source correspondence

- `Paper.tex` (Section `\label{sec:prelim}`, lines 179–224).
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### Diagrams, Slices, Weights, and Empty Positions -/

theorem colCount_eq_zero_iff {D : Diagram} {c : ℕ+} : colCount D c = 0 ↔ colCells D c = ∅ :=
  Finset.card_eq_zero

theorem colCount_pos_iff {D : Diagram} {c : ℕ+} : 0 < colCount D c ↔ (colCells D c).Nonempty :=
  Finset.card_pos

theorem rowCount_eq_zero_iff {D : Diagram} {r : ℕ+} : rowCount D r = 0 ↔ rowCells D r = ∅ :=
  Finset.card_eq_zero

theorem mem_nonemptyCols_iff_colCells_nonempty {D : Diagram} {c : ℕ+} :
    c ∈ nonemptyCols D ↔ (colCells D c).Nonempty := by
  simp only [mem_nonemptyCols_iff, Finset.Nonempty, mem_colCells_iff]

theorem mem_nonemptyCols_iff_colCount_pos {D : Diagram} {c : ℕ+} :
    c ∈ nonemptyCols D ↔ 0 < colCount D c :=
  mem_nonemptyCols_iff_colCells_nonempty.trans colCount_pos_iff.symm

theorem mem_nonemptyRows_iff_rowCells_nonempty {D : Diagram} {r : ℕ+} :
    r ∈ nonemptyRows D ↔ (rowCells D r).Nonempty := by
  simp only [mem_nonemptyRows_iff, Finset.Nonempty, mem_rowCells_iff]

/-- Every cell of `D` lies weakly below row `maxRow D`. -/
theorem le_maxRow_of_mem {D : Diagram} {p : ℕ+ × ℕ+} (hp : p ∈ D) : (p.1 : ℕ) ≤ maxRow D :=
  Finset.le_sup (f := fun r : ℕ+ ↦ (r : ℕ)) (mem_nonemptyRows_iff.mpr ⟨p.2, hp⟩)

/-- Every cell of `D` lies weakly to the left of column `maxCol D`. -/
theorem le_maxCol_of_mem {D : Diagram} {p : ℕ+ × ℕ+} (hp : p ∈ D) : (p.2 : ℕ) ≤ maxCol D :=
  Finset.le_sup (f := fun c : ℕ+ ↦ (c : ℕ)) (mem_nonemptyCols_iff.mpr ⟨p.1, hp⟩)

theorem maxRow_le_iff {D : Diagram} {m : ℕ} : maxRow D ≤ m ↔ ∀ p ∈ D, (p.1 : ℕ) ≤ m := by
  simp only [maxRow_def, Finset.sup_le_iff, mem_nonemptyRows_iff]
  exact ⟨fun h p hp ↦ h p.1 ⟨p.2, hp⟩, fun h r ⟨c, hrc⟩ ↦ h (r, c) hrc⟩

theorem maxCol_le_iff {D : Diagram} {n : ℕ} : maxCol D ≤ n ↔ ∀ p ∈ D, (p.2 : ℕ) ≤ n := by
  simp only [maxCol_def, Finset.sup_le_iff, mem_nonemptyCols_iff]
  exact ⟨fun h p hp ↦ h p.2 ⟨p.1, hp⟩, fun h c ⟨r, hrc⟩ ↦ h (r, c) hrc⟩

/-- Every cell in column `c` of `D` lies weakly below `topRowNat D c`. -/
theorem le_topRowNat_of_mem {D : Diagram} {r c : ℕ+} (h : (r, c) ∈ D) : (r : ℕ) ≤ topRowNat D c :=
  Finset.le_sup (f := fun s : ℕ+ ↦ (s : ℕ)) (mem_colCells_iff.mpr h)

theorem topRowNat_le_iff {D : Diagram} {c : ℕ+} {m : ℕ} :
    topRowNat D c ≤ m ↔ ∀ r : ℕ+, (r, c) ∈ D → (r : ℕ) ≤ m := by
  simp only [topRowNat_def, Finset.sup_le_iff, mem_colCells_iff]

/-- If column `c` of `D` is empty, then `topRowNat D c = 0`. -/
theorem topRowNat_eq_zero_of_notMem {D : Diagram} {c : ℕ+} (hc : c ∉ nonemptyCols D) :
    topRowNat D c = 0 := by
  have hEmpty : colCells D c = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (mt mem_nonemptyCols_iff_colCells_nonempty.mpr hc)
  simp only [topRowNat_def, hEmpty, Finset.sup_empty, Nat.bot_eq_zero]

/-- The topmost row in a nonempty column `c` occupies a cell in `D`. -/
theorem topRow_mem (D : Diagram) (c : ℕ+) (hc : c ∈ nonemptyCols D) : (topRow D c hc, c) ∈ D :=
  mem_colCells_iff.mp (Finset.max'_mem _ _)

/-- Every cell in a nonempty column `c` lies weakly below `topRow D c hc`. -/
theorem le_topRow_of_mem {D : Diagram} {r c : ℕ+} (hc : c ∈ nonemptyCols D) (h : (r, c) ∈ D) :
    r ≤ topRow D c hc := Finset.le_max' _ _ (mem_colCells_iff.mpr h)

/-- For a nonempty column `c`, `(topRow D c hc : ℕ) = topRowNat D c`. -/
theorem topRow_coe_eq_topRowNat (D : Diagram) (c : ℕ+) (hc : c ∈ nonemptyCols D) :
    (topRow D c hc : ℕ) = topRowNat D c :=
  le_antisymm (le_topRowNat_of_mem (topRow_mem D c hc))
    (topRowNat_le_iff.mpr fun _ hr ↦ (PNat.coe_le_coe _ _).mpr (le_topRow_of_mem hc hr))

/-- A nonempty column has strictly positive `topRowNat`. -/
theorem topRowNat_pos_of_mem_nonemptyCols {D : Diagram} {c : ℕ+} (hc : c ∈ nonemptyCols D) :
    0 < topRowNat D c := by rw [← topRow_coe_eq_topRowNat D c hc]; exact (topRow D c hc).pos

/-- Every nonempty column `c` of `D` contains a cell at row `topRowNat D c`. -/
theorem exists_mem_topRowNat_of_mem_nonemptyCols {D : Diagram} {c : ℕ+}
    (hc : c ∈ nonemptyCols D) : ∃ r : ℕ+, (r, c) ∈ D ∧ (r : ℕ) = topRowNat D c :=
  ⟨topRow D c hc, topRow_mem D c hc, topRow_coe_eq_topRowNat D c hc⟩

theorem getElem_rowWeight (D : Diagram) (i : ℕ) (hi : i < (rowWeight D).length) :
    (rowWeight D)[i] = rowCount D i.succPNat := by simp only [rowWeight_def, List.getElem_ofFn]

theorem getElem_colWeight (D : Diagram) (i : ℕ) (hi : i < (colWeight D).length) :
    (colWeight D)[i] = colCount D i.succPNat := by simp only [colWeight_def, List.getElem_ofFn]

private theorem mem_image_succPNat_range_iff {m : ℕ} {r : ℕ+} :
    r ∈ (Finset.range m).image Nat.succPNat ↔ (r : ℕ) ≤ m := by
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨_, hk, hEq⟩ ↦ hEq ▸ hk, fun hr ↦ ⟨r.natPred, ?_, PNat.succPNat_natPred r⟩⟩
  have hpos := r.pos; change (r : ℕ) - 1 < m; omega

private theorem card_image_succPNat_range (m : ℕ) :
    ((Finset.range m).image Nat.succPNat).card = m := by
  rw [Finset.card_image_of_injective _ Nat.succPNat_strictMono.injective, Finset.card_range]

@[simp, grind =]
theorem mem_emptyPositions_iff {D : Diagram} {p : ℕ+ × ℕ+} :
    p ∈ emptyPositions D ↔ p ∉ D ∧ ∃ r' : ℕ+, p.1 < r' ∧ (r', p.2) ∈ D := by
  simp only [emptyPositions_def, Finset.mem_filter, Finset.mem_product,
    mem_image_succPNat_range_iff]
  constructor
  · rintro ⟨⟨_, hc⟩, hpD, hlt⟩
    obtain ⟨r', hr'D, hr'Eq⟩ := exists_mem_topRowNat_of_mem_nonemptyCols hc
    exact ⟨hpD, r', (PNat.coe_lt_coe _ _).mp (hr'Eq ▸ hlt), hr'D⟩
  · rintro ⟨hpD, r', hlt, hr'D⟩
    have hpLt : (p.1 : ℕ) < (r' : ℕ) := (PNat.coe_lt_coe _ _).mpr hlt
    exact ⟨⟨le_trans (le_of_lt hpLt) (le_maxRow_of_mem hr'D),
      mem_nonemptyCols_iff.mpr ⟨r', hr'D⟩⟩, hpD, lt_of_lt_of_le hpLt (le_topRowNat_of_mem hr'D)⟩

theorem mem_emptyPositions_iff_lt_topRowNat {D : Diagram} {p : ℕ+ × ℕ+} :
    p ∈ emptyPositions D ↔ p ∉ D ∧ (p.1 : ℕ) < topRowNat D p.2 := by
  rw [mem_emptyPositions_iff]
  refine ⟨fun ⟨hpD, _, hlt, hr'D⟩ ↦ ⟨hpD, lt_of_lt_of_le ((PNat.coe_lt_coe _ _).mpr hlt)
    (le_topRowNat_of_mem hr'D)⟩, fun ⟨hpD, hlt⟩ ↦ ?_⟩
  have hc : p.2 ∈ nonemptyCols D := by
    by_contra hnc; rw [topRowNat_eq_zero_of_notMem hnc] at hlt; exact Nat.not_lt_zero _ hlt
  obtain ⟨r', hr'D, hr'Eq⟩ := exists_mem_topRowNat_of_mem_nonemptyCols hc
  exact ⟨hpD, r', (PNat.coe_lt_coe _ _).mp (hr'Eq ▸ hlt), hr'D⟩

/-- The number of cells in column `c` is at most the topmost occupied row index in column `c`. -/
theorem colCount_le_topRowNat (D : Diagram) (c : ℕ+) : colCount D c ≤ topRowNat D c := by
  rw [colCount_def, ← card_image_succPNat_range (topRowNat D c)]
  exact Finset.card_le_card fun r hr ↦
    mem_image_succPNat_range_iff.mpr (le_topRowNat_of_mem (mem_colCells_iff.mp hr))

/-- In any column `c`, the number of empty positions plus the number of cells equals
`topRowNat D c`. -/
theorem card_emptyPositions_filter_col_add_colCount (D : Diagram) (c : ℕ+) :
    ((emptyPositions D).filter (fun p ↦ p.2 = c)).card + colCount D c = topRowNat D c := by
  have hSub : colCells D c ⊆ (Finset.range (topRowNat D c)).image Nat.succPNat := fun r hr ↦
    mem_image_succPNat_range_iff.mpr (le_topRowNat_of_mem (mem_colCells_iff.mp hr))
  have hImg : ((emptyPositions D).filter (fun p ↦ p.2 = c)).image Prod.fst =
      (Finset.range (topRowNat D c)).image Nat.succPNat \ colCells D c := by
    ext r
    rw [Finset.mem_sdiff, mem_image_succPNat_range_iff, mem_colCells_iff]
    simp only [Finset.mem_image, Finset.mem_filter, mem_emptyPositions_iff_lt_topRowNat,
      Prod.exists]
    refine ⟨fun ⟨_, _, ⟨⟨hnotD, hlt⟩, hc⟩, hr⟩ ↦ ?_, fun ⟨hle, hnotD⟩ ↦ ?_⟩
    · subst hc hr; exact ⟨le_of_lt hlt, hnotD⟩
    refine ⟨r, c, ⟨⟨hnotD, ?_⟩, rfl⟩, rfl⟩
    rcases lt_or_eq_of_le hle with hlt | hEq
    · exact hlt
    · exfalso
      have hc : c ∈ nonemptyCols D := by
        by_contra hnc; rw [topRowNat_eq_zero_of_notMem hnc] at hEq; exact Nat.ne_of_gt r.pos hEq
      obtain ⟨r', hr'D, hr'Eq⟩ := exists_mem_topRowNat_of_mem_nonemptyCols hc
      exact hnotD ((PNat.eq (hEq.trans hr'Eq.symm)) ▸ hr'D)
  have hInj : Set.InjOn Prod.fst
      (((emptyPositions D).filter (fun p ↦ p.2 = c) : Finset _) : Set (ℕ+ × ℕ+)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext hpq (hp.2.trans hq.2.symm)
  rw [← Finset.card_image_of_injOn hInj, hImg, colCount_def,
    Finset.card_sdiff_add_card_eq_card hSub, card_image_succPNat_range]

/-- The total number of empty positions in `D` equals the sum over nonempty columns `c` of
`topRowNat D c - colCount D c`. -/
theorem card_emptyPositions_eq_sum_nonemptyCols (D : Diagram) :
    (emptyPositions D).card = ∑ c ∈ nonemptyCols D, (topRowNat D c - colCount D c) := by
  have hMaps : ∀ p ∈ emptyPositions D, p.2 ∈ nonemptyCols D := fun p hp ↦
    let ⟨_, r', _, hr'D⟩ := mem_emptyPositions_iff.mp hp; mem_nonemptyCols_iff.mpr ⟨r', hr'D⟩
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := card_emptyPositions_filter_col_add_colCount D c; omega

/-! ### Kohnert Moves -/

theorem IsRightmostInRow.mem {D : Diagram} {r c : ℕ+} (h : IsRightmostInRow D r c) :
    (r, c) ∈ D := h.1

theorem IsRightmostInRow.le_of_mem {D : Diagram} {r c c' : ℕ+} (h : IsRightmostInRow D r c)
    (hc' : (r, c') ∈ D) : c' ≤ c := h.2 c' hc'

/-- The rightmost cell in a row is unique. -/
theorem IsRightmostInRow.unique {D : Diagram} {r c₁ c₂ : ℕ+}
    (h₁ : IsRightmostInRow D r c₁) (h₂ : IsRightmostInRow D r c₂) : c₁ = c₂ :=
  le_antisymm (h₂.le_of_mem h₁.mem) (h₁.le_of_mem h₂.mem)

/-- Every occupied row has a unique rightmost cell. -/
theorem existsUnique_isRightmostInRow_of_mem {D : Diagram} {r c₀ : ℕ+} (h : (r, c₀) ∈ D) :
    ∃! c : ℕ+, IsRightmostInRow D r c := by
  have hne : (rowCells D r).Nonempty := ⟨c₀, mem_rowCells_iff.mpr h⟩
  have hmax : IsRightmostInRow D r ((rowCells D r).max' hne) :=
    ⟨mem_rowCells_iff.mp (Finset.max'_mem _ hne),
      fun _ hc' ↦ Finset.le_max' _ _ (mem_rowCells_iff.mpr hc')⟩
  exact ⟨(rowCells D r).max' hne, hmax, fun _ hc ↦ hc.unique hmax⟩

theorem IsKohnertTarget.lt {D : Diagram} {r r' c : ℕ+} (h : IsKohnertTarget D r r' c) :
    r' < r := h.1

theorem IsKohnertTarget.notMem {D : Diagram} {r r' c : ℕ+} (h : IsKohnertTarget D r r' c) :
    (r', c) ∉ D := h.2.1

theorem IsKohnertTarget.mem_between {D : Diagram} {r r' c s : ℕ+}
    (h : IsKohnertTarget D r r' c) (h₁ : r' < s) (h₂ : s < r) : (s, c) ∈ D := h.2.2 s h₁ h₂

/-- The Kohnert target row below `(r, c)` is unique when it exists. -/
theorem IsKohnertTarget.unique {D : Diagram} {r r₁ r₂ c : ℕ+}
    (h₁ : IsKohnertTarget D r r₁ c) (h₂ : IsKohnertTarget D r r₂ c) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | hEq | hgt
  · exact absurd (h₁.mem_between hlt h₂.lt) h₂.notMem
  · exact hEq
  · exact absurd (h₂.mem_between hgt h₁.lt) h₁.notMem

/-- If there is at least one unoccupied position strictly below `(r, c)` in column `c`, then
there is a unique highest such position. -/
theorem existsUnique_isKohnertTarget_of_exists_lt_notMem {D : Diagram} {r c : ℕ+}
    (h : ∃ r₀ : ℕ+, r₀ < r ∧ (r₀, c) ∉ D) : ∃! r' : ℕ+, IsKohnertTarget D r r' c := by
  set S : Finset ℕ+ := (Finset.Ico 1 r).filter (fun s ↦ (s, c) ∉ D)
  obtain ⟨r₀, hr₀lt, hr₀not⟩ := h
  have hne : S.Nonempty :=
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨one_le, hr₀lt⟩, hr₀not⟩⟩
  have hfilt := Finset.mem_filter.mp (Finset.max'_mem S hne)
  have hr'Spec : IsKohnertTarget D r (S.max' hne) c := by
    refine ⟨(Finset.mem_Ico.mp hfilt.1).2, hfilt.2, fun s hgt hlt ↦ ?_⟩
    by_contra hsnot
    exact not_le_of_gt hgt (Finset.le_max' S s
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨one_le, hlt⟩, hsnot⟩))
  exact ⟨S.max' hne, hr'Spec, fun _ hr'' ↦ hr''.unique hr'Spec⟩

/-- When `(r, c)` is rightmost in row `r` of `D` and `(r', c)` is its Kohnert target,
`kohnertMove D r` replaces `(r, c)` with `(r', c)`. -/
theorem kohnertMove_eq_insert_erase_of_isRightmostInRow_of_isKohnertTarget
    {D : Diagram} {r r' c : ℕ+}
    (hrm : IsRightmostInRow D r c) (htgt : IsKohnertTarget D r r' c) :
    kohnertMove D r = insert (r', c) (D.erase (r, c)) := by
  have hr : (rowCells D r).Nonempty := ⟨c, mem_rowCells_iff.mpr hrm.mem⟩
  have hcEq : (rowCells D r).max' hr = c :=
    IsRightmostInRow.unique
      ⟨mem_rowCells_iff.mp (Finset.max'_mem _ hr),
        fun _ hc' ↦ Finset.le_max' _ _ (mem_rowCells_iff.mpr hc')⟩ hrm
  set below := (Finset.Ico 1 r).filter (fun s ↦ (s, c) ∉ D)
  have hb : below.Nonempty :=
    ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨one_le, htgt.lt⟩, htgt.notMem⟩⟩
  have hr'Eq : below.max' hb = r' := by
    have hfilt := Finset.mem_filter.mp (Finset.max'_mem below hb)
    have hmaxTgt : IsKohnertTarget D r (below.max' hb) c := by
      refine ⟨(Finset.mem_Ico.mp hfilt.1).2, hfilt.2, fun s hgt hlt ↦ ?_⟩
      by_contra hsnot
      exact not_le_of_gt hgt (Finset.le_max' below s
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨one_le, hlt⟩, hsnot⟩))
    exact hmaxTgt.unique htgt
  rw [kohnertMove_def, dite_eq_left hr]; dsimp only; simp only [hcEq]; rw [dite_eq_left hb, hr'Eq]

/-- If `kohnertMove D r ≠ D`, then there exist the rightmost cell `(r, c)` in row `r` and its
Kohnert target `(r', c)` such that `kohnertMove D r = insert (r', c) (D.erase (r, c))`. -/
theorem exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne {D : Diagram} {r : ℕ+}
    (hne : kohnertMove D r ≠ D) :
    ∃ c r' : ℕ+, IsRightmostInRow D r c ∧ IsKohnertTarget D r r' c ∧
      kohnertMove D r = insert (r', c) (D.erase (r, c)) := by
  by_cases hr : (rowCells D r).Nonempty
  · set c := (rowCells D r).max' hr
    have hrm : IsRightmostInRow D r c :=
      ⟨mem_rowCells_iff.mp (Finset.max'_mem _ hr),
        fun _ hc' ↦ Finset.le_max' _ _ (mem_rowCells_iff.mpr hc')⟩
    set below := (Finset.Ico 1 r).filter (fun s ↦ (s, c) ∉ D)
    by_cases hb : below.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hb; have hfilt := Finset.mem_filter.mp hr₀
      obtain ⟨r', htgt, _⟩ := existsUnique_isKohnertTarget_of_exists_lt_notMem
        ⟨r₀, (Finset.mem_Ico.mp hfilt.1).2, hfilt.2⟩
      exact ⟨c, r', hrm, htgt,
        kohnertMove_eq_insert_erase_of_isRightmostInRow_of_isKohnertTarget hrm htgt⟩
    · exact absurd (by rw [kohnertMove_def, dite_eq_left hr]; exact dite_eq_right hb) hne
  · exact absurd (by rw [kohnertMove_def, dite_eq_right hr]) hne

/-- A Kohnert move at row `r` is nontrivial iff row `r` has a rightmost cell with a Kohnert
target below it. -/
theorem kohnertMove_ne_self_iff {D : Diagram} {r : ℕ+} :
    kohnertMove D r ≠ D ↔ ∃ c r' : ℕ+, IsRightmostInRow D r c ∧ IsKohnertTarget D r r' c := by
  refine ⟨fun hne ↦ ?_, fun ⟨c, r', hrm, htgt⟩ hEq ↦ ?_⟩
  · obtain ⟨c, r', hrm, htgt, _⟩ := exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
    exact ⟨c, r', hrm, htgt⟩
  · rw [kohnertMove_eq_insert_erase_of_isRightmostInRow_of_isKohnertTarget hrm htgt] at hEq
    exact htgt.notMem (hEq ▸ Finset.mem_insert_self _ _)

/-- A Kohnert move at row `r` is nontrivial iff row `r` has a rightmost cell `(r, c)` with at
least one unoccupied position `(r', c)` strictly below it. -/
theorem kohnertMove_ne_self_iff_exists_empty {D : Diagram} {r : ℕ+} :
    kohnertMove D r ≠ D ↔ ∃ c : ℕ+, IsRightmostInRow D r c ∧ ∃ r' < r, (r', c) ∉ D := by
  rw [kohnertMove_ne_self_iff]
  refine ⟨fun ⟨c, r', hrm, htgt⟩ ↦ ⟨c, hrm, r', htgt.lt, htgt.notMem⟩,
    fun ⟨c, hrm, r₀, hlt, hnot⟩ ↦ ?_⟩
  obtain ⟨r', htgt, _⟩ := existsUnique_isKohnertTarget_of_exists_lt_notMem ⟨r₀, hlt, hnot⟩
  exact ⟨c, r', hrm, htgt⟩

/-- A Kohnert move at row `r` is trivial iff every position strictly below the rightmost cell
in row `r` (if row `r` is nonempty) is occupied. -/
theorem kohnertMove_eq_self_iff_forall {D : Diagram} {r : ℕ+} :
    kohnertMove D r = D ↔ ∀ c : ℕ+, IsRightmostInRow D r c → ∀ r' < r, (r', c) ∈ D := by
  rw [← not_iff_not]
  have h := kohnertMove_ne_self_iff_exists_empty (D := D) (r := r)
  push Not at *; exact h

/-- A Kohnert move preserves the number of cells of a diagram. -/
theorem card_kohnertMove (D : Diagram) (r : ℕ+) : (kohnertMove D r).card = D.card := by
  by_cases hne : kohnertMove D r = D
  · rw [hne]
  · obtain ⟨c, r', hrm, htgt, hEq⟩ := exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
    rw [hEq, Finset.card_insert_of_notMem (fun h ↦ htgt.notMem (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hrm.mem]

/-- A Kohnert move preserves the number of cells in every column. -/
theorem colCount_kohnertMove (D : Diagram) (r c : ℕ+) :
    colCount (kohnertMove D r) c = colCount D c := by
  by_cases hne : kohnertMove D r = D
  · rw [hne]
  · obtain ⟨c₀, r', hrm, htgt, hEq⟩ :=
      exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
    by_cases hcc : c = c₀
    · subst hcc
      have hColEq : colCells (kohnertMove D r) c = insert r' ((colCells D c).erase r) := by
        ext s; simp only [mem_colCells_iff, hEq, Finset.mem_insert, Finset.mem_erase, ne_eq,
          Prod.mk.injEq, and_true]
      rw [colCount_def, colCount_def, hColEq,
        Finset.card_insert_of_notMem
          (fun hs ↦ htgt.notMem (mem_colCells_iff.mp (Finset.mem_of_mem_erase hs))),
        Finset.card_erase_add_one (mem_colCells_iff.mpr hrm.mem)]
    · have hColEq : colCells (kohnertMove D r) c = colCells D c := by
        ext s; simp only [mem_colCells_iff, hEq, Finset.mem_insert, Finset.mem_erase, ne_eq,
          Prod.mk.injEq, hcc, and_false, false_or, not_false_eq_true, true_and]
      rw [colCount_def, colCount_def, hColEq]

/-- A Kohnert move preserves the set of nonempty columns. -/
theorem nonemptyCols_kohnertMove (D : Diagram) (r : ℕ+) :
    nonemptyCols (kohnertMove D r) = nonemptyCols D := by
  ext c; rw [mem_nonemptyCols_iff_colCount_pos, mem_nonemptyCols_iff_colCount_pos,
    colCount_kohnertMove]

/-- A Kohnert move never increases `maxRow`. -/
theorem maxRow_kohnertMove_le (D : Diagram) (r : ℕ+) : maxRow (kohnertMove D r) ≤ maxRow D := by
  by_cases hne : kohnertMove D r = D
  · rw [hne]
  · obtain ⟨c, r', hrm, htgt, hEq⟩ := exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
    rw [maxRow_le_iff]; intro p hp; rw [hEq, Finset.mem_insert, Finset.mem_erase] at hp
    rcases hp with rfl | ⟨_, hpD⟩
    · exact le_trans (le_of_lt ((PNat.coe_lt_coe _ _).mpr htgt.lt)) (le_maxRow_of_mem hrm.mem)
    · exact le_maxRow_of_mem hpD

/-- A Kohnert move preserves `maxCol`. -/
theorem maxCol_kohnertMove (D : Diagram) (r : ℕ+) : maxCol (kohnertMove D r) = maxCol D := by
  rw [maxCol_def, maxCol_def, nonemptyCols_kohnertMove]

/-- A Kohnert move preserves `colWeight`. -/
theorem colWeight_kohnertMove (D : Diagram) (r : ℕ+) :
    colWeight (kohnertMove D r) = colWeight D :=
  List.ext_getElem (by rw [length_colWeight, length_colWeight, maxCol_kohnertMove])
    fun _ _ _ ↦ by rw [getElem_colWeight, getElem_colWeight, colCount_kohnertMove]

/-- A Kohnert move never increases `topRowNat` in any column. -/
theorem topRowNat_kohnertMove_le (D : Diagram) (r c : ℕ+) :
    topRowNat (kohnertMove D r) c ≤ topRowNat D c := by
  by_cases hne : kohnertMove D r = D
  · rw [hne]
  · obtain ⟨_, _, hrm, htgt, hEq⟩ := exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
    rw [topRowNat_le_iff]; intro s hs; rw [hEq, Finset.mem_insert, Finset.mem_erase] at hs
    rcases hs with hEq' | ⟨_, hsD⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq'
      exact le_trans (le_of_lt ((PNat.coe_lt_coe _ _).mpr htgt.lt)) (le_topRowNat_of_mem hrm.mem)
    · exact le_topRowNat_of_mem hsD

/-- A nontrivial Kohnert move strictly decreases `rowSum`. -/
theorem rowSum_kohnertMove_lt {D : Diagram} {r : ℕ+} (hne : kohnertMove D r ≠ D) :
    rowSum (kohnertMove D r) < rowSum D := by
  obtain ⟨c, r', hrm, htgt, hEq⟩ := exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
  have hNew : rowSum (kohnertMove D r) = (r' : ℕ) + ∑ p ∈ D.erase (r, c), (p.1 : ℕ) := by
    rw [rowSum_def, hEq, Finset.sum_insert (fun h ↦ htgt.notMem (Finset.mem_of_mem_erase h))]
  have hOld : rowSum D = (r : ℕ) + ∑ p ∈ D.erase (r, c), (p.1 : ℕ) := by
    rw [rowSum_def, ← Finset.add_sum_erase _ _ hrm.mem]
  have hlt : (r' : ℕ) < (r : ℕ) := (PNat.coe_lt_coe _ _).mpr htgt.lt; omega

/-- Any Kohnert move weakly decreases `rowSum`. -/
theorem rowSum_kohnertMove_le (D : Diagram) (r : ℕ+) : rowSum (kohnertMove D r) ≤ rowSum D := by
  by_cases hne : kohnertMove D r = D
  · rw [hne]
  · exact le_of_lt (rowSum_kohnertMove_lt hne)

/-- Applying a Kohnert move strictly above `maxRow D` leaves `D` unchanged. -/
theorem kohnertMove_eq_self_of_maxRow_lt {D : Diagram} {r : ℕ+} (h : maxRow D < (r : ℕ)) :
    kohnertMove D r = D :=
  kohnertMove_eq_self_iff_forall.mpr fun _ hrm ↦ absurd (le_maxRow_of_mem hrm.mem) (not_le_of_gt h)

/-- Distinct rows yielding the same nontrivial Kohnert move from `D` must coincide. -/
theorem kohnertMove_injective_row {D : Diagram} {r₁ r₂ : ℕ+}
    (hEq : kohnertMove D r₁ = kohnertMove D r₂) (hne : kohnertMove D r₁ ≠ D) : r₁ = r₂ := by
  obtain ⟨c₁, _, hrm₁, htgt₁, hEq₁⟩ :=
    exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
  obtain ⟨c₂, _, _, _, hEq₂⟩ :=
    exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne (hEq ▸ hne)
  have hnotIn₂ : (r₁, c₁) ∉ kohnertMove D r₂ := by
    rw [← hEq, hEq₁, Finset.mem_insert, Finset.mem_erase]
    rintro (hPair | ⟨hneq, _⟩)
    · exact ne_of_gt htgt₁.lt (Prod.mk.inj hPair).1
    · exact hneq rfl
  rw [hEq₂, Finset.mem_insert, Finset.mem_erase] at hnotIn₂
  have hPairEq : (r₁, c₁) = (r₂, c₂) := by
    by_contra hneq; exact hnotIn₂ (Or.inr ⟨hneq, hrm₁.mem⟩)
  exact (Prod.mk.inj hPairEq).1

/-! ### Reachability, `KD(D)`, `Min(D)`, `KSeq`, `MC(D)`, and `mc(D)` -/

theorem KohnertStep.ne {D D' : Diagram} (h : KohnertStep D D') : D' ≠ D := let ⟨_, _, h⟩ := h; h

theorem KohnertStep.rowSum_lt {D D' : Diagram} (h : KohnertStep D D') : rowSum D' < rowSum D :=
  let ⟨_, hr, hne⟩ := h; hr ▸ rowSum_kohnertMove_lt (hr.symm ▸ hne)

theorem KohnertStep.card_eq {D D' : Diagram} (h : KohnertStep D D') : D'.card = D.card :=
  let ⟨r, hr, _⟩ := h; hr ▸ card_kohnertMove D r

theorem KohnertStep.colCount_eq {D D' : Diagram} (h : KohnertStep D D') (c : ℕ+) :
    colCount D' c = colCount D c := let ⟨r, hr, _⟩ := h; hr ▸ colCount_kohnertMove D r c

theorem KohnertStep.nonemptyCols_eq {D D' : Diagram} (h : KohnertStep D D') :
    nonemptyCols D' = nonemptyCols D := let ⟨r, hr, _⟩ := h; hr ▸ nonemptyCols_kohnertMove D r

theorem KohnertStep.maxRow_le {D D' : Diagram} (h : KohnertStep D D') : maxRow D' ≤ maxRow D :=
  let ⟨r, hr, _⟩ := h; hr ▸ maxRow_kohnertMove_le D r

theorem KohnertStep.maxCol_eq {D D' : Diagram} (h : KohnertStep D D') : maxCol D' = maxCol D :=
  let ⟨r, hr, _⟩ := h; hr ▸ maxCol_kohnertMove D r

theorem KohnertStep.topRowNat_le {D D' : Diagram} (h : KohnertStep D D') (c : ℕ+) :
    topRowNat D' c ≤ topRowNat D c := let ⟨r, hr, _⟩ := h; hr ▸ topRowNat_kohnertMove_le D r c

/-- Unpacks a `KohnertStep` into the row `r`, rightmost cell `(r, c)`, target `(r', c)`, and
insert-erase presentation of `D'`. -/
theorem KohnertStep.exists_isRightmostInRow_isKohnertTarget {D D' : Diagram}
    (h : KohnertStep D D') :
    ∃ r c r' : ℕ+, IsRightmostInRow D r c ∧ IsKohnertTarget D r r' c ∧
      D' = insert (r', c) (D.erase (r, c)) := by
  obtain ⟨r, rfl, hne⟩ := h
  obtain ⟨c, r', hrm, htgt, hEq⟩ := exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne hne
  exact ⟨r, c, r', hrm, htgt, hEq⟩

theorem KohnertLe.rowSum_le {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) : rowSum D₂ ≤ rowSum D₁ := by
  induction h with | refl => exact le_rfl | tail _ s ih => exact le_trans (le_of_lt s.rowSum_lt) ih

theorem KohnertLe.rowSum_lt_of_ne {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) (hne : D₂ ≠ D₁) :
    rowSum D₂ < rowSum D₁ := by
  cases h with
  | refl => exact absurd rfl hne
  | tail p s => exact lt_of_lt_of_le s.rowSum_lt (KohnertLe.rowSum_le p)

theorem KohnertLe.antisymm {D₁ D₂ : Diagram} (h₁ : KohnertLe D₁ D₂) (h₂ : KohnertLe D₂ D₁) :
    D₁ = D₂ := by
  by_contra hne; have hlt := h₁.rowSum_lt_of_ne hne; have hle := h₂.rowSum_le; omega

theorem KohnertLe.card_eq {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) : D₂.card = D₁.card := by
  induction h with | refl => rfl | tail _ s ih => exact s.card_eq.trans ih

theorem KohnertLe.colCount_eq {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) (c : ℕ+) :
    colCount D₂ c = colCount D₁ c := by
  induction h with | refl => rfl | tail _ s ih => exact (s.colCount_eq c).trans ih

theorem KohnertLe.nonemptyCols_eq {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) :
    nonemptyCols D₂ = nonemptyCols D₁ := by
  induction h with | refl => rfl | tail _ s ih => exact s.nonemptyCols_eq.trans ih

theorem KohnertLe.maxRow_le {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) : maxRow D₂ ≤ maxRow D₁ := by
  induction h with | refl => exact le_rfl | tail _ s ih => exact le_trans s.maxRow_le ih

theorem KohnertLe.maxCol_eq {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) : maxCol D₂ = maxCol D₁ := by
  induction h with | refl => rfl | tail _ s ih => exact s.maxCol_eq.trans ih

theorem KohnertLe.topRowNat_le {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) (c : ℕ+) :
    topRowNat D₂ c ≤ topRowNat D₁ c := by
  induction h with | refl => exact le_rfl | tail _ s ih => exact le_trans (s.topRowNat_le c) ih

theorem kohnertLe_kohnertMove (D : Diagram) (r : ℕ+) : KohnertLe (kohnertMove D r) D := by
  by_cases hne : kohnertMove D r = D
  · rw [hne]; exact kohnertLe_refl D
  · exact KohnertStep.kohnertLe ⟨r, rfl, hne⟩

theorem kohnertLe_applyMoves (D : Diagram) (seq : List ℕ+) : KohnertLe (applyMoves D seq) D := by
  induction seq generalizing D with
  | nil => exact kohnertLe_refl D
  | cons r _ ih => rw [applyMoves_cons]; exact (ih _).trans (kohnertLe_kohnertMove D r)

/-- `D₂ ⪯ D₁` iff `D₂` can be obtained from `D₁` by applying some finite list of Kohnert moves. -/
theorem kohnertLe_iff_exists_applyMoves {D₂ D₁ : Diagram} :
    KohnertLe D₂ D₁ ↔ ∃ seq : List ℕ+, applyMoves D₁ seq = D₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨seq, hEq⟩ ↦ hEq ▸ kohnertLe_applyMoves D₁ seq⟩
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
    obtain ⟨seq, hseq⟩ := ih; obtain ⟨r, hr, _⟩ := hstep
    exact ⟨seq ++ [r], by rw [applyMoves_append, hseq, applyMoves_cons, applyMoves_nil, hr]⟩

/-- The finite set `KD(D)` of all diagrams obtainable from `D` by sequences of Kohnert moves. -/
noncomputable def kohnertDiagrams (D : Diagram) : Finset Diagram := by
  classical
  exact ((Finset.range (maxRow D)).image Nat.succPNat ×ˢ nonemptyCols D).powerset.filter
    (fun D' ↦ KohnertLe D' D)

theorem kohnertDiagrams_def (D : Diagram) :
    kohnertDiagrams D =
      @Finset.filter Diagram (fun D' ↦ KohnertLe D' D) (Classical.decPred _)
        ((Finset.range (maxRow D)).image Nat.succPNat ×ˢ nonemptyCols D).powerset := by
  classical
  rfl

@[simp, grind =]
theorem mem_kohnertDiagrams_iff {D D' : Diagram} : D' ∈ kohnertDiagrams D ↔ KohnertLe D' D := by
  classical
  simp only [kohnertDiagrams, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hle p hp
  simp only [Finset.mem_product, mem_image_succPNat_range_iff]
  refine ⟨le_trans (le_maxRow_of_mem hp) hle.maxRow_le, ?_⟩
  rw [← hle.nonemptyCols_eq]; exact mem_nonemptyCols_iff.mpr ⟨p.1, hp⟩

theorem self_mem_kohnertDiagrams (D : Diagram) : D ∈ kohnertDiagrams D :=
  mem_kohnertDiagrams_iff.mpr (kohnertLe_refl D)

theorem isMinimalDiagram_iff_forall_nonemptyRows {D : Diagram} :
    IsMinimalDiagram D ↔ ∀ r ∈ nonemptyRows D, kohnertMove D r = D := by
  refine ⟨fun h r _ ↦ h r, fun h r ↦ ?_⟩
  by_cases hr : r ∈ nonemptyRows D
  · exact h r hr
  · exact kohnertMove_eq_self_iff_forall.mpr fun c hrm ↦
      absurd (mem_nonemptyRows_iff.mpr ⟨c, hrm.mem⟩) hr

/-- Computable decidability of `IsMinimalDiagram` via checking only nonempty rows. -/
instance instDecidablePredIsMinimalDiagram : DecidablePred IsMinimalDiagram :=
  fun D ↦ decidable_of_iff (∀ r ∈ nonemptyRows D, kohnertMove D r = D)
    isMinimalDiagram_iff_forall_nonemptyRows.symm

theorem isMinimalDiagram_iff_no_step {D : Diagram} :
    IsMinimalDiagram D ↔ ∀ D' : Diagram, ¬ KohnertStep D D' := by
  refine ⟨fun h _ ⟨r, hr, hne⟩ ↦ hne (hr.symm.trans (h r)), fun h r ↦ ?_⟩
  by_contra hne; exact h (kohnertMove D r) ⟨r, rfl, hne⟩

/-- A minimal diagram admits no strictly smaller diagram in the Kohnert order. -/
theorem IsMinimalDiagram.eq_of_kohnertLe {D D' : Diagram}
    (hmin : IsMinimalDiagram D) (hle : KohnertLe D' D) : D' = D := by
  cases hle using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ => exact absurd hstep (isMinimalDiagram_iff_no_step.mp hmin _)

/-- The finite set `Min(D)` of minimal diagrams reachable from `D`. -/
@[expose] noncomputable def minimalDiagrams (D : Diagram) : Finset Diagram :=
  (kohnertDiagrams D).filter IsMinimalDiagram

theorem minimalDiagrams_def (D : Diagram) :
    minimalDiagrams D = (kohnertDiagrams D).filter IsMinimalDiagram := rfl

@[simp, grind =]
theorem mem_minimalDiagrams_iff {D D' : Diagram} :
    D' ∈ minimalDiagrams D ↔ KohnertLe D' D ∧ IsMinimalDiagram D' := by
  simp only [minimalDiagrams, Finset.mem_filter, mem_kohnertDiagrams_iff]

theorem IsValidKohnertSeq.applyMoves_eq {D D' : Diagram} {seq : List ℕ+}
    (h : IsValidKohnertSeq D D' seq) : applyMoves D seq = D' := by
  induction seq generalizing D with | nil => exact h | cons _ _ ih => exact ih h.2

theorem IsValidKohnertSeq.kohnertLe {D D' : Diagram} {seq : List ℕ+}
    (h : IsValidKohnertSeq D D' seq) : KohnertLe D' D :=
  kohnertLe_iff_exists_applyMoves.mpr ⟨seq, h.applyMoves_eq⟩

/-- Every valid Kohnert sequence from `D` to `D'` has length at most `rowSum D - rowSum D'`. -/
theorem IsValidKohnertSeq.length_le_rowSum_sub {D D' : Diagram} {seq : List ℕ+}
    (h : IsValidKohnertSeq D D' seq) : seq.length ≤ rowSum D - rowSum D' := by
  induction seq generalizing D with
  | nil => simp only [List.length_nil, Nat.zero_le]
  | cons _ _ ih =>
    have hlt := rowSum_kohnertMove_lt h.1; have hle := h.2.kohnertLe.rowSum_le
    have ih' := ih h.2; simp only [List.length_cons]; omega

theorem IsValidKohnertSeq.append {D₁ D₂ D₃ : Diagram} {s₁ s₂ : List ℕ+}
    (h₁ : IsValidKohnertSeq D₁ D₂ s₁) (h₂ : IsValidKohnertSeq D₂ D₃ s₂) :
    IsValidKohnertSeq D₁ D₃ (s₁ ++ s₂) := by
  induction s₁ generalizing D₁ with
  | nil => rw [isValidKohnertSeq_nil] at h₁; subst h₁; exact h₂
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2⟩

/-- Whenever `D₂ ⪯ D₁`, there exists a valid sequence of nontrivial Kohnert moves from `D₁`
to `D₂`. -/
theorem exists_isValidKohnertSeq_of_kohnertLe {D₂ D₁ : Diagram} (h : KohnertLe D₂ D₁) :
    ∃ seq : List ℕ+, IsValidKohnertSeq D₁ D₂ seq := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head hstep _ ih =>
    obtain ⟨r, hr, hne⟩ := hstep; obtain ⟨rs, hrs⟩ := ih
    exact ⟨r :: rs, by rw [isValidKohnertSeq_cons, hr]; exact ⟨hne, hrs⟩⟩

/-- Every diagram admits a valid sequence of nontrivial Kohnert moves ending at a minimal
diagram. -/
theorem exists_isValidKohnertSeq_minimal (D : Diagram) :
    ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+, IsValidKohnertSeq D D' seq := by
  suffices h : ∀ n (D : Diagram), rowSum D = n →
      ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+, IsValidKohnertSeq D D' seq from
    h (rowSum D) D rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn
    by_cases hmin : IsMinimalDiagram D
    · exact ⟨D, mem_minimalDiagrams_iff.mpr ⟨kohnertLe_refl D, hmin⟩, [], rfl⟩
    · have hex : ∃ r : ℕ+, kohnertMove D r ≠ D := by
        rw [isMinimalDiagram_def] at hmin; push Not at hmin; exact hmin
      obtain ⟨r, hne⟩ := hex
      obtain ⟨D', hD', rs, hrs⟩ := ih _ (hn ▸ rowSum_kohnertMove_lt hne) (kohnertMove D r) rfl
      obtain ⟨hle', hmin'⟩ := mem_minimalDiagrams_iff.mp hD'
      exact ⟨D', mem_minimalDiagrams_iff.mpr ⟨hle'.trans (kohnertLe_kohnertMove D r), hmin'⟩,
        r :: rs, hne, hrs⟩

/-- Every diagram has at least one reachable minimal diagram. -/
theorem minimalDiagrams_nonempty (D : Diagram) : (minimalDiagrams D).Nonempty :=
  let ⟨D', hD', _⟩ := exists_isValidKohnertSeq_minimal D; ⟨D', hD'⟩

private theorem kohnertMoveLengths_nonempty (D : Diagram) :
    {n : ℕ | ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = n}.Nonempty :=
  let ⟨D', hD', seq, hseq⟩ := exists_isValidKohnertSeq_minimal D
  ⟨seq.length, D', hD', seq, hseq, rfl⟩

private theorem kohnertMoveLengths_bddAbove (D : Diagram) :
    BddAbove {n : ℕ | ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = n} :=
  ⟨rowSum D, fun _ ⟨_, _, _, hseq, hn⟩ ↦ hn ▸ le_trans hseq.length_le_rowSum_sub (Nat.sub_le _ _)⟩

/-- The maximum number `MC(D)` of nontrivial Kohnert moves that can be applied to `D` to reach
a minimal diagram in `Min(D)`. -/
@[expose] noncomputable def maxKohnertMoves (D : Diagram) : ℕ :=
  sSup {n : ℕ | ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
    IsValidKohnertSeq D D' seq ∧ seq.length = n}

theorem maxKohnertMoves_def (D : Diagram) :
    maxKohnertMoves D = sSup {n : ℕ | ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = n} := rfl

/-- The minimum number `mc(D)` of nontrivial Kohnert moves needed to reach a minimal diagram
in `Min(D)` starting from `D`. -/
@[expose] noncomputable def minKohnertMoves (D : Diagram) : ℕ :=
  sInf {n : ℕ | ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
    IsValidKohnertSeq D D' seq ∧ seq.length = n}

theorem minKohnertMoves_def (D : Diagram) :
    minKohnertMoves D = sInf {n : ℕ | ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = n} := rfl

/-- Any valid Kohnert sequence from `D` to a minimal diagram has length at most `MC(D)`. -/
theorem le_maxKohnertMoves_of_isValidKohnertSeq {D D' : Diagram} {seq : List ℕ+}
    (hD' : D' ∈ minimalDiagrams D) (hseq : IsValidKohnertSeq D D' seq) :
    seq.length ≤ maxKohnertMoves D :=
  le_csSup (kohnertMoveLengths_bddAbove D) ⟨D', hD', seq, hseq, rfl⟩

/-- Any valid Kohnert sequence starting from `D` (ending at any diagram `D'`) has length at
most `MC(D)`. -/
theorem le_maxKohnertMoves_of_isValidKohnertSeq_any {D D' : Diagram} {seq : List ℕ+}
    (hseq : IsValidKohnertSeq D D' seq) : seq.length ≤ maxKohnertMoves D := by
  obtain ⟨_, hD'', _, hrs⟩ := exists_isValidKohnertSeq_minimal D'
  obtain ⟨hle'', hmin''⟩ := mem_minimalDiagrams_iff.mp hD''
  have hle := le_maxKohnertMoves_of_isValidKohnertSeq
    (mem_minimalDiagrams_iff.mpr ⟨hle''.trans hseq.kohnertLe, hmin''⟩) (hseq.append hrs)
  rw [List.length_append] at hle; omega

/-- There exists a minimal diagram `D' ∈ Min(D)` and a valid Kohnert sequence from `D` to `D'`
achieving length `MC(D)`. -/
theorem exists_isValidKohnertSeq_eq_maxKohnertMoves (D : Diagram) :
    ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = maxKohnertMoves D :=
  Nat.sSup_mem (kohnertMoveLengths_nonempty D) (kohnertMoveLengths_bddAbove D)

/-- Characterization of `MC(D)` by an upper bound over all minimal-ending valid sequences and
an attaining witness. -/
theorem maxKohnertMoves_eq_of_le_of_exists {D : Diagram} {N : ℕ}
    (hle : ∀ D' ∈ minimalDiagrams D, ∀ seq : List ℕ+,
      IsValidKohnertSeq D D' seq → seq.length ≤ N)
    (hex : ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = N) : maxKohnertMoves D = N :=
  le_antisymm
    (csSup_le (kohnertMoveLengths_nonempty D) fun _ ⟨D', hD', seq, hseq, hn⟩ ↦
      hn ▸ hle D' hD' seq hseq)
    (let ⟨_, hD', _, hseq, hlen⟩ := hex; hlen ▸ le_maxKohnertMoves_of_isValidKohnertSeq hD' hseq)

/-- Any valid Kohnert sequence from `D` to a minimal diagram has length at least `mc(D)`. -/
theorem minKohnertMoves_le_of_isValidKohnertSeq {D D' : Diagram} {seq : List ℕ+}
    (hD' : D' ∈ minimalDiagrams D) (hseq : IsValidKohnertSeq D D' seq) :
    minKohnertMoves D ≤ seq.length := Nat.sInf_le ⟨D', hD', seq, hseq, rfl⟩

/-- There exists a minimal diagram `D' ∈ Min(D)` and a valid Kohnert sequence from `D` to `D'`
achieving length `mc(D)`. -/
theorem exists_isValidKohnertSeq_eq_minKohnertMoves (D : Diagram) :
    ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = minKohnertMoves D :=
  Nat.sInf_mem (kohnertMoveLengths_nonempty D)

/-- Characterization of `mc(D)` by a lower bound over all minimal-ending valid sequences and
an attaining witness. -/
theorem minKohnertMoves_eq_of_le_of_exists {D : Diagram} {N : ℕ}
    (hle : ∀ D' ∈ minimalDiagrams D, ∀ seq : List ℕ+,
      IsValidKohnertSeq D D' seq → N ≤ seq.length)
    (hex : ∃ D' ∈ minimalDiagrams D, ∃ seq : List ℕ+,
      IsValidKohnertSeq D D' seq ∧ seq.length = N) : minKohnertMoves D = N :=
  le_antisymm
    (let ⟨_, hD', _, hseq, hlen⟩ := hex; hlen ▸ minKohnertMoves_le_of_isValidKohnertSeq hD' hseq)
    (le_csInf (kohnertMoveLengths_nonempty D) fun _ ⟨D', hD', seq, hseq, hn⟩ ↦
      hn ▸ hle D' hD' seq hseq)

/-- `mc(D) ≤ MC(D)` for every diagram `D`. -/
theorem minKohnertMoves_le_maxKohnertMoves (D : Diagram) :
    minKohnertMoves D ≤ maxKohnertMoves D :=
  let ⟨_, hD', _, hseq, hlen⟩ := exists_isValidKohnertSeq_eq_minKohnertMoves D
  hlen ▸ le_maxKohnertMoves_of_isValidKohnertSeq hD' hseq

end Papers.arxiv_2509_17170
