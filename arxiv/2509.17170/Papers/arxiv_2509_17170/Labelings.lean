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
public import Papers.arxiv_2509_17170.Basic
public import Papers.arxiv_2509_17170.Defs

/-!
# Labelings, Tableaux, and Standard `r`-Cells

Labelings of Kohnert diagrams, super-standard, strict, flagged, and column-equivalent labelings,
existence and uniqueness of the standard labeling relative to a top diagram `D₀`, standard
`r`-cells, one-step transition laws, the flagged property of standard labelings, and the
counterexample of a strict flagged labeling that is not standard relative to any diagram.

## Main declarations

- **Labelings and properties**: `Papers.arxiv_2509_17170.Labeling`,
  `Papers.arxiv_2509_17170.superStandardLabeling`,
  `Papers.arxiv_2509_17170.IsStrictLabeling`, `Papers.arxiv_2509_17170.IsFlaggedLabeling`,
  `Papers.arxiv_2509_17170.colLabelSet`, `Papers.arxiv_2509_17170.IsColEquiv`,
  `Papers.arxiv_2509_17170.isStrictLabeling_superStandardLabeling`,
  `Papers.arxiv_2509_17170.isFlaggedLabeling_superStandardLabeling`,
  `Papers.arxiv_2509_17170.IsColEquiv.colCount_eq`,
  `Papers.arxiv_2509_17170.IsColEquiv.colWeight_eq`.
- **Standard labeling and standard `r`-cells**: `Papers.arxiv_2509_17170.standardLabeling`,
  `Papers.arxiv_2509_17170.isStrictLabeling_standardLabeling`,
  `Papers.arxiv_2509_17170.isColEquiv_standardLabeling_superStandard`,
  `Papers.arxiv_2509_17170.standardLabeling_self`,
  `Papers.arxiv_2509_17170.eq_standardLabeling_of_isStrictLabeling_of_isColEquiv`,
  `Papers.arxiv_2509_17170.standardCellRow`, `Papers.arxiv_2509_17170.standardCellRow_mem`,
  `Papers.arxiv_2509_17170.standardLabeling_standardCellRow`,
  `Papers.arxiv_2509_17170.standardCellRow_eq_iff`,
  `Papers.arxiv_2509_17170.standardCellRow_self`.
- **One-step transitions and flagged property**:
  `Papers.arxiv_2509_17170.standardCellRow_step_of_ne_col`,
  `Papers.arxiv_2509_17170.standardCellRow_step_of_eq_col_between`,
  `Papers.arxiv_2509_17170.standardCellRow_step_of_eq_col_outside`,
  `Papers.arxiv_2509_17170.standardCellRow_le_of_kohnertStep`,
  `Papers.arxiv_2509_17170.standardCellRow_le_of_kohnertLe`,
  `Papers.arxiv_2509_17170.isFlaggedLabeling_standardLabeling`.
- **Nonstandard counterexample**: `Papers.arxiv_2509_17170.nonstandardDiagram`,
  `Papers.arxiv_2509_17170.nonstandardLabeling`,
  `Papers.arxiv_2509_17170.isStrictLabeling_nonstandardLabeling`,
  `Papers.arxiv_2509_17170.isFlaggedLabeling_nonstandardLabeling`,
  `Papers.arxiv_2509_17170.not_exists_kohnertLe_isColEquiv_nonstandardLabeling`.

## Source correspondence

- `Paper.tex` (Section `\label{sec:max}`, lines 332–349):
  - Labelings, tableaux, super-standard, strict, flagged, column-equivalent, and standard
    labelings (lines 332–334).
  - Strict, flagged, nonstandard counterexample (Figure `\label{fig:nonstandard}`, lines 334–346):
    `nonstandardDiagram`, `nonstandardLabeling`,
    `not_exists_kohnertLe_isColEquiv_nonstandardLabeling`.
  - Standard `r`-cell in column `c` (lines 348–349): `standardCellRow`.
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### Labelings, Standard Labeling, and Standard `r`-Cells -/

/-- A labeling of a diagram `D` assigns a positive integer to each cell of `D`. -/
abbrev Labeling (D : Diagram) := { p : ℕ+ × ℕ+ // p ∈ D } → ℕ+

/-- The super-standard labeling `L₀` of diagram `D`, mapping each cell `(r, c)` to its row `r`. -/
@[expose] def superStandardLabeling (D : Diagram) : Labeling D := fun p ↦ p.1.1
theorem superStandardLabeling_def (D : Diagram) :
    superStandardLabeling D = fun p ↦ p.1.1 := rfl
@[simp, grind =]
theorem superStandardLabeling_apply (D : Diagram) (p : { p : ℕ+ × ℕ+ // p ∈ D }) :
    superStandardLabeling D p = p.1.1 := rfl

/-- A labeling `L` of `D` is strict if its values increase strictly upwards within every column. -/
@[expose] def IsStrictLabeling {D : Diagram} (L : Labeling D) : Prop :=
  ∀ (r r' c : ℕ+) (hr : (r, c) ∈ D) (hr' : (r', c) ∈ D),
    r < r' → L ⟨(r, c), hr⟩ < L ⟨(r', c), hr'⟩
theorem isStrictLabeling_def {D : Diagram} (L : Labeling D) :
    IsStrictLabeling L ↔
      ∀ (r r' c : ℕ+) (hr : (r, c) ∈ D) (hr' : (r', c) ∈ D),
        r < r' → L ⟨(r, c), hr⟩ < L ⟨(r', c), hr'⟩ := Iff.rfl

/-- A labeling `L` of `D` is flagged if `r ≤ L(r, c)` for every cell `(r, c) ∈ D`. -/
@[expose] def IsFlaggedLabeling {D : Diagram} (L : Labeling D) : Prop :=
  ∀ p : { p : ℕ+ × ℕ+ // p ∈ D }, p.1.1 ≤ L p
theorem isFlaggedLabeling_def {D : Diagram} (L : Labeling D) :
    IsFlaggedLabeling L ↔ ∀ p : { p : ℕ+ × ℕ+ // p ∈ D }, p.1.1 ≤ L p := Iff.rfl

/-- The finite set of labels occurring in column `c` under labeling `L` of diagram `D`. -/
@[expose] def colLabelSet {D : Diagram} (L : Labeling D) (c : ℕ+) : Finset ℕ+ :=
  (D.attach.filter (fun p ↦ p.1.2 = c)).image L
theorem colLabelSet_def {D : Diagram} (L : Labeling D) (c : ℕ+) :
    colLabelSet L c = (D.attach.filter (fun p ↦ p.1.2 = c)).image L := rfl

@[simp, grind =]
theorem mem_colLabelSet_iff {D : Diagram} {L : Labeling D} {c l : ℕ+} :
    l ∈ colLabelSet L c ↔ ∃ (r : ℕ+) (hr : (r, c) ∈ D), L ⟨(r, c), hr⟩ = l := by
  simp only [colLabelSet, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Subtype.exists, Prod.exists]
  exact ⟨fun ⟨r, _, hmem, hc, hL⟩ ↦ hc ▸ ⟨r, hmem, hL⟩, fun ⟨r, hmem, hL⟩ ↦ ⟨r, c, hmem, rfl, hL⟩⟩

/-- Under the super-standard labeling of `D`, the set of labels in column `c` is `colCells D c`. -/
theorem colLabelSet_superStandardLabeling (D : Diagram) (c : ℕ+) :
    colLabelSet (superStandardLabeling D) c = colCells D c := by
  ext l; simp only [mem_colLabelSet_iff, superStandardLabeling_apply, mem_colCells_iff]
  exact ⟨fun ⟨_, hr, hEq⟩ ↦ hEq ▸ hr, fun hl ↦ ⟨l, hl, rfl⟩⟩

/-- Two labelings `L` on `D` and `L'` on `D'` are column-equivalent if they have the same set of
labels in every column `c`. -/
@[expose] def IsColEquiv {D D' : Diagram} (L : Labeling D) (L' : Labeling D') : Prop :=
  ∀ c : ℕ+, colLabelSet L c = colLabelSet L' c
theorem isColEquiv_def {D D' : Diagram} (L : Labeling D) (L' : Labeling D') :
    IsColEquiv L L' ↔ ∀ c : ℕ+, colLabelSet L c = colLabelSet L' c := Iff.rfl

/-- The super-standard labeling of any diagram is strict. -/
theorem isStrictLabeling_superStandardLabeling (D : Diagram) :
    IsStrictLabeling (superStandardLabeling D) := fun _ _ _ _ _ h ↦ h

/-- The super-standard labeling of any diagram is flagged. -/
theorem isFlaggedLabeling_superStandardLabeling (D : Diagram) :
    IsFlaggedLabeling (superStandardLabeling D) := fun _ ↦ le_rfl

private theorem injOn_of_isStrictLabeling {D : Diagram} {L : Labeling D}
    (hL : IsStrictLabeling L) (c : ℕ+) {S : Finset { p : ℕ+ × ℕ+ // p ∈ D }}
    (hS : ∀ p ∈ S, p.1.2 = c) : Set.InjOn L (S : Set _) := by
  intro ⟨⟨r₁, c₁⟩, h₁⟩ hp₁ ⟨⟨r₂, c₂⟩, h₂⟩ hp₂ hEq
  have hc₁ : c₁ = c := hS _ (Finset.mem_coe.mp hp₁)
  have hc₂ : c₂ = c := hS _ (Finset.mem_coe.mp hp₂)
  subst hc₁ hc₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd hEq (ne_of_lt (hL r₁ r₂ _ h₁ h₂ hlt))
  · rfl
  · exact absurd hEq (ne_of_gt (hL r₂ r₁ _ h₂ h₁ hgt))

private theorem card_colLabelSet_of_isStrictLabeling {D : Diagram} {L : Labeling D}
    (hL : IsStrictLabeling L) (c : ℕ+) : (colLabelSet L c).card = colCount D c := by
  rw [colLabelSet_def, colCount_def, Finset.card_image_of_injOn
    (injOn_of_isStrictLabeling hL c fun _ hp ↦ (Finset.mem_filter.mp hp).2)]
  have hImg : (D.attach.filter (fun p ↦ p.1.2 = c)).image (fun p ↦ p.1.1) = colCells D c := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      mem_colCells_iff, Subtype.exists, Prod.exists]
    exact ⟨fun ⟨_, _, hmem, hb, ha⟩ ↦ ha ▸ hb ▸ hmem, fun h ↦ ⟨r, c, h, rfl, rfl⟩⟩
  rw [← hImg]
  refine (Finset.card_image_of_injOn fun p hp q hq hEq ↦ ?_).symm
  rw [Finset.mem_coe, Finset.mem_filter] at hp hq
  exact Subtype.ext (Prod.ext hEq (hp.2.trans hq.2.symm))

/-- Column-equivalent strict labelings live on diagrams with identical column counts. -/
theorem IsColEquiv.colCount_eq {D D' : Diagram} {L : Labeling D} {L' : Labeling D'}
    (hL : IsStrictLabeling L) (hL' : IsStrictLabeling L') (heq : IsColEquiv L L') (c : ℕ+) :
    colCount D c = colCount D' c := by
  rw [← card_colLabelSet_of_isStrictLabeling hL c, ← card_colLabelSet_of_isStrictLabeling hL' c,
    heq c]

/-- Column-equivalent strict labelings live on diagrams with identical column weights. -/
theorem IsColEquiv.colWeight_eq {D D' : Diagram} {L : Labeling D} {L' : Labeling D'}
    (hL : IsStrictLabeling L) (hL' : IsStrictLabeling L') (heq : IsColEquiv L L') :
    colWeight D = colWeight D' := by
  have hne : nonemptyCols D = nonemptyCols D' := by
    ext c; rw [mem_nonemptyCols_iff_colCount_pos, mem_nonemptyCols_iff_colCount_pos,
      heq.colCount_eq hL hL' c]
  have hmc : maxCol D = maxCol D' := by rw [maxCol_def, maxCol_def, hne]
  exact List.ext_getElem (by rw [length_colWeight, length_colWeight, hmc])
    fun _ _ _ ↦ by rw [getElem_colWeight, getElem_colWeight, heq.colCount_eq hL hL']

private theorem card_filter_lt_eq_orderIsoOfFin_symm_val (S : Finset ℕ+) {r : ℕ+} (hr : r ∈ S) :
    (S.filter (· < r)).card = ((S.orderIsoOfFin rfl).symm ⟨r, hr⟩).1 := by
  set e := S.orderIsoOfFin rfl
  set k := e.symm ⟨r, hr⟩
  set I : Finset (Fin S.card) := Finset.univ.filter (· < k)
  have hImg : I.image (fun i : Fin S.card ↦ (e i : ℕ+)) = S.filter (· < r) := by
    ext x; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hik, hi⟩ ↦ hi ▸ ⟨(e i).2, by
      have hlt : e i < e k := e.strictMono hik
      change (e i : ℕ+) < (e k : ℕ+) at hlt
      simpa only [k, OrderIso.apply_symm_apply] using hlt⟩,
      fun ⟨hxS, hxr⟩ ↦ ⟨e.symm ⟨x, hxS⟩, e.symm.strictMono hxr,
        by simp only [OrderIso.apply_symm_apply]⟩⟩
  have hIcard : I.card = k.1 := by
    have hValImg : I.image Fin.val = Finset.range k.1 := by
      ext m; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hik, hm⟩ ↦ hm ▸ hik, fun hm ↦ ⟨⟨m, lt_trans hm k.2⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective I Fin.val_injective, hValImg, Finset.card_range]
  rw [← hImg, Finset.card_image_of_injOn (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)), hIcard]

private theorem orderIsoOfFin_cast_eq_iff_card_filter_lt {S T : Finset ℕ+} (hcard : S.card = T.card)
    {r : ℕ+} (hr : r ∈ S) {t : ℕ+} (ht : t ∈ T) :
    ((T.orderIsoOfFin rfl (((S.orderIsoOfFin rfl).symm ⟨r, hr⟩).cast hcard)) : ℕ+) = t ↔
      (S.filter (· < r)).card = (T.filter (· < t)).card := by
  rw [card_filter_lt_eq_orderIsoOfFin_symm_val S hr,
    card_filter_lt_eq_orderIsoOfFin_symm_val T ht]
  refine ⟨fun hEq ↦ ?_, fun hVal ↦ ?_⟩
  · have hSub : T.orderIsoOfFin rfl (((S.orderIsoOfFin rfl).symm ⟨r, hr⟩).cast hcard) =
        ⟨t, ht⟩ := Subtype.ext hEq
    have hFin := (T.orderIsoOfFin rfl).symm_apply_eq.mpr hSub.symm
    exact (congrArg Fin.val hFin).symm
  · have hFin : ((S.orderIsoOfFin rfl).symm ⟨r, hr⟩).cast hcard =
        (T.orderIsoOfFin rfl).symm ⟨t, ht⟩ := Fin.ext hVal
    rw [hFin, OrderIso.apply_symm_apply]

/-- The standard labeling of `D` relative to `D₀` (for `D ⪯ D₀`): within each column `c`, it maps
the `k`-th smallest cell row in `D` to the `k`-th smallest cell row in `D₀`. -/
@[expose] def standardLabeling (D₀ D : Diagram) (h : KohnertLe D D₀) : Labeling D :=
  fun p ↦
    have hcard : (colCells D p.1.2).card = (colCells D₀ p.1.2).card := by
      rw [← colCount_def, ← colCount_def, h.colCount_eq p.1.2]
    ((colCells D₀ p.1.2).orderIsoOfFin rfl
      ((((colCells D p.1.2).orderIsoOfFin rfl).symm
        ⟨p.1.1, mem_colCells_iff.mpr p.2⟩).cast hcard) : ℕ+)

theorem standardLabeling_def (D₀ D : Diagram) (h : KohnertLe D D₀) (p : { p : ℕ+ × ℕ+ // p ∈ D }) :
    standardLabeling D₀ D h p =
      ((colCells D₀ p.1.2).orderIsoOfFin rfl
        ((((colCells D p.1.2).orderIsoOfFin rfl).symm
          ⟨p.1.1, mem_colCells_iff.mpr p.2⟩).cast
          (by rw [← colCount_def, ← colCount_def, h.colCount_eq p.1.2])) : ℕ+) := rfl

/-- The standard labeling `standardLabeling D₀ D h` is strict. -/
theorem isStrictLabeling_standardLabeling (D₀ D : Diagram) (h : KohnertLe D D₀) :
    IsStrictLabeling (standardLabeling D₀ D h) := by
  intro r r' c hr hr' hlt
  simp only [standardLabeling_def]
  exact ((colCells D₀ c).orderIsoOfFin rfl).strictMono
    (show (((colCells D c).orderIsoOfFin rfl).symm ⟨r, mem_colCells_iff.mpr hr⟩).cast _ <
        (((colCells D c).orderIsoOfFin rfl).symm ⟨r', mem_colCells_iff.mpr hr'⟩).cast _ from
      ((colCells D c).orderIsoOfFin rfl).symm.strictMono hlt)

/-- The standard labeling of `D` relative to `D₀` is column-equivalent to the super-standard
labeling of `D₀`. -/
theorem isColEquiv_standardLabeling_superStandard (D₀ D : Diagram) (h : KohnertLe D D₀) :
    IsColEquiv (standardLabeling D₀ D h) (superStandardLabeling D₀) := by
  intro c
  rw [colLabelSet_superStandardLabeling]
  ext l; rw [mem_colLabelSet_iff]
  have hcard : (colCells D c).card = (colCells D₀ c).card := by
    rw [← colCount_def, ← colCount_def, h.colCount_eq c]
  refine ⟨fun ⟨_, _, hl⟩ ↦ hl ▸ ((colCells D₀ c).orderIsoOfFin rfl _).2, fun hl ↦ ?_⟩
  set k : Fin (colCells D c).card :=
    (((colCells D₀ c).orderIsoOfFin rfl).symm ⟨l, hl⟩).cast hcard.symm
  set rCell := (colCells D c).orderIsoOfFin rfl k
  refine ⟨rCell.1, mem_colCells_iff.mp rCell.2, ?_⟩
  rw [standardLabeling_def, orderIsoOfFin_cast_eq_iff_card_filter_lt hcard rCell.2 hl,
    card_filter_lt_eq_orderIsoOfFin_symm_val (colCells D c) rCell.2,
    card_filter_lt_eq_orderIsoOfFin_symm_val (colCells D₀ c) hl]
  have hEq : ((colCells D c).orderIsoOfFin rfl).symm ⟨rCell.1, rCell.2⟩ = k :=
    ((colCells D c).orderIsoOfFin rfl).symm_apply_apply k
  rw [hEq]; rfl

/-- The standard labeling of `D₀` relative to itself is the super-standard labeling. -/
theorem standardLabeling_self (D₀ : Diagram) :
    standardLabeling D₀ D₀ (kohnertLe_refl D₀) = superStandardLabeling D₀ := by
  funext ⟨⟨r, c⟩, hr⟩
  rw [standardLabeling_def, superStandardLabeling_apply,
    orderIsoOfFin_cast_eq_iff_card_filter_lt rfl
      (mem_colCells_iff.mpr hr) (mem_colCells_iff.mpr hr)]

/-- Uniqueness of the standard labeling: any strict labeling of `D` that is column-equivalent to
`superStandardLabeling D₀` equals `standardLabeling D₀ D h`. -/
theorem eq_standardLabeling_of_isStrictLabeling_of_isColEquiv {D₀ D : Diagram}
    (h : KohnertLe D D₀) {L : Labeling D} (hL : IsStrictLabeling L)
    (heq : IsColEquiv L (superStandardLabeling D₀)) : L = standardLabeling D₀ D h := by
  funext ⟨⟨r, c⟩, hr⟩
  have hLmem : L ⟨(r, c), hr⟩ ∈ colCells D₀ c := by
    rw [← colLabelSet_superStandardLabeling, ← heq c, mem_colLabelSet_iff]; exact ⟨r, hr, rfl⟩
  have hcard : (colCells D c).card = (colCells D₀ c).card := by
    rw [← colCount_def, ← colCount_def, h.colCount_eq c]
  symm
  rw [standardLabeling_def,
    orderIsoOfFin_cast_eq_iff_card_filter_lt hcard (mem_colCells_iff.mpr hr) hLmem]
  set S := D.attach.filter (fun p ↦ p.1.2 = c ∧ p.1.1 < r)
  have hImg : S.image L = (colCells D₀ c).filter (· < L ⟨(r, c), hr⟩) := by
    ext l; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists, Prod.exists]
    refine ⟨fun ⟨r', c', hr', ⟨hc', hlt⟩, hl⟩ ↦ ?_, fun ⟨hlMem, hlt⟩ ↦ ?_⟩
    · rw [hc'] at hr'; subst hc'; subst hl
      have hlMem : L ⟨(r', c'), hr'⟩ ∈ colCells D₀ c' := by
        rw [← colLabelSet_superStandardLabeling, ← heq c', mem_colLabelSet_iff]
        exact ⟨r', hr', rfl⟩
      exact ⟨hlMem, hL r' r c' hr' hr hlt⟩
    · rw [← colLabelSet_superStandardLabeling, ← heq c, mem_colLabelSet_iff] at hlMem
      obtain ⟨r', hr', rfl⟩ := hlMem
      refine ⟨r', c, hr', ⟨rfl, ?_⟩, rfl⟩
      rcases lt_trichotomy r' r with hlt' | rfl | hgt'
      · exact hlt'
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (hL r r' c hr hr' hgt')) (lt_irrefl _)
  have hImgFst : S.image (fun p ↦ p.1.1) = (colCells D c).filter (· < r) := by
    ext s; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      mem_colCells_iff, Subtype.exists, Prod.exists]
    exact ⟨fun ⟨_, _, hmem, ⟨hb, ha⟩, hs⟩ ↦ hs ▸ hb ▸ ⟨hmem, ha⟩,
      fun ⟨hmem, hs⟩ ↦ ⟨s, c, hmem, ⟨rfl, hs⟩, rfl⟩⟩
  have hInjFst : Set.InjOn (fun p : { p : ℕ+ × ℕ+ // p ∈ D } ↦ p.1.1) (S : Set _) :=
    fun p hp q hq hEq ↦ by
      rw [Finset.mem_coe] at hp hq
      exact Subtype.ext (Prod.ext hEq ((Finset.mem_filter.mp hp).2.1.trans
        (Finset.mem_filter.mp hq).2.1.symm))
  rw [← hImg, Finset.card_image_of_injOn (injOn_of_isStrictLabeling hL c
    fun _ hp ↦ (Finset.mem_filter.mp hp).2.1), ← hImgFst, Finset.card_image_of_injOn hInjFst]

/-- The row index of the standard `r`-cell in column `c` of `D` (with respect to `D₀`), defined
when `D ⪯ D₀` and `(r, c) ∈ D₀`. -/
@[expose] def standardCellRow (D₀ D : Diagram) (h : KohnertLe D D₀) (r c : ℕ+) (hrc : (r,
  c) ∈ D₀) : ℕ+ :=
  have hcard : (colCells D₀ c).card = (colCells D c).card := by
    rw [← colCount_def, ← colCount_def, h.colCount_eq c]
  ((colCells D c).orderIsoOfFin rfl
    ((((colCells D₀ c).orderIsoOfFin rfl).symm ⟨r, mem_colCells_iff.mpr hrc⟩).cast hcard) : ℕ+)

theorem standardCellRow_def (D₀ D : Diagram) (h : KohnertLe D D₀) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    standardCellRow D₀ D h r c hrc =
      ((colCells D c).orderIsoOfFin rfl
        ((((colCells D₀ c).orderIsoOfFin rfl).symm ⟨r, mem_colCells_iff.mpr hrc⟩).cast
          (by rw [← colCount_def, ← colCount_def, h.colCount_eq c])) : ℕ+) := rfl

/-- The standard `r`-cell in column `c` of `D` belongs to `D`. -/
theorem standardCellRow_mem (D₀ D : Diagram) (h : KohnertLe D D₀) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    (standardCellRow D₀ D h r c hrc, c) ∈ D :=
  mem_colCells_iff.mp ((colCells D c).orderIsoOfFin rfl _).2

/-- Characterization of `standardCellRow` by column-rank equality. -/
theorem standardCellRow_eq_iff_card_filter_lt {D₀ D : Diagram} (h : KohnertLe D D₀)
    {r c r' : ℕ+} (hrc : (r, c) ∈ D₀) (hr' : (r', c) ∈ D) :
    standardCellRow D₀ D h r c hrc = r' ↔
      ((colCells D₀ c).filter (· < r)).card = ((colCells D c).filter (· < r')).card := by
  have hcard : (colCells D₀ c).card = (colCells D c).card := by
    rw [← colCount_def, ← colCount_def, h.colCount_eq c]
  rw [standardCellRow_def]
  exact orderIsoOfFin_cast_eq_iff_card_filter_lt hcard (mem_colCells_iff.mpr hrc)
    (mem_colCells_iff.mpr hr')

/-- The standard `r`-cell in column `c` of `D` carries label `r` under `standardLabeling D₀ D h`. -/
theorem standardLabeling_standardCellRow (D₀ D : Diagram) (h : KohnertLe D D₀)
    (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    standardLabeling D₀ D h ⟨(standardCellRow D₀ D h r c hrc, c),
      standardCellRow_mem D₀ D h r c hrc⟩ = r := by
  have hcard : (colCells D c).card = (colCells D₀ c).card := by
    rw [← colCount_def, ← colCount_def, h.colCount_eq c]
  rw [standardLabeling_def, orderIsoOfFin_cast_eq_iff_card_filter_lt hcard
    (mem_colCells_iff.mpr (standardCellRow_mem D₀ D h r c hrc)) (mem_colCells_iff.mpr hrc)]
  exact ((standardCellRow_eq_iff_card_filter_lt h hrc
    (standardCellRow_mem D₀ D h r c hrc)).mp rfl).symm

/-- A cell `(r', c) ∈ D` is the standard `r`-cell in column `c` of `D` iff its standard label is
`r`. -/
theorem standardCellRow_eq_iff {D₀ D : Diagram} (h : KohnertLe D D₀)
    {r c r' : ℕ+} (hrc : (r, c) ∈ D₀) (hr' : (r', c) ∈ D) :
    standardCellRow D₀ D h r c hrc = r' ↔ standardLabeling D₀ D h ⟨(r', c), hr'⟩ = r := by
  have hcard : (colCells D c).card = (colCells D₀ c).card := by
    rw [← colCount_def, ← colCount_def, h.colCount_eq c]
  rw [standardCellRow_eq_iff_card_filter_lt h hrc hr', standardLabeling_def,
    orderIsoOfFin_cast_eq_iff_card_filter_lt hcard (mem_colCells_iff.mpr hr')
      (mem_colCells_iff.mpr hrc), eq_comm]

/-- In `D₀` itself, the standard `r`-cell in column `c` is `(r, c)`. -/
@[simp, grind =]
theorem standardCellRow_self (D₀ : Diagram) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    standardCellRow D₀ D₀ (kohnertLe_refl D₀) r c hrc = r := by
  rw [standardCellRow_eq_iff (kohnertLe_refl D₀) hrc hrc, standardLabeling_self,
    superStandardLabeling_apply]

/-! ### One-Step Transition of Standard Cells and Flagged Property -/

private theorem colCells_insert_erase_ne {D₁ D₂ : Diagram} {s s' d c : ℕ+}
    (hEq : D₂ = insert (s', d) (D₁.erase (s, d))) (hdc : d ≠ c) :
    colCells D₂ c = colCells D₁ c := by
  ext x; simp only [mem_colCells_iff, hEq, Finset.mem_insert, Finset.mem_erase, ne_eq,
    Prod.mk.injEq, hdc.symm, and_false, false_or, not_false_eq_true, true_and]

private theorem colCells_insert_erase_eq {D₁ D₂ : Diagram} {s s' d : ℕ+}
    (hEq : D₂ = insert (s', d) (D₁.erase (s, d))) :
    colCells D₂ d = insert s' ((colCells D₁ d).erase s) := by
  ext x; simp only [mem_colCells_iff, hEq, Finset.mem_insert, Finset.mem_erase, ne_eq,
    Prod.mk.injEq, and_true]

private theorem card_filter_lt_step_between {D₁ D₂ : Diagram} {s s' d t t' : ℕ+}
    (htgt : IsKohnertTarget D₁ s s' d) (hEq : D₂ = insert (s', d) (D₁.erase (s, d)))
    (hs't : s' < t) (hts : t ≤ s) (htt' : (t' : ℕ) + 1 = (t : ℕ)) :
    (t', d) ∈ D₂ ∧
      ((colCells D₂ d).filter (· < t')).card = ((colCells D₁ d).filter (· < t)).card := by
  have hcol := colCells_insert_erase_eq hEq
  have ht'lt : t' < t := (PNat.coe_lt_coe _ _).mp (by omega)
  have ht'le : s' ≤ t' := (PNat.coe_le_coe _ _).mp (by
    have := (PNat.coe_lt_coe _ _).mpr hs't; omega)
  have hmem : (t', d) ∈ D₂ := by
    rw [← mem_colCells_iff, hcol, Finset.mem_insert, Finset.mem_erase]
    exact (eq_or_lt_of_le ht'le).elim (fun hsEq ↦ Or.inl hsEq.symm) fun hgt ↦
      Or.inr ⟨ne_of_lt (lt_of_lt_of_le ht'lt hts),
        mem_colCells_iff.mpr (htgt.mem_between hgt (lt_of_lt_of_le ht'lt hts))⟩
  refine ⟨hmem, ?_⟩
  rcases eq_or_lt_of_le ht'le with hsEq | hgt
  · have hSet : (colCells D₂ d).filter (· < t') = (colCells D₁ d).filter (· < t) := by
      ext x; simp only [Finset.mem_filter, hcol, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hx, hxt'⟩ ↦ hx.elim (fun h ↦ absurd hxt' (h ▸ hsEq ▸ lt_irrefl _))
        (fun ⟨_, hx⟩ ↦ ⟨hx, lt_trans hxt' ht'lt⟩), fun ⟨hx, hxt⟩ ↦ ?_⟩
      have hxlt : x < t' := lt_of_le_of_ne ((PNat.coe_le_coe _ _).mp (by
          have := (PNat.coe_lt_coe _ _).mpr hxt; omega))
        (fun hEq' ↦ htgt.notMem (mem_colCells_iff.mp ((hsEq.trans hEq'.symm) ▸ hx)))
      exact ⟨Or.inr ⟨ne_of_lt (lt_trans hxlt (lt_of_lt_of_le ht'lt hts)), hx⟩, hxlt⟩
    rw [hSet]
  · have hSet : (colCells D₂ d).filter (· < t') =
        insert s' (((colCells D₁ d).filter (· < t)).erase t') := by
      ext x; simp only [Finset.mem_filter, hcol, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hx, hxt'⟩ ↦ hx.elim (fun h ↦ Or.inl h) fun ⟨_, hx⟩ ↦
        Or.inr ⟨ne_of_lt hxt', hx, lt_trans hxt' ht'lt⟩, fun hx ↦ hx.elim (fun h ↦
        ⟨Or.inl h, h ▸ hgt⟩) fun ⟨hne, hx, hxt⟩ ↦ ?_⟩
      have hxlt : x < t' := (PNat.coe_lt_coe _ _).mp (by
        have h1 := (PNat.coe_lt_coe _ _).mpr hxt
        have h2 : (x : ℕ) ≠ (t' : ℕ) := fun h ↦ hne (PNat.eq h); omega)
      exact ⟨Or.inr ⟨ne_of_lt (lt_trans hxlt (lt_of_lt_of_le ht'lt hts)), hx⟩, hxlt⟩
    have hs'not : s' ∉ ((colCells D₁ d).filter (· < t)).erase t' := fun h ↦
      htgt.notMem (mem_colCells_iff.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1)
    have ht'in : t' ∈ (colCells D₁ d).filter (· < t) := Finset.mem_filter.mpr
      ⟨mem_colCells_iff.mpr (htgt.mem_between hgt (lt_of_lt_of_le ht'lt hts)), ht'lt⟩
    rw [hSet, Finset.card_insert_of_notMem hs'not, Finset.card_erase_add_one ht'in]

/-- Under a single Kohnert step in column `d ≠ c`, the standard `r`-cell in column `c` does not
move. -/
theorem standardCellRow_step_of_ne_col {D₀ D₁ D₂ : Diagram} {s s' d r c : ℕ+}
    (h₁ : KohnertLe D₁ D₀) (h₂ : KohnertLe D₂ D₀) (hrc : (r, c) ∈ D₀)
    (hEq : D₂ = insert (s', d) (D₁.erase (s, d))) (hdc : d ≠ c) :
    standardCellRow D₀ D₂ h₂ r c hrc = standardCellRow D₀ D₁ h₁ r c hrc := by
  have hcol := colCells_insert_erase_ne hEq hdc
  have hmem₁ := standardCellRow_mem D₀ D₁ h₁ r c hrc
  have hmem₂ : (standardCellRow D₀ D₁ h₁ r c hrc, c) ∈ D₂ :=
    mem_colCells_iff.mp (hcol ▸ mem_colCells_iff.mpr hmem₁)
  rw [standardCellRow_eq_iff_card_filter_lt h₂ hrc hmem₂, hcol]
  exact (standardCellRow_eq_iff_card_filter_lt h₁ hrc hmem₁).mp rfl

/-- Under a single Kohnert step `(s, c) → (s', c)` in column `c`, if the standard `r`-cell row `r₁`
satisfies `s' < r₁ ≤ s`, then the new standard `r`-cell row is `r₁ - 1`. -/
theorem standardCellRow_step_of_eq_col_between {D₀ D₁ D₂ : Diagram} {s s' r c : ℕ+}
    (h₁ : KohnertLe D₁ D₀) (h₂ : KohnertLe D₂ D₀) (hrc : (r, c) ∈ D₀)
    (htgt : IsKohnertTarget D₁ s s' c) (hEq : D₂ = insert (s', c) (D₁.erase (s, c)))
    (hs'lt : s' < standardCellRow D₀ D₁ h₁ r c hrc)
    (hle : standardCellRow D₀ D₁ h₁ r c hrc ≤ s) :
    (standardCellRow D₀ D₂ h₂ r c hrc : ℕ) + 1 = (standardCellRow D₀ D₁ h₁ r c hrc : ℕ) := by
  set r₁ := standardCellRow D₀ D₁ h₁ r c hrc
  have hpos : 0 < (r₁ : ℕ) - 1 := by
    have := (PNat.coe_lt_coe _ _).mpr hs'lt; have := s'.pos; omega
  let r₂ : ℕ+ := ⟨(r₁ : ℕ) - 1, hpos⟩
  have hr₂ : (r₂ : ℕ) + 1 = (r₁ : ℕ) := by change ((r₁ : ℕ) - 1) + 1 = (r₁ : ℕ); omega
  obtain ⟨hmem₂, hcard⟩ := card_filter_lt_step_between htgt hEq hs'lt hle hr₂
  have hEq₂ : standardCellRow D₀ D₂ h₂ r c hrc = r₂ := by
    rw [standardCellRow_eq_iff_card_filter_lt h₂ hrc hmem₂, hcard]
    exact (standardCellRow_eq_iff_card_filter_lt h₁ hrc
      (standardCellRow_mem D₀ D₁ h₁ r c hrc)).mp rfl
  rw [hEq₂, hr₂]

/-- Under a single Kohnert step `(s, c) → (s', c)` in column `c`, if the standard `r`-cell row `r₁`
lies outside `(s', s]`, then the standard `r`-cell does not move. -/
theorem standardCellRow_step_of_eq_col_outside {D₀ D₁ D₂ : Diagram} {s s' r c : ℕ+}
    (h₁ : KohnertLe D₁ D₀) (h₂ : KohnertLe D₂ D₀) (hrc : (r, c) ∈ D₀)
    (hrm : IsRightmostInRow D₁ s c) (htgt : IsKohnertTarget D₁ s s' c)
    (hEq : D₂ = insert (s', c) (D₁.erase (s, c)))
    (hout : standardCellRow D₀ D₁ h₁ r c hrc ≤ s' ∨ s < standardCellRow D₀ D₁ h₁ r c hrc) :
    standardCellRow D₀ D₂ h₂ r c hrc = standardCellRow D₀ D₁ h₁ r c hrc := by
  set r₁ := standardCellRow D₀ D₁ h₁ r c hrc
  have hmem₁ := standardCellRow_mem D₀ D₁ h₁ r c hrc; have hcol := colCells_insert_erase_eq hEq
  rcases hout with hle | hgt
  · have hlt : r₁ < s' := lt_of_le_of_ne hle fun hEq' ↦ htgt.notMem (hEq' ▸ hmem₁)
    have hmem₂ : (r₁, c) ∈ D₂ := by
      rw [← mem_colCells_iff, hcol, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨ne_of_lt (lt_trans hlt htgt.lt), mem_colCells_iff.mpr hmem₁⟩
    rw [standardCellRow_eq_iff_card_filter_lt h₂ hrc hmem₂]
    have hSet : (colCells D₂ c).filter (· < r₁) = (colCells D₁ c).filter (· < r₁) := by
      ext x; simp only [Finset.mem_filter, hcol, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hx, hxr⟩ ↦ ⟨hx.elim (fun h ↦ absurd (lt_trans (h ▸ hxr) hlt) (lt_irrefl _))
        And.right, hxr⟩, fun ⟨hx, hxr⟩ ↦
        ⟨Or.inr ⟨ne_of_lt (lt_trans hxr (lt_trans hlt htgt.lt)), hx⟩, hxr⟩⟩
    rw [hSet]; exact (standardCellRow_eq_iff_card_filter_lt h₁ hrc hmem₁).mp rfl
  · have hmem₂ : (r₁, c) ∈ D₂ := by
      rw [← mem_colCells_iff, hcol, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨ne_of_gt hgt, mem_colCells_iff.mpr hmem₁⟩
    rw [standardCellRow_eq_iff_card_filter_lt h₂ hrc hmem₂]
    have hSet : (colCells D₂ c).filter (· < r₁) =
        insert s' (((colCells D₁ c).filter (· < r₁)).erase s) := by
      ext x; simp only [Finset.mem_filter, hcol, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hx, hxr⟩ ↦ hx.elim Or.inl (fun ⟨hxs, hx⟩ ↦ Or.inr ⟨hxs, hx, hxr⟩),
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ lt_trans htgt.lt hgt⟩)
          (fun ⟨hxs, hx, hxr⟩ ↦ ⟨Or.inr ⟨hxs, hx⟩, hxr⟩)⟩
    have hs'not : s' ∉ ((colCells D₁ c).filter (· < r₁)).erase s := fun h ↦
      htgt.notMem (mem_colCells_iff.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1)
    have hsin : s ∈ (colCells D₁ c).filter (· < r₁) :=
      Finset.mem_filter.mpr ⟨mem_colCells_iff.mpr hrm.mem, hgt⟩
    rw [hSet, Finset.card_insert_of_notMem hs'not, Finset.card_erase_add_one hsin]
    exact (standardCellRow_eq_iff_card_filter_lt h₁ hrc hmem₁).mp rfl

/-- Along any single Kohnert step `D₁ → D₂`, the standard `r`-cell row weakly decreases. -/
theorem standardCellRow_le_of_kohnertStep {D₀ D₁ D₂ : Diagram}
    (h₁ : KohnertLe D₁ D₀) (hstep : KohnertStep D₁ D₂) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    standardCellRow D₀ D₂ (hstep.kohnertLe.trans h₁) r c hrc ≤
      standardCellRow D₀ D₁ h₁ r c hrc := by
  obtain ⟨s, d, s', hrm, htgt, hEq⟩ := hstep.exists_isRightmostInRow_isKohnertTarget
  by_cases hdc : d = c
  · subst hdc
    by_cases hbt : s' < standardCellRow D₀ D₁ h₁ r d hrc ∧ standardCellRow D₀ D₁ h₁ r d hrc ≤ s
    · have hdec := standardCellRow_step_of_eq_col_between h₁ (hstep.kohnertLe.trans h₁) hrc
        htgt hEq hbt.1 hbt.2
      exact (PNat.coe_le_coe _ _).mp (by omega)
    · have hout : standardCellRow D₀ D₁ h₁ r d hrc ≤ s' ∨
          s < standardCellRow D₀ D₁ h₁ r d hrc :=
        (le_or_gt _ s').imp_right fun hgt ↦ lt_of_not_ge fun hs ↦ hbt ⟨hgt, hs⟩
      rw [standardCellRow_step_of_eq_col_outside h₁ (hstep.kohnertLe.trans h₁) hrc hrm htgt hEq
        hout]
  · rw [standardCellRow_step_of_ne_col h₁ (hstep.kohnertLe.trans h₁) hrc hEq hdc]

/-- Whenever `D₂ ⪯ D₁ ⪯ D₀`, the standard `r`-cell in column `c` of `D₂` lies weakly below that of
`D₁`. -/
theorem standardCellRow_le_of_kohnertLe {D₀ D₁ D₂ : Diagram}
    (h₁ : KohnertLe D₁ D₀) (h₂ : KohnertLe D₂ D₁) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    standardCellRow D₀ D₂ (h₂.trans h₁) r c hrc ≤ standardCellRow D₀ D₁ h₁ r c hrc := by
  rw [kohnertLe_def] at h₂
  induction h₂ with
  | refl => exact le_rfl
  | tail hpath hstep ih =>
    exact le_trans (standardCellRow_le_of_kohnertStep
      (((kohnertLe_def _ _).mpr hpath).trans h₁) hstep r c hrc)
      (ih ((kohnertLe_def _ _).mpr hpath))

/-- The standard labeling of `D` relative to `D₀` is always flagged (`r' ≤ L(r', c)`). -/
theorem isFlaggedLabeling_standardLabeling (D₀ D : Diagram) (h : KohnertLe D D₀) :
    IsFlaggedLabeling (standardLabeling D₀ D h) := by
  intro ⟨⟨r', c⟩, hr'⟩
  set r := standardLabeling D₀ D h ⟨(r', c), hr'⟩
  have hrc : (r, c) ∈ D₀ := by
    rw [← mem_colCells_iff, ← colLabelSet_superStandardLabeling,
      ← isColEquiv_standardLabeling_superStandard D₀ D h c, mem_colLabelSet_iff]
    exact ⟨r', hr', rfl⟩
  have hle := standardCellRow_le_of_kohnertLe (kohnertLe_refl D₀) h r c hrc
  rw [(standardCellRow_eq_iff h hrc hr').mpr rfl, standardCellRow_self] at hle
  exact hle

/-! ### Nonstandard Strict Flagged Labeling Counterexample -/

/-- The diagram `{(1, 1), (1, 2), (2, 2)}` admitting a strict, flagged labeling that is not
standard relative to any diagram `D₀` with `D ⪯ D₀`. -/
@[expose] def nonstandardDiagram : Diagram := {(1, 1), (1, 2), (2, 2)}

/-- The labeling on `nonstandardDiagram` sending `(1, 1) ↦ 2`, `(1, 2) ↦ 1`, `(2, 2) ↦ 2`. -/
@[expose] def nonstandardLabeling : Labeling nonstandardDiagram :=
  fun p ↦ if p.1 = (1, 2) then 1 else 2

/-- `nonstandardLabeling` is strict. -/
theorem isStrictLabeling_nonstandardLabeling : IsStrictLabeling nonstandardLabeling := by
  intro r r' c hr hr' hlt
  have h1 : (r, c) = (1, 1) ∨ (r, c) = (1, 2) ∨ (r, c) = (2, 2) := by
    simpa only [nonstandardDiagram, Finset.mem_insert, Finset.mem_singleton] using hr
  have h2 : (r', c) = (1, 1) ∨ (r', c) = (1, 2) ∨ (r', c) = (2, 2) := by
    simpa only [nonstandardDiagram, Finset.mem_insert, Finset.mem_singleton] using hr'
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> obtain ⟨rfl, hc⟩ := Prod.mk.inj h2
  · exact absurd hlt (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hlt (by decide)
  · simp only [nonstandardLabeling, ite_true]
    rw [ite_eq_right (by decide)]; decide
  · exact absurd hc (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

/-- `nonstandardLabeling` is flagged. -/
theorem isFlaggedLabeling_nonstandardLabeling : IsFlaggedLabeling nonstandardLabeling := by
  intro ⟨p, hp⟩
  have h : p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 2) := by
    simpa only [nonstandardDiagram, Finset.mem_insert, Finset.mem_singleton] using hp
  rcases h with rfl | rfl | rfl <;> simp only [nonstandardLabeling]
  · rw [ite_eq_right (by decide)]; decide
  · simp only [ite_true, le_rfl]
  · rw [ite_eq_right (by decide)]

/-- `nonstandardLabeling` is not standard relative to any diagram `D₀` above
`nonstandardDiagram` in the Kohnert order. -/
theorem not_exists_kohnertLe_isColEquiv_nonstandardLabeling :
    ¬ ∃ D₀ : Diagram, KohnertLe nonstandardDiagram D₀ ∧
      IsColEquiv nonstandardLabeling (superStandardLabeling D₀) := by
  rintro ⟨D₀, hle, heq⟩
  have hD₀ : D₀ = {(2, 1), (1, 2), (2, 2)} := by
    ext ⟨r, c⟩
    rw [← mem_colCells_iff, ← colLabelSet_superStandardLabeling, ← heq c, mem_colLabelSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨r', hr', hval⟩
      have hp : (r', c) = (1, 1) ∨ (r', c) = (1, 2) ∨ (r', c) = (2, 2) := by
        simpa only [nonstandardDiagram, Finset.mem_insert, Finset.mem_singleton] using hr'
      rcases hp with hp | hp | hp <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp <;>
        simp only [nonstandardLabeling] at hval
      · exact Or.inl ⟨hval.symm, rfl⟩
      · exact Or.inr (Or.inl ⟨hval.symm, rfl⟩)
      · exact Or.inr (Or.inr ⟨hval.symm, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨1, by decide, by simp only [nonstandardLabeling]; rfl⟩
      · exact ⟨1, by decide, by simp only [nonstandardLabeling]; rfl⟩
      · exact ⟨2, by decide, by simp only [nonstandardLabeling]; rfl⟩
  have hmin : IsMinimalDiagram D₀ := by rw [hD₀]; decide
  have hEq := hmin.eq_of_kohnertLe hle
  rw [hD₀] at hEq; exact absurd hEq (by decide)

end Papers.arxiv_2509_17170
