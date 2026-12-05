module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhu, Xian Yu, Yu-Li Huang,
   "Distributionally Robust Optimization for Chemotherapy Scheduling under Asymmetric and
   Multi-Modal Uncertainty", arXiv:2510.10953, https://arxiv.org/abs/2510.10953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_10953.OptimalityAnalysis

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# Section 3.2 Breakpoint Interval Refinement and Regularity (`arXiv:2510.10953`)

Breakpoint interval refinement $\{\mathcal{T}_j\}_{j=1}^J$ across active patient-type modes,
piecewise constancy of `closedFormInnerCost` on each refined cell $\mathcal{T}_j$, Lipschitz
continuity of `innerModeCost` and `groupWorstCaseCost`, and compact attainment of group
worst-case minimizers for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Five-piece indexing**: `pieceIndex`, `innerPieceAt`, `closedFormInnerCost_eq_innerPieceAt`.
- **Breakpoint partition**: `groupBreakpointSet`, `mem_groupBreakpointSet_iff`,
  `mem_groupBreakpointSet_zero`, `mem_groupBreakpointSet_T`, `groupBreakpointSet_subset_Icc`,
  `groupBreakpointVal`, `groupCell`, `groupHalfOpenCell`, `cellPiece`,
  `iUnion_groupCell_eq_Icc`, `iUnion_groupHalfOpenCell_eq_Ico`,
  `closedFormInnerCost_eq_innerPieceAt_of_mem_groupCell`.
- **Regularity & attainment**: `continuous_innerModeCost`, `continuous_groupWorstCaseCost`,
  `exists_isMinOn_groupWorstCaseCost_Icc`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2 (lines 754–765, 788–796, 970–979): refined interval partition
  $\{\mathcal{T}_j\}_{j=1}^J$ of $[0, T]$ induced by the active-mode breakpoints from
  Theorem `\ref{thm:thm1}` and attainment of group subproblem minima.

-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

/-! ### 1. Five-Piece Indexing, Breakpoint Refinement, and Regularity -/

section IntervalRefinement

/-- Piece index `Fin 5` identifying which closed-form formula applies at duration `t`. -/
noncomputable def pieceIndex (m σ s t : ℝ) : Fin 5 :=
  if t ≤ innerBreakpoint1 m then 0
  else if t ≤ innerBreakpoint2 m σ s then 1
  else if t ≤ innerBreakpoint3 m σ s then 2
  else if t ≤ innerBreakpoint4 m s then 3
  else 4

lemma pieceIndex_def (m σ s t : ℝ) :
    pieceIndex m σ s t =
      if t ≤ innerBreakpoint1 m then 0
      else if t ≤ innerBreakpoint2 m σ s then 1
      else if t ≤ innerBreakpoint3 m σ s then 2
      else if t ≤ innerBreakpoint4 m s then 3
      else 4 := by
  unfold pieceIndex; rfl

@[simp, grind =] lemma pieceIndex_apply (m σ s t : ℝ) :
    pieceIndex m σ s t =
      if t ≤ innerBreakpoint1 m then 0
      else if t ≤ innerBreakpoint2 m σ s then 1
      else if t ≤ innerBreakpoint3 m σ s then 2
      else if t ≤ innerBreakpoint4 m s then 3
      else 4 := pieceIndex_def m σ s t

/-- Closed-form inner cost piece $f_{l, i+1}(t)$ indexed by `i : Fin 5`. -/
noncomputable def innerPieceAt (i : Fin 5) (m σ s b q t : ℝ) : ℝ :=
  match i with
  | 0 => innerPiece1 m σ s b q t
  | 1 => innerPiece2 m σ s b q t
  | 2 => innerPiece3 m σ s b q t
  | 3 => innerPiece4 m σ s b q t
  | 4 => innerPiece5 m σ s b q t

lemma innerPieceAt_def (i : Fin 5) (m σ s b q t : ℝ) :
    innerPieceAt i m σ s b q t =
      match i with
      | 0 => innerPiece1 m σ s b q t
      | 1 => innerPiece2 m σ s b q t
      | 2 => innerPiece3 m σ s b q t
      | 3 => innerPiece4 m σ s b q t
      | 4 => innerPiece5 m σ s b q t := by
  unfold innerPieceAt; rfl

@[simp, grind =] lemma innerPieceAt_zero (m σ s b q t : ℝ) :
    innerPieceAt 0 m σ s b q t = innerPiece1 m σ s b q t := by
  rw [innerPieceAt_def]

@[simp, grind =] lemma innerPieceAt_one (m σ s b q t : ℝ) :
    innerPieceAt 1 m σ s b q t = innerPiece2 m σ s b q t := by
  rw [innerPieceAt_def]

@[simp, grind =] lemma innerPieceAt_two (m σ s b q t : ℝ) :
    innerPieceAt 2 m σ s b q t = innerPiece3 m σ s b q t := by
  rw [innerPieceAt_def]

@[simp, grind =] lemma innerPieceAt_three (m σ s b q t : ℝ) :
    innerPieceAt 3 m σ s b q t = innerPiece4 m σ s b q t := by
  rw [innerPieceAt_def]

@[simp, grind =] lemma innerPieceAt_four (m σ s b q t : ℝ) :
    innerPieceAt 4 m σ s b q t = innerPiece5 m σ s b q t := by
  rw [innerPieceAt_def]

/-- Equality `closedFormInnerCost = innerPieceAt (pieceIndex ...)`. -/
theorem closedFormInnerCost_eq_innerPieceAt (m σ s b q t : ℝ) :
    closedFormInnerCost m σ s b q t = innerPieceAt (pieceIndex m σ s t) m σ s b q t := by
  rw [closedFormInnerCost_def, pieceIndex_def]
  split_ifs <;> rfl

/-- Clipped breakpoint finset `{0, T} ∪ {clip(b_{lk}) | x_l = true, k = 1..4}` on `[0, T]`. -/
noncomputable def groupBreakpointSet {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool)
    (T : ℝ) : Finset ℝ := by
  classical
  exact insert 0 (insert T ((Finset.univ.filter fun l ↦ x l = true).biUnion fun l ↦
    {max 0 (min T (innerBreakpoint1 (m l))),
     max 0 (min T (innerBreakpoint2 (m l) (σ l) (s l))),
     max 0 (min T (innerBreakpoint3 (m l) (σ l) (s l))),
     max 0 (min T (innerBreakpoint4 (m l) (s l)))}))

@[simp, grind =] theorem mem_groupBreakpointSet_iff {L : ℕ} {m σ s : Fin L → ℝ}
    {x : Fin L → Bool} {T y : ℝ} :
    y ∈ groupBreakpointSet m σ s x T ↔
      y = 0 ∨ y = T ∨ ∃ l : Fin L, x l = true ∧
        (y = max 0 (min T (innerBreakpoint1 (m l))) ∨
         y = max 0 (min T (innerBreakpoint2 (m l) (σ l) (s l))) ∨
         y = max 0 (min T (innerBreakpoint3 (m l) (σ l) (s l))) ∨
         y = max 0 (min T (innerBreakpoint4 (m l) (s l)))) := by
  classical
  unfold groupBreakpointSet
  simp

theorem mem_groupBreakpointSet_zero {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ) :
    (0 : ℝ) ∈ groupBreakpointSet m σ s x T :=
  mem_groupBreakpointSet_iff.mpr (Or.inl rfl)

theorem mem_groupBreakpointSet_T {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ) :
    T ∈ groupBreakpointSet m σ s x T :=
  mem_groupBreakpointSet_iff.mpr (Or.inr (Or.inl rfl))

theorem groupBreakpointSet_subset_Icc {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) {T : ℝ}
    (hT : 0 ≤ T) {y : ℝ} (hy : y ∈ groupBreakpointSet m σ s x T) : y ∈ Set.Icc 0 T := by
  rw [mem_groupBreakpointSet_iff] at hy
  rcases hy with rfl | rfl | ⟨l, _, hclip⟩
  · exact ⟨le_rfl, hT⟩
  · exact ⟨hT, le_rfl⟩
  · rcases hclip with rfl | rfl | rfl | rfl <;>
      exact ⟨le_max_left 0 _, max_le hT (min_le_left T _)⟩

/-- Increasing `i`-th element of `groupBreakpointSet m σ s x T`. -/
noncomputable def groupBreakpointVal {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (i : Fin (groupBreakpointSet m σ s x T).card) : ℝ :=
  (groupBreakpointSet m σ s x T).orderEmbOfFin rfl i

lemma groupBreakpointVal_def {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (i : Fin (groupBreakpointSet m σ s x T).card) :
    groupBreakpointVal m σ s x T i = (groupBreakpointSet m σ s x T).orderEmbOfFin rfl i := by
  unfold groupBreakpointVal; rfl

/-- Closed subinterval $\mathcal{T}_j = [\tau_j, \tau_{j+1}]$ of the refined partition. -/
noncomputable def groupCell {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) : Set ℝ :=
  Set.Icc (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
    (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩)

lemma groupCell_def {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) :
    groupCell m σ s x T j =
      Set.Icc (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
        (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩) := by
  unfold groupCell; rfl

@[simp, grind =] lemma mem_groupCell_iff {L : ℕ} {m σ s : Fin L → ℝ} {x : Fin L → Bool}
    {T : ℝ} {j : Fin ((groupBreakpointSet m σ s x T).card - 1)} {t : ℝ} :
    t ∈ groupCell m σ s x T j ↔
      groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ ≤ t ∧
        t ≤ groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ := by
  rw [groupCell_def, Set.mem_Icc]

/-- Half-open subinterval $[\tau_j, \tau_{j+1})$ of the refined partition. -/
noncomputable def groupHalfOpenCell {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) : Set ℝ :=
  Set.Ico (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
    (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩)

lemma groupHalfOpenCell_def {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) :
    groupHalfOpenCell m σ s x T j =
      Set.Ico (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
        (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩) := by
  unfold groupHalfOpenCell; rfl

@[simp, grind =] lemma mem_groupHalfOpenCell_iff {L : ℕ} {m σ s : Fin L → ℝ} {x : Fin L → Bool}
    {T : ℝ} {j : Fin ((groupBreakpointSet m σ s x T).card - 1)} {t : ℝ} :
    t ∈ groupHalfOpenCell m σ s x T j ↔
      groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ ≤ t ∧
        t < groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ := by
  rw [groupHalfOpenCell_def, Set.mem_Ico]

/-- Constant active mode piece index `Fin 5` on `groupCell m σ s x T j`. -/
noncomputable def cellPiece {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) (l : Fin L) : Fin 5 :=
  pieceIndex (m l) (σ l) (s l)
    ((groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ +
      groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩) / 2)

theorem nonempty_groupCell {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) :
    (groupCell m σ s x T j).Nonempty := by
  refine ⟨groupBreakpointVal m σ s x T ⟨j.1, by omega⟩, mem_groupCell_iff.mpr ⟨le_rfl, ?_⟩⟩
  exact (((groupBreakpointSet m σ s x T).orderEmbOfFin rfl).strictMono
    (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).le

theorem two_le_card_groupBreakpointSet {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool)
    {T : ℝ} (hT : 0 < T) : 2 ≤ (groupBreakpointSet m σ s x T).card := by
  classical
  have hsub : ({0, T} : Finset ℝ) ⊆ groupBreakpointSet m σ s x T := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | hyT
    · exact mem_groupBreakpointSet_zero m σ s x T
    · rw [hyT]; exact mem_groupBreakpointSet_T m σ s x T
  have hcard2 : ({0, T} : Finset ℝ).card = 2 := Finset.card_pair hT.ne
  exact hcard2 ▸ Finset.card_le_card hsub

theorem groupBreakpointVal_strictMono {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) (T : ℝ) :
    StrictMono (groupBreakpointVal m σ s x T) := fun _ _ h ↦ by
  rw [groupBreakpointVal_def, groupBreakpointVal_def]
  exact ((groupBreakpointSet m σ s x T).orderEmbOfFin rfl).strictMono h

theorem groupBreakpointVal_zero {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool)
    {T : ℝ} (hT : 0 ≤ T) :
    groupBreakpointVal m σ s x T ⟨0, Finset.card_pos.mpr
      ⟨0, mem_groupBreakpointSet_zero m σ s x T⟩⟩ = 0 := by
  have hpos : 0 < (groupBreakpointSet m σ s x T).card :=
    Finset.card_pos.mpr ⟨0, mem_groupBreakpointSet_zero m σ s x T⟩
  rw [groupBreakpointVal_def, Finset.orderEmbOfFin_zero rfl hpos]
  refine le_antisymm ?_ (groupBreakpointSet_subset_Icc m σ s x hT (Finset.min'_mem _ _)).1
  exact Finset.min'_le _ _ (mem_groupBreakpointSet_zero m σ s x T)

theorem groupBreakpointVal_last {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool)
    {T : ℝ} (hT : 0 ≤ T) :
    let card := (groupBreakpointSet m σ s x T).card
    groupBreakpointVal m σ s x T ⟨card - 1, Nat.sub_lt (Finset.card_pos.mpr
      ⟨0, mem_groupBreakpointSet_zero m σ s x T⟩) Nat.zero_lt_one⟩ = T := by
  dsimp only
  have hpos : 0 < (groupBreakpointSet m σ s x T).card :=
    Finset.card_pos.mpr ⟨0, mem_groupBreakpointSet_zero m σ s x T⟩
  rw [groupBreakpointVal_def, Finset.orderEmbOfFin_last rfl hpos]
  refine le_antisymm (groupBreakpointSet_subset_Icc m σ s x hT (Finset.max'_mem _ _)).2 ?_
  exact Finset.le_max' _ _ (mem_groupBreakpointSet_T m σ s x T)

theorem groupCell_subset_Icc {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) {T : ℝ}
    (hT : 0 ≤ T) (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) :
    groupCell m σ s x T j ⊆ Set.Icc 0 T := by
  intro t ht
  have ha := groupBreakpointSet_subset_Icc m σ s x hT
    (by rw [groupBreakpointVal_def]; exact Finset.orderEmbOfFin_mem _ _ _)
    (y := groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
  have hb := groupBreakpointSet_subset_Icc m σ s x hT
    (by rw [groupBreakpointVal_def]; exact Finset.orderEmbOfFin_mem _ _ _)
    (y := groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩)
  exact ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩

/-- Refined closed intervals $\mathcal{T}_j = [\tau_j, \tau_{j+1}]$ cover `[0, T]` (`0 < T`). -/
theorem iUnion_groupCell_eq_Icc {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool) {T : ℝ}
    (hT : 0 < T) :
    (⋃ j : Fin ((groupBreakpointSet m σ s x T).card - 1), groupCell m σ s x T j) =
      Set.Icc 0 T := by
  have h2 := two_le_card_groupBreakpointSet m σ s x hT
  refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ groupCell_subset_Icc m σ s x hT.le j)
    fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.2 with htT_eq | htT
  · refine Set.mem_iUnion.mpr ⟨⟨(groupBreakpointSet m σ s x T).card - 2, by omega⟩, ?_⟩
    have hlast := groupBreakpointVal_last m σ s x hT.le
    have hlt : groupBreakpointVal m σ s x T ⟨(groupBreakpointSet m σ s x T).card - 2, by omega⟩ ≤
        groupBreakpointVal m σ s x T ⟨(groupBreakpointSet m σ s x T).card - 1, by omega⟩ :=
      (groupBreakpointVal_strictMono m σ s x T (by simp; omega)).le
    have hidx : (⟨(groupBreakpointSet m σ s x T).card - 2 + 1, by omega⟩ :
        Fin (groupBreakpointSet m σ s x T).card) =
        ⟨(groupBreakpointSet m σ s x T).card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [groupCell, Set.mem_Icc, hidx, htT_eq]
    exact ⟨hlt.trans_eq hlast, hlast.symm.le⟩
  · let S := Finset.univ.filter fun i : Fin (groupBreakpointSet m σ s x T).card ↦
      groupBreakpointVal m σ s x T i ≤ t
    have h0_mem : (⟨0, by omega⟩ : Fin _) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [groupBreakpointVal_zero m σ s x hT.le]; exact ht.1
    let i := S.max' ⟨_, h0_mem⟩
    have hi_le : groupBreakpointVal m σ s x T i ≤ t :=
      (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    have hi_lt : i.1 < (groupBreakpointSet m σ s x T).card := i.isLt
    have hi_lt_last : i.1 < (groupBreakpointSet m σ s x T).card - 1 := by
      by_contra hge; push Not at hge
      have hi_eq : i = ⟨(groupBreakpointSet m σ s x T).card - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hlast := groupBreakpointVal_last m σ s x hT.le
      rw [hi_eq, hlast] at hi_le
      linarith
    refine Set.mem_iUnion.mpr ⟨⟨i.1, hi_lt_last⟩, hi_le, ?_⟩
    by_contra hgt; push Not at hgt
    have hi1_mem : (⟨i.1 + 1, by omega⟩ : Fin _) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
    have hle_max : (⟨i.1 + 1, by omega⟩ : Fin (groupBreakpointSet m σ s x T).card) ≤ i :=
      Finset.le_max' S _ hi1_mem
    have : i.1 + 1 ≤ i.1 := hle_max
    omega

/-- Half-open cells $[\tau_j, \tau_{j+1})$ partition `[0, T)` pairwise disjointly (`0 < T`). -/
theorem iUnion_groupHalfOpenCell_eq_Ico {L : ℕ} (m σ s : Fin L → ℝ) (x : Fin L → Bool)
    {T : ℝ} (hT : 0 < T) :
    (Pairwise fun j₁ j₂ ↦
        Disjoint (groupHalfOpenCell m σ s x T j₁) (groupHalfOpenCell m σ s x T j₂)) ∧
      (⋃ j : Fin ((groupBreakpointSet m σ s x T).card - 1), groupHalfOpenCell m σ s x T j) =
        Set.Ico 0 T := by
  have h2 := two_le_card_groupBreakpointSet m σ s x hT
  refine ⟨fun j₁ j₂ hne ↦ ?_, ?_⟩
  · dsimp only
    rw [Set.disjoint_iff]
    rintro t ⟨ht₁, ht₂⟩
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : groupBreakpointVal m σ s x T ⟨j₁.1 + 1, by omega⟩ ≤
          groupBreakpointVal m σ s x T ⟨j₂.1, by omega⟩ :=
        (groupBreakpointVal_strictMono m σ s x T).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [ht₁.2, ht₂.1]
    · have hle : groupBreakpointVal m σ s x T ⟨j₂.1 + 1, by omega⟩ ≤
          groupBreakpointVal m σ s x T ⟨j₁.1, by omega⟩ :=
        (groupBreakpointVal_strictMono m σ s x T).monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [ht₁.1, ht₂.2]
  · refine Set.Subset.antisymm (Set.iUnion_subset fun j t ht ↦ ?_) fun t ht ↦ ?_
    · have hsub := groupCell_subset_Icc m σ s x hT.le j ⟨ht.1, ht.2.le⟩
      have hlast := groupBreakpointVal_last m σ s x hT.le
      have hle : groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ ≤
          groupBreakpointVal m σ s x T ⟨(groupBreakpointSet m σ s x T).card - 1, by omega⟩ :=
        (groupBreakpointVal_strictMono m σ s x T).monotone (Fin.mk_le_mk.mpr (by omega))
      exact ⟨hsub.1, ht.2.trans_le (hle.trans_eq hlast)⟩
    · let S := Finset.univ.filter fun i : Fin (groupBreakpointSet m σ s x T).card ↦
        groupBreakpointVal m σ s x T i ≤ t
      have h0_mem : (⟨0, by omega⟩ : Fin _) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [groupBreakpointVal_zero m σ s x hT.le]; exact ht.1
      let i := S.max' ⟨_, h0_mem⟩
      have hi_le : groupBreakpointVal m σ s x T i ≤ t :=
        (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hi_lt : i.1 < (groupBreakpointSet m σ s x T).card := i.isLt
      have hi_lt_last : i.1 < (groupBreakpointSet m σ s x T).card - 1 := by
        by_contra hge; push Not at hge
        have hi_eq : i = ⟨(groupBreakpointSet m σ s x T).card - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq, groupBreakpointVal_last m σ s x hT.le] at hi_le
        linarith [ht.2]
      refine Set.mem_iUnion.mpr ⟨⟨i.1, hi_lt_last⟩, hi_le, ?_⟩
      by_contra hge; push Not at hge
      have hi1_mem : (⟨i.1 + 1, by omega⟩ : Fin _) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle_max : (⟨i.1 + 1, by omega⟩ : Fin (groupBreakpointSet m σ s x T).card) ≤ i :=
        Finset.le_max' S _ hi1_mem
      have : i.1 + 1 ≤ i.1 := hle_max
      omega

private lemma breakpoint_not_mem_Ioo_groupCell {L : ℕ} {m σ s : Fin L → ℝ} {x : Fin L → Bool}
    {T : ℝ} (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) {τ : ℝ}
    (hτ : τ ∈ groupBreakpointSet m σ s x T) :
    τ ≤ groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ ∨
      groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ ≤ τ := by
  have hrange : Set.range (groupBreakpointVal m σ s x T) =
      (groupBreakpointSet m σ s x T : Set ℝ) := by
    have heq : groupBreakpointVal m σ s x T =
        ⇑((groupBreakpointSet m σ s x T).orderEmbOfFin rfl) :=
      funext (groupBreakpointVal_def m σ s x T)
    rw [heq]; exact Finset.range_orderEmbOfFin _ rfl
  have hτ_set : τ ∈ (groupBreakpointSet m σ s x T : Set ℝ) := hτ
  rw [← hrange] at hτ_set
  obtain ⟨i, rfl⟩ := hτ_set
  rcases le_or_gt i.1 j.1 with hij | hij
  · exact Or.inl ((groupBreakpointVal_strictMono m σ s x T).monotone (Fin.mk_le_mk.mpr hij))
  · exact Or.inr ((groupBreakpointVal_strictMono m σ s x T).monotone (Fin.mk_le_mk.mpr hij))

private lemma mode_breakpoint_trichotomy {L : ℕ} {m σ s : Fin L → ℝ} {x : Fin L → Bool}
    {T : ℝ} (hT : 0 ≤ T) (j : Fin ((groupBreakpointSet m σ s x T).card - 1))
    {l : Fin L} (hl : x l = true) (k : Fin 4) :
    let bp : ℝ := match k with
      | 0 => innerBreakpoint1 (m l)
      | 1 => innerBreakpoint2 (m l) (σ l) (s l)
      | 2 => innerBreakpoint3 (m l) (σ l) (s l)
      | 3 => innerBreakpoint4 (m l) (s l)
    bp ≤ groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ ∨
      groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ ≤ bp := by
  intro bp
  have hmem : max 0 (min T bp) ∈ groupBreakpointSet m σ s x T := by
    rw [mem_groupBreakpointSet_iff]
    refine Or.inr (Or.inr ⟨l, hl, ?_⟩)
    fin_cases k <;> simp [bp]
  have ha0 : 0 ≤ groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ :=
    (groupBreakpointSet_subset_Icc m σ s x hT
      (by rw [groupBreakpointVal_def]; exact Finset.orderEmbOfFin_mem _ _ _)).1
  have hbT : groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ ≤ T :=
    (groupBreakpointSet_subset_Icc m σ s x hT
      (by rw [groupBreakpointVal_def]; exact Finset.orderEmbOfFin_mem _ _ _)).2
  have hlt : groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ <
      groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ :=
    groupBreakpointVal_strictMono m σ s x T (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  rcases breakpoint_not_mem_Ioo_groupCell j hmem with hle | hge
  · rcases le_or_gt bp 0 with hbp0 | hbp0
    · exact Or.inl (hbp0.trans ha0)
    · rcases le_or_gt bp T with hbpT | hbpT
      · rw [min_eq_right hbpT, max_eq_right hbp0.le] at hle; exact Or.inl hle
      · rw [min_eq_left hbpT.le, max_eq_right hT] at hle
        exfalso; linarith
  · rcases le_or_gt bp 0 with hbp0 | hbp0
    · rw [max_eq_left ((min_le_right T bp).trans hbp0)] at hge
      exfalso; linarith
    · rcases le_or_gt bp T with hbpT | hbpT
      · rw [min_eq_right hbpT, max_eq_right hbp0.le] at hge; exact Or.inr hge
      · exact Or.inr (hbT.trans hbpT.le)

/-- **Constancy of each active mode's piece formula on $\mathcal{T}_j$**: for every cell `j`,
active mode `l`, and `t ∈ groupCell m σ s x T j`, `closedFormInnerCost` agrees with the single
closed-form piece `innerPieceAt (cellPiece m σ s x T j l)`. -/
theorem closedFormInnerCost_eq_innerPieceAt_of_mem_groupCell {L : ℕ} {m σ s : Fin L → ℝ}
    {x : Fin L → Bool} (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b q T : ℝ} (hT : 0 ≤ T) (j : Fin ((groupBreakpointSet m σ s x T).card - 1))
    {l : Fin L} (hl : x l = true) {t : ℝ} (ht : t ∈ groupCell m σ s x T j) :
    closedFormInnerCost (m l) (σ l) (s l) b q t =
      innerPieceAt (cellPiece m σ s x T j l) (m l) (σ l) (s l) b q t := by
  let a := groupBreakpointVal m σ s x T ⟨j.1, by omega⟩
  let b' := groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩
  have hab : a < b' :=
    groupBreakpointVal_strictMono m σ s x T (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hmid1 : a < (a + b') / 2 := by linarith
  have hmid2 : (a + b') / 2 < b' := by linarith
  have hfl := hfeas l hl
  have hbp1 := mode_breakpoint_trichotomy hT j hl 0
  have hbp2 := mode_breakpoint_trichotomy hT j hl 1
  have hbp3 := mode_breakpoint_trichotomy hT j hl 2
  have hbp4 := mode_breakpoint_trichotomy hT j hl 3
  dsimp only at hbp1 hbp2 hbp3 hbp4
  rw [cellPiece]; change closedFormInnerCost (m l) (σ l) (s l) b q t =
    innerPieceAt (pieceIndex (m l) (σ l) (s l) ((a + b') / 2)) (m l) (σ l) (s l) b q t
  rw [pieceIndex_def]
  split_ifs with hm1 hm2 hm3 hm4
  · rcases hbp1 with ha1 | hb1
    · exfalso; linarith
    · rw [innerPieceAt_zero]; exact closedFormInnerCost_eq_innerPiece1 (ht.2.trans hb1)
  · rcases hbp1 with ha1 | hb1
    swap
    · exfalso; linarith
    rcases hbp2 with ha2 | hb2
    · exfalso; linarith
    · rw [innerPieceAt_one]
      exact closedFormInnerCost_eq_innerPiece2 hfl (ha1.trans ht.1) (ht.2.trans hb2)
  · rcases hbp2 with ha2 | hb2
    swap
    · exfalso; linarith
    rcases hbp3 with ha3 | hb3
    · exfalso; linarith
    · rw [innerPieceAt_two]
      exact closedFormInnerCost_eq_innerPiece3 hfl (ha2.trans ht.1) (ht.2.trans hb3)
  · rcases hbp3 with ha3 | hb3
    swap
    · exfalso; linarith
    rcases hbp4 with ha4 | hb4
    · exfalso; linarith
    · rw [innerPieceAt_three]
      exact closedFormInnerCost_eq_innerPiece4 hfl (ha3.trans ht.1) (ht.2.trans hb4)
  · rcases hbp4 with ha4 | hb4
    swap
    · exfalso; linarith
    · rw [innerPieceAt_four]; exact closedFormInnerCost_eq_innerPiece5 hfl (ha4.trans ht.1)

private lemma abs_newsvendorCost_sub_le {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (t₁ t₂ ξ : ℝ) :
    |newsvendorCost b q t₁ ξ - newsvendorCost b q t₂ ξ| ≤ max b q * |t₁ - t₂| := by
  have hnonneg : 0 ≤ max b q := le_trans hb (le_max_left b q)
  rcases le_total t₁ ξ with h1 | h1 <;> rcases le_total t₂ ξ with h2 | h2
  · rw [newsvendorCost_of_le h1, newsvendorCost_of_le h2,
      show q * (ξ - t₁) - q * (ξ - t₂) = q * (t₂ - t₁) by ring, abs_mul, abs_of_nonneg hq,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right b q) (abs_nonneg _)
  · rw [newsvendorCost_of_le h1, newsvendorCost_of_ge h2,
      show |t₁ - t₂| = t₂ - t₁ by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    have hA_nn : 0 ≤ q * (ξ - t₁) := mul_nonneg hq (by linarith)
    have hB_nn : 0 ≤ b * (t₂ - ξ) := mul_nonneg hb (by linarith)
    have hA_le : q * (ξ - t₁) ≤ max b q * (t₂ - t₁) :=
      mul_le_mul (le_max_right b q) (by linarith) (by linarith) hnonneg
    have hB_le : b * (t₂ - ξ) ≤ max b q * (t₂ - t₁) :=
      mul_le_mul (le_max_left b q) (by linarith) (by linarith) hnonneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [newsvendorCost_of_ge h1, newsvendorCost_of_le h2,
      show |t₁ - t₂| = t₁ - t₂ by exact abs_of_nonneg (by linarith)]
    have hA_nn : 0 ≤ b * (t₁ - ξ) := mul_nonneg hb (by linarith)
    have hB_nn : 0 ≤ q * (ξ - t₂) := mul_nonneg hq (by linarith)
    have hA_le : b * (t₁ - ξ) ≤ max b q * (t₁ - t₂) :=
      mul_le_mul (le_max_left b q) (by linarith) (by linarith) hnonneg
    have hB_le : q * (ξ - t₂) ≤ max b q * (t₁ - t₂) :=
      mul_le_mul (le_max_right b q) (by linarith) (by linarith) hnonneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [newsvendorCost_of_ge h1, newsvendorCost_of_ge h2,
      show b * (t₁ - ξ) - b * (t₂ - ξ) = b * (t₁ - t₂) by ring, abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_right (le_max_left b q) (abs_nonneg _)

/-- Continuity of `innerModeCost Ξ m σ s b q` on `ℝ` whenever `0 ≤ b, q` and `U_l` is nonempty.
-/
theorem continuous_innerModeCost {Ξ : Set ℝ} {m σ s b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hU : (modeAmbiguitySet Ξ m σ s).Nonempty) :
    Continuous (innerModeCost Ξ m σ s b q) := by
  rw [← continuousOn_univ]
  exact (convexOn_innerModeCost hb hq hU).continuousOn isOpen_univ

/-- Lipschitz bound and continuity of `groupWorstCaseCost` when active modes have nonempty
ambiguity sets and `Δ_g` is nonempty. -/
theorem continuous_groupWorstCaseCost {L : ℕ} {Ξ : Set ℝ} {m σ s pHat x : Fin L → ℝ}
    {y ρ b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hne : (modeVariationSet pHat x y ρ).Nonempty)
    (hU : ∀ l, x l ≠ 0 → (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) :
    Continuous (groupWorstCaseCost Ξ m σ s pHat x y ρ b q) := by
  have hlip_i : ∀ l : Fin L, x l ≠ 0 → ∀ t₁ t₂ : ℝ,
      |innerModeCost Ξ (m l) (σ l) (s l) b q t₁ - innerModeCost Ξ (m l) (σ l) (s l) b q t₂| ≤
        max b q * |t₁ - t₂| := fun l hl t₁ t₂ ↦ by
    have hdir : ∀ u v : ℝ,
        innerModeCost Ξ (m l) (σ l) (s l) b q u - innerModeCost Ξ (m l) (σ l) (s l) b q v ≤
          max b q * |u - v| := fun u v ↦ by
      rw [innerModeCost_def, innerModeCost_def, sub_le_iff_le_add]
      refine csSup_le ((hU l hl).image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have hprob := hμ.1
      have h1 := integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q u
      have h2 := integrable_newsvendorCost_of_mem_modeAmbiguitySet hμ b q v
      have hdiff_le : ∫ ξ, newsvendorCost b q u ξ ∂μ - ∫ ξ, newsvendorCost b q v ξ ∂μ ≤
          max b q * |u - v| := by
        rw [← integral_sub h1 h2]
        refine (integral_mono (h1.sub h2) (integrable_const (max b q * |u - v|)) fun ξ ↦
          (le_abs_self _).trans (abs_newsvendorCost_sub_le hb hq u v ξ)).trans ?_
        rw [integral_const, probReal_univ, one_smul]
      linarith [le_csSup (bddAbove_innerModeCost (m l) (σ l) (s l) hb hq v)
        (Set.mem_image_of_mem _ hμ)]
    have h21 := hdir t₂ t₁
    rw [abs_sub_comm] at h21
    exact abs_le.mpr ⟨by linarith, hdir t₁ t₂⟩
  have hlip_g : ∀ t₁ t₂ : ℝ,
      |groupWorstCaseCost Ξ m σ s pHat x y ρ b q t₁ -
        groupWorstCaseCost Ξ m σ s pHat x y ρ b q t₂| ≤ y * max b q * |t₁ - t₂| := fun t₁ t₂ ↦ by
    have hdir : ∀ u v : ℝ,
        groupWorstCaseCost Ξ m σ s pHat x y ρ b q u -
          groupWorstCaseCost Ξ m σ s pHat x y ρ b q v ≤ y * max b q * |u - v| := fun u v ↦ by
      obtain ⟨p, hp, hp_eq⟩ := exists_mem_modeVariationSet_eq_groupWorstCaseCost Ξ m σ s pHat x y ρ
        b q u hne
      rw [← hp_eq]
      have hsum_le : ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q u -
          ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q v ≤ y * max b q * |u - v| := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ l, (p l * innerModeCost Ξ (m l) (σ l) (s l) b q u -
              p l * innerModeCost Ξ (m l) (σ l) (s l) b q v)
            ≤ ∑ l, p l * (max b q * |u - v|) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              by_cases hx0 : x l = 0
              · have hp0 : p l = 0 := le_antisymm (hx0 ▸ hp.2.1 l) (hp.1 l)
                simp [hp0]
              · rw [← mul_sub]
                exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hlip_i l hx0 u v))
                  (hp.1 l)
          _ = y * max b q * |u - v| := by rw [← Finset.sum_mul, hp.2.2.1]; ring
      have hv_ge : ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q v ≤
          groupWorstCaseCost Ξ m σ s pHat x y ρ b q v := by
        rw [groupWorstCaseCost_def]
        exact le_csSup (((isCompact_modeVariationSet pHat x y ρ).image
          (by fun_prop : Continuous fun p' : Fin L → ℝ ↦
            ∑ l, p' l * innerModeCost Ξ (m l) (σ l) (s l) b q v)).bddAbove)
          (Set.mem_image_of_mem _ hp)
      linarith
    have h21 := hdir t₂ t₁
    rw [abs_sub_comm] at h21
    exact abs_le.mpr ⟨by linarith, hdir t₁ t₂⟩
  have hy_nn : 0 ≤ y := by
    obtain ⟨p₀, hp₀⟩ := hne
    exact hp₀.2.2.1 ▸ Finset.sum_nonneg fun l _ ↦ hp₀.1 l
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  let K : ℝ := y * max b q + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  calc |groupWorstCaseCost Ξ m σ s pHat x y ρ b q t -
          groupWorstCaseCost Ξ m σ s pHat x y ρ b q t₀|
      ≤ y * max b q * |t - t₀| := hlip_g t t₀
    _ ≤ K * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left ht hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Attainment of the minimum of `groupWorstCaseCost` on any nonempty compact interval `[a, b']`.
-/
theorem exists_isMinOn_groupWorstCaseCost_Icc {L : ℕ} {Ξ : Set ℝ} {m σ s pHat x : Fin L → ℝ}
    {y ρ b q a b' : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hab : a ≤ b')
    (hne : (modeVariationSet pHat x y ρ).Nonempty)
    (hU : ∀ l, x l ≠ 0 → (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) :
    ∃ tStar ∈ Set.Icc a b',
      IsMinOn (groupWorstCaseCost Ξ m σ s pHat x y ρ b q) (Set.Icc a b') tStar :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    (continuous_groupWorstCaseCost hb hq hne hU).continuousOn

end IntervalRefinement

end Papers.arxiv_2510_10953
