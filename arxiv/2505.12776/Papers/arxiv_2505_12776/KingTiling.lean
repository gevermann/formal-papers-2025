module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, "Independent Set Enumeration in
   King Graphs by Tensor Network Contractions", arXiv:2505.12776 (arXiv:2505.12776v2),
   https://arxiv.org/abs/2505.12776v2. Original paper copyright (c) 2025 Kai Liang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import PaperLib.Combinatorics.Chessboard.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# King Graph Independent Sets and 2x2 Tile Packing

Formalization of Sections 1 and 2.2 of Kai Liang,
*Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`).

## Main declarations

- `Papers.arxiv_2505_12776.kingIndepSets`,
  `Papers.arxiv_2505_12776.kingNIndepSets`,
  `Papers.arxiv_2505_12776.kingIndepCount`,
  `Papers.arxiv_2505_12776.kingNIndepCount`: finite collections and exact counts of independent
  sets and `c`-vertex independent sets in the `m × n` king graph `K_{m × n}`, together with
  positivity, degenerate boundary values, cardinality decomposition, and transpose symmetry.
- `Papers.arxiv_2505_12776.unitTile`,
  `Papers.arxiv_2505_12776.twoByTwoTile`,
  `Papers.arxiv_2505_12776.kingIndepEquivRectTiling`,
  `Papers.arxiv_2505_12776.card_rectTiling_eq_kingIndepCount`,
  `Papers.arxiv_2505_12776.card_rectTiling_twoByTwo_eq_kingNIndepCount`: canonical bijection
  between independent sets in `K_{m × n}` and exact rectangle tilings of the
  `(m + 1) × (n + 1)` grid by `{1 × 1, 2 × 2}` tiles, and the resulting unweighted and
  vertex-restricted enumeration identities.
- `Papers.arxiv_2505_12776.kingIndepCount_one_right`,
  `Papers.arxiv_2505_12776.kingIndepCount_one_left`,
  `Papers.arxiv_2505_12776.kingIndepCount_two_right_rec`,
  `Papers.arxiv_2505_12776.three_mul_kingIndepCount_two_right`,
  `Papers.arxiv_2505_12776.kingIndepCount_39_1`,
  `Papers.arxiv_2505_12776.kingIndepCount_39_2`: exact Fibonacci and closed-form formulas for
  width-1 and width-2 strips, and exact numerical validation for `m = 39`, `n ∈ {1, 2}`.

## Source correspondence

- Section 1 (`O4_til.tex`): king graph independent sets `N_{m×n}`, bijection with non-overlapping
  `2 × 2` tiles (filled with `1 × 1` unit squares) on the `(m + 1) × (n + 1)` rectangular grid.
- Section 2.2 (`O4_til.tex`): transpose symmetry `N_{m×n} = N_{n×m}` and narrow-strip values
  `N_{39×1} = 165580141`, `N_{39×2} = 733007751851`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Independent Set Enumeration on Rectangular King Graphs -/

section KingEnumeration

private lemma isIndepSet_kingGraph_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        1 < |u.1.1 - v.1.1| ∨ 1 < |u.1.2 - v.1.2| := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have hadj := h hu hv huv
    dsimp only at hadj
    rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def] at hadj
    have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    by_contra hnot
    push Not at hnot
    exact hadj ⟨hne, hnot.1, hnot.2⟩
  · dsimp only
    rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def]
    rintro ⟨_, h1, h2⟩
    rcases h u hu v hv huv with hlt | hlt <;> omega

/-- The finset of all independent sets of the `m × n` king graph
`Combinatorics.Chessboard.kingGraph (Combinatorics.Chessboard.rectBoard m n)`. -/
def kingIndepSets (m n : ℕ) :
    Finset (Finset (Combinatorics.Chessboard.rectBoard m n)) :=
  Finset.univ.filter fun S ↦
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kingIndepSets`. -/
theorem kingIndepSets_def (m n : ℕ) :
    kingIndepSets m n =
      Finset.univ.filter fun S : Finset (Combinatorics.Chessboard.rectBoard m n) ↦
        (Combinatorics.Chessboard.kingGraph
          (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) := rfl

@[simp, grind =]
theorem mem_kingIndepSets_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    S ∈ kingIndepSets m n ↔
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) := by
  simp only [kingIndepSets_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finset of all `c`-vertex independent sets of the `m × n` king graph. -/
def kingNIndepSets (m n c : ℕ) :
    Finset (Finset (Combinatorics.Chessboard.rectBoard m n)) :=
  (kingIndepSets m n).filter fun S ↦ S.card = c

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kingNIndepSets`. -/
theorem kingNIndepSets_def (m n c : ℕ) :
    kingNIndepSets m n c = (kingIndepSets m n).filter fun S ↦ S.card = c := rfl

@[simp, grind =]
theorem mem_kingNIndepSets_iff {m n c : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    S ∈ kingNIndepSets m n c ↔
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsNIndepSet c S := by
  simp only [kingNIndepSets_def, Finset.mem_filter, mem_kingIndepSets_iff,
    SimpleGraph.isNIndepSet_iff]

/-- Total number of independent sets `N_{m × n}` in the `m × n` king graph. -/
def kingIndepCount (m n : ℕ) : ℕ :=
  (kingIndepSets m n).card

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kingIndepCount`. -/
theorem kingIndepCount_def (m n : ℕ) :
    kingIndepCount m n = (kingIndepSets m n).card := rfl

/-- Number `N_{m × n, c}` of `c`-vertex independent sets in the `m × n` king graph. -/
def kingNIndepCount (m n c : ℕ) : ℕ :=
  (kingNIndepSets m n c).card

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kingNIndepCount`. -/
theorem kingNIndepCount_def (m n c : ℕ) :
    kingNIndepCount m n c = (kingNIndepSets m n c).card := rfl

/-- Every `m × n` king graph has at least one independent set, namely the empty set. -/
theorem kingIndepCount_pos (m n : ℕ) : 1 ≤ kingIndepCount m n := by
  rw [kingIndepCount_def, Finset.one_le_card]
  refine ⟨∅, mem_kingIndepSets_iff.mpr ?_⟩
  simp [SimpleGraph.isIndepSet_iff]

/-- A `0 × n` king graph has empty vertex set and hence a unique independent set. -/
theorem kingIndepCount_zero_left (n : ℕ) : kingIndepCount 0 n = 1 := by
  rw [kingIndepCount_def, Finset.card_eq_one]
  refine ⟨∅, Finset.ext fun S ↦ ?_⟩
  rw [mem_kingIndepSets_iff, Finset.mem_singleton]
  have hS : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x
    have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    omega
  subst hS
  simp [SimpleGraph.isIndepSet_iff]

/-- An `m × 0` king graph has empty vertex set and hence a unique independent set. -/
theorem kingIndepCount_zero_right (m : ℕ) : kingIndepCount m 0 = 1 := by
  rw [kingIndepCount_def, Finset.card_eq_one]
  refine ⟨∅, Finset.ext fun S ↦ ?_⟩
  rw [mem_kingIndepSets_iff, Finset.mem_singleton]
  have hS : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x
    have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    omega
  subst hS
  simp [SimpleGraph.isIndepSet_iff]

/-- Partitioning independent sets by cardinality yields
`N_{m × n} = ∑_{c = 0}^{m n} N_{m × n, c}`. -/
theorem kingIndepCount_eq_sum_range (m n : ℕ) :
    kingIndepCount m n = ∑ c ∈ Finset.range (m * n + 1), kingNIndepCount m n c := by
  have hunion :
      (Finset.range (m * n + 1)).biUnion (kingNIndepSets m n) = kingIndepSets m n := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_kingNIndepSets_iff,
      SimpleGraph.isNIndepSet_iff, mem_kingIndepSets_iff]
    refine ⟨fun ⟨_, _, hS, _⟩ ↦ hS, fun hS ↦ ⟨S.card, ?_, hS, rfl⟩⟩
    have hle : S.card ≤ Fintype.card (Combinatorics.Chessboard.rectBoard m n) :=
      Finset.card_le_univ S
    rw [Combinatorics.Chessboard.card_rectBoard] at hle
    omega
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (m * n + 1) : Set ℕ) (kingNIndepSets m n) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (kingNIndepSets m n c₁) (kingNIndepSets m n c₂)
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)
  rw [kingIndepCount_def, ← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ ↦ (kingNIndepCount_def m n c).symm

private def swapBoardVert (m n : ℕ) :
    Combinatorics.Chessboard.rectBoard m n ≃ Combinatorics.Chessboard.rectBoard n m where
  toFun u := ⟨Prod.swap u.1, by
    have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]
    exact ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩⟩
  invFun v := ⟨Prod.swap v.1, by
    have hv := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]
    exact ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩⟩
  left_inv u := Subtype.ext (Prod.swap_swap u.1)
  right_inv v := Subtype.ext (Prod.swap_swap v.1)

private lemma isIndepSet_swapBoardVert_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard n m)).IsIndepSet
        ((S.map (swapBoardVert m n).toEmbedding :
          Finset (Combinatorics.Chessboard.rectBoard n m)) : Set _) ↔
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) := by
  rw [isIndepSet_kingGraph_iff, isIndepSet_kingGraph_iff]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have hne : swapBoardVert m n u ≠ swapBoardVert m n v := (swapBoardVert m n).injective.ne huv
    rcases h u hu v hv hne with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  · have hne : u ≠ v := fun hEq ↦ huv (congrArg (swapBoardVert m n) hEq)
    rcases h u hu v hv hne with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2

/-- Transpose symmetry for cardinality-restricted independent sets:
`N_{m × n, c} = N_{n × m, c}`. -/
theorem kingNIndepCount_comm (m n c : ℕ) :
    kingNIndepCount m n c = kingNIndepCount n m c := by
  rw [kingNIndepCount_def, kingNIndepCount_def]
  refine Finset.card_bij (fun S _ ↦ S.map (swapBoardVert m n).toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS ⊢
    exact ⟨isIndepSet_swapBoardVert_iff.mpr hS.1, by simp [hS.2]⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective (swapBoardVert m n).toEmbedding hEq
  · intro T hT
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hT
    have hTmap :
        ((T.map (swapBoardVert m n).symm.toEmbedding).map
          (swapBoardVert m n).toEmbedding) = T := by
      ext v
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ⟨b, hb, hba⟩, hav⟩ ↦ by simpa [← hba, ← hav] using hb,
        fun hv ↦ ⟨(swapBoardVert m n).symm v, ⟨v, hv, rfl⟩,
          (swapBoardVert m n).apply_symm_apply v⟩⟩
    refine ⟨T.map (swapBoardVert m n).symm.toEmbedding, ?_, hTmap⟩
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
    exact ⟨isIndepSet_swapBoardVert_iff.mp (hTmap.symm ▸ hT.1), by simp [hT.2]⟩

/-- Transpose symmetry for total independent sets: `N_{m × n} = N_{n × m}`. -/
theorem kingIndepCount_comm (m n : ℕ) : kingIndepCount m n = kingIndepCount n m := by
  rw [kingIndepCount_eq_sum_range, kingIndepCount_eq_sum_range, Nat.mul_comm]
  exact Finset.sum_congr rfl fun c _ ↦ kingNIndepCount_comm m n c

end KingEnumeration

/-! ### Bijection with `{1 × 1, 2 × 2}` Tilings of the `(m + 1) × (n + 1)` Grid -/

section TilingBijection

/-- The `1 × 1` unit tile used to pad grid cells not covered by a `2 × 2` king tile. -/
def unitTile : Combinatorics.Grid.RectTile :=
  ⟨1, 1, Nat.one_pos, Nat.one_pos⟩

/-- Definitional unfolding of `Papers.arxiv_2505_12776.unitTile`. -/
theorem unitTile_def : unitTile = ⟨1, 1, Nat.one_pos, Nat.one_pos⟩ := rfl

@[simp, grind =]
theorem unitTile_width : unitTile.width = 1 := rfl

@[simp, grind =]
theorem unitTile_height : unitTile.height = 1 := rfl

/-- The `2 × 2` tile whose `(x, y)` corner (the bottom-right cell when column `0` is leftmost and
row `0` is topmost) marks a king placement at `(x, y)`. -/
def twoByTwoTile : Combinatorics.Grid.RectTile :=
  ⟨2, 2, by omega, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2505_12776.twoByTwoTile`. -/
theorem twoByTwoTile_def : twoByTwoTile = ⟨2, 2, by omega, by omega⟩ := rfl

@[simp, grind =]
theorem twoByTwoTile_width : twoByTwoTile.width = 2 := rfl

@[simp, grind =]
theorem twoByTwoTile_height : twoByTwoTile.height = 2 := rfl

@[simp]
private lemma unitTile_cellsAt (v : ℤ × ℤ) : unitTile.cellsAt v = {v} := by
  ext p
  rw [Combinatorics.Grid.RectTile.mem_cellsAt, Finset.mem_singleton, Prod.ext_iff]
  simp only [unitTile_width, unitTile_height, Nat.cast_one]
  omega

private lemma card_unitTile_cellsAt (v : ℤ × ℤ) : (unitTile.cellsAt v).card = 1 := by
  simp

private lemma card_twoByTwoTile_cellsAt (v : ℤ × ℤ) : (twoByTwoTile.cellsAt v).card = 4 := by
  rw [Combinatorics.Grid.RectTile.card_cellsAt, twoByTwoTile_width, twoByTwoTile_height]

private lemma mem_twoByTwoTile_cellsAt_iff {v p : ℤ × ℤ} :
    p ∈ twoByTwoTile.cellsAt v ↔
      (v.1 ≤ p.1 ∧ p.1 ≤ v.1 + 1) ∧ (v.2 ≤ p.2 ∧ p.2 ≤ v.2 + 1) := by
  rw [Combinatorics.Grid.RectTile.mem_cellsAt, twoByTwoTile_width, twoByTwoTile_height]
  omega

private lemma mem_twoByTwoTile_topRight_iff {x y px py : ℤ} :
    (px, py) ∈ twoByTwoTile.cellsAt (x - 1, y - 1) ↔
      (x - 1 ≤ px ∧ px ≤ x) ∧ (y - 1 ≤ py ∧ py ≤ y) := by
  rw [mem_twoByTwoTile_cellsAt_iff]
  omega

private lemma twoByTwoTile_cellsAt_inj {v₁ v₂ : ℤ × ℤ}
    (h : twoByTwoTile.cellsAt v₁ = twoByTwoTile.cellsAt v₂) : v₁ = v₂ := by
  have hv₁ : v₁ ∈ twoByTwoTile.cellsAt v₂ :=
    h ▸ (mem_twoByTwoTile_cellsAt_iff.mpr ⟨by omega, by omega⟩)
  have hv₂ : v₂ ∈ twoByTwoTile.cellsAt v₁ :=
    h.symm ▸ (mem_twoByTwoTile_cellsAt_iff.mpr ⟨by omega, by omega⟩)
  rw [mem_twoByTwoTile_cellsAt_iff] at hv₁ hv₂
  ext <;> omega

private lemma disjoint_twoByTwoTile_cellsAt_iff {u v : ℤ × ℤ} :
    Disjoint (twoByTwoTile.cellsAt (u.1 - 1, u.2 - 1))
        (twoByTwoTile.cellsAt (v.1 - 1, v.2 - 1)) ↔
      1 < |u.1 - v.1| ∨ 1 < |u.2 - v.2| := by
  rw [Finset.disjoint_left]
  refine ⟨fun hdisj ↦ ?_, fun hsep p hp₁ hp₂ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases abs_le.mp hnot.1 with ⟨h1l, h1r⟩
    rcases abs_le.mp hnot.2 with ⟨h2l, h2r⟩
    let px : ℤ := min u.1 v.1
    let py : ℤ := min u.2 v.2
    have hpx₁ : u.1 - 1 ≤ px ∧ px ≤ u.1 := by dsimp [px]; omega
    have hpy₁ : u.2 - 1 ≤ py ∧ py ≤ u.2 := by dsimp [py]; omega
    have hpx₂ : v.1 - 1 ≤ px ∧ px ≤ v.1 := by dsimp [px]; omega
    have hpy₂ : v.2 - 1 ≤ py ∧ py ≤ v.2 := by dsimp [py]; omega
    exact hdisj (mem_twoByTwoTile_topRight_iff.mpr ⟨hpx₁, hpy₁⟩)
      (mem_twoByTwoTile_topRight_iff.mpr ⟨hpx₂, hpy₂⟩)
  · rw [mem_twoByTwoTile_topRight_iff] at hp₁ hp₂
    rcases hsep with hsep | hsep <;> rcases lt_abs.mp hsep with h | h <;> omega

private lemma twoByTwoTile_subset_gridRectBoard_iff {m n : ℕ} {v : ℤ × ℤ} :
    twoByTwoTile.cellsAt v ⊆ Combinatorics.Grid.rectBoard (m + 1) (n + 1) ↔
      (v.1 + 1, v.2 + 1) ∈ Combinatorics.Chessboard.rectBoard m n ∧
        0 ≤ v.1 ∧ 0 ≤ v.2 := by
  refine ⟨fun hsub ↦ ?_, fun ⟨hmem, _, _⟩ p hp ↦ ?_⟩
  · have hv0 : v ∈ Combinatorics.Grid.rectBoard (m + 1) (n + 1) :=
      hsub (mem_twoByTwoTile_cellsAt_iff.mpr ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩)
    have hv1 : (v.1 + 1, v.2 + 1) ∈ Combinatorics.Grid.rectBoard (m + 1) (n + 1) :=
      hsub (mem_twoByTwoTile_cellsAt_iff.mpr ⟨⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩⟩)
    rw [Combinatorics.Grid.mem_rectBoard] at hv0 hv1
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hv0.1, hv0.2.2.1⟩
  · rw [Combinatorics.Chessboard.mem_rectBoard_iff] at hmem
    rw [mem_twoByTwoTile_cellsAt_iff] at hp
    rw [Combinatorics.Grid.mem_rectBoard]
    omega

private lemma twoByTwoTile_topRight_subset_gridRectBoard {m n : ℕ}
    {u : Combinatorics.Chessboard.rectBoard m n} :
    twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1) ⊆
      Combinatorics.Grid.rectBoard (m + 1) (n + 1) := by
  have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
  rw [twoByTwoTile_subset_gridRectBoard_iff, Combinatorics.Chessboard.mem_rectBoard_iff]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩

private lemma rectTiling_part_cases {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    (hP : P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile))
    {part : Finset (ℤ × ℤ)} (hpart : part ∈ P.parts) :
    (∃ v : ℤ × ℤ, part = unitTile.cellsAt v) ∨
      (∃ v : ℤ × ℤ, part = twoByTwoTile.cellsAt v) := by
  rcases hP part hpart with ⟨t, ht, v, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, rfl⟩

/-- The finset of parts of the `{1 × 1, 2 × 2}` tiling of `(m + 1) × (n + 1)` corresponding to a
subset `S` of the `m × n` chessboard. -/
def tilingPartsOfIndepSet (m n : ℕ)
    (S : Finset (Combinatorics.Chessboard.rectBoard m n)) : Finset (Finset (ℤ × ℤ)) :=
  let twoParts : Finset (Finset (ℤ × ℤ)) :=
    S.image fun u ↦ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)
  let covered : Finset (ℤ × ℤ) := twoParts.biUnion id
  let unitParts : Finset (Finset (ℤ × ℤ)) :=
    ((Combinatorics.Grid.rectBoard (m + 1) (n + 1)) \ covered).image fun p ↦ unitTile.cellsAt p
  twoParts ∪ unitParts

/-- Definitional unfolding of `tilingPartsOfIndepSet`. -/
theorem tilingPartsOfIndepSet_def (m n : ℕ)
    (S : Finset (Combinatorics.Chessboard.rectBoard m n)) :
    tilingPartsOfIndepSet m n S =
      (S.image fun u ↦ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)) ∪
        ((Combinatorics.Grid.rectBoard (m + 1) (n + 1) \
          (S.image fun u ↦ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)).biUnion id).image
            fun p ↦ unitTile.cellsAt p) := rfl

private lemma mem_tilingPartsOfIndepSet_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} {part : Finset (ℤ × ℤ)} :
    part ∈ tilingPartsOfIndepSet m n S ↔
      (∃ u ∈ S, part = twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)) ∨
        (∃ p ∈ Combinatorics.Grid.rectBoard (m + 1) (n + 1),
          (∀ u ∈ S, p ∉ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)) ∧
          part = unitTile.cellsAt p) := by
  simp only [tilingPartsOfIndepSet, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
    Finset.mem_biUnion, id_eq, not_exists, not_and]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨p, ⟨hpB, hpCov⟩, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · refine Or.inr ⟨p, hpB, fun u hu ↦ ?_, rfl⟩
      exact hpCov (twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)) ⟨u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨p, hpB, hpNot, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · refine Or.inr ⟨p, ⟨hpB, fun B' ⟨u, hu, hB'⟩ ↦ ?_⟩, rfl⟩
      rw [← hB']
      exact hpNot u hu

/-- The `Finpartition` of `Combinatorics.Grid.rectBoard (m + 1) (n + 1)` constructed from an
independent set `S` of `K_{m × n}`. -/
def rectTilingOfIndepSet {m n : ℕ}
    (S : {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)}) :
    Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) where
  parts := tilingPartsOfIndepSet m n S.1
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, mem_tilingPartsOfIndepSet_iff] at hA hB
    change Disjoint A B
    rcases hA with ⟨u, hu, rfl⟩ | ⟨p, hpB, hpNot, rfl⟩ <;>
      rcases hB with ⟨v, hv, rfl⟩ | ⟨q, hqB, hqNot, rfl⟩
    · have huv : u ≠ v := fun hEq ↦ hAB (by rw [hEq])
      have hsep := (isIndepSet_kingGraph_iff.mp S.2) u hu v hv huv
      exact disjoint_twoByTwoTile_cellsAt_iff.mpr hsep
    · rw [Finset.disjoint_right]
      intro x hx
      rw [unitTile_cellsAt, Finset.mem_singleton] at hx
      subst hx
      exact hqNot u hu
    · rw [Finset.disjoint_left]
      intro x hx
      rw [unitTile_cellsAt, Finset.mem_singleton] at hx
      subst hx
      exact hpNot v hv
    · have hpq : p ≠ q := fun hEq ↦ hAB (by rw [hEq])
      rw [unitTile_cellsAt, unitTile_cellsAt, Finset.disjoint_singleton]
      exact hpq
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext p
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨part, hpart, hp⟩
      rw [mem_tilingPartsOfIndepSet_iff] at hpart
      rcases hpart with ⟨u, _, rfl⟩ | ⟨q, hqB, _, rfl⟩
      · exact twoByTwoTile_topRight_subset_gridRectBoard hp
      · rw [unitTile_cellsAt, Finset.mem_singleton] at hp
        exact hp ▸ hqB
    · intro hpB
      by_cases hcov : ∃ u ∈ S.1, p ∈ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)
      · rcases hcov with ⟨u, hu, hpu⟩
        exact ⟨twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1),
          mem_tilingPartsOfIndepSet_iff.mpr (Or.inl ⟨u, hu, rfl⟩), hpu⟩
      · push Not at hcov
        refine ⟨unitTile.cellsAt p,
          mem_tilingPartsOfIndepSet_iff.mpr (Or.inr ⟨p, hpB, hcov, rfl⟩), ?_⟩
        rw [unitTile_cellsAt, Finset.mem_singleton]
  bot_notMem := by
    rw [mem_tilingPartsOfIndepSet_iff]
    rintro (⟨u, _, hbot⟩ | ⟨p, _, _, hbot⟩)
    · have hne := twoByTwoTile.cellsAt_nonempty (u.1.1 - 1, u.1.2 - 1)
      exact hne.ne_empty hbot.symm
    · have hne := unitTile.cellsAt_nonempty p
      exact hne.ne_empty hbot.symm

/-- Definitional characterization of the parts of `rectTilingOfIndepSet`. -/
@[simp]
theorem rectTilingOfIndepSet_parts {m n : ℕ}
    (S : {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)}) :
    (rectTilingOfIndepSet S).parts = tilingPartsOfIndepSet m n S.1 := rfl

private lemma isRectTiling_rectTilingOfIndepSet {m n : ℕ}
    (S : {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)}) :
    (rectTilingOfIndepSet S).IsRectTiling
      ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile) := by
  intro part hpart
  change part ∈ tilingPartsOfIndepSet m n S.1 at hpart
  rw [mem_tilingPartsOfIndepSet_iff] at hpart
  rcases hpart with ⟨u, _, rfl⟩ | ⟨p, _, _, rfl⟩
  · exact ⟨twoByTwoTile, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      (u.1.1 - 1, u.1.2 - 1), rfl⟩
  · exact ⟨unitTile, Set.mem_insert _ _, p, rfl⟩

private lemma twoByTwo_topRight_mem_chessboard {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1))}
    {part : Finset (ℤ × ℤ)} (hpart : part ∈ P.parts) {v : ℤ × ℤ}
    (hv : part = twoByTwoTile.cellsAt v) :
    (v.1 + 1, v.2 + 1) ∈ Combinatorics.Chessboard.rectBoard m n := by
  have hsub : twoByTwoTile.cellsAt v ⊆ Combinatorics.Grid.rectBoard (m + 1) (n + 1) := by
    rw [← hv]
    exact P.subset hpart
  exact (twoByTwoTile_subset_gridRectBoard_iff.mp hsub).1

/-- Independent set of `K_{m × n}` extracted from the `2 × 2` blocks of a tiling `P`. -/
noncomputable def indepSetOfRectTiling {m n : ℕ}
    (P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1))) :
    Finset (Combinatorics.Chessboard.rectBoard m n) := by
  classical
  exact Finset.univ.filter fun u ↦ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1) ∈ P.parts

/-- Definitional characterization of membership in `indepSetOfRectTiling`. -/
theorem indepSetOfRectTiling_def {m n : ℕ}
    (P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)))
    (u : Combinatorics.Chessboard.rectBoard m n) :
    u ∈ indepSetOfRectTiling P ↔ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1) ∈ P.parts := by
  classical
  simp only [indepSetOfRectTiling, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_indepSetOfRectTiling_iff {m n : ℕ}
    {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1))}
    {u : Combinatorics.Chessboard.rectBoard m n} :
    u ∈ indepSetOfRectTiling P ↔ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1) ∈ P.parts :=
  indepSetOfRectTiling_def P u

private lemma isIndepSet_indepSetOfRectTiling {m n : ℕ}
    (P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1))) :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet
        ((indepSetOfRectTiling P : Finset (Combinatorics.Chessboard.rectBoard m n)) : Set _) := by
  rw [isIndepSet_kingGraph_iff]
  intro u hu v hv huv
  rw [mem_indepSetOfRectTiling_iff] at hu hv
  have hpartNe : twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1) ≠
      twoByTwoTile.cellsAt (v.1.1 - 1, v.1.2 - 1) := by
    intro hEq
    have hvEq := twoByTwoTile_cellsAt_inj hEq
    apply huv
    ext <;> simp only [Prod.ext_iff] at hvEq <;> omega
  have hdisj : Disjoint (twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1))
      (twoByTwoTile.cellsAt (v.1.1 - 1, v.1.2 - 1)) :=
    P.supIndep.pairwiseDisjoint hu hv hpartNe
  exact disjoint_twoByTwoTile_cellsAt_iff.mp hdisj

private lemma card_indepSetOfRectTiling {m n : ℕ}
    (P : {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) //
      P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile)}) :
    (indepSetOfRectTiling P.1).card =
      (P.1.parts.filter fun part ↦ part.card = 4).card := by
  refine Finset.card_bij (fun u _ ↦ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1)) ?_ ?_ ?_
  · intro u hu
    rw [mem_indepSetOfRectTiling_iff] at hu
    exact Finset.mem_filter.mpr ⟨hu, card_twoByTwoTile_cellsAt _⟩
  · intro u₁ _ u₂ _ hEq
    have hv := twoByTwoTile_cellsAt_inj hEq
    ext <;> simp only [Prod.ext_iff] at hv <;> omega
  · intro part hpart
    rw [Finset.mem_filter] at hpart
    rcases rectTiling_part_cases P.2 hpart.1 with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have h1 := card_unitTile_cellsAt v
      omega
    · have huMem := twoByTwo_topRight_mem_chessboard hpart.1 rfl
      let u : Combinatorics.Chessboard.rectBoard m n := ⟨(v.1 + 1, v.2 + 1), huMem⟩
      have hvEq : (u.1.1 - 1, u.1.2 - 1) = v := by ext <;> simp [u]
      refine ⟨u, ?_, hvEq ▸ rfl⟩
      rw [mem_indepSetOfRectTiling_iff, hvEq]
      exact hpart.1

private lemma indepSetOfRectTiling_rectTilingOfIndepSet {m n : ℕ}
    (S : {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)}) :
    indepSetOfRectTiling (rectTilingOfIndepSet S) = S.1 := by
  ext u
  rw [mem_indepSetOfRectTiling_iff, rectTilingOfIndepSet_parts, mem_tilingPartsOfIndepSet_iff]
  constructor
  · rintro (⟨w, hw, hEq⟩ | ⟨p, _, _, hEq⟩)
    · have hv := twoByTwoTile_cellsAt_inj hEq
      have huw : u = w := by ext <;> simp only [Prod.ext_iff] at hv <;> omega
      exact huw ▸ hw
    · have hc := congrArg Finset.card hEq
      rw [card_twoByTwoTile_cellsAt, card_unitTile_cellsAt] at hc
      omega
  · intro hu
    exact Or.inl ⟨u, hu, rfl⟩

private lemma rectTilingOfIndepSet_indepSetOfRectTiling {m n : ℕ}
    (P : {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) //
      P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile)}) :
    rectTilingOfIndepSet
        ⟨indepSetOfRectTiling P.1, isIndepSet_indepSetOfRectTiling P.1⟩ = P.1 := by
  ext part
  rw [rectTilingOfIndepSet_parts, mem_tilingPartsOfIndepSet_iff]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨p, hpB, hpNot, rfl⟩)
    · exact mem_indepSetOfRectTiling_iff.mp hu
    · have hmem : p ∈ P.1.part p := P.1.mem_part hpB
      have hpartP : P.1.part p ∈ P.1.parts := P.1.part_mem.mpr hpB
      rcases rectTiling_part_cases P.2 hpartP with ⟨q, hq⟩ | ⟨v, hv⟩
      · have hpq : p = q := by
          rw [hq, unitTile_cellsAt, Finset.mem_singleton] at hmem
          exact hmem
        rw [hq, ← hpq] at hpartP
        exact hpartP
      · exfalso
        have huMem := twoByTwo_topRight_mem_chessboard hpartP hv
        let u : Combinatorics.Chessboard.rectBoard m n := ⟨(v.1 + 1, v.2 + 1), huMem⟩
        have hvEq : (u.1.1 - 1, u.1.2 - 1) = v := by
          ext <;> simp [u]
        have huIn : u ∈ indepSetOfRectTiling P.1 := by
          rw [mem_indepSetOfRectTiling_iff, hvEq, ← hv]
          exact hpartP
        have hpIn : p ∈ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1) := by
          rw [hvEq, ← hv]
          exact hmem
        exact hpNot u huIn hpIn
  · intro hpart
    rcases rectTiling_part_cases P.2 hpart with ⟨p, rfl⟩ | ⟨v, rfl⟩
    · refine Or.inr ⟨p, P.1.subset hpart (by simp), fun u hu hpIn ↦ ?_, rfl⟩
      rw [mem_indepSetOfRectTiling_iff] at hu
      have hne : unitTile.cellsAt p ≠ twoByTwoTile.cellsAt (u.1.1 - 1, u.1.2 - 1) := by
        intro hEq
        have hc := congrArg Finset.card hEq
        rw [card_unitTile_cellsAt, card_twoByTwoTile_cellsAt] at hc
        omega
      have hdisj := P.1.supIndep.pairwiseDisjoint hpart hu hne
      exact Finset.disjoint_left.mp hdisj (by simp) hpIn
    · have huMem := twoByTwo_topRight_mem_chessboard hpart rfl
      let u : Combinatorics.Chessboard.rectBoard m n := ⟨(v.1 + 1, v.2 + 1), huMem⟩
      have hvEq : (u.1.1 - 1, u.1.2 - 1) = v := by
        ext <;> simp [u]
      refine Or.inl ⟨u, ?_, ?_⟩
      · rw [mem_indepSetOfRectTiling_iff, hvEq]
        exact hpart
      · rw [hvEq]

/-- Canonical bijection between independent sets of the `m × n` king graph and exact
`{1 × 1, 2 × 2}` rectangle tilings of the `(m + 1) × (n + 1)` lattice board.
Each king `(x, y)` (`1 ≤ x ≤ m`, `1 ≤ y ≤ n`) corresponds to a `2 × 2` tile anchored at
`(x - 1, y - 1)` (so `(x, y)` is its bottom-right cell when column `0` is leftmost and row `0`
is topmost), and remaining cells are covered by `1 × 1` unit tiles. -/
noncomputable def kingIndepEquivRectTiling (m n : ℕ) :
    {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)} ≃
      {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) //
        P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile)} where
  toFun S := ⟨rectTilingOfIndepSet S, by exact isRectTiling_rectTilingOfIndepSet S⟩
  invFun P := ⟨indepSetOfRectTiling P.1, by exact isIndepSet_indepSetOfRectTiling P.1⟩
  left_inv S := by exact Subtype.ext (indepSetOfRectTiling_rectTilingOfIndepSet S)
  right_inv P := by exact Subtype.ext (rectTilingOfIndepSet_indepSetOfRectTiling P)

/-- Definitional unfolding of `kingIndepEquivRectTiling` on the underlying partition. -/
theorem kingIndepEquivRectTiling_def (m n : ℕ)
    (S : {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)}) :
    (kingIndepEquivRectTiling m n S).1 = rectTilingOfIndepSet S := rfl

@[simp, grind =]
theorem card_twoByTwo_kingIndepEquivRectTiling (m n : ℕ)
    (S : {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _)}) :
    ((kingIndepEquivRectTiling m n S).1.parts.filter fun part ↦ part.card = 4).card =
      S.1.card := by
  have h := card_indepSetOfRectTiling (kingIndepEquivRectTiling m n S)
  have hS : indepSetOfRectTiling (kingIndepEquivRectTiling m n S).1 = S.1 := by
    rw [kingIndepEquivRectTiling_def]
    exact indepSetOfRectTiling_rectTilingOfIndepSet S
  rw [hS] at h
  exact h.symm

/-- The number of exact `{1 × 1, 2 × 2}` rectangle tilings of the `(m + 1) × (n + 1)` grid equals
`N_{m × n} = kingIndepCount m n`. -/
theorem card_rectTiling_eq_kingIndepCount (m n : ℕ) :
    Nat.card {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) //
        P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile)} =
      kingIndepCount m n := by
  classical
  have heq :
      {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) //
        P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile)} ≃
        {S : Finset (Combinatorics.Chessboard.rectBoard m n) // S ∈ kingIndepSets m n} :=
    (kingIndepEquivRectTiling m n).symm.trans
      { toFun := fun S ↦ ⟨S.1, mem_kingIndepSets_iff.mpr S.2⟩
        invFun := fun S ↦ ⟨S.1, mem_kingIndepSets_iff.mp S.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, kingIndepCount_def]

/-- Filtering exact `{1 × 1, 2 × 2}` rectangle tilings of the `(m + 1) × (n + 1)` grid by those
having `c` tiles of size `2 × 2` (i.e., `part.card = 4`) yields `N_{m × n, c}`. -/
theorem card_rectTiling_twoByTwo_eq_kingNIndepCount (m n c : ℕ) :
    Nat.card {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) //
        P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile) ∧
          (P.parts.filter fun part ↦ part.card = 4).card = c} =
      kingNIndepCount m n c := by
  classical
  rw [kingNIndepCount_def]
  have heq :
      {P : Finpartition (Combinatorics.Grid.rectBoard (m + 1) (n + 1)) //
        P.IsRectTiling ({unitTile, twoByTwoTile} : Set Combinatorics.Grid.RectTile) ∧
          (P.parts.filter fun part ↦ part.card = 4).card = c} ≃
        {S : Finset (Combinatorics.Chessboard.rectBoard m n) //
          S ∈ kingNIndepSets m n c} :=
    { toFun := fun P ↦ ⟨indepSetOfRectTiling P.1, by
        rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
        refine ⟨isIndepSet_indepSetOfRectTiling P.1, ?_⟩
        rw [card_indepSetOfRectTiling ⟨P.1, P.2.1⟩, P.2.2]⟩
      invFun := fun S ↦ by
        have hS := mem_kingNIndepSets_iff.mp S.2
        refine ⟨(kingIndepEquivRectTiling m n ⟨S.1, hS.1⟩).1,
          (kingIndepEquivRectTiling m n ⟨S.1, hS.1⟩).2, ?_⟩
        rw [card_twoByTwo_kingIndepEquivRectTiling, hS.2]
      left_inv := fun P ↦ Subtype.ext (rectTilingOfIndepSet_indepSetOfRectTiling ⟨P.1, P.2.1⟩)
      right_inv := fun S ↦ by
        apply Subtype.ext
        have hS := (mem_kingNIndepSets_iff.mp S.2).1
        exact (indepSetOfRectTiling_rectTilingOfIndepSet ⟨S.1, hS⟩ :
          indepSetOfRectTiling ((kingIndepEquivRectTiling m n ⟨S.1, hS⟩).1) = S.1) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

end TilingBijection

/-! ### Narrow-Strip Exact Enumeration (`n = 1`, `n = 2`, and `m = 39`) -/

section NarrowStrips

private def liftBoardLe {m m' : ℕ} (hm : m ≤ m') (n : ℕ) :
    Combinatorics.Chessboard.rectBoard m n ↪ Combinatorics.Chessboard.rectBoard m' n where
  toFun u := ⟨u.1, by
    have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]
    exact ⟨hu.1, by omega, hu.2.2.1, hu.2.2.2⟩⟩
  inj' _ _ h := by
    apply Subtype.ext
    exact congrArg (fun z : Combinatorics.Chessboard.rectBoard m' n ↦ z.1) h

private lemma liftBoardLe_apply {m m' : ℕ} (hm : m ≤ m') (n : ℕ)
    (u : Combinatorics.Chessboard.rectBoard m n) :
    (liftBoardLe hm n u).1 = u.1 := rfl

private def colSubsetLe {m m' : ℕ} (hm : m ≤ m') (n : ℕ)
    (S : Finset (Combinatorics.Chessboard.rectBoard m' n)) :
    Finset (Combinatorics.Chessboard.rectBoard m n) :=
  Finset.univ.filter fun u ↦ liftBoardLe hm n u ∈ S

private lemma mem_colSubsetLe_iff {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m' n)}
    {u : Combinatorics.Chessboard.rectBoard m n} :
    u ∈ colSubsetLe hm n S ↔ liftBoardLe hm n u ∈ S := by
  simp only [colSubsetLe, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isIndepSet_liftBoardLe_iff {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m' n)).IsIndepSet
        ((S.map (liftBoardLe hm n) :
          Finset (Combinatorics.Chessboard.rectBoard m' n)) : Set _) ↔
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) := by
  rw [isIndepSet_kingGraph_iff, isIndepSet_kingGraph_iff]
  simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · exact h u hu v hv ((liftBoardLe hm n).injective.ne huv)
  · exact h u hu v hv fun hEq ↦ huv (congrArg (liftBoardLe hm n) hEq)

private lemma isIndepSet_colSubsetLe {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m' n)}
    (hS : S ∈ kingIndepSets m' n) :
    colSubsetLe hm n S ∈ kingIndepSets m n := by
  rw [mem_kingIndepSets_iff] at hS ⊢
  rw [isIndepSet_kingGraph_iff]
  intro u hu v hv huv
  rw [mem_colSubsetLe_iff] at hu hv
  exact isIndepSet_kingGraph_iff.mp hS _ hu _ hv ((liftBoardLe hm n).injective.ne huv)

private lemma colSubsetLe_map_lift {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    (T : Finset (Combinatorics.Chessboard.rectBoard m n)) :
    colSubsetLe hm n (T.map (liftBoardLe hm n)) = T := by
  ext u
  rw [mem_colSubsetLe_iff, Finset.mem_map]
  exact ⟨fun ⟨v, hv, hEq⟩ ↦ (liftBoardLe hm n).injective hEq ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

private def colVert (m n y : ℕ) (hm : 1 ≤ m) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    Combinatorics.Chessboard.rectBoard m n :=
  ⟨(m, y), by
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]
    omega⟩

private lemma colVert_ne_lift {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {x : Combinatorics.Chessboard.rectBoard m' n} (hx : (m : ℤ) < x.1.1)
    (u : Combinatorics.Chessboard.rectBoard m n) :
    liftBoardLe hm n u ≠ x := by
  intro hEq
  have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
  have hx1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m' n ↦ z.1.1) hEq
  rw [liftBoardLe_apply] at hx1
  omega

private lemma kingIndepSets_one_right_empty_last (m : ℕ) :
    ((kingIndepSets (m + 1) 1).filter fun S ↦
        colVert (m + 1) 1 1 (by omega) le_rfl le_rfl ∉ S).card =
      kingIndepCount m 1 := by
  rw [kingIndepCount_def]
  let pLast := colVert (m + 1) 1 1 (by omega) le_rfl le_rfl
  refine Finset.card_bij (fun S _ ↦ colSubsetLe (Nat.le_succ m) 1 S) ?_ ?_ ?_
  · intro S hS
    exact isIndepSet_colSubsetLe (Nat.le_succ m) (Finset.mem_filter.mp hS).1
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_filter] at hS₁ hS₂
    ext x
    have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    by_cases hxLast : x.1.1 = ((m + 1 : ℕ) : ℤ)
    · have hxeq : x = pLast := by ext <;> dsimp [pLast, colVert] <;> omega
      rw [hxeq]
      exact iff_of_false hS₁.2 hS₂.2
    · let u : Combinatorics.Chessboard.rectBoard m 1 :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩⟩
      have hu₁ : u ∈ colSubsetLe (Nat.le_succ m) 1 S₁ ↔ x ∈ S₁ := by
        rw [mem_colSubsetLe_iff]; rfl
      have hu₂ : u ∈ colSubsetLe (Nat.le_succ m) 1 S₂ ↔ x ∈ S₂ := by
        rw [mem_colSubsetLe_iff]; rfl
      rw [← hu₁, ← hu₂, hEq]
  · intro T hT
    rw [mem_kingIndepSets_iff] at hT
    refine ⟨T.map (liftBoardLe (Nat.le_succ m) 1), Finset.mem_filter.mpr ⟨?_, ?_⟩,
      colSubsetLe_map_lift (Nat.le_succ m) T⟩
    · rw [mem_kingIndepSets_iff]
      exact isIndepSet_liftBoardLe_iff (Nat.le_succ m) |>.mpr hT
    · rw [Finset.mem_map]
      rintro ⟨u, _, huEq⟩
      exact colVert_ne_lift (Nat.le_succ m) (by dsimp [pLast, colVert]; omega) u huEq

private lemma le_add_two (m : ℕ) : m ≤ m + 2 := Nat.le_add_right m 2

private lemma not_mem_of_adjacent_colVert {m n : ℕ}
    {pr : Combinatorics.Chessboard.rectBoard (m + 2) n}
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    {S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) n)}
    (hS : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S : Set _))
    (hlast : pr ∈ S)
    {x : Combinatorics.Chessboard.rectBoard (m + 2) n}
    (hx1 : ((m + 1 : ℕ) : ℤ) ≤ x.1.1)
    (hxy1 : -1 ≤ x.1.2 - pr.1.2) (hxy2 : x.1.2 - pr.1.2 ≤ 1)
    (hne : x ≠ pr) :
    x ∉ S := by
  intro hxS
  have hxB := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  rw [isIndepSet_kingGraph_iff] at hS
  have hsep := hS x hxS pr hlast hne
  rcases hsep with h1 | h2
  · have hm : ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rcases lt_abs.mp h1 with h | h <;> linarith only [h, hx1, hxB.2.1, hpr1, hm]
  · rcases lt_abs.mp h2 with h | h <;> linarith only [h, hxy1, hxy2]

private lemma lastCol_two_right_at_row_ext {m n : ℕ} (hn : n ≤ 2)
    {pr : Combinatorics.Chessboard.rectBoard (m + 2) n}
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    {S₁ S₂ : Finset (Combinatorics.Chessboard.rectBoard (m + 2) n)}
    (hS₁ : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S₁ : Set _))
    (hS₂ : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S₂ : Set _))
    (hl₁ : pr ∈ S₁) (hl₂ : pr ∈ S₂)
    (hEq : colSubsetLe (le_add_two m) n S₁ = colSubsetLe (le_add_two m) n S₂) :
    S₁ = S₂ := by
  have hprB := Combinatorics.Chessboard.mem_rectBoard_iff.mp pr.2
  have hnZ : (n : ℤ) ≤ 2 := by exact_mod_cast hn
  ext x
  have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  by_cases hx2 : x.1.1 = ((m + 2 : ℕ) : ℤ)
  · by_cases hxr : x.1.2 = pr.1.2
    · have hxeq : x = pr := Subtype.ext (Prod.ext (hx2.trans hpr1.symm) hxr)
      rw [hxeq]
      exact iff_of_true hl₁ hl₂
    · have hne : x ≠ pr := fun h ↦ hxr (congrArg (fun z ↦ z.1.2) h)
      have hxy1 : -1 ≤ x.1.2 - pr.1.2 := by linarith only [hx.2.2.1, hprB.2.2.2, hnZ]
      have hxy2 : x.1.2 - pr.1.2 ≤ 1 := by linarith only [hx.2.2.2, hprB.2.2.1, hnZ]
      have hm1 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by
        push_cast; linarith only
      have hxm1 : ((m + 1 : ℕ) : ℤ) ≤ x.1.1 := by linarith only [hx2, hm1]
      exact iff_of_false
        (not_mem_of_adjacent_colVert hpr1 hS₁ hl₁ hxm1 hxy1 hxy2 hne)
        (not_mem_of_adjacent_colVert hpr1 hS₂ hl₂ hxm1 hxy1 hxy2 hne)
  · by_cases hx1 : x.1.1 = ((m + 1 : ℕ) : ℤ)
    · have hne : x ≠ pr := fun h ↦ hx2 ((congrArg (fun z ↦ z.1.1) h).trans hpr1)
      have hxy1 : -1 ≤ x.1.2 - pr.1.2 := by linarith only [hx.2.2.1, hprB.2.2.2, hnZ]
      have hxy2 : x.1.2 - pr.1.2 ≤ 1 := by linarith only [hx.2.2.2, hprB.2.2.1, hnZ]
      have hxm1 : ((m + 1 : ℕ) : ℤ) ≤ x.1.1 := le_of_eq hx1.symm
      exact iff_of_false
        (not_mem_of_adjacent_colVert hpr1 hS₁ hl₁ hxm1 hxy1 hxy2 hne)
        (not_mem_of_adjacent_colVert hpr1 hS₂ hl₂ hxm1 hxy1 hxy2 hne)
    · have hxm : x.1.1 ≤ (m : ℤ) := by
        have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        have hm2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
        omega
      let u : Combinatorics.Chessboard.rectBoard m n :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, hxm, hx.2.2.1, hx.2.2.2⟩⟩
      have hlift : liftBoardLe (le_add_two m) n u = x := Subtype.ext rfl
      have hu₁ : u ∈ colSubsetLe (le_add_two m) n S₁ ↔ x ∈ S₁ := by
        rw [mem_colSubsetLe_iff, hlift]
      have hu₂ : u ∈ colSubsetLe (le_add_two m) n S₂ ↔ x ∈ S₂ := by
        rw [mem_colSubsetLe_iff, hlift]
      rw [← hu₁, ← hu₂, hEq]

private lemma colVert_not_mem_map_lift {m n : ℕ}
    {pr : Combinatorics.Chessboard.rectBoard (m + 2) n}
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    (T : Finset (Combinatorics.Chessboard.rectBoard m n)) :
    pr ∉ T.map (liftBoardLe (le_add_two m) n) := by
  rw [Finset.mem_map]
  rintro ⟨u, _, huEq⟩
  exact colVert_ne_lift (le_add_two m) (by rw [hpr1]; omega) u huEq

private lemma insert_colVert_lift_isIndep {m n : ℕ}
    {pr : Combinatorics.Chessboard.rectBoard (m + 2) n}
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    {T : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (hT : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (T : Set _)) :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet
        (((T.map (liftBoardLe (le_add_two m) n)).cons pr
          (colVert_not_mem_map_lift hpr1 T) : Finset _) : Set _) := by
  rw [isIndepSet_kingGraph_iff]
  intro a ha b hb hab
  simp only [Finset.mem_cons, Finset.mem_map] at ha hb
  rcases ha with rfl | ⟨u, hu, rfl⟩ <;>
    rcases hb with rfl | ⟨v, hv, rfl⟩
  · exact (hab rfl).elim
  · have hvB := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
    rw [liftBoardLe_apply]
    left
    rw [hpr1, abs_of_pos (by omega)]
    omega
  · have huB := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [liftBoardLe_apply]
    left
    rw [hpr1, abs_sub_comm, abs_of_pos (by omega)]
    omega
  · have huv : u ≠ v := fun hEq ↦ hab (by subst hEq; rfl)
    exact isIndepSet_kingGraph_iff.mp hT u hu v hv huv

private lemma colSubsetLe_insert_lift {m n : ℕ}
    {pr : Combinatorics.Chessboard.rectBoard (m + 2) n}
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    (T : Finset (Combinatorics.Chessboard.rectBoard m n)) :
    colSubsetLe (le_add_two m) n
      ((T.map (liftBoardLe (le_add_two m) n)).cons pr
        (colVert_not_mem_map_lift hpr1 T)) = T := by
  ext u
  rw [mem_colSubsetLe_iff]
  simp only [Finset.mem_cons, Finset.mem_map]
  constructor
  · rintro (hEq | ⟨v, hv, haEq⟩)
    · have huB := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
      have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard (m + 2) n ↦ z.1.1) hEq
      rw [liftBoardLe_apply, hpr1] at h1
      omega
    · exact (liftBoardLe (le_add_two m) n).injective haEq ▸ hv
  · intro hu
    exact Or.inr ⟨u, hu, rfl⟩

private lemma kingIndepSets_two_right_left_inv (m n : ℕ) (hn : n ≤ 2)
    (pr : Combinatorics.Chessboard.rectBoard (m + 2) n)
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    (S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) n))
    (hS : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S : Set _))
    (hprS : pr ∈ S) :
    ((colSubsetLe (le_add_two m) n S).map (liftBoardLe (le_add_two m) n)).cons pr
        (colVert_not_mem_map_lift hpr1 (colSubsetLe (le_add_two m) n S)) = S := by
  have hsub : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet
        ((colSubsetLe (le_add_two m) n S : Finset _) : Set _) :=
    mem_kingIndepSets_iff.mp (isIndepSet_colSubsetLe (le_add_two m) (mem_kingIndepSets_iff.mpr hS))
  have hT' := insert_colVert_lift_isIndep hpr1 hsub
  exact lastCol_two_right_at_row_ext hn hpr1 hT' hS
    (Finset.mem_cons_self pr _) hprS
    (colSubsetLe_insert_lift hpr1 (colSubsetLe (le_add_two m) n S))

private def kingIndepSets_two_right_equiv (m n : ℕ) (hn : n ≤ 2)
    (pr : Combinatorics.Chessboard.rectBoard (m + 2) n)
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ)) :
    {S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S : Set _) ∧ pr ∈ S} ≃
    {T : Finset (Combinatorics.Chessboard.rectBoard m n) //
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (T : Set _)} where
  toFun S := ⟨colSubsetLe (le_add_two m) n S.1, by
    exact mem_kingIndepSets_iff.mp
      (isIndepSet_colSubsetLe (le_add_two m) (mem_kingIndepSets_iff.mpr S.2.1))⟩
  invFun T := ⟨(T.1.map (liftBoardLe (le_add_two m) n)).cons pr
      (colVert_not_mem_map_lift hpr1 T.1),
    ⟨insert_colVert_lift_isIndep hpr1 T.2, Finset.mem_cons_self pr _⟩⟩
  left_inv S := by
    exact Subtype.ext (kingIndepSets_two_right_left_inv m n hn pr hpr1 S.1 S.2.1 S.2.2)
  right_inv T := by
    exact Subtype.ext (colSubsetLe_insert_lift hpr1 T.1)

private lemma kingIndepSets_two_right_at_row (m n : ℕ) (hn : n ≤ 2)
    (pr : Combinatorics.Chessboard.rectBoard (m + 2) n)
    (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ)) :
    ((kingIndepSets (m + 2) n).filter fun S ↦ pr ∈ S).card =
      kingIndepCount m n := by
  rw [kingIndepCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  let e1 :
      ↥((kingIndepSets (m + 2) n).filter fun S ↦ pr ∈ S) ≃
        {S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) n) //
          (Combinatorics.Chessboard.kingGraph
            (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S : Set _) ∧
              pr ∈ S} :=
    { toFun := fun S ↦ ⟨S.1, by
        have h := Finset.mem_filter.mp S.2
        exact ⟨mem_kingIndepSets_iff.mp h.1, h.2⟩⟩
      invFun := fun S ↦ ⟨S.1, by
        rw [Finset.mem_filter]
        exact ⟨mem_kingIndepSets_iff.mpr S.2.1, S.2.2⟩⟩
      left_inv := fun _ ↦ by exact Subtype.ext rfl
      right_inv := fun _ ↦ by exact Subtype.ext rfl }
  let e2 :
      {T : Finset (Combinatorics.Chessboard.rectBoard m n) //
        (Combinatorics.Chessboard.kingGraph
          (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (T : Set _)} ≃
        ↥(kingIndepSets m n) :=
    { toFun := fun T ↦ ⟨T.1, by rw [mem_kingIndepSets_iff]; exact T.2⟩
      invFun := fun T ↦ ⟨T.1, by rw [← mem_kingIndepSets_iff]; exact T.2⟩
      left_inv := fun _ ↦ by exact Subtype.ext rfl
      right_inv := fun _ ↦ by exact Subtype.ext rfl }
  exact Fintype.card_congr (e1.trans ((kingIndepSets_two_right_equiv m n hn pr hpr1).trans e2))

/-- Exact Fibonacci formula for a `m × 1` king graph: `N_{m × 1} = Nat.fib (m + 2)`. -/
theorem kingIndepCount_one_right (m : ℕ) :
    kingIndepCount m 1 = Nat.fib (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [kingIndepCount_zero_left]
    decide
  | one =>
    rw [kingIndepCount_def]
    have hcard : (kingIndepSets 1 1).card = 2 := by
      let v : Combinatorics.Chessboard.rectBoard 1 1 :=
        ⟨(1, 1), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩
      have hv_uniq : ∀ x : Combinatorics.Chessboard.rectBoard 1 1, x = v := fun x ↦ by
        have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
        ext <;> dsimp [v] <;> omega
      have hset : kingIndepSets 1 1 = {∅, {v}} := by
        ext S
        rw [mem_kingIndepSets_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro _
          by_cases hne : S.Nonempty
          · right
            ext x
            rw [Finset.mem_singleton]
            refine ⟨fun _ ↦ hv_uniq x, fun hx ↦ ?_⟩
            rcases hne with ⟨y, hy⟩
            rwa [hx, ← hv_uniq y]
          · left
            exact Finset.not_nonempty_iff_eq_empty.mp hne
        · rintro (rfl | rfl)
          · simp [SimpleGraph.isIndepSet_iff]
          · simp [SimpleGraph.isIndepSet_iff]
      rw [hset, Finset.card_pair]
      intro hEq
      exact Finset.ne_empty_of_mem (Finset.mem_singleton_self v) hEq.symm
    simpa [Nat.fib_add_two] using hcard
  | more k ih₀ ih₁ =>
    let pLast := colVert (k + 2) 1 1 (by omega) le_rfl le_rfl
    have hsplit :
        ((kingIndepSets (k + 2) 1).filter fun S ↦ pLast ∈ S).card +
          ((kingIndepSets (k + 2) 1).filter fun S ↦ pLast ∉ S).card =
        (kingIndepSets (k + 2) 1).card :=
      Finset.card_filter_add_card_filter_not (fun S ↦ pLast ∈ S)
    have h1 := kingIndepSets_two_right_at_row k 1 (by omega) pLast rfl
    have h2 : ((kingIndepSets (k + 2) 1).filter fun S ↦ pLast ∉ S).card =
        kingIndepCount (k + 1) 1 := by
      simpa only [pLast, show k + 1 + 1 = k + 2 from rfl] using
        kingIndepSets_one_right_empty_last (k + 1)
    rw [← kingIndepCount_def] at hsplit
    rw [h1, h2] at hsplit
    rw [← hsplit, ih₀, ih₁]
    rw [show k + 2 + 2 = (k + 2) + 2 by omega, Nat.fib_add_two (n := k + 2), add_comm]

/-- Exact Fibonacci formula for a `1 × n` king graph: `N_{1 × n} = Nat.fib (n + 2)`. -/
theorem kingIndepCount_one_left (n : ℕ) :
    kingIndepCount 1 n = Nat.fib (n + 2) := by
  rw [kingIndepCount_comm, kingIndepCount_one_right]

private lemma lastCol_two_right_cases (m : ℕ)
    {p1 p2 : Combinatorics.Chessboard.rectBoard (m + 2) 2}
    (hp1 : p1.1 = (((m + 2 : ℕ) : ℤ), (1 : ℤ)))
    (hp2 : p2.1 = (((m + 2 : ℕ) : ℤ), (2 : ℤ)))
    {S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) 2)}
    (hS : S ∈ kingIndepSets (m + 2) 2) :
    ¬ (p1 ∈ S ∧ p2 ∈ S) := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hS
  rintro ⟨h1, h2⟩
  have hne : p1 ≠ p2 := fun hEq ↦ by
    have h := congrArg (fun z : Combinatorics.Chessboard.rectBoard (m + 2) 2 ↦ z.1.2) hEq
    rw [hp1, hp2] at h
    omega
  have hsep := hS p1 h1 p2 h2 hne
  rw [hp1, hp2] at hsep
  rcases hsep with h | h <;> rcases lt_abs.mp h with hlt | hlt <;> omega

private lemma kingIndepSets_two_right_empty_last (m : ℕ)
    (p1 p2 : Combinatorics.Chessboard.rectBoard (m + 2) 2)
    (hp1 : p1.1 = (((m + 2 : ℕ) : ℤ), (1 : ℤ)))
    (hp2 : p2.1 = (((m + 2 : ℕ) : ℤ), (2 : ℤ))) :
    ((kingIndepSets (m + 2) 2).filter fun S ↦ p1 ∉ S ∧ p2 ∉ S).card =
      kingIndepCount (m + 1) 2 := by
  rw [kingIndepCount_def]
  have hmle : m + 1 ≤ m + 2 := Nat.le_succ (m + 1)
  refine Finset.card_bij (fun S _ ↦ colSubsetLe hmle 2 S) ?_ ?_ ?_
  · intro S hS
    exact isIndepSet_colSubsetLe hmle (Finset.mem_filter.mp hS).1
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_filter] at hS₁ hS₂
    ext x
    have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    by_cases hxLast : x.1.1 = ((m + 2 : ℕ) : ℤ)
    · have hy : x.1.2 = 1 ∨ x.1.2 = 2 := by omega
      rcases hy with hy1 | hy2
      · have hxeq : x = p1 := Subtype.ext ((Prod.ext hxLast hy1).trans hp1.symm)
        rw [hxeq]
        exact iff_of_false hS₁.2.1 hS₂.2.1
      · have hxeq : x = p2 := Subtype.ext ((Prod.ext hxLast hy2).trans hp2.symm)
        rw [hxeq]
        exact iff_of_false hS₁.2.2 hS₂.2.2
    · let u : Combinatorics.Chessboard.rectBoard (m + 1) 2 :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩⟩
      have hu₁ : u ∈ colSubsetLe hmle 2 S₁ ↔ x ∈ S₁ := by rw [mem_colSubsetLe_iff]; rfl
      have hu₂ : u ∈ colSubsetLe hmle 2 S₂ ↔ x ∈ S₂ := by rw [mem_colSubsetLe_iff]; rfl
      rw [← hu₁, ← hu₂, hEq]
  · intro T hT
    rw [mem_kingIndepSets_iff] at hT
    refine ⟨T.map (liftBoardLe hmle 2), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩,
      colSubsetLe_map_lift hmle T⟩
    · rw [mem_kingIndepSets_iff]; exact (isIndepSet_liftBoardLe_iff hmle).mpr hT
    · rw [Finset.mem_map]
      rintro ⟨u, _, huEq⟩
      exact colVert_ne_lift hmle (by rw [hp1]; omega) u huEq
    · rw [Finset.mem_map]
      rintro ⟨u, _, huEq⟩
      exact colVert_ne_lift hmle (by rw [hp2]; omega) u huEq

private lemma filter_three_card {β : Type*} [DecidableEq β]
    (U : Finset (Finset β)) (p1 p2 : β)
    (hnot : ∀ S ∈ U, ¬ (p1 ∈ S ∧ p2 ∈ S)) :
    U.card = (U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S).card +
      ((U.filter fun S ↦ p1 ∈ S).card + (U.filter fun S ↦ p2 ∈ S).card) := by
  have hdisj01 : Disjoint (U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S) (U.filter fun S ↦ p1 ∈ S) :=
    Finset.disjoint_left.mpr fun S h0 h1 ↦
      (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h1).2
  have hdisj02 : Disjoint (U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S) (U.filter fun S ↦ p2 ∈ S) :=
    Finset.disjoint_left.mpr fun S h0 h2 ↦
      (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h2).2
  have hdisj12 : Disjoint (U.filter fun S ↦ p1 ∈ S) (U.filter fun S ↦ p2 ∈ S) :=
    Finset.disjoint_left.mpr fun S h1 h2 ↦
      hnot S (Finset.mem_filter.mp h1).1
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hunion : (U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S) ∪
      ((U.filter fun S ↦ p1 ∈ S) ∪ (U.filter fun S ↦ p2 ∈ S)) = U := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h | h) <;> exact h.1
    · intro hS
      by_cases h1 : p1 ∈ S
      · exact Or.inr (Or.inl ⟨hS, h1⟩)
      · by_cases h2 : p2 ∈ S
        · exact Or.inr (Or.inr ⟨hS, h2⟩)
        · exact Or.inl ⟨hS, h1, h2⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
    Finset.card_union_of_disjoint hdisj12]

/-- Second-order linear recurrence for `m × 2` king graphs:
`N_{(m+2) × 2} = N_{(m+1) × 2} + 2 * N_{m × 2}`. -/
theorem kingIndepCount_two_right_rec (m : ℕ) :
    kingIndepCount (m + 2) 2 = kingIndepCount (m + 1) 2 + 2 * kingIndepCount m 2 := by
  let p1 := colVert (m + 2) 2 1 (by omega) (by omega) (by omega)
  let p2 := colVert (m + 2) 2 2 (by omega) (by omega) (by omega)
  have hcard := filter_three_card (kingIndepSets (m + 2) 2) p1 p2
    fun S hS ↦ lastCol_two_right_cases m rfl rfl hS
  rw [← kingIndepCount_def,
    kingIndepSets_two_right_empty_last m p1 p2 rfl rfl,
    kingIndepSets_two_right_at_row m 2 (by omega) p1 rfl,
    kingIndepSets_two_right_at_row m 2 (by omega) p2 rfl] at hcard
  rw [hcard]
  ring

private lemma kingIndepCount_one_two_val : kingIndepCount 1 2 = 3 := by
  rw [kingIndepCount_one_left]
  decide

/-- Closed-form formula for `m × 2` king graphs:
`3 * N_{m × 2} = 2^{m + 2} + (-1)^{m + 1}`. -/
theorem three_mul_kingIndepCount_two_right (m : ℕ) :
    (3 : ℤ) * (kingIndepCount m 2 : ℤ) = 2 ^ (m + 2) + (-1 : ℤ) ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [kingIndepCount_zero_left]
    norm_num
  | one =>
    rw [kingIndepCount_one_two_val]
    norm_num
  | more k ih₀ ih₁ =>
    have hrec := kingIndepCount_two_right_rec k
    have hz : ((kingIndepCount (k + 2) 2 : ℕ) : ℤ) =
        (kingIndepCount (k + 1) 2 : ℤ) + 2 * (kingIndepCount k 2 : ℤ) := by
      exact_mod_cast hrec
    calc
      (3 : ℤ) * (kingIndepCount (k + 2) 2 : ℤ)
          = (3 : ℤ) * (kingIndepCount (k + 1) 2 : ℤ) +
              2 * ((3 : ℤ) * (kingIndepCount k 2 : ℤ)) := by
            rw [hz]; ring
      _ = (2 ^ (k + 1 + 2) + (-1 : ℤ) ^ (k + 1 + 1)) +
              2 * (2 ^ (k + 2) + (-1 : ℤ) ^ (k + 1)) := by
            rw [ih₁, ih₀]
      _ = 2 ^ (k + 2 + 2) + (-1 : ℤ) ^ (k + 2 + 1) := by
            ring

/-- Exact table validation for `m = 39`, `n = 1`: `N_{39 × 1} = 165580141`. -/
theorem kingIndepCount_39_1 : kingIndepCount 39 1 = 165580141 := by
  rw [kingIndepCount_one_right]
  have hfib : Nat.fib 41 = 165580141 := by
    rw [Nat.fib_eq_fastFib]
    rfl
  exact hfib

/-- Exact table validation for `m = 39`, `n = 2`: `N_{39 × 2} = 733007751851`. -/
theorem kingIndepCount_39_2 : kingIndepCount 39 2 = 733007751851 := by
  have h := three_mul_kingIndepCount_two_right 39
  omega

end NarrowStrips

end Papers.arxiv_2505_12776
