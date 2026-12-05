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

public import Papers.arxiv_2505_12776.WangTiles
public import Papers.arxiv_2505_12776.WeightedTile

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Primed-State Threading and Black-King Extraction for Weighted Wang Tilings

Auxiliary projection, promotion, row-major indexing, and unique black-king extraction results
for valid weighted Wang tilings (`arXiv:2505.12776v2`, Section 4.1).

## Main declarations

- `Papers.arxiv_2505_12776.weightedLabelIsPrimed`,
  `Papers.arxiv_2505_12776.toWangTile`,
  `Papers.arxiv_2505_12776.promoteTopLeft`,
  `Papers.arxiv_2505_12776.promotePrimed`,
  `Papers.arxiv_2505_12776.promoteUnprimed`,
  `Papers.arxiv_2505_12776.blackKingTile`:
  forgetting and promoting between `WangTile` and `WeightedWangTile`.
- `Papers.arxiv_2505_12776.not_exists_unthreaded_weightedWangTiling`:
  impossibility of rectangular weighted Wang tilings without row-end `'`-state threading.
- `Papers.arxiv_2505_12776.rowMajorIndex`,
  `Papers.arxiv_2505_12776.indepSetOfWeightedGrid`,
  `Papers.arxiv_2505_12776.blackVertexOfGrid`,
  `Papers.arxiv_2505_12776.blackVertexOfGrid_spec`:
  row-major index, underlying independent set, and unique black-king vertex extraction with exact
  prefix-priming characterization.

## Source correspondence

- Section 4.1 (`O4_til.tex`): row-major `'`-state propagation from `\mathcal{U}_{00}` to the unique
  black king in `\mathcal{U}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Tile Projections and Promotions -/

section WeightedTileMaps

/-- Returns `true` iff a weighted Wang label carries a `'`-tag (`♯'` or `1'`). -/
def weightedLabelIsPrimed : WeightedWangLabel → Bool
  | .sharp => false
  | .one => false
  | .sharpPrime => true
  | .onePrime => true

/-- Forgets the `'`-tag on a weighted Wang label. -/
def toWangLabel : WeightedWangLabel → WangEdgeLabel
  | .sharp => .sharp
  | .one => .one
  | .sharpPrime => .sharp
  | .onePrime => .one

/-- Forgets `'`-tags and king color on a `WeightedWangTile`, yielding the underlying `WangTile`. -/
def toWangTile (t : WeightedWangTile) : WangTile :=
  ⟨toWangLabel t.left, toWangLabel t.top, toWangLabel t.bottom, toWangLabel t.right,
    t.kingMark != .none⟩

/-- Attaches a `'`-tag to a basic `WangEdgeLabel`. -/
def primeLabel : WangEdgeLabel → WeightedWangLabel
  | .sharp => .sharpPrime
  | .one => .onePrime

/-- Embeds a basic `WangEdgeLabel` as an unprimed `WeightedWangLabel`. -/
def unprimeLabel : WangEdgeLabel → WeightedWangLabel
  | .sharp => .sharp
  | .one => .one

/-- Promotes a top-left boundary `WangTile` to `weightedTopLeftTileSet`. -/
def promoteTopLeft (w : WangTile) : WeightedWangTile :=
  ⟨.sharp, .sharp, .sharp, primeLabel w.right, .none⟩

/-- Promotes a `WangTile` strictly preceding the black king in row-major order to a primed
tile in `weightedTileSet`. -/
def promotePrimed (w : WangTile) : WeightedWangTile :=
  ⟨primeLabel w.left, unprimeLabel w.top, unprimeLabel w.bottom, primeLabel w.right,
    if w.hasKing then .white else .none⟩

/-- Promotes a `WangTile` strictly following the black king in row-major order to an unprimed
tile in `weightedTileSet`. -/
def promoteUnprimed (w : WangTile) : WeightedWangTile :=
  ⟨unprimeLabel w.left, unprimeLabel w.top, unprimeLabel w.bottom, unprimeLabel w.right,
    if w.hasKing then .white else .none⟩

/-- The unique black-king tile `(1', 1, ♯, ♯, black)` removing the `'`-tag. -/
def blackKingTile : WeightedWangTile :=
  ⟨.onePrime, .one, .sharp, .sharp, .black⟩

/-- A tile produced by `promoteTopLeft` carries no king marker. -/
@[simp, grind =]
lemma promoteTopLeft_kingMark (w : WangTile) : (promoteTopLeft w).kingMark = .none := rfl

/-- A tile produced by `promotePrimed` never carries `.black`. -/
@[simp, grind =]
lemma promotePrimed_kingMark (w : WangTile) :
    (promotePrimed w).kingMark = if w.hasKing then .white else .none := rfl

/-- A tile produced by `promoteUnprimed` never carries `.black`. -/
@[simp, grind =]
lemma promoteUnprimed_kingMark (w : WangTile) :
    (promoteUnprimed w).kingMark = if w.hasKing then .white else .none := rfl

/-- Forgetting tags sends `weightedTopLeftTileSet` into `kingWangTileSet`. -/
lemma toWangTile_mem_kingWangTileSet_of_topLeft {t : WeightedWangTile}
    (ht : t ∈ weightedTopLeftTileSet) : toWangTile t ∈ kingWangTileSet := by
  rw [mem_weightedTopLeftTileSet_iff] at ht
  rcases ht with rfl | rfl <;> decide

/-- Forgetting tags sends `weightedTileSet` into `kingWangTileSet`. -/
lemma toWangTile_mem_kingWangTileSet_of_tileSet {t : WeightedWangTile}
    (ht : t ∈ weightedTileSet) : toWangTile t ∈ kingWangTileSet := by
  rw [mem_weightedTileSet_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `promoteTopLeft` maps left-boundary tiles of `kingWangTileSet` into
`weightedTopLeftTileSet`. -/
lemma promoteTopLeft_mem {w : WangTile} (hw : w ∈ kingWangTileSet)
    (hl : w.left = .sharp) :
    promoteTopLeft w ∈ weightedTopLeftTileSet := by
  rw [mem_kingWangTileSet_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · decide
  · decide

/-- `promotePrimed` maps `kingWangTileSet` into `weightedTileSet`. -/
lemma promotePrimed_mem {w : WangTile} (hw : w ∈ kingWangTileSet) :
    promotePrimed w ∈ weightedTileSet := by
  rw [mem_kingWangTileSet_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-- `promoteUnprimed` maps `kingWangTileSet` into `weightedTileSet`. -/
lemma promoteUnprimed_mem {w : WangTile} (hw : w ∈ kingWangTileSet) :
    promoteUnprimed w ∈ weightedTileSet := by
  rw [mem_kingWangTileSet_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-- `blackKingTile` belongs to `weightedTileSet`. -/
lemma blackKingTile_mem : blackKingTile ∈ weightedTileSet := by decide

/-- `toWangTile` is a left inverse to `promoteTopLeft` on left-boundary tiles. -/
lemma toWangTile_promoteTopLeft {w : WangTile} (hw : w ∈ kingWangTileSet)
    (hl : w.left = .sharp) :
    toWangTile (promoteTopLeft w) = w := by
  rw [mem_kingWangTileSet_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact absurd hl (by decide)
  · exact absurd hl (by decide)
  · rfl
  · rfl

/-- `toWangTile` is a left inverse to `promotePrimed` on `kingWangTileSet`. -/
lemma toWangTile_promotePrimed {w : WangTile} (hw : w ∈ kingWangTileSet) :
    toWangTile (promotePrimed w) = w := by
  rw [mem_kingWangTileSet_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-- `toWangTile` is a left inverse to `promoteUnprimed` on `kingWangTileSet`. -/
lemma toWangTile_promoteUnprimed {w : WangTile} (hw : w ∈ kingWangTileSet) :
    toWangTile (promoteUnprimed w) = w := by
  rw [mem_kingWangTileSet_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-- `toWangTile blackKingTile` equals `wangKingTile`. -/
lemma toWangTile_blackKingTile : toWangTile blackKingTile = wangKingTile := by decide

/-- Tiles in `weightedTopLeftTileSet` are uniquely determined by their `toWangTile` image. -/
lemma eq_of_mem_topLeft_toWangTile {t₁ t₂ : WeightedWangTile}
    (h₁ : t₁ ∈ weightedTopLeftTileSet) (h₂ : t₂ ∈ weightedTopLeftTileSet)
    (hw : toWangTile t₁ = toWangTile t₂) : t₁ = t₂ := by
  rw [mem_weightedTopLeftTileSet_iff] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · rfl

/-- Tiles in `weightedTileSet` are uniquely determined by left-edge priming, black-king status,
and `toWangTile` image. -/
lemma eq_of_mem_tileSet_inv {t₁ t₂ : WeightedWangTile}
    (h₁ : t₁ ∈ weightedTileSet) (h₂ : t₂ ∈ weightedTileSet)
    (hl : weightedLabelIsPrimed t₁.left = weightedLabelIsPrimed t₂.left)
    (hb : (t₁.kingMark = .black) ↔ (t₂.kingMark = .black))
    (hw : toWangTile t₁ = toWangTile t₂) : t₁ = t₂ := by
  rw [mem_weightedTileSet_iff] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd hl (by decide)
    | exact absurd hw (by decide)
    | (exfalso; have := hb.mp rfl; revert this; decide)
    | (exfalso; have := hb.mpr rfl; revert this; decide)

end WeightedTileMaps

/-! ### Impossibility of Unthreaded Rectangular Weighted Tilings -/

/-- Impossibility of unthreaded rectangular weighted Wang tilings: replacing the row-major
`'`-threading across row ends with `.right = .sharp` on every row admits no tiling from
`(weightedTopLeftTileSet, weightedTileSet)`. -/
theorem not_exists_unthreaded_weightedWangTiling (m n : ℕ) :
    ¬ ∃ grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile,
      grid 0 0 ∈ weightedTopLeftTileSet ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (i, j) ≠ (0, 0) → grid i j ∈ weightedTileSet) ∧
      (∀ i : Fin (m + 1), (grid i 0).top = .sharp) ∧
      (∀ i : Fin (m + 1), (grid i (Fin.last n)).bottom = .sharp) ∧
      (∀ j : Fin (n + 1), (grid (Fin.last m) j).right = .sharp) ∧
      (∀ (i : Fin m) (j : Fin (n + 1)), (grid i.castSucc j).right = (grid i.succ j).left) ∧
      (∀ (i : Fin (m + 1)) (j : Fin n), (grid i j.castSucc).bottom = (grid i j.succ).top) := by
  rintro ⟨grid, h00, hmem, htop, _, hr, hh, _⟩
  have hrow : ∀ k : ℕ, ∀ hk : k < m + 1,
      weightedLabelIsPrimed (grid ⟨k, hk⟩ 0).right = true := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0]
      rw [mem_weightedTopLeftTileSet_iff] at h00
      rcases h00 with h | h <;> rw [h] <;> rfl
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt_succ hk
      have ih' := ih (Nat.lt_of_succ_lt hk)
      have hjoin := hh ⟨k, hk'⟩ 0
      change (grid ⟨k, Nat.lt_of_succ_lt hk⟩ 0).right = (grid ⟨k + 1, hk⟩ 0).left at hjoin
      have hprimedL : weightedLabelIsPrimed (grid ⟨k + 1, hk⟩ 0).left = true := hjoin ▸ ih'
      have hne : ((⟨k + 1, hk⟩ : Fin (m + 1)), (0 : Fin (n + 1))) ≠ (0, 0) := by
        intro hEq
        have h1 := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.1.1) hEq
        simp at h1
      have hm := hmem ⟨k + 1, hk⟩ 0 hne
      have ht := htop ⟨k + 1, hk⟩
      rw [mem_weightedTileSet_iff] at hm
      rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] at ht hprimedL ⊢ <;>
        first | rfl | (exfalso; revert ht; decide) | (exfalso; revert hprimedL; decide)
  have hm := hrow m (Nat.lt_succ_self m)
  have hrm : (grid ⟨m, Nat.lt_succ_self m⟩ 0).right = .sharp := hr 0
  rw [hrm] at hm
  exact absurd hm (by decide)

/-! ### Row-Major Indexing and Unique Black-King Extraction -/

section RowMajorThreading

/-- Row-major linear index `j * (m + 1) + i` on `Fin (m + 1) × Fin (n + 1)`. -/
def rowMajorIndex {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) : ℕ :=
  j.1 * (m + 1) + i.1

/-- Definitional unfolding of `Papers.arxiv_2505_12776.rowMajorIndex`. -/
theorem rowMajorIndex_def {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rowMajorIndex i j = j.1 * (m + 1) + i.1 := rfl

/-- Strict upper bound `rowMajorIndex i j < (m + 1) * (n + 1)`. -/
lemma rowMajorIndex_lt {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rowMajorIndex i j < (m + 1) * (n + 1) := by
  rw [rowMajorIndex]
  calc
    j.1 * (m + 1) + i.1 < j.1 * (m + 1) + (m + 1) := Nat.add_lt_add_left i.isLt _
    _ = (j.1 + 1) * (m + 1) := by ring
    _ ≤ (n + 1) * (m + 1) := Nat.mul_le_mul_right _ j.isLt
    _ = (m + 1) * (n + 1) := Nat.mul_comm _ _

/-- Injectivity of `rowMajorIndex` on `Fin (m + 1) × Fin (n + 1)`. -/
lemma rowMajorIndex_inj {m n : ℕ} {i₁ i₂ : Fin (m + 1)} {j₁ j₂ : Fin (n + 1)}
    (h : rowMajorIndex i₁ j₁ = rowMajorIndex i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  rw [rowMajorIndex, rowMajorIndex] at h
  have hj : j₁.1 = j₂.1 := by
    have hdiv := congrArg (· / (m + 1)) h
    rwa [Nat.mul_comm j₁.1 (m + 1), Nat.mul_comm j₂.1 (m + 1),
      Nat.mul_add_div (Nat.succ_pos m), Nat.mul_add_div (Nat.succ_pos m),
      Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, add_zero, add_zero] at hdiv
  have hi : i₁.1 = i₂.1 := by
    rw [hj] at h
    exact Nat.add_left_cancel h
  exact ⟨Fin.ext hi, Fin.ext hj⟩

private def cellOfIndex (m n k : ℕ) (hk : k < (m + 1) * (n + 1)) :
    Fin (m + 1) × Fin (n + 1) :=
  (⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩,
   ⟨k / (m + 1), Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hk)⟩)

private lemma rowMajorIndex_cellOfIndex (m n k : ℕ) (hk : k < (m + 1) * (n + 1)) :
    rowMajorIndex (cellOfIndex m n k hk).1 (cellOfIndex m n k hk).2 = k := by
  rw [rowMajorIndex, cellOfIndex]
  dsimp only
  rw [Nat.mul_comm (k / (m + 1)) (m + 1)]
  exact Nat.div_add_mod k (m + 1)

private lemma cellOfIndex_rowMajorIndex {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    cellOfIndex m n (rowMajorIndex i j) (rowMajorIndex_lt i j) = (i, j) := by
  have h := rowMajorIndex_inj
    (rowMajorIndex_cellOfIndex m n (rowMajorIndex i j) (rowMajorIndex_lt i j))
  exact Prod.ext h.1 h.2

private lemma cellOfIndex_zero (m n : ℕ) (h0 : 0 < (m + 1) * (n + 1)) :
    cellOfIndex m n 0 h0 = (0, 0) := by
  ext <;> simp [cellOfIndex]

private lemma cellOfIndex_last (m n : ℕ) (hlast : (m + 1) * (n + 1) - 1 < (m + 1) * (n + 1)) :
    cellOfIndex m n ((m + 1) * (n + 1) - 1) hlast = (Fin.last m, Fin.last n) := by
  have h : rowMajorIndex (Fin.last m) (Fin.last n) = (m + 1) * (n + 1) - 1 := by
    rw [rowMajorIndex, Fin.val_last, Fin.val_last]
    have hm1 : 1 ≤ (m + 1) * (n + 1) := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos m)
      (Nat.succ_pos n))
    zify [hm1]
    ring
  have heq : cellOfIndex m n ((m + 1) * (n + 1) - 1) hlast =
      cellOfIndex m n (rowMajorIndex (Fin.last m) (Fin.last n))
        (rowMajorIndex_lt (Fin.last m) (Fin.last n)) := by
    congr 1; exact h.symm
  exact heq.trans (cellOfIndex_rowMajorIndex (Fin.last m) (Fin.last n))

private lemma grid_left_eq_prev_right {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile}
    (hg : IsValidWeightedWangTiling m n grid) {k : ℕ} (hk : k + 1 < (m + 1) * (n + 1)) :
    (grid (cellOfIndex m n (k + 1) hk).1 (cellOfIndex m n (k + 1) hk).2).left =
      (grid (cellOfIndex m n k (Nat.lt_of_succ_lt hk)).1
        (cellOfIndex m n k (Nat.lt_of_succ_lt hk)).2).right := by
  let c0 := cellOfIndex m n k (Nat.lt_of_succ_lt hk)
  let c1 := cellOfIndex m n (k + 1) hk
  change (grid c1.1 c1.2).left = (grid c0.1 c0.2).right
  by_cases him : c0.1.1 < m
  · have hc1 : c1 = (⟨c0.1.1 + 1, Nat.succ_lt_succ him⟩, c0.2) := by
      have hidx : rowMajorIndex c1.1 c1.2 =
          rowMajorIndex ⟨c0.1.1 + 1, Nat.succ_lt_succ him⟩ c0.2 := by
        rw [rowMajorIndex_cellOfIndex, rowMajorIndex, ← rowMajorIndex_cellOfIndex m n k
          (Nat.lt_of_succ_lt hk), rowMajorIndex]
        dsimp only
        ring
      have h := rowMajorIndex_inj hidx
      exact Prod.ext h.1 h.2
    rw [hc1]
    exact (hg.2.2.1.2 ⟨c0.1.1, him⟩ c0.2).symm
  · have hi_last : c0.1 = Fin.last m := Fin.ext (by
      have := c0.1.isLt
      simp only [Fin.val_last]
      omega)
    have hjn : c0.2.1 < n := by
      by_contra hge
      have hj_last : c0.2.1 = n := by have := c0.2.isLt; omega
      have hk_eq : k = (m + 1) * (n + 1) - 1 := by
        rw [← rowMajorIndex_cellOfIndex m n k (Nat.lt_of_succ_lt hk)]
        change c0.2.1 * (m + 1) + c0.1.1 = (m + 1) * (n + 1) - 1
        have hcol : c0.1.1 = m := by simpa [Fin.val_last] using congrArg Fin.val hi_last
        rw [hcol, hj_last]
        have hm1 : 1 ≤ (m + 1) * (n + 1) :=
          Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n))
        zify [hm1]; ring
      omega
    have hc1 : c1 = (0, ⟨c0.2.1 + 1, Nat.succ_lt_succ hjn⟩) := by
      have hidx : rowMajorIndex c1.1 c1.2 =
          rowMajorIndex (0 : Fin (m + 1)) ⟨c0.2.1 + 1, Nat.succ_lt_succ hjn⟩ := by
        have hk0 : c0.2.1 * (m + 1) + c0.1.1 = k := by
          simpa [rowMajorIndex] using rowMajorIndex_cellOfIndex m n k (Nat.lt_of_succ_lt hk)
        have hcol : c0.1.1 = m := by simpa [Fin.val_last] using congrArg Fin.val hi_last
        rw [rowMajorIndex_cellOfIndex, rowMajorIndex]
        simp only [Fin.val_zero, add_zero]
        rw [← hk0, hcol]
        ring
      have h := rowMajorIndex_inj hidx
      exact Prod.ext h.1 h.2
    rw [hc1, hi_last]
    exact (hg.2.2.2.1 ⟨c0.2.1, hjn⟩).2

private lemma seq_exists_unique_black (f b : ℕ → Bool) (N : ℕ)
    (hf0 : f 0 = true) (hb0 : b 0 = false) (hfN : f N = false)
    (hstep_true : ∀ k < N, b (k + 1) = true → f k = true ∧ f (k + 1) = false)
    (hstep_false : ∀ k < N, b (k + 1) = false → f (k + 1) = f k) :
    ∃ k₀ ≤ N, 0 < k₀ ∧ b k₀ = true ∧
      (∀ k ≤ N, k < k₀ → f k = true ∧ b k = false) ∧
      (∀ k ≤ N, k₀ < k → f k = false ∧ b k = false) := by
  have hstay : ∀ k₁ ≤ N, f k₁ = false → ∀ k₂ ≤ N, k₁ ≤ k₂ →
      f k₂ = false ∧ (k₁ < k₂ → b k₂ = false) := by
    intro k₁ hk₁ hf₁ k₂ hk₂ hle
    induction k₂ with
    | zero =>
      have hk10 : k₁ = 0 := by omega
      subst hk10
      exact ⟨hf₁, fun hlt ↦ by omega⟩
    | succ k₂ ih =>
      by_cases hEq : k₁ = k₂ + 1
      · subst hEq; exact ⟨hf₁, fun hlt ↦ by omega⟩
      · have ih' := ih (Nat.le_of_lt hk₂) (by omega)
        have hbk : b (k₂ + 1) = false := by
          by_contra hbt
          have hb_true : b (k₂ + 1) = true := by cases h : b (k₂ + 1) <;> simp_all
          have hft := (hstep_true k₂ (by omega) hb_true).1
          rw [ih'.1] at hft
          simp at hft
        exact ⟨(hstep_false k₂ (by omega) hbk).trans ih'.1, fun _ ↦ hbk⟩
  have hex : ∃ k ≤ N, b k = true := by
    by_contra hno
    push Not at hno
    have hall : ∀ k ≤ N, f k = true := by
      intro k
      induction k with
      | zero => intro _; exact hf0
      | succ k ih =>
        intro hk
        have hbk : b (k + 1) = false := by
          have := hno (k + 1) hk
          cases h : b (k + 1) <;> simp_all
        exact (hstep_false k (by omega) hbk).trans (ih (Nat.le_of_lt hk))
    have := hall N le_rfl
    rw [hfN] at this
    simp at this
  rcases hex with ⟨k₀, hk₀N, hbk₀⟩
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hz : k₀ = 0 := by omega
    subst hz
    rw [hb0] at hbk₀
    simp at hbk₀
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
  have hstep₀ := hstep_true k' (by omega) hbk₀
  refine ⟨k' + 1, hk₀N, hk₀_pos, hbk₀, ?_, ?_⟩
  · intro k hkN hlt
    have hfk : f k = true := by
      by_contra hnot
      have hff : f k = false := by cases h : f k <;> simp_all
      have := (hstay k hkN hff k' (by omega) (by omega)).1
      rw [hstep₀.1] at this
      simp at this
    have hbk : b k = false := by
      cases k with
      | zero => exact hb0
      | succ k'' =>
        by_contra hnot
        have hbt : b (k'' + 1) = true := by cases h : b (k'' + 1) <;> simp_all
        have := (hstep_true k'' (by omega) hbt).2
        rw [hfk] at this
        simp at this
    exact ⟨hfk, hbk⟩
  · intro k hkN hgt
    have := hstay (k' + 1) hk₀N hstep₀.2 k hkN hgt.le
    exact ⟨this.1, this.2 hgt⟩

private lemma validWeightedTiling_black_spec {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile}
    (hg : IsValidWeightedWangTiling m n grid) :
    ∃ k₀ < (m + 1) * (n + 1), 0 < k₀ ∧
      (∀ hk₀ : k₀ < (m + 1) * (n + 1),
        (grid (cellOfIndex m n k₀ hk₀).1 (cellOfIndex m n k₀ hk₀).2).kingMark = .black) ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        ((grid i j).kingMark = .black ↔ rowMajorIndex i j = k₀)) ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (i, j) ≠ (0, 0) →
        weightedLabelIsPrimed (grid i j).left = decide (rowMajorIndex i j ≤ k₀)) := by
  let N := (m + 1) * (n + 1) - 1
  have hpos : 0 < (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  let f : ℕ → Bool := fun k ↦
    if hk : k < (m + 1) * (n + 1) then
      weightedLabelIsPrimed (grid (cellOfIndex m n k hk).1 (cellOfIndex m n k hk).2).right
    else false
  let b : ℕ → Bool := fun k ↦
    if hk : k < (m + 1) * (n + 1) then
      decide ((grid (cellOfIndex m n k hk).1 (cellOfIndex m n k hk).2).kingMark = .black)
    else false
  have hf0 : f 0 = true := by
    simp only [f, hpos, ↓reduceDIte, cellOfIndex_zero]
    have h00 := hg.1.1
    rw [mem_weightedTopLeftTileSet_iff] at h00
    rcases h00 with h | h <;> rw [h] <;> rfl
  have hb0 : b 0 = false := by
    simp only [b, hpos, ↓reduceDIte, cellOfIndex_zero]
    have h00 := hg.1.1
    rw [mem_weightedTopLeftTileSet_iff] at h00
    rcases h00 with h | h <;> rw [h] <;> rfl
  have hfN : f N = false := by
    have hNlt : N < (m + 1) * (n + 1) := by omega
    simp only [f, hNlt, ↓reduceDIte]
    change weightedLabelIsPrimed (grid (cellOfIndex m n ((m + 1) * (n + 1) - 1) hNlt).1
      (cellOfIndex m n ((m + 1) * (n + 1) - 1) hNlt).2).right = false
    rw [cellOfIndex_last m n hNlt, hg.2.2.2.2]
    rfl
  have hstep_true : ∀ k < N, b (k + 1) = true → f k = true ∧ f (k + 1) = false := by
    intro k hkN hbt
    have hk1 : k + 1 < (m + 1) * (n + 1) := by omega
    have hk0 : k < (m + 1) * (n + 1) := Nat.lt_of_succ_lt hk1
    let c1 := cellOfIndex m n (k + 1) hk1
    simp only [b, hk1, ↓reduceDIte, decide_eq_true_eq] at hbt
    change (grid c1.1 c1.2).kingMark = .black at hbt
    have hne : c1 ≠ (0, 0) := by
      intro hEq
      have hidx := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ rowMajorIndex p.1 p.2) hEq
      dsimp only [c1] at hidx
      rw [rowMajorIndex_cellOfIndex, rowMajorIndex] at hidx
      simp at hidx
    have hm := hg.1.2 c1.1 c1.2 hne
    have hleft := grid_left_eq_prev_right hg hk1
    change (grid c1.1 c1.2).left =
      (grid (cellOfIndex m n k hk0).1 (cellOfIndex m n k hk0).2).right at hleft
    simp only [f, hk0, hk1, ↓reduceDIte]
    change weightedLabelIsPrimed
        (grid (cellOfIndex m n k hk0).1 (cellOfIndex m n k hk0).2).right = true ∧
      weightedLabelIsPrimed (grid c1.1 c1.2).right = false
    rw [← hleft]
    rw [mem_weightedTileSet_iff] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] at hbt ⊢ <;>
      first | exact ⟨rfl, rfl⟩ | (exfalso; revert hbt; decide)
  have hstep_false : ∀ k < N, b (k + 1) = false → f (k + 1) = f k := by
    intro k hkN hbf
    have hk1 : k + 1 < (m + 1) * (n + 1) := by omega
    have hk0 : k < (m + 1) * (n + 1) := Nat.lt_of_succ_lt hk1
    let c1 := cellOfIndex m n (k + 1) hk1
    simp only [b, hk1, ↓reduceDIte, decide_eq_false_iff_not] at hbf
    change (grid c1.1 c1.2).kingMark ≠ .black at hbf
    have hne : c1 ≠ (0, 0) := by
      intro hEq
      have hidx := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ rowMajorIndex p.1 p.2) hEq
      dsimp only [c1] at hidx
      rw [rowMajorIndex_cellOfIndex, rowMajorIndex] at hidx
      simp at hidx
    have hm := hg.1.2 c1.1 c1.2 hne
    have hleft := grid_left_eq_prev_right hg hk1
    change (grid c1.1 c1.2).left =
      (grid (cellOfIndex m n k hk0).1 (cellOfIndex m n k hk0).2).right at hleft
    simp only [f, hk0, hk1, ↓reduceDIte]
    change weightedLabelIsPrimed (grid c1.1 c1.2).right =
      weightedLabelIsPrimed (grid (cellOfIndex m n k hk0).1 (cellOfIndex m n k hk0).2).right
    rw [← hleft]
    rw [mem_weightedTileSet_iff] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] at hbf ⊢ <;>
      first | rfl | (exfalso; exact hbf rfl)
  obtain ⟨k₀, hk₀N, hk₀_pos, hbk₀, hlt, hgt⟩ :=
    seq_exists_unique_black f b N hf0 hb0 hfN hstep_true hstep_false
  have hk₀_lt : k₀ < (m + 1) * (n + 1) := by omega
  simp only [b, hk₀_lt, ↓reduceDIte, decide_eq_true_eq] at hbk₀
  refine ⟨k₀, hk₀_lt, hk₀_pos, fun _ ↦ hbk₀, ?_, ?_⟩
  · intro i j
    have hij_lt := rowMajorIndex_lt i j
    have hijN : rowMajorIndex i j ≤ N := by
      have : rowMajorIndex i j < (m + 1) * (n + 1) := hij_lt
      dsimp [N]; omega
    constructor
    · intro hblk
      rcases lt_trichotomy (rowMajorIndex i j) k₀ with h1 | h2 | h3
      · have hb_false := (hlt (rowMajorIndex i j) hijN h1).2
        simp only [b, hij_lt, ↓reduceDIte, cellOfIndex_rowMajorIndex,
          decide_eq_false_iff_not] at hb_false
        exact absurd hblk hb_false
      · exact h2
      · have hb_false := (hgt (rowMajorIndex i j) hijN h3).2
        simp only [b, hij_lt, ↓reduceDIte, cellOfIndex_rowMajorIndex,
          decide_eq_false_iff_not] at hb_false
        exact absurd hblk hb_false
    · intro hEq
      have hc : cellOfIndex m n k₀ hk₀_lt = (i, j) := by
        rw [← cellOfIndex_rowMajorIndex i j]
        congr 1; exact hEq.symm
      have hi : (cellOfIndex m n k₀ hk₀_lt).1 = i := congrArg Prod.fst hc
      have hj : (cellOfIndex m n k₀ hk₀_lt).2 = j := congrArg Prod.snd hc
      rw [← hi, ← hj]; exact hbk₀
  · intro i j hij_ne
    have hij_pos : 0 < rowMajorIndex i j := by
      by_contra h0
      have hz : rowMajorIndex i j = 0 := by omega
      have h00 := rowMajorIndex_inj (i₂ := 0) (j₂ := 0) (by simpa [rowMajorIndex] using hz)
      exact hij_ne (Prod.ext h00.1 h00.2)
    obtain ⟨k, hkEq⟩ := Nat.exists_eq_succ_of_ne_zero hij_pos.ne'
    rw [Nat.succ_eq_add_one] at hkEq
    have hk_lt : k + 1 < (m + 1) * (n + 1) := by rw [← hkEq]; exact rowMajorIndex_lt i j
    have hleft := grid_left_eq_prev_right hg hk_lt
    have hc1 : cellOfIndex m n (k + 1) hk_lt = (i, j) := by
      rw [← cellOfIndex_rowMajorIndex i j]
      congr 1; exact hkEq.symm
    have hi : (cellOfIndex m n (k + 1) hk_lt).1 = i := congrArg Prod.fst hc1
    have hj : (cellOfIndex m n (k + 1) hk_lt).2 = j := congrArg Prod.snd hc1
    rw [hi, hj] at hleft
    rw [hleft]
    have hf_eq : weightedLabelIsPrimed (grid (cellOfIndex m n k (Nat.lt_of_succ_lt hk_lt)).1
        (cellOfIndex m n k (Nat.lt_of_succ_lt hk_lt)).2).right = f k := by
      simp only [f, Nat.lt_of_succ_lt hk_lt, ↓reduceDIte]
    rw [hf_eq, hkEq]
    have hkN : k ≤ N := by dsimp [N]; omega
    by_cases hlt' : k < k₀
    · rw [(hlt k hkN hlt').1]
      simp [show k + 1 ≤ k₀ from hlt']
    · have hnot : ¬ k + 1 ≤ k₀ := by omega
      have hlt_false : decide (k + 1 ≤ k₀) = false := decide_eq_false hnot
      rw [hlt_false]
      by_cases hk_eq : k = k₀
      · rw [hk_eq]
        have hb_eq : b (k₀ - 1 + 1) = true := by
          rw [show k₀ - 1 + 1 = k₀ from by omega]
          simp only [b, hk₀_lt, ↓reduceDIte, decide_eq_true_eq]
          exact hbk₀
        have hstep₀ := (hstep_true (k₀ - 1) (by omega) hb_eq).2
        rwa [show k₀ - 1 + 1 = k₀ from by omega] at hstep₀
      · have hgt' : k₀ < k := by omega
        exact (hgt k hkN hgt').1

/-- Forgetting tags sends every valid weighted Wang tiling to a valid basic Wang tiling. -/
lemma toWangTile_grid_valid {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile}
    (hg : IsValidWeightedWangTiling m n grid) :
    IsValidWangTiling m n (fun i j ↦ toWangTile (grid i j)) := by
  rw [isValidWangTiling_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : (i, j) = (0, 0)
    · have hi : i = 0 := congrArg Prod.fst hij
      have hj : j = 0 := congrArg Prod.snd hij
      subst hi; subst hj
      exact toWangTile_mem_kingWangTileSet_of_topLeft hg.1.1
    · exact toWangTile_mem_kingWangTileSet_of_tileSet (hg.1.2 i j hij)
  · intro j
    cases j using Fin.cases with
    | zero =>
      dsimp only [toWangTile]
      rw [hg.2.2.1.1]
      rfl
    | succ j' =>
      dsimp only [toWangTile]
      rw [(hg.2.2.2.1 j').2]
      rcases (hg.2.2.2.1 j').1 with h | h <;> rw [h] <;> rfl
  · intro j
    cases j using Fin.lastCases with
    | last =>
      dsimp only [toWangTile]
      rw [hg.2.2.2.2]
      rfl
    | cast j' =>
      dsimp only [toWangTile]
      rcases (hg.2.2.2.1 j').1 with h | h <;> rw [h] <;> rfl
  · intro i
    dsimp only [toWangTile]
    rw [hg.2.1.1 i]
    rfl
  · intro i
    dsimp only [toWangTile]
    rw [hg.2.1.2.1 i]
    rfl
  · intro i j
    dsimp only [toWangTile]
    rw [hg.2.2.1.2 i j]
  · intro i j
    dsimp only [toWangTile]
    rw [hg.2.1.2.2 i j]

/-- Underlying king set on `rectBoard m n` extracted from a weighted Wang grid. -/
def indepSetOfWeightedGrid {m n : ℕ}
    (grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile) :
    Finset (Combinatorics.Chessboard.rectBoard m n) :=
  Finset.univ.filter fun u ↦
    (grid
      ⟨u.1.1.toNat, by have h := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩
      ⟨u.1.2.toNat, by have h := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩).kingMark
      != .none

/-- `indepSetOfWeightedGrid` agrees with `indepSetOfWangGrid` of the untagged projection. -/
lemma indepSetOfWeightedGrid_eq {m n : ℕ}
    (grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile) :
    indepSetOfWeightedGrid grid = indepSetOfWangGrid (fun i j ↦ toWangTile (grid i j)) := by
  ext u
  rw [indepSetOfWeightedGrid, Finset.mem_filter, mem_indepSetOfWangGrid_iff]
  simp only [Finset.mem_univ, true_and, toWangTile]

private lemma exists_black_vertex {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile}
    (hg : IsValidWeightedWangTiling m n grid) :
    ∃ v : Combinatorics.Chessboard.rectBoard m n,
      let ib : Fin (m + 1) :=
        ⟨v.1.1.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
      let jb : Fin (n + 1) :=
        ⟨v.1.2.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
      (grid ib jb).kingMark = .black ∧
        (∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
          ((grid i j).kingMark = .black ↔ rowMajorIndex i j = rowMajorIndex ib jb)) ∧
        (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (i, j) ≠ (0, 0) →
          weightedLabelIsPrimed (grid i j).left =
            decide (rowMajorIndex i j ≤ rowMajorIndex ib jb)) := by
  obtain ⟨k₀, hk₀, hk₀_pos, hmark, huniq, hprim⟩ := validWeightedTiling_black_spec hg
  let ib := (cellOfIndex m n k₀ hk₀).1
  let jb := (cellOfIndex m n k₀ hk₀).2
  have hmark' := hmark hk₀
  change (grid ib jb).kingMark = .black at hmark'
  have hblk : grid ib jb = blackKingTile := by
    have hm := hg.1.2 ib jb (fun hEq ↦ by
      have h0 := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ rowMajorIndex p.1 p.2) hEq
      change rowMajorIndex ib jb = rowMajorIndex 0 0 at h0
      rw [rowMajorIndex_cellOfIndex, rowMajorIndex] at h0
      simp only [Fin.val_zero, zero_mul, add_zero] at h0
      exact hk₀_pos.ne' h0)
    rw [mem_weightedTileSet_iff] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] at hmark' ⊢ <;>
      first | rfl | (exfalso; revert hmark'; decide)
  have hib : 1 ≤ ib.1 := by
    by_contra h0
    have hi0 : ib = 0 := Fin.ext (by change ib.1 = 0; omega)
    cases hjb : jb using Fin.cases with
    | zero =>
      have h00 := hg.1.1
      rw [← hi0, ← hjb, hblk] at h00
      exact absurd h00 (by decide)
    | succ j' =>
      have hthread := (hg.2.2.2.1 j').2
      have hL : (grid 0 j'.succ).left = .onePrime := by
        rw [← hi0, ← hjb, hblk]; rfl
      rw [hL] at hthread
      rcases (hg.2.2.2.1 j').1 with hr | hr <;> rw [hr] at hthread <;>
        exact absurd hthread (by decide)
  have hjb : 1 ≤ jb.1 := by
    by_contra h0
    have hj0 : jb = 0 := Fin.ext (by change jb.1 = 0; omega)
    have ht := hg.2.1.1 ib
    rw [← hj0, hblk] at ht
    exact absurd ht (by decide)
  refine ⟨⟨(ib.1, jb.1), Combinatorics.Chessboard.mem_rectBoard_iff.mpr
    ⟨by omega, by have := ib.isLt; omega, by omega, by have := jb.isLt; omega⟩⟩, ?_⟩
  have hib_eq : (⟨((ib.1 : ℤ)).toNat, by have := ib.isLt; omega⟩ : Fin (m + 1)) = ib :=
    Fin.ext (by simp)
  have hjb_eq : (⟨((jb.1 : ℤ)).toNat, by have := jb.isLt; omega⟩ : Fin (n + 1)) = jb :=
    Fin.ext (by simp)
  have hrow : rowMajorIndex ib jb = k₀ := rowMajorIndex_cellOfIndex m n k₀ hk₀
  dsimp only
  rw [hib_eq, hjb_eq, hrow]
  exact ⟨hmark', huniq, hprim⟩

end RowMajorThreading

end Papers.arxiv_2505_12776

end

public section

namespace Papers.arxiv_2505_12776

/-- Extracts the distinguished black-king vertex from a valid weighted Wang tiling. -/
noncomputable def blackVertexOfGrid {m n : ℕ}
    (grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile)
    (hg : IsValidWeightedWangTiling m n grid) :
    Combinatorics.Chessboard.rectBoard m n :=
  Classical.choose (exists_black_vertex hg)

/-- Uniqueness and row-major prefix-priming specification for `blackVertexOfGrid`. -/
lemma blackVertexOfGrid_spec {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile}
    (hg : IsValidWeightedWangTiling m n grid) :
    let v := blackVertexOfGrid grid hg
    let ib : Fin (m + 1) :=
      ⟨v.1.1.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
    let jb : Fin (n + 1) :=
      ⟨v.1.2.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
    (grid ib jb).kingMark = .black ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        ((grid i j).kingMark = .black ↔ rowMajorIndex i j = rowMajorIndex ib jb)) ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (i, j) ≠ (0, 0) →
        weightedLabelIsPrimed (grid i j).left =
          decide (rowMajorIndex i j ≤ rowMajorIndex ib jb)) :=
  Classical.choose_spec (exists_black_vertex hg)

/-- The distinguished black-king vertex lies in `indepSetOfWeightedGrid grid`. -/
lemma blackVertexOfGrid_mem {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile}
    (hg : IsValidWeightedWangTiling m n grid) :
    blackVertexOfGrid grid hg ∈ indepSetOfWeightedGrid grid := by
  rw [indepSetOfWeightedGrid_eq, mem_indepSetOfWangGrid_iff]
  dsimp only [toWangTile]
  rw [(blackVertexOfGrid_spec hg).1]
  rfl

end Papers.arxiv_2505_12776

end
