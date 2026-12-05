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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2505_12776.KingTiling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wang Tile Reduction, Horizontal Tile Merging, and Transfer-Matrix Contraction

Formalization of Section 2.1 of Kai Liang,
*Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`).

## Main declarations

- `Papers.arxiv_2505_12776.WangEdgeLabel`, `WangTile`, `kingWangTileSet`: the four basic tiles
  over `{♯, 1}` realizing empty cells and `2 × 2` king blocks, with unique `2 × 2` assembly.
- `Papers.arxiv_2505_12776.IsValidWangTiling`, `wangTilings`, `wangTilingCount`,
  `wangTilingEquivIndepSet`, `wangTilingCount_eq_kingIndepCount`: valid `(m + 1) × (n + 1)` Wang
  tilings and their king-count-preserving bijection with independent sets of `rectBoard m n`.
- `Papers.arxiv_2505_12776.mergedWangTiles`, `mergedLeftWangTiles`: horizontally merged tiles of
  width `l` with cardinalities `2^{l + 1}` and `2^l`, plus explicit width-2 verification.
- `Papers.arxiv_2505_12776.vertAlphabet`, `vertAlphabetLeft`, `card_vertAlphabet`,
  `card_vertAlphabetLeft`, `mergedStateTensorSize`: vertical alphabets (no adjacent `1`s),
  Fibonacci cardinalities `F_{l + 2}` and `F_{l + 1}`, and merged state-tensor dimensions.
- `Papers.arxiv_2505_12776.wangTransferMatrix`,
  `pow_wangTransferMatrix_sharp_eq_wangTilingCount`: transfer matrix over `vertAlphabet w` whose
  `(n + 1)`-st power recovers `kingIndepCount m n` at the all-sharp entry.

## Source correspondence

- Section 2.1 (`O4_til.tex`): basic Wang tiles, `2 × 2` assembly, horizontal merging, vertical
  alphabets, Fibonacci bounds, merged state-tensor size, and transfer-matrix contraction.

## Formalization Notes

- In `O4_til.tex`, the explicit width-2 expansion of the merged tile set omits
  `[wangKingTile, wangLeftTile]` and `[wangTopRightTile, wangLeftTile]`; the exact cardinality is
  `8 = 2^3` rather than `6` (`card_mergedWangTiles_two`, `mergedWangTiles_two_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Basic Wang Tiles and Unique 2x2 Assembly -/

section BasicWangTiles

/-- Edge label alphabet `{♯, 1}` for the Wang tile reduction of king-graph independent sets. -/
inductive WangEdgeLabel
  | sharp
  | one
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `WangEdgeLabel`. -/
instance instFintypeWangEdgeLabel : Fintype WangEdgeLabel :=
  ⟨{.sharp, .one}, fun x ↦ by cases x <;> simp⟩

/-- Distinctness of `WangEdgeLabel.sharp` and `WangEdgeLabel.one`. -/
@[simp]
theorem WangEdgeLabel.sharp_ne_one : WangEdgeLabel.sharp ≠ WangEdgeLabel.one := by decide

/-- A Wang tile carrying edge labels on its four sides and a Boolean marker recording whether a
king occupies its position. -/
@[ext]
structure WangTile where
  /-- Label on the left edge of the Wang tile. -/
  left : WangEdgeLabel
  /-- Label on the top edge of the Wang tile. -/
  top : WangEdgeLabel
  /-- Label on the bottom edge of the Wang tile. -/
  bottom : WangEdgeLabel
  /-- Label on the right edge of the Wang tile. -/
  right : WangEdgeLabel
  /-- Whether this tile represents a king at the bottom-right corner of a `2 × 2` block. -/
  hasKing : Bool
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `WangTile`. -/
instance instFintypeWangTile : Fintype WangTile :=
  Fintype.ofEquiv (WangEdgeLabel × WangEdgeLabel × WangEdgeLabel × WangEdgeLabel × Bool)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun t ↦ (t.left, t.top, t.bottom, t.right, t.hasKing)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- Bottom-right king tile (`left = 1`, `top = 1`, `bottom = ♯`, `right = ♯`, `hasKing = true`). -/
def wangKingTile : WangTile := ⟨.one, .one, .sharp, .sharp, true⟩
/-- Top-right tile of a `2 × 2` king block (`left = 1`, `top = ♯`, `bottom = 1`, `right = ♯`). -/
def wangTopRightTile : WangTile := ⟨.one, .sharp, .one, .sharp, false⟩
/-- Left-half tile of a `2 × 2` king block (`left = ♯`, `top = ♯`, `bottom = ♯`, `right = 1`). -/
def wangLeftTile : WangTile := ⟨.sharp, .sharp, .sharp, .one, false⟩
/-- Unit filler tile with all four edges labeled `♯` and `hasKing = false`. -/
def wangUnitTile : WangTile := ⟨.sharp, .sharp, .sharp, .sharp, false⟩

/-- Definitional unfolding of `wangKingTile`. -/
theorem wangKingTile_def : wangKingTile = ⟨.one, .one, .sharp, .sharp, true⟩ := rfl
/-- Definitional unfolding of `wangTopRightTile`. -/
theorem wangTopRightTile_def : wangTopRightTile = ⟨.one, .sharp, .one, .sharp, false⟩ := rfl
/-- Definitional unfolding of `wangLeftTile`. -/
theorem wangLeftTile_def : wangLeftTile = ⟨.sharp, .sharp, .sharp, .one, false⟩ := rfl
/-- Definitional unfolding of `wangUnitTile`. -/
theorem wangUnitTile_def : wangUnitTile = ⟨.sharp, .sharp, .sharp, .sharp, false⟩ := rfl

@[simp, grind =] theorem wangKingTile_left : wangKingTile.left = .one := rfl
@[simp, grind =] theorem wangKingTile_top : wangKingTile.top = .one := rfl
@[simp, grind =] theorem wangKingTile_bottom : wangKingTile.bottom = .sharp := rfl
@[simp, grind =] theorem wangKingTile_right : wangKingTile.right = .sharp := rfl
@[simp, grind =] theorem wangKingTile_hasKing : wangKingTile.hasKing = true := rfl
@[simp, grind =] theorem wangTopRightTile_left : wangTopRightTile.left = .one := rfl
@[simp, grind =] theorem wangTopRightTile_top : wangTopRightTile.top = .sharp := rfl
@[simp, grind =] theorem wangTopRightTile_bottom : wangTopRightTile.bottom = .one := rfl
@[simp, grind =] theorem wangTopRightTile_right : wangTopRightTile.right = .sharp := rfl
@[simp, grind =] theorem wangTopRightTile_hasKing : wangTopRightTile.hasKing = false := rfl
@[simp, grind =] theorem wangLeftTile_left : wangLeftTile.left = .sharp := rfl
@[simp, grind =] theorem wangLeftTile_top : wangLeftTile.top = .sharp := rfl
@[simp, grind =] theorem wangLeftTile_bottom : wangLeftTile.bottom = .sharp := rfl
@[simp, grind =] theorem wangLeftTile_right : wangLeftTile.right = .one := rfl
@[simp, grind =] theorem wangLeftTile_hasKing : wangLeftTile.hasKing = false := rfl
@[simp, grind =] theorem wangUnitTile_left : wangUnitTile.left = .sharp := rfl
@[simp, grind =] theorem wangUnitTile_top : wangUnitTile.top = .sharp := rfl
@[simp, grind =] theorem wangUnitTile_bottom : wangUnitTile.bottom = .sharp := rfl
@[simp, grind =] theorem wangUnitTile_right : wangUnitTile.right = .sharp := rfl
@[simp, grind =] theorem wangUnitTile_hasKing : wangUnitTile.hasKing = false := rfl

/-- The four-element basic Wang tile set realizing king-graph independent sets. -/
def kingWangTileSet : Finset WangTile :=
  {wangKingTile, wangTopRightTile, wangLeftTile, wangUnitTile}

/-- Definitional unfolding of `kingWangTileSet`. -/
theorem kingWangTileSet_def :
    kingWangTileSet = {wangKingTile, wangTopRightTile, wangLeftTile, wangUnitTile} := rfl

/-- Membership characterization for `kingWangTileSet`. -/
@[simp, grind =]
theorem mem_kingWangTileSet_iff {t : WangTile} :
    t ∈ kingWangTileSet ↔
      t = wangKingTile ∨ t = wangTopRightTile ∨ t = wangLeftTile ∨ t = wangUnitTile := by
  simp only [kingWangTileSet_def, Finset.mem_insert, Finset.mem_singleton]

/-- The basic Wang tile set has exactly `4` tiles. -/
theorem card_kingWangTileSet : kingWangTileSet.card = 4 := by decide

/-- Unique `2 × 2` assembly lemma: any valid `2 × 2` arrangement of tiles from `kingWangTileSet`
with `♯` on all outer boundary edges and at least one non-unit tile is uniquely the `2 × 2` king
block `(wangLeftTile, wangTopRightTile; wangLeftTile, wangKingTile)`. -/
theorem unique_twoByTwo_wangAssembly {tl tr bl br : WangTile}
    (htl : tl ∈ kingWangTileSet) (htr : tr ∈ kingWangTileSet) (hbl : bl ∈ kingWangTileSet)
    (hbr : br ∈ kingWangTileSet) (htl_top : tl.top = .sharp) (htr_top : tr.top = .sharp)
    (hbl_bot : bl.bottom = .sharp) (hbr_bot : br.bottom = .sharp) (htl_left : tl.left = .sharp)
    (hbl_left : bl.left = .sharp) (htr_right : tr.right = .sharp) (hbr_right : br.right = .sharp)
    (h_top : tl.right = tr.left) (h_bot : bl.right = br.left) (h_left : tl.bottom = bl.top)
    (h_right : tr.bottom = br.top)
    (hne : tl ≠ wangUnitTile ∨ tr ≠ wangUnitTile ∨ bl ≠ wangUnitTile ∨ br ≠ wangUnitTile) :
    tl = wangLeftTile ∧ tr = wangTopRightTile ∧ bl = wangLeftTile ∧ br = wangKingTile := by
  rw [mem_kingWangTileSet_iff] at htl htr hbl hbr
  rcases htl with rfl | rfl | rfl | rfl <;> [simp at htl_top; simp at htl_left; skip; skip]
  all_goals rcases htr with rfl | rfl | rfl | rfl <;>
    [simp at htr_top; skip; simp at htr_right; skip]
  all_goals rcases hbl with rfl | rfl | rfl | rfl <;>
    [simp at hbl_left; simp at hbl_bot; skip; skip]
  all_goals rcases hbr with rfl | rfl | rfl | rfl <;>
    [skip; simp at hbr_bot; simp at hbr_right; skip]
  all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ |
    (exfalso; simp only [wangKingTile_def, wangTopRightTile_def, wangLeftTile_def,
      wangUnitTile_def] at h_top h_bot h_left h_right hne; simp at h_top h_bot h_left h_right hne)

/-- Unique `2 × 2` assembly triggered by a `1` label on any interior edge. -/
theorem unique_twoByTwo_wangAssembly_of_one {tl tr bl br : WangTile}
    (htl : tl ∈ kingWangTileSet) (htr : tr ∈ kingWangTileSet) (hbl : bl ∈ kingWangTileSet)
    (hbr : br ∈ kingWangTileSet) (htl_top : tl.top = .sharp) (htr_top : tr.top = .sharp)
    (hbl_bot : bl.bottom = .sharp) (hbr_bot : br.bottom = .sharp) (htl_left : tl.left = .sharp)
    (hbl_left : bl.left = .sharp) (htr_right : tr.right = .sharp) (hbr_right : br.right = .sharp)
    (h_top : tl.right = tr.left) (h_bot : bl.right = br.left) (h_left : tl.bottom = bl.top)
    (h_right : tr.bottom = br.top)
    (hone : tl.right = .one ∨ bl.right = .one ∨ tl.bottom = .one ∨ tr.bottom = .one) :
    tl = wangLeftTile ∧ tr = wangTopRightTile ∧ bl = wangLeftTile ∧ br = wangKingTile :=
  unique_twoByTwo_wangAssembly htl htr hbl hbr htl_top htr_top hbl_bot hbr_bot htl_left hbl_left
    htr_right hbr_right h_top h_bot h_left h_right (by
      by_contra hn; push Not at hn; rcases hn with ⟨rfl, rfl, rfl, rfl⟩; simp at hone)

end BasicWangTiles

/-! ### Valid Rectangular Wang Tilings and Bijection with King Independent Sets -/

section WangTilingBijection

/-- Validity predicate for an `(m + 1) × (n + 1)` Wang tiling using tiles from `kingWangTileSet`.
Column index `i : Fin (m + 1)` runs left to right (`0` left, `Fin.last m` right) and row index
`j : Fin (n + 1)` runs top to bottom (`0` top, `Fin.last n` bottom), with `♯` on all four outer
boundaries and matching labels on all interior horizontal and vertical edges. -/
def IsValidWangTiling (m n : ℕ) (grid : Fin (m + 1) → Fin (n + 1) → WangTile) : Prop :=
  (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), grid i j ∈ kingWangTileSet) ∧
    (∀ j : Fin (n + 1), (grid 0 j).left = .sharp) ∧
    (∀ j : Fin (n + 1), (grid (Fin.last m) j).right = .sharp) ∧
    (∀ i : Fin (m + 1), (grid i 0).top = .sharp) ∧
    (∀ i : Fin (m + 1), (grid i (Fin.last n)).bottom = .sharp) ∧
    (∀ (i : Fin m) (j : Fin (n + 1)), (grid i.castSucc j).right = (grid i.succ j).left) ∧
    (∀ (i : Fin (m + 1)) (j : Fin n), (grid i j.castSucc).bottom = (grid i j.succ).top)

/-- Definitional unfolding of `IsValidWangTiling`. -/
theorem isValidWangTiling_def (m n : ℕ) (grid : Fin (m + 1) → Fin (n + 1) → WangTile) :
    IsValidWangTiling m n grid = ((∀ (i : Fin (m + 1)) (j : Fin (n + 1)), grid i j ∈
      kingWangTileSet) ∧ (∀ j, (grid 0 j).left = .sharp) ∧ (∀ j, (grid (Fin.last m) j).right =
      .sharp) ∧ (∀ i, (grid i 0).top = .sharp) ∧ (∀ i, (grid i (Fin.last n)).bottom = .sharp) ∧
      (∀ (i : Fin m) j, (grid i.castSucc j).right = (grid i.succ j).left) ∧
      ∀ i (j : Fin n), (grid i j.castSucc).bottom = (grid i j.succ).top) := rfl

/-- Logical equivalence unfolding `IsValidWangTiling`. -/
theorem isValidWangTiling_iff {m n : ℕ} {grid : Fin (m + 1) → Fin (n + 1) → WangTile} :
    IsValidWangTiling m n grid ↔ (∀ (i : Fin (m + 1)) (j : Fin (n + 1)), grid i j ∈
      kingWangTileSet) ∧ (∀ j, (grid 0 j).left = .sharp) ∧ (∀ j, (grid (Fin.last m) j).right =
      .sharp) ∧ (∀ i, (grid i 0).top = .sharp) ∧ (∀ i, (grid i (Fin.last n)).bottom = .sharp) ∧
      (∀ (i : Fin m) j, (grid i.castSucc j).right = (grid i.succ j).left) ∧
      ∀ i (j : Fin n), (grid i j.castSucc).bottom = (grid i j.succ).top := Iff.rfl

/-- Decidability of `IsValidWangTiling m n`. -/
instance instDecidablePredIsValidWangTiling (m n : ℕ) : DecidablePred (IsValidWangTiling m n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Unique non-unit `2 × 2` valid Wang tiling on `Fin 2 → Fin 2 → WangTile`. -/
theorem isValidWangTiling_one_one_unique
    {grid : Fin 2 → Fin 2 → WangTile} (hgrid : IsValidWangTiling 1 1 grid)
    (hne : ¬ ∀ i j, grid i j = wangUnitTile) :
    grid 0 0 = wangLeftTile ∧ grid 1 0 = wangTopRightTile ∧
      grid 0 1 = wangLeftTile ∧ grid 1 1 = wangKingTile := by
  rcases hgrid with ⟨hm, hl, hr, ht, hb, hh, hv⟩
  refine unique_twoByTwo_wangAssembly (hm 0 0) (hm 1 0) (hm 0 1) (hm 1 1) (ht 0) (ht 1)
    (hb 0) (hb 1) (hl 0) (hl 1) (hr 0) (hr 1) (hh 0 0) (hh 0 1) (hv 0 0) (hv 1 0) ?_
  by_contra hnot; push Not at hnot; apply hne
  intro i j; fin_cases i <;> fin_cases j <;> simp [hnot]

/-- Finset of all valid `(m + 1) × (n + 1)` Wang tilings. -/
def wangTilings (m n : ℕ) : Finset (Fin (m + 1) → Fin (n + 1) → WangTile) :=
  Finset.univ.filter (IsValidWangTiling m n)

/-- Definitional unfolding of `wangTilings`. -/
theorem wangTilings_def (m n : ℕ) :
    wangTilings m n = Finset.univ.filter (IsValidWangTiling m n) := rfl

/-- Membership characterization for `wangTilings`. -/
@[simp, grind =]
theorem mem_wangTilings_iff {m n : ℕ} {grid : Fin (m + 1) → Fin (n + 1) → WangTile} :
    grid ∈ wangTilings m n ↔ IsValidWangTiling m n grid := by
  simp only [wangTilings_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of valid `(m + 1) × (n + 1)` Wang tilings. -/
def wangTilingCount (m n : ℕ) : ℕ := (wangTilings m n).card

/-- Definitional unfolding of `wangTilingCount`. -/
theorem wangTilingCount_def (m n : ℕ) : wangTilingCount m n = (wangTilings m n).card := rfl

/-- Boolean indicator testing whether `(x, y)` lies in `rectBoard m n` and belongs to `S`. -/
def hasKingAt {m n : ℕ} (S : Finset (Combinatorics.Chessboard.rectBoard m n)) (x y : ℕ) : Bool :=
  if h : 1 ≤ x ∧ x ≤ m ∧ 1 ≤ y ∧ y ≤ n then decide
    (⟨((x : ℤ), (y : ℤ)), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩ ∈ S)
  else false

/-- Definitional unfolding of `hasKingAt`. -/
theorem hasKingAt_def {m n : ℕ} (S : Finset (Combinatorics.Chessboard.rectBoard m n)) (x y : ℕ) :
    hasKingAt S x y = if h : 1 ≤ x ∧ x ≤ m ∧ 1 ≤ y ∧ y ≤ n then decide
      (⟨((x : ℤ), (y : ℤ)), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩ ∈ S)
    else false := rfl

private lemma hasKingAt_eq_true_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} {x y : ℕ} :
    hasKingAt S x y = true ↔ ∃ h : 1 ≤ x ∧ x ≤ m ∧ 1 ≤ y ∧ y ≤ n,
      ⟨((x : ℤ), (y : ℤ)), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩ ∈ S := by
  rw [hasKingAt_def]; split_ifs with h <;> simp [h]

private lemma hasKingAt_eq_false_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} {x y : ℕ} :
    hasKingAt S x y = false ↔ ¬ (hasKingAt S x y = true) := by cases hasKingAt S x y <;> simp

private lemma hasKingAt_eq_false_of_oob {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} {x y : ℕ}
    (hoob : x = 0 ∨ m < x ∨ y = 0 ∨ n < y) : hasKingAt S x y = false := by
  rw [hasKingAt_eq_false_iff, hasKingAt_eq_true_iff]; rintro ⟨h, _⟩; omega

private lemma abs_sub_succ_le_one (a : ℕ) : |(a : ℤ) - (a + 1 : ℕ)| ≤ 1 := by
  push_cast; rw [abs_le]; omega

private lemma hasKingAt_false_of_indep_adj {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} (hS : S ∈ kingIndepSets m n)
    (x₁ y₁ x₂ y₂ : ℕ) (h2 : hasKingAt S x₂ y₂ = true) (hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂)
    (hx : |(x₁ : ℤ) - x₂| ≤ 1) (hy : |(y₁ : ℤ) - y₂| ≤ 1) : hasKingAt S x₁ y₁ = false := by
  rw [hasKingAt_eq_false_iff]; intro h1
  rw [mem_kingIndepSets_iff, SimpleGraph.isIndepSet_iff] at hS
  rw [hasKingAt_eq_true_iff] at h1 h2; rcases h1 with ⟨hb₁, hm₁⟩; rcases h2 with ⟨hb₂, hm₂⟩
  have hu_ne : (⟨((x₁ : ℤ), (y₁ : ℤ)), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩ :
      Combinatorics.Chessboard.rectBoard m n) ≠ ⟨((x₂ : ℤ), (y₂ : ℤ)),
        Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩ := fun e ↦ by
    have h1' : (x₁ : ℤ) = x₂ := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.1) e
    have h2' : (y₁ : ℤ) = y₂ := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.2) e
    rcases hne with h | h <;> apply h <;> omega
  have hadj := hS hm₁ hm₂ hu_ne; dsimp only at hadj
  rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def] at hadj
  exact hadj ⟨Subtype.coe_ne_coe.mpr hu_ne, hx, hy⟩

/-- Wang grid on `(m + 1) × (n + 1)` associated with a subset `S` of `rectBoard m n`. -/
def wangGridOfIndepSet {m n : ℕ} (S : Finset (Combinatorics.Chessboard.rectBoard m n))
    (i : Fin (m + 1)) (j : Fin (n + 1)) : WangTile :=
  if hasKingAt S i.1 j.1 then wangKingTile else if hasKingAt S i.1 (j.1 + 1) then wangTopRightTile
  else if hasKingAt S (i.1 + 1) j.1 || hasKingAt S (i.1 + 1) (j.1 + 1) then wangLeftTile
  else wangUnitTile

/-- Definitional unfolding of `wangGridOfIndepSet`. -/
theorem wangGridOfIndepSet_def {m n : ℕ} (S : Finset (Combinatorics.Chessboard.rectBoard m n))
    (i : Fin (m + 1)) (j : Fin (n + 1)) : wangGridOfIndepSet S i j = if hasKingAt S i.1 j.1 then
      wangKingTile else if hasKingAt S i.1 (j.1 + 1) then wangTopRightTile else if
      hasKingAt S (i.1 + 1) j.1 || hasKingAt S (i.1 + 1) (j.1 + 1) then wangLeftTile else
      wangUnitTile := rfl

private lemma wangGridOfIndepSet_eq_wangKingTile {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (h : hasKingAt S i.1 j.1 = true) :
    wangGridOfIndepSet S i j = wangKingTile := by
  rw [wangGridOfIndepSet_def, ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h)]

private lemma wangGridOfIndepSet_eq_wangTopRightTile {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} (hS : S ∈ kingIndepSets m n)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (h : hasKingAt S i.1 (j.1 + 1) = true) :
    wangGridOfIndepSet S i j = wangTopRightTile := by
  have h0 := hasKingAt_false_of_indep_adj hS i.1 j.1 i.1 (j.1 + 1) h (Or.inr (by omega))
    (by simp) (abs_sub_succ_le_one j.1)
  rw [wangGridOfIndepSet_def, h0]; simp [h]

private lemma wangGridOfIndepSet_eq_wangLeftTile {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} (hS : S ∈ kingIndepSets m n)
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (h : hasKingAt S (i.1 + 1) j.1 = true ∨ hasKingAt S (i.1 + 1) (j.1 + 1) = true) :
    wangGridOfIndepSet S i j = wangLeftTile := by
  have h01 : ∀ y : ℕ, y = j.1 ∨ y = j.1 + 1 → hasKingAt S i.1 y = false := fun y hy ↦ by
    rcases h with h1 | h2
    · exact hasKingAt_false_of_indep_adj hS i.1 y (i.1 + 1) j.1 h1 (Or.inl (by omega))
        (abs_sub_succ_le_one i.1) (by rw [abs_le]; rcases hy with rfl | rfl <;> omega)
    · exact hasKingAt_false_of_indep_adj hS i.1 y (i.1 + 1) (j.1 + 1) h2 (Or.inl (by omega))
        (abs_sub_succ_le_one i.1) (by rw [abs_le]; rcases hy with rfl | rfl <;> omega)
  have hor : (hasKingAt S (i.1 + 1) j.1 || hasKingAt S (i.1 + 1) (j.1 + 1)) = true := by
    rcases h with h | h <;> simp [h]
  rw [wangGridOfIndepSet_def, h01 j.1 (Or.inl rfl), h01 (j.1 + 1) (Or.inr rfl), hor]; simp

private lemma wangGridOfIndepSet_valid {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} (hS : S ∈ kingIndepSets m n) :
    IsValidWangTiling m n (wangGridOfIndepSet S) := by
  have hL : ∀ i j, hasKingAt S i.1 j.1 = false → hasKingAt S i.1 (j.1 + 1) = false →
      (wangGridOfIndepSet S i j).left = .sharp := fun i j h0 h1 ↦ by
    rw [wangGridOfIndepSet_def, h0, h1]
    simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
  have hR : ∀ i j, hasKingAt S (i.1 + 1) j.1 = false → hasKingAt S (i.1 + 1) (j.1 + 1) = false →
      (wangGridOfIndepSet S i j).right = .sharp := fun i j h0 h1 ↦ by
    rw [wangGridOfIndepSet_def, h0, h1]
    simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]; split_ifs <;> rfl
  have hT : ∀ i j, hasKingAt S i.1 j.1 = false → (wangGridOfIndepSet S i j).top = .sharp :=
    fun i j h0 ↦ by rw [wangGridOfIndepSet_def, h0]; simp only [Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> rfl
  have hB : ∀ i j, hasKingAt S i.1 (j.1 + 1) = false →
      (wangGridOfIndepSet S i j).bottom = .sharp := fun i j h1 ↦ by
    rw [wangGridOfIndepSet_def, h1]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
  refine ⟨fun _ _ ↦ by rw [wangGridOfIndepSet_def]; split_ifs <;> simp,
    fun j ↦ hL 0 j (hasKingAt_eq_false_of_oob (Or.inl rfl))
      (hasKingAt_eq_false_of_oob (Or.inl rfl)),
    fun j ↦ hR (Fin.last m) j (hasKingAt_eq_false_of_oob (Or.inr (Or.inl (by simp [Fin.val_last]))))
      (hasKingAt_eq_false_of_oob (Or.inr (Or.inl (by simp [Fin.val_last])))),
    fun i ↦ hT i 0 (hasKingAt_eq_false_of_oob (Or.inr (Or.inr (Or.inl rfl)))),
    fun i ↦ hB i (Fin.last n)
      (hasKingAt_eq_false_of_oob (Or.inr (Or.inr (Or.inr (by simp [Fin.val_last]))))),
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases ha : hasKingAt S (i.1 + 1) j.1 = true
    · rw [wangGridOfIndepSet_eq_wangLeftTile hS i.castSucc j (Or.inl ha),
        wangGridOfIndepSet_eq_wangKingTile i.succ j ha]; simp
    · by_cases hb : hasKingAt S (i.1 + 1) (j.1 + 1) = true
      · rw [wangGridOfIndepSet_eq_wangLeftTile hS i.castSucc j (Or.inr hb),
          wangGridOfIndepSet_eq_wangTopRightTile hS i.succ j hb]; simp
      · rw [hR i.castSucc j (hasKingAt_eq_false_iff.mpr ha) (hasKingAt_eq_false_iff.mpr hb),
          hL i.succ j (hasKingAt_eq_false_iff.mpr ha) (hasKingAt_eq_false_iff.mpr hb)]
  · by_cases ha : hasKingAt S i.1 (j.1 + 1) = true
    · rw [wangGridOfIndepSet_eq_wangTopRightTile hS i j.castSucc ha,
        wangGridOfIndepSet_eq_wangKingTile i j.succ ha]; simp
    · rw [hB i j.castSucc (hasKingAt_eq_false_iff.mpr ha),
        hT i j.succ (hasKingAt_eq_false_iff.mpr ha)]

/-- Chessboard subset of `rectBoard m n` extracted from the `hasKing` cells of a Wang grid. -/
def indepSetOfWangGrid {m n : ℕ} (grid : Fin (m + 1) → Fin (n + 1) → WangTile) :
    Finset (Combinatorics.Chessboard.rectBoard m n) := Finset.univ.filter fun u ↦ (grid
  ⟨u.1.1.toNat, by have h := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩
  ⟨u.1.2.toNat, by have h := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩).hasKing

/-- Membership characterization for `indepSetOfWangGrid`. -/
@[simp, grind =]
theorem mem_indepSetOfWangGrid_iff {m n : ℕ} {grid : Fin (m + 1) → Fin (n + 1) → WangTile}
    {u : Combinatorics.Chessboard.rectBoard m n} : u ∈ indepSetOfWangGrid grid ↔ (grid
  ⟨u.1.1.toNat, by have h := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩
  ⟨u.1.2.toNat, by have h := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩).hasKing =
    true := by simp only [indepSetOfWangGrid, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma eq_wangKingTile_of_top_one {t : WangTile} (hm : t ∈ kingWangTileSet)
    (ht : t.top = .one) : t = wangKingTile := by
  rw [mem_kingWangTileSet_iff] at hm; rcases hm with rfl | rfl | rfl | rfl <;> [rfl; simp at ht;
    simp at ht; simp at ht]

private lemma kingCell_of_hasKing {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WangTile} (hgrid : IsValidWangTiling m n grid)
    {i : Fin (m + 1)} {j : Fin (n + 1)} (hk : (grid i j).hasKing = true) :
    grid i j = wangKingTile ∧ 1 ≤ i.1 ∧ 1 ≤ j.1 := by
  rcases hgrid with ⟨hmem, hl, _, ht, _, _, _⟩
  have hmi := hmem i j; rw [mem_kingWangTileSet_iff] at hmi
  rcases hmi with h | h | h | h
  · exact ⟨h, by by_contra h0; have hlj := hl j; rw [show (0 : Fin (m + 1)) = i from
        Fin.ext (by simp; omega), h] at hlj; simp at hlj,
      by by_contra h0; have hti := ht i; rw [show (0 : Fin (n + 1)) = j from
        Fin.ext (by simp; omega), h] at hti; simp at hti⟩
  all_goals (rw [h] at hk; simp at hk)

private lemma wangTopRightTile_of_king_below {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WangTile} (hgrid : IsValidWangTiling m n grid)
    {i : Fin (m + 1)} {j : Fin n} (hk : grid i j.succ = wangKingTile) :
    grid i j.castSucc = wangTopRightTile := by
  have hv := hgrid.2.2.2.2.2.2 i j; rw [hk, wangKingTile_top] at hv
  have hm := hgrid.1 i j.castSucc; rw [mem_kingWangTileSet_iff] at hm
  rcases hm with h | h | h | h <;> rw [h] at hv ⊢ <;> simp at hv

private lemma wangLeftTile_of_left_one {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WangTile} (hgrid : IsValidWangTiling m n grid)
    {i : Fin m} {j : Fin (n + 1)} (hl : (grid i.succ j).left = .one) :
    grid i.castSucc j = wangLeftTile := by
  have hh := hgrid.2.2.2.2.2.1 i j; rw [hl] at hh
  have hm := hgrid.1 i.castSucc j; rw [mem_kingWangTileSet_iff] at hm
  rcases hm with h | h | h | h <;> rw [h] at hh ⊢ <;> simp at hh

private lemma not_king_le_step {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WangTile} (hgrid : IsValidWangTiling m n grid)
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : x₁ ≤ m) (hy₁ : y₁ ≤ n) (hx₂ : x₂ ≤ m) (hy₂ : y₂ ≤ n)
    (hk₁ : grid ⟨x₁, Nat.lt_succ_of_le hx₁⟩ ⟨y₁, Nat.lt_succ_of_le hy₁⟩ = wangKingTile)
    (hk₂ : grid ⟨x₂, Nat.lt_succ_of_le hx₂⟩ ⟨y₂, Nat.lt_succ_of_le hy₂⟩ = wangKingTile)
    (hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂) (hdx : x₁ = x₂ ∨ x₂ = x₁ + 1) (hdy : |(y₁ : ℤ) - y₂| ≤ 1) :
    False := by
  have htr_abs : ∀ {i₀ : Fin (m + 1)} {j₀ : Fin n},
      grid i₀ j₀.castSucc = wangKingTile → grid i₀ j₀.succ = wangKingTile → False := fun ha hb ↦ by
    have h := wangTopRightTile_of_king_below hgrid hb; rw [ha] at h; simp [wangKingTile_def,
      wangTopRightTile_def] at h
  have hl_abs : ∀ {i₀ : Fin m} {j₀ : Fin (n + 1)},
      grid i₀.castSucc j₀ = wangKingTile → (grid i₀.succ j₀).left = .one → False := fun ha hb ↦ by
    have h := wangLeftTile_of_left_one hgrid hb; rw [ha] at h; simp [wangKingTile_def,
      wangLeftTile_def] at h
  rw [abs_le] at hdy; rcases hdx with rfl | rfl
  · have hy_ne : y₁ ≠ y₂ := hne.resolve_left fun h ↦ h rfl
    rcases show y₂ = y₁ + 1 ∨ y₁ = y₂ + 1 by omega with rfl | rfl
    · exact htr_abs (i₀ := ⟨x₁, Nat.lt_succ_of_le hx₁⟩) (j₀ := ⟨y₁, hy₂⟩) hk₁ hk₂
    · exact htr_abs (i₀ := ⟨x₁, Nat.lt_succ_of_le hx₁⟩) (j₀ := ⟨y₂, hy₁⟩) hk₂ hk₁
  · rcases show y₁ = y₂ ∨ y₂ = y₁ + 1 ∨ y₁ = y₂ + 1 by omega with rfl | rfl | rfl
    · exact hl_abs (i₀ := ⟨x₁, hx₂⟩) (j₀ := ⟨y₁, Nat.lt_succ_of_le hy₁⟩) hk₁ (by
        rw [show (⟨x₁, hx₂⟩ : Fin m).succ = ⟨x₁ + 1, Nat.lt_succ_of_le hx₂⟩ from rfl, hk₂]; rfl)
    · have htr := wangTopRightTile_of_king_below hgrid (i := ⟨x₁ + 1, Nat.lt_succ_of_le hx₂⟩)
        (j := ⟨y₁, hy₂⟩) hk₂
      exact hl_abs (i₀ := ⟨x₁, hx₂⟩) (j₀ := ⟨y₁, Nat.lt_succ_of_le hy₁⟩) hk₁ (by
        rw [show (⟨x₁, hx₂⟩ : Fin m).succ = ⟨x₁ + 1, Nat.lt_succ_of_le hx₂⟩ from rfl,
          show (⟨y₁, Nat.lt_succ_of_le hy₁⟩ : Fin (n + 1)) = (⟨y₁, hy₂⟩ : Fin n).castSucc from rfl,
          htr]; rfl)
    · have hl := wangLeftTile_of_left_one hgrid (i := ⟨x₁, hx₂⟩) (j := ⟨y₂, Nat.lt_succ_of_le hy₂⟩)
        (by rw [show (⟨x₁, hx₂⟩ : Fin m).succ = ⟨x₁ + 1, Nat.lt_succ_of_le hx₂⟩ from rfl, hk₂]; rfl)
      have htr := wangTopRightTile_of_king_below hgrid (i := ⟨x₁, Nat.lt_succ_of_le hx₁⟩)
        (j := ⟨y₂, hy₁⟩) hk₁
      rw [show (⟨x₁, hx₂⟩ : Fin m).castSucc = ⟨x₁, Nat.lt_succ_of_le hx₁⟩ from rfl] at hl
      rw [show (⟨y₂, hy₁⟩ : Fin n).castSucc = ⟨y₂, Nat.lt_succ_of_le hy₂⟩ from rfl, hl] at htr
      simp [wangLeftTile_def, wangTopRightTile_def] at htr

private lemma indepSetOfWangGrid_isIndep {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WangTile} (hgrid : IsValidWangTiling m n grid) :
    indepSetOfWangGrid grid ∈ kingIndepSets m n := by
  rw [mem_kingIndepSets_iff, SimpleGraph.isIndepSet_iff]; intro u hu v hv huv
  rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def]
  rintro ⟨_, hx, hy⟩; rw [abs_le] at hx hy; rw [Finset.mem_coe, mem_indepSetOfWangGrid_iff] at hu hv
  have hu' := (kingCell_of_hasKing hgrid hu).1; have hv' := (kingCell_of_hasKing hgrid hv).1
  have hbu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
  have hbv := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
  let ux := u.1.1.toNat; let uy := u.1.2.toNat; let vx := v.1.1.toNat; let vy := v.1.2.toNat
  have hne : ux ≠ vx ∨ uy ≠ vy := by by_contra hE; push Not at hE; exact huv (Subtype.ext
    (Prod.ext (by omega) (by omega)))
  rcases show (ux = vx ∨ vx = ux + 1) ∨ ux = vx + 1 by omega with hdx | hdx
  · exact not_king_le_step hgrid (by omega) (by omega) (by omega) (by omega) hu' hv' hne hdx
      (by rw [abs_le]; omega)
  · exact not_king_le_step hgrid (by omega) (by omega) (by omega) (by omega) hv' hu'
      (by rcases hne with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm])
      (Or.inr hdx) (by rw [abs_le]; omega)

private lemma indepSetOfWangGrid_wangGridOfIndepSet {m n : ℕ}
    (S : Finset (Combinatorics.Chessboard.rectBoard m n)) :
    indepSetOfWangGrid (wangGridOfIndepSet S) = S := by
  ext u; rw [mem_indepSetOfWangGrid_iff]; have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp
    u.2; have hk : hasKingAt S u.1.1.toNat u.1.2.toNat = true ↔ u ∈ S := by
    rw [hasKingAt_eq_true_iff]
    exact ⟨fun ⟨_, hm⟩ ↦ by convert hm using 2; ext <;> dsimp <;> omega,
      fun hS ↦ ⟨⟨by omega, by omega, by omega, by omega⟩, by convert hS using 2; ext <;> dsimp <;>
        omega⟩⟩
  rw [← hk, wangGridOfIndepSet_def]; split_ifs with h0 <;> simp [h0]

private lemma wangGridOfIndepSet_indepSetOfWangGrid {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WangTile} (hgrid : IsValidWangTiling m n grid) :
    wangGridOfIndepSet (indepSetOfWangGrid grid) = grid := by
  funext i j; let S := indepSetOfWangGrid grid
  have hasKing_iff : ∀ a b : ℕ, hasKingAt S a b = true ↔ ∃ (ha : a ≤ m) (hb : b ≤ n),
      grid ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩ = wangKingTile := fun a b ↦ by
    rw [hasKingAt_eq_true_iff]; constructor
    · rintro ⟨⟨_, ha2, _, hb2⟩, hm⟩; rw [mem_indepSetOfWangGrid_iff] at hm
      exact ⟨ha2, hb2, (kingCell_of_hasKing hgrid (by simpa using hm)).1⟩
    · rintro ⟨ha2, hb2, hk⟩; have hk' := kingCell_of_hasKing hgrid (by rw [hk]; simp)
      refine ⟨⟨hk'.2.1, ha2, hk'.2.2, hb2⟩, mem_indepSetOfWangGrid_iff.mpr ?_⟩
      simpa using (by rw [hk]; simp :
        (grid ⟨a, Nat.lt_succ_of_le ha2⟩ ⟨b, Nat.lt_succ_of_le hb2⟩).hasKing = true)
  have king_of_topRight : ∀ {i₀ : Fin (m + 1)} {j₀ : Fin (n + 1)}, grid i₀ j₀ = wangTopRightTile →
      ∃ hj : j₀.1 < n, grid i₀ ⟨j₀.1 + 1, Nat.lt_succ_of_le hj⟩ = wangKingTile :=
    fun {i₀ j₀} htr ↦ by
      have hj : j₀.1 < n := by by_contra hge; have hbot := hgrid.2.2.2.2.1 i₀; rw [show
        Fin.last n = j₀ from Fin.ext (by simp [Fin.val_last]; omega), htr] at hbot; simp at hbot
      have hv := hgrid.2.2.2.2.2.2 i₀ ⟨j₀.1, hj⟩
      change (grid i₀ j₀).bottom = (grid i₀ ⟨j₀.1 + 1, Nat.lt_succ_of_le hj⟩).top at hv
      rw [htr, wangTopRightTile_bottom] at hv
      exact ⟨hj, eq_wangKingTile_of_top_one (hgrid.1 i₀ ⟨j₀.1 + 1, _⟩) hv.symm⟩
  have hmem := hgrid.1 i j; rw [mem_kingWangTileSet_iff] at hmem
  rcases hmem with h | h | h | h
  · rw [h, wangGridOfIndepSet_eq_wangKingTile]
    exact (hasKing_iff i.1 j.1).mpr ⟨Nat.lt_succ_iff.mp i.2, Nat.lt_succ_iff.mp j.2, h⟩
  · rcases king_of_topRight h with ⟨hj, hk⟩
    rw [h, wangGridOfIndepSet_eq_wangTopRightTile (indepSetOfWangGrid_isIndep hgrid) i j
      ((hasKing_iff i.1 (j.1 + 1)).mpr ⟨Nat.lt_succ_iff.mp i.2, hj, hk⟩)]
  · have hi_lt : i.1 < m := by by_contra hge; have hright := hgrid.2.2.1 j; rw [show Fin.last m = i
      from Fin.ext (by simp [Fin.val_last]; omega), h] at hright; simp at hright
    have hh := hgrid.2.2.2.2.2.1 ⟨i.1, hi_lt⟩ j
    change (grid i j).right = (grid ⟨i.1 + 1, Nat.lt_succ_of_le hi_lt⟩ j).left at hh
    rw [h, wangLeftTile_right] at hh; have hmem' := hgrid.1 ⟨i.1 + 1, Nat.lt_succ_of_le hi_lt⟩ j
    rw [mem_kingWangTileSet_iff] at hmem'
    rw [h]; exact wangGridOfIndepSet_eq_wangLeftTile (indepSetOfWangGrid_isIndep hgrid) i j (by
      rcases hmem' with h' | h' | h' | h'
      · exact Or.inl ((hasKing_iff (i.1 + 1) j.1).mpr ⟨hi_lt, Nat.lt_succ_iff.mp j.2, h'⟩)
      · rcases king_of_topRight h' with ⟨hj, hk⟩
        exact Or.inr ((hasKing_iff (i.1 + 1) (j.1 + 1)).mpr ⟨hi_lt, hj, hk⟩)
      all_goals (rw [h'] at hh; simp at hh))
  · have hk_false : ∀ x y : ℕ, (∀ (hx : x ≤ m) (hy : y ≤ n),
        grid ⟨x, Nat.lt_succ_of_le hx⟩ ⟨y, Nat.lt_succ_of_le hy⟩ ≠ wangKingTile) →
        hasKingAt S x y = false := fun x y hne ↦ hasKingAt_eq_false_iff.mpr fun hm ↦ by
      rcases (hasKing_iff x y).mp hm with ⟨hx, hy, hk⟩; exact hne hx hy hk
    rw [h, wangGridOfIndepSet_def,
      hk_false i.1 j.1 (fun _ _ hk ↦ by rw [h] at hk; simp [wangUnitTile_def, wangKingTile_def]
        at hk),
      hk_false i.1 (j.1 + 1) (fun _ hj_le hk ↦ by
        have hv := hgrid.2.2.2.2.2.2 i ⟨j.1, hj_le⟩
        change (grid i j).bottom = (grid i ⟨j.1 + 1, _⟩).top at hv; rw [h, hk] at hv; simp at hv),
      hk_false (i.1 + 1) j.1 (fun hi_le _ hk ↦ by
        have hh := hgrid.2.2.2.2.2.1 ⟨i.1, hi_le⟩ j
        change (grid i j).right = (grid ⟨i.1 + 1, _⟩ j).left at hh; rw [h, hk] at hh; simp at hh),
      hk_false (i.1 + 1) (j.1 + 1) (fun hi_le hj_le hk ↦ by
        have htr := wangTopRightTile_of_king_below hgrid
          (i := ⟨i.1 + 1, Nat.lt_succ_of_le hi_le⟩) (j := ⟨j.1, hj_le⟩) hk
        have hh := hgrid.2.2.2.2.2.1 ⟨i.1, hi_le⟩ j
        have hjEq : j = (⟨j.1, hj_le⟩ : Fin n).castSucc := Fin.ext rfl
        rw [show (⟨i.1, hi_le⟩ : Fin m).castSucc = i from rfl, show (⟨i.1, hi_le⟩ : Fin m).succ =
          ⟨i.1 + 1, Nat.lt_succ_of_le hi_le⟩ from rfl, hjEq, htr, ← hjEq, h] at hh; simp at hh)]
    simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]

/-- Canonical bijection between valid `(m + 1) × (n + 1)` Wang tilings and independent sets of
the `m × n` king graph. -/
def wangTilingEquivIndepSet (m n : ℕ) :
    {g : Fin (m + 1) → Fin (n + 1) → WangTile // IsValidWangTiling m n g} ≃
      {S : Finset (Combinatorics.Chessboard.rectBoard m n) // S ∈ kingIndepSets m n} where
  toFun g := ⟨indepSetOfWangGrid g.1, by exact indepSetOfWangGrid_isIndep g.2⟩
  invFun S := ⟨wangGridOfIndepSet S.1, by exact wangGridOfIndepSet_valid S.2⟩
  left_inv g := by exact Subtype.ext (wangGridOfIndepSet_indepSetOfWangGrid g.2)
  right_inv S := by exact Subtype.ext (indepSetOfWangGrid_wangGridOfIndepSet S.1)

/-- Definitional unfolding of `wangTilingEquivIndepSet`. -/
theorem wangTilingEquivIndepSet_def (m n : ℕ)
    (g : {g : Fin (m + 1) → Fin (n + 1) → WangTile // IsValidWangTiling m n g}) :
    (wangTilingEquivIndepSet m n g).1 = indepSetOfWangGrid g.1 := rfl

/-- The bijection `wangTilingEquivIndepSet` preserves the number of kings. -/
theorem card_hasKing_wangTilingEquivIndepSet (m n : ℕ)
    (g : {g : Fin (m + 1) → Fin (n + 1) → WangTile // IsValidWangTiling m n g}) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (n + 1) ↦ (g.1 p.1 p.2).hasKing).card =
      (wangTilingEquivIndepSet m n g).1.card := by
  rw [wangTilingEquivIndepSet_def]; refine Finset.card_bij (fun p hp ↦ ⟨((p.1.1 : ℤ), (p.2.1 : ℤ)),
    by
      have hk := kingCell_of_hasKing g.2 (Finset.mem_filter.mp hp).2
      rw [Combinatorics.Chessboard.mem_rectBoard_iff]; exact ⟨by omega, by omega, by omega, by
        omega⟩⟩)
    (fun p hp ↦ by rw [mem_indepSetOfWangGrid_iff]; simpa [show (⟨((p.1.1 : ℤ)).toNat,
          by omega⟩ : Fin (m + 1)) = p.1 from Fin.ext (by simp), show (⟨((p.2.1 : ℤ)).toNat, by
            omega⟩ : Fin (n + 1)) = p.2 from Fin.ext (by simp)] using (Finset.mem_filter.mp hp).2)
    (fun p₁ _ p₂ _ hEq ↦ by
      have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.1) hEq
      have h2 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.2) hEq
      ext <;> dsimp at h1 h2 <;> omega)
    (fun u hu ↦ by
      rw [mem_indepSetOfWangGrid_iff] at hu
      have hb := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
      refine ⟨(⟨u.1.1.toNat, by omega⟩, ⟨u.1.2.toNat, by omega⟩), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu⟩, ?_⟩; ext <;> dsimp <;> omega)

/-- Exact equality between the number of valid `(m + 1) × (n + 1)` Wang tilings and the number
of independent sets `kingIndepCount m n` in the `m × n` king graph. -/
theorem wangTilingCount_eq_kingIndepCount (m n : ℕ) : wangTilingCount m n = kingIndepCount m n := by
  rw [wangTilingCount_def, kingIndepCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (({
    toFun := fun g ↦ ⟨g.1, mem_wangTilings_iff.mp g.2⟩
    invFun := fun g ↦ ⟨g.1, mem_wangTilings_iff.mpr g.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl } : ↥(wangTilings m n) ≃
      {g : Fin (m + 1) → Fin (n + 1) → WangTile // IsValidWangTiling m n g}).trans
    (wangTilingEquivIndepSet m n))

end WangTilingBijection

/-! ### Horizontal Tile Merging and Width-2 Verification -/

section MergedWangTiles

/-- Predicate characterizing horizontally merged rows of `l` Wang tiles from `kingWangTileSet`
with matching horizontal edge labels across every internal seam. -/
def IsMergedWangTile (l : ℕ) (tiles : Fin l → WangTile) : Prop :=
  (∀ i : Fin l, tiles i ∈ kingWangTileSet) ∧
    ∀ i : Fin l, ∀ hi : i.1 + 1 < l, (tiles i).right = (tiles ⟨i.1 + 1, hi⟩).left

/-- Definitional unfolding of `IsMergedWangTile`. -/
theorem isMergedWangTile_def (l : ℕ) (tiles : Fin l → WangTile) : IsMergedWangTile l tiles =
    ((∀ i : Fin l, tiles i ∈ kingWangTileSet) ∧ ∀ i : Fin l, ∀ hi : i.1 + 1 < l,
      (tiles i).right = (tiles ⟨i.1 + 1, hi⟩).left) := rfl

/-- Logical equivalence unfolding `IsMergedWangTile`. -/
theorem isMergedWangTile_iff {l : ℕ} {tiles : Fin l → WangTile} : IsMergedWangTile l tiles ↔
    (∀ i : Fin l, tiles i ∈ kingWangTileSet) ∧ ∀ i : Fin l, ∀ hi : i.1 + 1 < l,
      (tiles i).right = (tiles ⟨i.1 + 1, hi⟩).left := Iff.rfl

/-- Successor-width characterization of `IsMergedWangTile (n + 1)` using `Fin.castSucc` and
`Fin.succ`. -/
theorem isMergedWangTile_succ_iff {n : ℕ} {tiles : Fin (n + 1) → WangTile} :
    IsMergedWangTile (n + 1) tiles ↔ (∀ i : Fin (n + 1), tiles i ∈ kingWangTileSet) ∧
      ∀ i : Fin n, (tiles i.castSucc).right = (tiles i.succ).left :=
  ⟨fun ⟨hm, hs⟩ ↦ ⟨hm, fun i ↦ hs i.castSucc (Nat.succ_lt_succ i.isLt)⟩,
    fun ⟨hm, hs⟩ ↦ ⟨hm, fun i hi ↦ hs ⟨i.1, Nat.lt_of_succ_lt_succ hi⟩⟩⟩

/-- Decidability of `IsMergedWangTile l`. -/
instance instDecidablePredIsMergedWangTile (l : ℕ) : DecidablePred (IsMergedWangTile l) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Predicate characterizing horizontally merged rows of `l` Wang tiles whose leftmost edge is
constrained to the boundary character `♯`. -/
def IsMergedLeftWangTile (l : ℕ) (tiles : Fin l → WangTile) : Prop :=
  IsMergedWangTile l tiles ∧ ∀ h : 0 < l, (tiles ⟨0, h⟩).left = .sharp

/-- Definitional unfolding of `IsMergedLeftWangTile`. -/
theorem isMergedLeftWangTile_def (l : ℕ) (tiles : Fin l → WangTile) : IsMergedLeftWangTile l tiles =
    (IsMergedWangTile l tiles ∧ ∀ h : 0 < l, (tiles ⟨0, h⟩).left = .sharp) := rfl

/-- Logical equivalence unfolding `IsMergedLeftWangTile`. -/
theorem isMergedLeftWangTile_iff {l : ℕ} {tiles : Fin l → WangTile} : IsMergedLeftWangTile l tiles ↔
    IsMergedWangTile l tiles ∧ ∀ h : 0 < l, (tiles ⟨0, h⟩).left = .sharp := Iff.rfl

/-- Decidability of `IsMergedLeftWangTile l`. -/
instance instDecidablePredIsMergedLeftWangTile (l : ℕ) :
    DecidablePred (IsMergedLeftWangTile l) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Finset of all horizontally merged Wang tiles of width `l`. -/
def mergedWangTiles (l : ℕ) : Finset (Fin l → WangTile) := Finset.univ.filter (IsMergedWangTile l)

/-- Definitional unfolding of `mergedWangTiles`. -/
theorem mergedWangTiles_def (l : ℕ) : mergedWangTiles l = Finset.univ.filter (IsMergedWangTile l) :=
  rfl

/-- Membership characterization for `mergedWangTiles`. -/
@[simp, grind =]
theorem mem_mergedWangTiles_iff {l : ℕ} {tiles : Fin l → WangTile} : tiles ∈ mergedWangTiles l ↔
    IsMergedWangTile l tiles := by simp only [mergedWangTiles_def, Finset.mem_filter,
      Finset.mem_univ, true_and]

/-- Finset of all left-boundary-constrained horizontally merged Wang tiles of width `l`. -/
def mergedLeftWangTiles (l : ℕ) : Finset (Fin l → WangTile) :=
  Finset.univ.filter (IsMergedLeftWangTile l)

/-- Definitional unfolding of `mergedLeftWangTiles`. -/
theorem mergedLeftWangTiles_def (l : ℕ) :
    mergedLeftWangTiles l = Finset.univ.filter (IsMergedLeftWangTile l) := rfl

/-- Membership characterization for `mergedLeftWangTiles`. -/
@[simp, grind =]
theorem mem_mergedLeftWangTiles_iff {l : ℕ} {tiles : Fin l → WangTile} :
    tiles ∈ mergedLeftWangTiles l ↔ IsMergedLeftWangTile l tiles := by
  simp only [mergedLeftWangTiles_def, Finset.mem_filter, Finset.mem_univ, true_and]

private def tilesWithLeft (c : WangEdgeLabel) : Finset WangTile :=
  kingWangTileSet.filter fun t ↦ t.left = c

private lemma card_tilesWithLeft (c : WangEdgeLabel) : (tilesWithLeft c).card = 2 := by
  cases c <;> decide

private lemma isMergedWangTile_snoc_iff {n : ℕ} {s : Fin (n + 1) → WangTile} {x : WangTile} :
    IsMergedWangTile (n + 2) (Fin.snoc s x) ↔
      IsMergedWangTile (n + 1) s ∧ x ∈ kingWangTileSet ∧ (s (Fin.last n)).right = x.left := by
  rw [isMergedWangTile_succ_iff, isMergedWangTile_succ_iff]; constructor
  · rintro ⟨hm, hs⟩
    refine ⟨⟨fun i ↦ by simpa [Fin.snoc_castSucc] using hm i.castSucc, fun i ↦ by
        have h := hs i.castSucc; rw [show (i.castSucc : Fin (n + 1)).succ = i.succ.castSucc from
          Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc] at h; exact h⟩,
      by simpa [Fin.snoc_last] using hm (Fin.last (n + 1)),
      by have h := hs (Fin.last n); rw [show (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1)
        from Fin.ext (by simp), Fin.snoc_castSucc, Fin.snoc_last] at h; exact h⟩
  · rintro ⟨⟨hsm, hss⟩, hx, hjoin⟩
    refine ⟨Fin.lastCases (by rw [Fin.snoc_last]; exact hx) (fun i ↦ by
        rw [Fin.snoc_castSucc]; exact hsm i),
      fun i ↦ Fin.lastCases (by rw [show (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) from
        Fin.ext (by simp), Fin.snoc_castSucc, Fin.snoc_last]; exact hjoin) (fun j ↦ by
        rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hss j) i⟩

private lemma card_snoc_merged {n : ℕ} (P : (Fin (n + 1) → WangTile) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun t : Fin (n + 2) → WangTile ↦ IsMergedWangTile (n + 2) t ∧
      P (Fin.init t)).card = 2 * (Finset.univ.filter fun s : Fin (n + 1) → WangTile ↦
      IsMergedWangTile (n + 1) s ∧ P s).card := by
  let S₀ := Finset.univ.filter fun s : Fin (n + 1) → WangTile ↦ IsMergedWangTile (n + 1) s ∧ P s
  have hc := Fintype.card_congr ({
    toFun := fun t ↦ let ht := (Finset.mem_filter.mp t.2).2
      let hd := isMergedWangTile_snoc_iff.mp ((Fin.snoc_init_self t.1).symm ▸ ht.1)
      ⟨⟨Fin.init t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.1, ht.2⟩⟩,
        ⟨t.1 (Fin.last (n + 1)), Finset.mem_filter.mpr ⟨hd.2.1, hd.2.2.symm⟩⟩⟩
    invFun := fun sx ↦ ⟨Fin.snoc sx.1.1 sx.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isMergedWangTile_snoc_iff.mpr ⟨(Finset.mem_filter.mp sx.1.2).2.1,
        (Finset.mem_filter.mp sx.2.2).1, (Finset.mem_filter.mp sx.2.2).2.symm⟩,
      by simpa using (Finset.mem_filter.mp sx.1.2).2.2⟩⟩
    left_inv := fun t ↦ Subtype.ext (Fin.snoc_init_self t.1)
    right_inv := fun ⟨s, x⟩ ↦ by
      have h1 : Fin.init (Fin.snoc (α := fun _ ↦ WangTile) s.1 x.1) = s.1 := by simp
      exact Sigma.ext (Subtype.ext h1) ((Subtype.heq_iff_coe_eq fun y ↦ by simp [tilesWithLeft,
        h1]).mpr (by simp)) } : ↥(Finset.univ.filter fun t : Fin (n + 2) → WangTile ↦
          IsMergedWangTile (n + 2) t ∧ P (Fin.init t)) ≃
      Σ s : ↥S₀, ↥(tilesWithLeft (s.1 (Fin.last n)).right))
  rw [Fintype.card_coe, Fintype.card_sigma, Finset.sum_congr rfl fun s _ ↦ by
    rw [Fintype.card_coe, card_tilesWithLeft], Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_comm] at hc; exact hc

/-- Exact cardinality of the width-`l` merged Wang tile set: `|𝒯^{(l)}| = 2^{l + 1}` for `l ≥ 1`. -/
theorem card_mergedWangTiles (l : ℕ) (hl : 1 ≤ l) : (mergedWangTiles l).card = 2 ^ (l + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction k with
  | zero =>
    have hc := Fintype.card_congr ({
      toFun := fun t ↦ ⟨t.1 0, (mem_mergedWangTiles_iff.mp t.2).1 0⟩
      invFun := fun x ↦ ⟨fun _ ↦ x.1, mem_mergedWangTiles_iff.mpr ⟨fun _ ↦ x.2, fun i h ↦ by
        omega⟩⟩
      left_inv := fun t ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ Subtype.ext rfl } : ↥(mergedWangTiles 1) ≃ ↥kingWangTileSet)
    rw [Fintype.card_coe, Fintype.card_coe, card_kingWangTileSet] at hc; simpa using hc
  | succ k ih =>
    have hs := card_snoc_merged (n := k) (fun _ ↦ True)
    rw [show (Finset.univ.filter fun t : Fin (k + 2) → WangTile ↦ IsMergedWangTile (k + 2) t ∧ True)
        = mergedWangTiles (k + 2) from by ext; simp, show (Finset.univ.filter fun s : Fin (k + 1)
        → WangTile ↦ IsMergedWangTile (k + 1) s ∧ True) = mergedWangTiles (k + 1) from by
        ext; simp] at hs; rw [show k + 1 + 1 = k + 2 from rfl, hs, ih (by omega)]; ring

/-- Exact cardinality of the left-boundary-constrained width-`l` merged Wang tile set:
`|𝒯_0^{(l)}| = 2^l` for `l ≥ 1`. -/
theorem card_mergedLeftWangTiles (l : ℕ) (hl : 1 ≤ l) : (mergedLeftWangTiles l).card = 2 ^ l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction k with
  | zero =>
    have hc := Fintype.card_congr ({
      toFun := fun t ↦ ⟨t.1 0, Finset.mem_filter.mpr
        ⟨(mem_mergedLeftWangTiles_iff.mp t.2).1.1 0, (mem_mergedLeftWangTiles_iff.mp t.2).2
          (by omega)⟩⟩
      invFun := fun x ↦ ⟨fun _ ↦ x.1, mem_mergedLeftWangTiles_iff.mpr
        ⟨⟨fun _ ↦ (Finset.mem_filter.mp x.2).1, fun i hi ↦ by omega⟩,
          fun _ ↦ (Finset.mem_filter.mp x.2).2⟩⟩
      left_inv := fun t ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ Subtype.ext rfl } : ↥(mergedLeftWangTiles 1) ≃ ↥(tilesWithLeft .sharp))
    rw [Fintype.card_coe, Fintype.card_coe, card_tilesWithLeft] at hc; simpa using hc
  | succ k ih =>
    have hs := card_snoc_merged (n := k) fun s ↦ (s ⟨0, Nat.zero_lt_succ _⟩).left = .sharp
    have hf : ∀ m : ℕ, (Finset.univ.filter fun s : Fin (m + 1) → WangTile ↦ IsMergedWangTile (m + 1)
        s ∧ (s ⟨0, Nat.zero_lt_succ _⟩).left = .sharp) = mergedLeftWangTiles (m + 1) := fun m ↦ by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mergedLeftWangTiles_iff,
        isMergedLeftWangTile_iff]
      exact and_congr_right fun _ ↦ ⟨fun h _ ↦ h, fun h ↦ h (Nat.zero_lt_succ _)⟩
    rw [show (Finset.univ.filter fun t : Fin (k + 2) → WangTile ↦ IsMergedWangTile (k + 2) t ∧
      (Fin.init t ⟨0, Nat.zero_lt_succ _⟩).left = .sharp) = mergedLeftWangTiles (k + 2) from by
        rw [← hf (k + 1)]; congr 1, hf k] at hs; rw [show k + 1 + 1 = k + 2 from rfl, hs, ih
          (by omega)]; ring

/-- Width-2 merged Wang tile set has cardinality `8`. -/
theorem card_mergedWangTiles_two : (mergedWangTiles 2).card = 8 := by
  simpa using card_mergedWangTiles 2 (by omega)

/-- Explicit membership of the two width-2 merged tiles `[wangKingTile, wangLeftTile]` and
`[wangTopRightTile, wangLeftTile]` omitted from the width-2 list in the source paper. -/
theorem mergedWangTiles_two_omitted_mem : ![wangKingTile, wangLeftTile] ∈ mergedWangTiles 2 ∧
    ![wangTopRightTile, wangLeftTile] ∈ mergedWangTiles 2 := by
  constructor <;> rw [mem_mergedWangTiles_iff, isMergedWangTile_succ_iff] <;>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;> simp)

/-- Complete 8-element characterization of `mergedWangTiles 2`. -/
theorem mergedWangTiles_two_eq : mergedWangTiles 2 =
    { ![wangUnitTile, wangUnitTile], ![wangUnitTile, wangLeftTile],
      ![wangLeftTile, wangKingTile], ![wangLeftTile, wangTopRightTile],
      ![wangKingTile, wangUnitTile], ![wangTopRightTile, wangUnitTile],
      ![wangKingTile, wangLeftTile], ![wangTopRightTile, wangLeftTile] } := by
  ext t; rw [mem_mergedWangTiles_iff, isMergedWangTile_succ_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨hm, hs⟩; have h0 := hm 0; have h1 := hm 1; have hs0 : (t 0).right = (t 1).left := hs 0
    rw [mem_kingWangTileSet_iff] at h0 h1
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;> rw [h0, h1] at hs0
    all_goals first | (exfalso; revert hs0; decide) |
      (rw [show t = ![t 0, t 1] from funext fun i ↦ by fin_cases i <;> rfl, h0, h1]; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;> simp)

end MergedWangTiles

/-! ### Vertical Alphabets, Fibonacci Cardinalities, and Merged State-Tensor Size -/

section VerticalAlphabets

/-- Predicate asserting that a width-`l` vertical edge word has no two adjacent `1` labels. -/
def IsNoAdjacentOne (l : ℕ) (w : Fin l → WangEdgeLabel) : Prop :=
  ∀ i : Fin l, ∀ hi : i.1 + 1 < l, ¬ (w i = .one ∧ w ⟨i.1 + 1, hi⟩ = .one)

/-- Definitional unfolding of `IsNoAdjacentOne`. -/
theorem isNoAdjacentOne_def (l : ℕ) (w : Fin l → WangEdgeLabel) : IsNoAdjacentOne l w =
    (∀ i : Fin l, ∀ hi : i.1 + 1 < l, ¬ (w i = .one ∧ w ⟨i.1 + 1, hi⟩ = .one)) := rfl

/-- Logical equivalence unfolding `IsNoAdjacentOne`. -/
theorem isNoAdjacentOne_iff {l : ℕ} {w : Fin l → WangEdgeLabel} : IsNoAdjacentOne l w ↔
    ∀ i : Fin l, ∀ hi : i.1 + 1 < l, ¬ (w i = .one ∧ w ⟨i.1 + 1, hi⟩ = .one) := Iff.rfl

/-- Successor-width characterization of `IsNoAdjacentOne (n + 1)` using `Fin.castSucc` and
`Fin.succ`. -/
theorem isNoAdjacentOne_succ_iff {n : ℕ} {w : Fin (n + 1) → WangEdgeLabel} :
    IsNoAdjacentOne (n + 1) w ↔ ∀ i : Fin n, ¬ (w i.castSucc = .one ∧ w i.succ = .one) :=
  ⟨fun h i ↦ h i.castSucc (Nat.succ_lt_succ i.isLt),
    fun h i hi ↦ h ⟨i.1, Nat.lt_of_succ_lt_succ hi⟩⟩

/-- Decidability of `IsNoAdjacentOne l`. -/
instance instDecidablePredIsNoAdjacentOne (l : ℕ) : DecidablePred (IsNoAdjacentOne l) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ : Fin l, _))

/-- The width-`l` vertical alphabet `Θ^{(l)}` consisting of edge words without adjacent `1`s. -/
def vertAlphabet (l : ℕ) : Finset (Fin l → WangEdgeLabel) := Finset.univ.filter (IsNoAdjacentOne l)

/-- Definitional unfolding of `vertAlphabet`. -/
theorem vertAlphabet_def (l : ℕ) : vertAlphabet l = Finset.univ.filter (IsNoAdjacentOne l) := rfl

/-- Membership characterization for `vertAlphabet`. -/
@[simp, grind =]
theorem mem_vertAlphabet_iff {l : ℕ} {w : Fin l → WangEdgeLabel} : w ∈ vertAlphabet l ↔
    IsNoAdjacentOne l w := by simp only [vertAlphabet_def, Finset.mem_filter, Finset.mem_univ,
      true_and]

private lemma isNoAdjacentOne_top_of_merged {l : ℕ} {t : Fin l → WangTile}
    (ht : IsMergedWangTile l t) : IsNoAdjacentOne l (fun i ↦ (t i).top) := by
  intro i hi ⟨h1, h2⟩; dsimp only at h1 h2; have hm1 := ht.1 i; have hm2 := ht.1 ⟨i.1 + 1, hi⟩
  have hs := ht.2 i hi; rw [mem_kingWangTileSet_iff] at hm1 hm2
  rcases hm1 with hti | hti | hti | hti <;> rw [hti] at h1 hs
  · rcases hm2 with htj | htj | htj | htj <;> rw [htj] at h2 hs <;> simp at h2 hs
  all_goals simp at h1

private lemma isNoAdjacentOne_bottom_of_merged {l : ℕ} {t : Fin l → WangTile}
    (ht : IsMergedWangTile l t) : IsNoAdjacentOne l (fun i ↦ (t i).bottom) := by
  intro i hi ⟨h1, h2⟩; dsimp only at h1 h2; have hm1 := ht.1 i; have hm2 := ht.1 ⟨i.1 + 1, hi⟩
  have hs := ht.2 i hi; rw [mem_kingWangTileSet_iff] at hm1 hm2
  rcases hm1 with hti | hti | hti | hti <;> rw [hti] at h1 hs
  · simp at h1
  · rcases hm2 with htj | htj | htj | htj <;> rw [htj] at h2 hs <;> simp at h2 hs
  all_goals simp at h1

private def liftTile (kingTile : WangTile) {l : ℕ} (w : Fin l → WangEdgeLabel)
    (i : Fin l) : WangTile :=
  if w i = .one then kingTile
  else if h : i.1 + 1 < l then
    if w ⟨i.1 + 1, h⟩ = .one then wangLeftTile else wangUnitTile
  else wangUnitTile

private lemma liftTile_isMerged {kingTile : WangTile} (hkm : kingTile ∈ kingWangTileSet)
    (hkl : kingTile.left = .one) (hkr : kingTile.right = .sharp)
    {l : ℕ} {w : Fin l → WangEdgeLabel} (hw : IsNoAdjacentOne l w) :
    IsMergedWangTile l (liftTile kingTile w) := by
  refine ⟨fun i ↦ by unfold liftTile; split_ifs <;> simp [hkm], fun i hi ↦ ?_⟩
  let j : Fin l := ⟨i.1 + 1, hi⟩
  have hRs : w j ≠ .one → (liftTile kingTile w j).left = .sharp := fun hc ↦ by
    unfold liftTile; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)]; split_ifs <;> rfl
  by_cases hwi : w i = .one
  · rw [show liftTile kingTile w i = kingTile by simp [liftTile, hwi], hkr, hRs fun hj ↦ hw i hi
      ⟨hwi, hj⟩]
  · by_cases hwj : w j = .one
    · rw [show liftTile kingTile w i = wangLeftTile by unfold liftTile; simp [hwi, hi, hwj, j],
        show liftTile kingTile w j = kingTile by simp [liftTile, hwj], wangLeftTile_right, hkl]
    · rw [show liftTile kingTile w i = wangUnitTile by unfold liftTile; simp [hwi, hi, hwj, j],
        wangUnitTile_right, hRs hwj]

private lemma liftTile_top_eq {l : ℕ} (w : Fin l → WangEdgeLabel) :
    (fun i ↦ (liftTile wangKingTile w i).top) = w := by
  funext i; unfold liftTile; cases w i <;> [(simp; split_ifs <;> rfl); simp]

private lemma liftTile_bot_eq {l : ℕ} (w : Fin l → WangEdgeLabel) :
    (fun i ↦ (liftTile wangTopRightTile w i).bottom) = w := by
  funext i; unfold liftTile; cases w i <;> [(simp; split_ifs <;> rfl); simp]

/-- For every `l : ℕ`, `vertAlphabet l` equals the image of top-edge profiles of
`mergedWangTiles l`. -/
theorem vertAlphabet_eq_image_top (l : ℕ) :
    vertAlphabet l = (mergedWangTiles l).image fun t i ↦ (t i).top := by
  ext w; rw [mem_vertAlphabet_iff, Finset.mem_image]; exact ⟨fun hw ↦ ⟨liftTile wangKingTile w,
    mem_mergedWangTiles_iff.mpr (liftTile_isMerged (by simp) rfl rfl hw), liftTile_top_eq w⟩,
    fun ⟨_, ht, hEq⟩ ↦ hEq ▸ isNoAdjacentOne_top_of_merged (mem_mergedWangTiles_iff.mp ht)⟩

/-- For every `l : ℕ`, `vertAlphabet l` equals the image of bottom-edge profiles of
`mergedWangTiles l`. -/
theorem vertAlphabet_eq_image_bottom (l : ℕ) :
    vertAlphabet l = (mergedWangTiles l).image fun t i ↦ (t i).bottom := by
  ext w; rw [mem_vertAlphabet_iff, Finset.mem_image]; exact ⟨fun hw ↦ ⟨liftTile wangTopRightTile w,
    mem_mergedWangTiles_iff.mpr (liftTile_isMerged (by simp) rfl rfl hw), liftTile_bot_eq w⟩,
    fun ⟨_, ht, hEq⟩ ↦ hEq ▸ isNoAdjacentOne_bottom_of_merged (mem_mergedWangTiles_iff.mp ht)⟩

/-- Word `w` lies in `vertAlphabet l` iff it is the top-edge profile of some
`t ∈ mergedWangTiles l`. -/
theorem mem_vertAlphabet_iff_exists_top (l : ℕ) (w : Fin l → WangEdgeLabel) :
    w ∈ vertAlphabet l ↔ ∃ t ∈ mergedWangTiles l, (fun i ↦ (t i).top) = w := by
  rw [vertAlphabet_eq_image_top l, Finset.mem_image]

/-- Word `w` lies in `vertAlphabet l` iff it is the bottom-edge profile of some
`t ∈ mergedWangTiles l`. -/
theorem mem_vertAlphabet_iff_exists_bottom (l : ℕ) (w : Fin l → WangEdgeLabel) :
    w ∈ vertAlphabet l ↔ ∃ t ∈ mergedWangTiles l, (fun i ↦ (t i).bottom) = w := by
  rw [vertAlphabet_eq_image_bottom l, Finset.mem_image]

private lemma isNoAdjacentOne_snoc_sharp {k : ℕ} {u : Fin (k + 1) → WangEdgeLabel} :
    IsNoAdjacentOne (k + 2) (Fin.snoc u .sharp) ↔ IsNoAdjacentOne (k + 1) u := by
  rw [isNoAdjacentOne_succ_iff, isNoAdjacentOne_succ_iff]; constructor
  · intro h i; have h' := h i.castSucc; rwa [show (i.castSucc : Fin (k + 1)).succ =
      i.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc] at h'
  · exact fun hu ↦ Fin.lastCases (by rw [show (Fin.last k : Fin (k + 1)).succ =
      Fin.last (k + 1) from Fin.ext (by simp), Fin.snoc_last]; simp) (fun j ↦ by
      rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hu j)

private lemma isNoAdjacentOne_snoc_sharp_one {k : ℕ} {u : Fin k → WangEdgeLabel} :
    IsNoAdjacentOne (k + 2) (Fin.snoc (Fin.snoc u .sharp) .one) ↔ IsNoAdjacentOne k u := by
  cases k with
  | zero =>
    refine ⟨fun _ i _ ↦ Fin.elim0 i, fun _ i hi ↦ ?_⟩; fin_cases i <;> [simp [Fin.snoc]; simp at hi]
  | succ k' =>
    rw [isNoAdjacentOne_succ_iff, isNoAdjacentOne_succ_iff]; constructor
    · intro h i; have h' := h i.castSucc.castSucc; rwa [show i.castSucc.castSucc.succ =
        i.succ.castSucc.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc] at h'
    · exact fun hu ↦ Fin.lastCases (by rw [show (Fin.last (k' + 1) : Fin (k' + 2)).succ =
        Fin.last (k' + 2) from Fin.ext (by simp), Fin.snoc_castSucc, Fin.snoc_last]; simp)
        (Fin.lastCases (by rw [show (Fin.last k' : Fin (k' + 1)).castSucc.succ =
          (Fin.last (k' + 1) : Fin (k' + 2)).castSucc from Fin.ext (by simp), Fin.snoc_castSucc,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; simp) (fun r ↦ by
          rw [show r.castSucc.castSucc.succ = r.succ.castSucc.castSucc from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hu r))

private lemma snoc_init_sharp_one_eq {k : ℕ} {w : Fin (k + 2) → WangEdgeLabel}
    (hw : IsNoAdjacentOne (k + 2) w) (hlast : w (Fin.last (k + 1)) = .one) :
    Fin.snoc (Fin.snoc (Fin.init (Fin.init w)) .sharp) .one = w := by
  have hpen : Fin.init w (Fin.last k) = .sharp := by
    cases h : Fin.init w (Fin.last k)
    · rfl
    · exact False.elim (hw (Fin.last k).castSucc (by simp) ⟨h, by simpa [Fin.last] using hlast⟩)
  have h1 := Fin.snoc_init_self (Fin.init w); rw [hpen] at h1
  have h2 := Fin.snoc_init_self w; rw [hlast] at h2; rw [h1, h2]

/-- Exact Fibonacci cardinality of the vertical alphabet: `|Θ^{(l)}| = F_{l + 2}`. -/
theorem card_vertAlphabet (l : ℕ) : (vertAlphabet l).card = Nat.fib (l + 2) := by
  induction l using Nat.twoStepInduction with
  | zero =>
    rw [show vertAlphabet 0 = {Fin.elim0} from by
      ext w
      simp only [mem_vertAlphabet_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i _ ↦ Fin.elim0 i⟩,
      Finset.card_singleton]; rfl
  | one =>
    rw [show vertAlphabet 1 = {fun _ ↦ .sharp, fun _ ↦ .one} from by
      ext w; simp only [mem_vertAlphabet_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ by cases h : w 0 <;> [left; right] <;> (funext i; fin_cases i; exact h),
        fun _ i hi ↦ by omega⟩, Finset.card_pair (fun h ↦ by simpa using congrFun h 0)]; rfl
  | more k ih₀ ih₁ =>
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun w : Fin (k + 2) → WangEdgeLabel ↦ w (Fin.last (k + 1)) = .sharp)
      (s := vertAlphabet (k + 2))
    have hc1 := Fintype.card_congr ({
      toFun := fun w ↦ ⟨Fin.init w.1, by
        have hw := Finset.mem_filter.mp w.2; have hs := Fin.snoc_init_self w.1; rw [hw.2] at hs
        have hw1 := mem_vertAlphabet_iff.mp hw.1; rw [← hs] at hw1
        exact mem_vertAlphabet_iff.mpr (isNoAdjacentOne_snoc_sharp.mp hw1)⟩
      invFun := fun u ↦ ⟨Fin.snoc u.1 .sharp, Finset.mem_filter.mpr ⟨mem_vertAlphabet_iff.mpr
        (isNoAdjacentOne_snoc_sharp.mpr (mem_vertAlphabet_iff.mp u.2)), by simp⟩⟩
      left_inv := fun w ↦ Subtype.ext (by
        have hs := Fin.snoc_init_self w.1; rw [(Finset.mem_filter.mp w.2).2] at hs; exact hs)
      right_inv := fun _ ↦ Subtype.ext (by simp) } : ↥((vertAlphabet (k + 2)).filter fun w ↦
        w (Fin.last (k + 1)) = .sharp) ≃ ↥(vertAlphabet (k + 1)))
    have hc2 := Fintype.card_congr ({
      toFun := fun w ↦ ⟨Fin.init (Fin.init w.1), by
        have hw := Finset.mem_filter.mp w.2
        have hl : w.1 (Fin.last (k + 1)) = .one := by
          cases h : w.1 (Fin.last (k + 1)) <;> [exact False.elim (hw.2 h); rfl]
        have hw' := mem_vertAlphabet_iff.mp hw.1; rw [← snoc_init_sharp_one_eq hw' hl] at hw'
        exact mem_vertAlphabet_iff.mpr (isNoAdjacentOne_snoc_sharp_one.mp hw')⟩
      invFun := fun u ↦ ⟨Fin.snoc (Fin.snoc u.1 .sharp) .one, Finset.mem_filter.mpr
        ⟨mem_vertAlphabet_iff.mpr (isNoAdjacentOne_snoc_sharp_one.mpr
          (mem_vertAlphabet_iff.mp u.2)), by rw [Fin.snoc_last]; simp⟩⟩
      left_inv := fun w ↦ Subtype.ext (by
        have hw := Finset.mem_filter.mp w.2
        exact snoc_init_sharp_one_eq (mem_vertAlphabet_iff.mp hw.1) (by
          cases h : w.1 (Fin.last (k + 1)) <;> [exact False.elim (hw.2 h); exact h]))
      right_inv := fun _ ↦ Subtype.ext (by simp) } : ↥((vertAlphabet (k + 2)).filter fun w ↦
        ¬ w (Fin.last (k + 1)) = .sharp) ≃ ↥(vertAlphabet k))
    rw [Fintype.card_coe, Fintype.card_coe] at hc1 hc2
    rw [← hsplit, hc1, show #((vertAlphabet (k + 2)).filter fun a ↦ ¬ a (Fin.last (k + 1)) = .sharp)
        = (vertAlphabet k).card from hc2, ih₀, ih₁, show Nat.fib (k + 2 + 2) = Nat.fib (k + 2) +
        Nat.fib (k + 1 + 2) from by rw [Nat.fib_add_two (n := k + 2), show k + 2 + 1 = k + 1 + 2
          from by omega]]; omega

private lemma fib_add_two_lt_two_pow (n : ℕ) (hn : 2 ≤ n) : Nat.fib (n + 2) < 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih₀ ih₁ =>
    have h0 := ih₀ (by omega); have h1 := ih₁ (by omega)
    rw [show m + 2 + 2 = m + 4 from rfl] at h0; rw [show m + 1 + 2 = m + 3 from rfl,
      show m + 3 + 2 = m + 5 from rfl] at h1
    rw [show m + 2 + 2 + 2 = (m + 4) + 2 from rfl, show m + 2 + 2 = m + 4 from rfl, Nat.fib_add_two,
      show m + 4 + 1 = m + 5 from rfl, show (2 ^ (m + 4) : ℕ) = 2 ^ (m + 2) + 2 ^ (m + 2) +
        2 ^ (m + 3) from by ring]; omega

/-- Strict compression bound `|Θ^{(l)}| < 2^l` for all `l ≥ 2`. -/
theorem card_vertAlphabet_lt_two_pow (l : ℕ) (hl : 2 ≤ l) : (vertAlphabet l).card < 2 ^ l := by
  rw [card_vertAlphabet]; exact fib_add_two_lt_two_pow l hl

/-- Concrete cardinality `|Θ^{(2)}| = 3`. -/
theorem card_vertAlphabet_two : (vertAlphabet 2).card = 3 := by rw [card_vertAlphabet]; decide
/-- Concrete cardinality `|Θ^{(3)}| = 5`. -/
theorem card_vertAlphabet_three : (vertAlphabet 3).card = 5 := by rw [card_vertAlphabet]; decide
/-- Concrete cardinality `|Θ^{(4)}| = 8`. -/
theorem card_vertAlphabet_four : (vertAlphabet 4).card = 8 := by rw [card_vertAlphabet]; decide

/-- The left-boundary-constrained vertical alphabet `Θ_0^{(l)}`, defined as the top-edge
profiles of `mergedLeftWangTiles l`. -/
def vertAlphabetLeft (l : ℕ) : Finset (Fin l → WangEdgeLabel) :=
  (mergedLeftWangTiles l).image fun t i ↦ (t i).top

/-- Definitional unfolding of `vertAlphabetLeft`. -/
theorem vertAlphabetLeft_def (l : ℕ) :
    vertAlphabetLeft l = (mergedLeftWangTiles l).image fun t i ↦ (t i).top := rfl

private lemma left_sharp_forces_top_bot {t : WangTile} (hm : t ∈ kingWangTileSet)
    (hl : t.left = .sharp) : t.top = .sharp ∧ t.bottom = .sharp := by
  rw [mem_kingWangTileSet_iff] at hm; rcases hm with rfl | rfl | rfl | rfl <;> simp_all

private lemma liftTile_left_zero (kt : WangTile) {l : ℕ} (hl : 1 ≤ l)
    {w : Fin l → WangEdgeLabel} (hw0 : w ⟨0, hl⟩ = .sharp) (h0 : 0 < l) :
    (liftTile kt w ⟨0, h0⟩).left = .sharp := by
  rw [show (⟨0, h0⟩ : Fin l) = ⟨0, hl⟩ from rfl]; unfold liftTile; split_ifs with h1
  · exact False.elim (by simp [hw0] at h1)
  all_goals simp

/-- Characterization of `vertAlphabetLeft l` for `l ≥ 1` as the words in `vertAlphabet l` whose
first label is `♯`. -/
theorem vertAlphabetLeft_eq_filter (l : ℕ) (hl : 1 ≤ l) :
    vertAlphabetLeft l = (vertAlphabet l).filter fun w ↦ w ⟨0, hl⟩ = .sharp := by
  ext w; rw [vertAlphabetLeft_def, Finset.mem_image, Finset.mem_filter, mem_vertAlphabet_iff]
  exact ⟨fun ⟨t, ht, hEq⟩ ↦ hEq ▸ ⟨isNoAdjacentOne_top_of_merged (mem_mergedLeftWangTiles_iff.mp
    ht).1, (left_sharp_forces_top_bot ((mem_mergedLeftWangTiles_iff.mp ht).1.1 ⟨0, hl⟩)
      ((mem_mergedLeftWangTiles_iff.mp ht).2 hl)).1⟩, fun ⟨hw, hw0⟩ ↦ ⟨liftTile wangKingTile w,
    mem_mergedLeftWangTiles_iff.mpr ⟨liftTile_isMerged (by simp) rfl rfl hw,
      liftTile_left_zero wangKingTile hl hw0⟩, liftTile_top_eq w⟩⟩

/-- For every `l ≥ 1`, `vertAlphabetLeft l` also equals the image of bottom-edge profiles of
`mergedLeftWangTiles l`. -/
theorem vertAlphabetLeft_eq_image_bottom (l : ℕ) (hl : 1 ≤ l) :
    vertAlphabetLeft l = (mergedLeftWangTiles l).image fun t i ↦ (t i).bottom := by
  rw [vertAlphabetLeft_eq_filter l hl]; ext w; rw [Finset.mem_filter, mem_vertAlphabet_iff,
    Finset.mem_image]
  exact ⟨fun ⟨hw, hw0⟩ ↦ ⟨liftTile wangTopRightTile w, mem_mergedLeftWangTiles_iff.mpr
    ⟨liftTile_isMerged (by simp) rfl rfl hw, liftTile_left_zero wangTopRightTile hl hw0⟩,
    liftTile_bot_eq w⟩, fun ⟨t, ht, hEq⟩ ↦ hEq ▸ ⟨isNoAdjacentOne_bottom_of_merged
      (mem_mergedLeftWangTiles_iff.mp ht).1, (left_sharp_forces_top_bot
        ((mem_mergedLeftWangTiles_iff.mp ht).1.1 ⟨0, hl⟩)
        ((mem_mergedLeftWangTiles_iff.mp ht).2 hl)).2⟩⟩

/-- Exact Fibonacci cardinality of the left-boundary-constrained vertical alphabet:
`|Θ_0^{(l)}| = F_{l + 1}` for `l ≥ 1`. -/
theorem card_vertAlphabetLeft (l : ℕ) (hl : 1 ≤ l) :
    (vertAlphabetLeft l).card = Nat.fib (l + 1) := by
  rw [vertAlphabetLeft_eq_filter l hl]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  cases k with
  | zero => rw [show ((vertAlphabet 1).filter fun w ↦ w ⟨0, Nat.one_pos⟩ = .sharp) =
      {fun _ ↦ .sharp} from by ext w; simp only [Finset.mem_filter, mem_vertAlphabet_iff,
        Finset.mem_singleton]; exact ⟨fun ⟨_, h0⟩ ↦ funext fun i ↦ by fin_cases i; exact h0,
        fun hw ↦ ⟨fun i hi ↦ by omega, by simp [hw]⟩⟩, Finset.card_singleton]; rfl
  | succ k =>
    have hc : ∀ {u : Fin (k + 1) → WangEdgeLabel},
        IsNoAdjacentOne (k + 2) (Fin.cons .sharp u) ↔ IsNoAdjacentOne (k + 1) u := by
      intro u; rw [isNoAdjacentOne_succ_iff, isNoAdjacentOne_succ_iff]
      exact ⟨fun h i ↦ by simpa [Fin.cons_succ] using h i.succ,
        fun hu ↦ Fin.cases (by simp) (fun j ↦ by simpa [Fin.cons_succ] using hu j)⟩
    have hc' := Fintype.card_congr ({
      toFun := fun w ↦ ⟨Fin.tail w.1, by
        have hw := Finset.mem_filter.mp w.2; have h0 : w.1 0 = .sharp := hw.2
        have hceq := Fin.cons_self_tail w.1; rw [h0] at hceq
        have hw1 := mem_vertAlphabet_iff.mp hw.1; rw [← hceq] at hw1
        exact mem_vertAlphabet_iff.mpr (hc.mp hw1)⟩
      invFun := fun u ↦ ⟨Fin.cons .sharp u.1, Finset.mem_filter.mpr
        ⟨mem_vertAlphabet_iff.mpr (hc.mpr (mem_vertAlphabet_iff.mp u.2)), rfl⟩⟩
      left_inv := fun w ↦ Subtype.ext (by
        have h0 : w.1 0 = .sharp := (Finset.mem_filter.mp w.2).2
        have hceq := Fin.cons_self_tail w.1; rw [h0] at hceq; exact hceq)
      right_inv := fun _ ↦ Subtype.ext (by simp) } : ↥((vertAlphabet (k + 2)).filter fun w ↦
        w ⟨0, Nat.zero_lt_succ _⟩ = .sharp) ≃ ↥(vertAlphabet (k + 1)))
    rw [Fintype.card_coe, Fintype.card_coe, card_vertAlphabet] at hc'; exact hc'

/-- Concrete values of `|Θ_0^{(l)}|` for `l = 1, 2, 3, 4`: `1, 2, 3, 5`. -/
theorem card_vertAlphabetLeft_one_to_four :
    (vertAlphabetLeft 1).card = 1 ∧ (vertAlphabetLeft 2).card = 2 ∧
      (vertAlphabetLeft 3).card = 3 ∧ (vertAlphabetLeft 4).card = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [card_vertAlphabetLeft _ (by omega)]; decide

/-- Size of the state tensor for a width-`m` region (`m ≥ 1`) after horizontal merging by blocks
of width `4`, matching `2 · |Θ_0^{(m₀)}| · |Θ^{(4)}|^{m₁}` for `m = 4 m₁ + m₀` (`1 ≤ m₀ ≤ 4`). -/
def mergedStateTensorSize (m : ℕ) : ℕ := if m = 0 then 0 else
  2 * (vertAlphabetLeft ((m - 1) % 4 + 1)).card * (vertAlphabet 4).card ^ ((m - 1) / 4)

/-- Definitional unfolding of `mergedStateTensorSize`. -/
theorem mergedStateTensorSize_def (m : ℕ) :
    mergedStateTensorSize m = if m = 0 then 0 else 2 *
      (vertAlphabetLeft ((m - 1) % 4 + 1)).card * (vertAlphabet 4).card ^ ((m - 1) / 4) := rfl

/-- Merged state-tensor size when `m = 4 * m₁` (`m₁ ≥ 1`): `10 * 8 ^ (m₁ - 1)`. -/
theorem mergedStateTensorSize_four_mul (m₁ : ℕ) (hm₁ : 1 ≤ m₁) : mergedStateTensorSize (4 * m₁) =
    10 * 8 ^ (m₁ - 1) := by rw [mergedStateTensorSize_def, ite_eq_right_iff.mpr (fun _ ↦ by
      omega), show (4 * m₁ - 1) % 4 + 1 = 4 by omega, show (4 * m₁ - 1) / 4 = m₁ - 1 by omega,
      card_vertAlphabet_four, card_vertAlphabetLeft_one_to_four.2.2.2]

/-- Merged state-tensor size when `m = 4 * m₁ + 1`: `2 * 8 ^ m₁`. -/
theorem mergedStateTensorSize_four_mul_add_one (m₁ : ℕ) : mergedStateTensorSize (4 * m₁ + 1) =
    2 * 8 ^ m₁ := by rw [mergedStateTensorSize_def, ite_eq_right_iff.mpr (fun _ ↦ by omega), show
      (4 * m₁ + 1 - 1) % 4 + 1 = 1 by omega, show (4 * m₁ + 1 - 1) / 4 = m₁ by omega,
      card_vertAlphabet_four, card_vertAlphabetLeft_one_to_four.1]

/-- Merged state-tensor size when `m = 4 * m₁ + 2`: `4 * 8 ^ m₁`. -/
theorem mergedStateTensorSize_four_mul_add_two (m₁ : ℕ) : mergedStateTensorSize (4 * m₁ + 2) =
    4 * 8 ^ m₁ := by rw [mergedStateTensorSize_def, ite_eq_right_iff.mpr (fun _ ↦ by omega), show
      (4 * m₁ + 2 - 1) % 4 + 1 = 2 by omega, show (4 * m₁ + 2 - 1) / 4 = m₁ by omega,
      card_vertAlphabet_four, card_vertAlphabetLeft_one_to_four.2.1]

/-- Merged state-tensor size when `m = 4 * m₁ + 3`: `6 * 8 ^ m₁`. -/
theorem mergedStateTensorSize_four_mul_add_three (m₁ : ℕ) : mergedStateTensorSize (4 * m₁ + 3) =
    6 * 8 ^ m₁ := by rw [mergedStateTensorSize_def, ite_eq_right_iff.mpr (fun _ ↦ by omega), show
      (4 * m₁ + 3 - 1) % 4 + 1 = 3 by omega, show (4 * m₁ + 3 - 1) / 4 = m₁ by omega,
      card_vertAlphabet_four, card_vertAlphabetLeft_one_to_four.2.2.1]

/-- Width-39 benchmark: `mergedStateTensorSize 39 = 6 * 8 ^ 9`. -/
theorem mergedStateTensorSize_39 : mergedStateTensorSize 39 = 6 * 8 ^ 9 :=
  show mergedStateTensorSize (4 * 9 + 3) = 6 * 8 ^ 9 from mergedStateTensorSize_four_mul_add_three 9

/-- Exact numerical value and bound `mergedStateTensorSize 39 = 805306368 < 2 ^ 39`. -/
theorem mergedStateTensorSize_39_lt : mergedStateTensorSize 39 = 805306368 ∧
    mergedStateTensorSize 39 < 2 ^ 39 := by rw [mergedStateTensorSize_39]; norm_num

end VerticalAlphabets

/-! ### Transfer-Matrix Tensor-Network Contraction -/

section TransferMatrix

/-- The all-`♯` boundary word in `vertAlphabet w`. -/
def allSharpVert (w : ℕ) : vertAlphabet w := ⟨fun _ ↦ .sharp, mem_vertAlphabet_iff.mpr fun _ _
  ⟨h1, _⟩ ↦ by cases h1⟩

/-- Definitional unfolding of `allSharpVert`. -/
theorem allSharpVert_def (w : ℕ) : (allSharpVert w).1 = fun _ ↦ .sharp := rfl

/-- Entrywise evaluation of `allSharpVert`. -/
@[simp, grind =]
theorem allSharpVert_apply (w : ℕ) (i : Fin w) : (allSharpVert w).1 i = .sharp := rfl

/-- Horizontally merged rows of width `w` satisfying both left and right `♯` boundary
conditions. -/
def boundaryMergedWangTiles (w : ℕ) : Finset (Fin w → WangTile) := (mergedLeftWangTiles w).filter
  fun t ↦ ∀ h : 0 < w, (t ⟨w - 1, Nat.sub_lt h Nat.one_pos⟩).right = .sharp

/-- Definitional unfolding of `boundaryMergedWangTiles`. -/
theorem boundaryMergedWangTiles_def (w : ℕ) : boundaryMergedWangTiles w =
    (mergedLeftWangTiles w).filter fun t ↦ ∀ h : 0 < w, (t ⟨w - 1, Nat.sub_lt h
      Nat.one_pos⟩).right = .sharp := rfl

/-- Membership characterization for `boundaryMergedWangTiles`. -/
@[simp, grind =]
theorem mem_boundaryMergedWangTiles_iff {w : ℕ} {t : Fin w → WangTile} :
    t ∈ boundaryMergedWangTiles w ↔ IsMergedLeftWangTile w t ∧ ∀ h : 0 < w, (t ⟨w - 1,
      Nat.sub_lt h Nat.one_pos⟩).right = .sharp := by simp only [boundaryMergedWangTiles_def,
        Finset.mem_filter, mem_mergedLeftWangTiles_iff]

/-- Row-to-row transfer matrix over `vertAlphabet w`: entry `(u, v)` counts the number of
boundary-valid rows `t ∈ boundaryMergedWangTiles w` whose top-edge profile is `u` and
bottom-edge profile is `v`. -/
def wangTransferMatrix (w : ℕ) : Matrix (vertAlphabet w) (vertAlphabet w) ℕ := Matrix.of fun u v ↦
  ((boundaryMergedWangTiles w).filter fun t ↦ (fun i ↦ (t i).top) = u.1 ∧
    (fun i ↦ (t i).bottom) = v.1).card

/-- Definitional unfolding of `wangTransferMatrix`. -/
theorem wangTransferMatrix_def (w : ℕ) : wangTransferMatrix w = Matrix.of fun u v ↦
    ((boundaryMergedWangTiles w).filter fun t ↦ (fun i ↦ (t i).top) = u.1 ∧
      (fun i ↦ (t i).bottom) = v.1).card := rfl

/-- Entrywise evaluation of `wangTransferMatrix`. -/
@[simp, grind =]
theorem wangTransferMatrix_apply (w : ℕ) (u v : vertAlphabet w) : wangTransferMatrix w u v =
    ((boundaryMergedWangTiles w).filter fun t ↦ (fun i ↦ (t i).top) = u.1 ∧
      (fun i ↦ (t i).bottom) = v.1).card := rfl

private def IsValidStrip (w n : ℕ) (u v : vertAlphabet w)
    (g : Fin w → Fin (n + 1) → WangTile) : Prop :=
  (∀ j : Fin (n + 1), (fun i ↦ g i j) ∈ boundaryMergedWangTiles w) ∧
    (∀ (i : Fin w) (j : Fin n), (g i j.castSucc).bottom = (g i j.succ).top) ∧
    (fun i ↦ (g i 0).top) = u.1 ∧ (fun i ↦ (g i (Fin.last n)).bottom) = v.1

private instance instDecidablePredIsValidStrip (w n : ℕ) (u v : vertAlphabet w) :
    DecidablePred (IsValidStrip w n u v) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def wangStripTilings (w n : ℕ) (u v : vertAlphabet w) :
    Finset (Fin w → Fin (n + 1) → WangTile) := Finset.univ.filter (IsValidStrip w n u v)

private lemma mem_wangStripTilings_iff {w n : ℕ} {u v : vertAlphabet w}
    {g : Fin w → Fin (n + 1) → WangTile} : g ∈ wangStripTilings w n u v ↔
    IsValidStrip w n u v g := by simp only [wangStripTilings, Finset.mem_filter,
      Finset.mem_univ, true_and]

private lemma row_bot_mem_vertAlphabet {w : ℕ} {r : Fin w → WangTile}
    (hr : r ∈ boundaryMergedWangTiles w) : (fun i ↦ (r i).bottom) ∈ vertAlphabet w := by
  rw [mem_vertAlphabet_iff]; exact isNoAdjacentOne_bottom_of_merged
    (mem_boundaryMergedWangTiles_iff.mp hr).1.1

private lemma card_wangStripTilings_zero (w : ℕ) (u v : vertAlphabet w) :
    wangTransferMatrix w u v = (wangStripTilings w 0 u v).card := by
  rw [wangTransferMatrix_apply]; refine Finset.card_bij (fun t _ i _ ↦ t i)
    (fun t ht ↦ by
      rw [Finset.mem_filter] at ht; rw [mem_wangStripTilings_iff]
      exact ⟨fun _ ↦ ht.1, fun _ j ↦ Fin.elim0 j, ht.2.1, ht.2.2⟩)
    (fun _ _ _ _ hEq ↦ funext fun i ↦ congrFun (congrFun hEq i) 0)
    (fun g hg ↦ by
      rw [mem_wangStripTilings_iff] at hg
      exact ⟨fun i ↦ g i 0, Finset.mem_filter.mpr ⟨hg.1 0, hg.2.2.1, hg.2.2.2⟩,
        funext fun i ↦ funext fun j ↦ by fin_cases j; rfl⟩)

private lemma card_wangStripTilings_succ (w n : ℕ) (u v : vertAlphabet w) :
    (wangStripTilings w (n + 1) u v).card =
      ∑ z : vertAlphabet w, (wangStripTilings w n u z).card * wangTransferMatrix w z v := by
  let rowFilter (z : vertAlphabet w) := (boundaryMergedWangTiles w).filter fun t ↦
    (fun i ↦ (t i).top) = z.1 ∧ (fun i ↦ (t i).bottom) = v.1
  have hc := Fintype.card_congr ({
    toFun := fun g ↦ let hg := mem_wangStripTilings_iff.mp g.2
      let gInit : Fin w → Fin (n + 1) → WangTile := fun i j ↦ g.1 i j.castSucc
      ⟨⟨fun i ↦ (gInit i (Fin.last n)).bottom, row_bot_mem_vertAlphabet
        (hg.1 (Fin.last n).castSucc)⟩, ⟨gInit, mem_wangStripTilings_iff.mpr ⟨fun j ↦ hg.1
        j.castSucc, fun i j ↦ hg.2.1 i j.castSucc, by simpa [gInit] using hg.2.2.1, rfl⟩⟩,
        ⟨fun i ↦ g.1 i (Fin.last (n + 1)), Finset.mem_filter.mpr ⟨hg.1 (Fin.last (n + 1)),
          funext fun i ↦ (hg.2.1 i (Fin.last n)).symm, hg.2.2.2⟩⟩⟩
    invFun := fun p ↦ let g' : Fin w → Fin (n + 2) → WangTile :=
        fun i ↦ Fin.lastCases (motive := fun _ ↦ WangTile) (p.2.2.1 i) (fun j' ↦ p.2.1.1 i j')
      ⟨g', by
        have hgInit := mem_wangStripTilings_iff.mp p.2.1.2
        have hlast := Finset.mem_filter.mp p.2.2.2; rw [mem_wangStripTilings_iff]
        refine ⟨fun j ↦ Fin.lastCases (by simpa [g'] using hlast.1)
          (fun j' ↦ by simpa [g'] using hgInit.1 j') j, fun i j ↦ Fin.lastCases (by
            dsimp only [g']; rw [show (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) from
              Fin.ext (by simp), Fin.lastCases_castSucc, Fin.lastCases_last]
            exact (congrFun hgInit.2.2.2 i).trans (congrFun hlast.2.1 i).symm) (fun k ↦ by
              dsimp only [g']; rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl,
                Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact hgInit.2.1 i k) j,
          by dsimp only [g']; rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl]
             simp only [Fin.lastCases_castSucc]; exact hgInit.2.2.1, by simpa [g'] using hlast.2.2⟩⟩
    left_inv := fun g ↦ Subtype.ext (funext fun i ↦ funext fun j ↦
      Fin.lastCases (by simp) (fun _ ↦ by simp) j)
    right_inv := fun ⟨z, gInit, lastRow⟩ ↦ by
      have hln := (mem_wangStripTilings_iff.mp gInit.2).1 (Fin.last n)
      have hz : (⟨fun i ↦ (Fin.lastCases (motive := fun _ ↦ WangTile) (lastRow.1 i)
          (fun j'' ↦ gInit.1 i j'') (Fin.last n).castSucc).bottom,
          row_bot_mem_vertAlphabet (by simpa [Fin.lastCases_castSucc] using hln)⟩ :
          vertAlphabet w) = z := Subtype.ext (funext fun i ↦ by
        simp only [Fin.lastCases_castSucc]
        exact congrFun (mem_wangStripTilings_iff.mp gInit.2).2.2.2 i)
      refine Sigma.ext hz ?_
      have hpair : ∀ {z₁ z₂ : vertAlphabet w} (_ : z₁ = z₂) (a₁ : ↥(wangStripTilings w n u z₁))
          (a₂ : ↥(wangStripTilings w n u z₂)) (b₁ : ↥(rowFilter z₁)) (b₂ : ↥(rowFilter z₂)),
          a₁.1 = a₂.1 → b₁.1 = b₂.1 → (a₁, b₁) ≍ (a₂, b₂) := by
        rintro z₁ _ rfl a₁ a₂ b₁ b₂ ha hb; cases Subtype.ext ha; cases Subtype.ext hb; rfl
      exact hpair hz _ _ _ _ (funext fun i ↦ funext fun j' ↦ by simp) (funext fun i ↦ by simp) } :
      ↥(wangStripTilings w (n + 1) u v) ≃
      Σ z : vertAlphabet w, ↥(wangStripTilings w n u z) × ↥(rowFilter z))
  rw [Fintype.card_coe, Fintype.card_sigma] at hc; rw [hc]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, wangTransferMatrix_apply]

private lemma pow_wangTransferMatrix_eq_card_strip (w n : ℕ) (u v : vertAlphabet w) :
    ((wangTransferMatrix w) ^ (n + 1)) u v = (wangStripTilings w n u v).card := by
  induction n generalizing v with
  | zero => rw [pow_one]; exact card_wangStripTilings_zero w u v
  | succ n ih => rw [pow_succ, Matrix.mul_apply, card_wangStripTilings_succ]; exact
      Finset.sum_congr rfl fun z _ ↦ by rw [ih z]

private lemma wangStripTilings_sharp_eq_wangTilings (m n : ℕ) : wangStripTilings (m + 1) n
    (allSharpVert (m + 1)) (allSharpVert (m + 1)) = wangTilings m n := by
  ext g; rw [mem_wangStripTilings_iff, mem_wangTilings_iff, isValidWangTiling_iff]; exact
    ⟨fun ⟨hr, hv, ht, hb⟩ ↦ ⟨fun i j ↦ (mem_boundaryMergedWangTiles_iff.mp (hr j)).1.1.1 i,
      fun j ↦ (mem_boundaryMergedWangTiles_iff.mp (hr j)).1.2 (Nat.zero_lt_succ m), fun j ↦
      (mem_boundaryMergedWangTiles_iff.mp (hr j)).2 (Nat.zero_lt_succ m), congrFun ht, congrFun hb,
      fun i j ↦ (isMergedWangTile_succ_iff.mp (mem_boundaryMergedWangTiles_iff.mp (hr j)).1.1).2
        i, hv⟩, fun ⟨hm, hl, hr, ht, hb, hh, hv⟩ ↦ ⟨fun j ↦ mem_boundaryMergedWangTiles_iff.mpr
      ⟨⟨isMergedWangTile_succ_iff.mpr ⟨fun i ↦ hm i j, fun i ↦ hh i j⟩, fun _ ↦ hl j⟩,
        fun _ ↦ hr j⟩, hv, funext ht, funext hb⟩⟩

/-- Transfer-matrix power formula recovering the number of valid `(m + 1) × (n + 1)` Wang
tilings at the all-`♯` boundary entry. -/
theorem pow_wangTransferMatrix_sharp_eq_tilingCount (m n : ℕ) : ((wangTransferMatrix (m + 1)) ^
    (n + 1)) (allSharpVert (m + 1)) (allSharpVert (m + 1)) = wangTilingCount m n := by
  rw [pow_wangTransferMatrix_eq_card_strip, wangStripTilings_sharp_eq_wangTilings,
    wangTilingCount_def]

/-- Transfer-matrix tensor-network contraction theorem: the `(allSharpVert, allSharpVert)` entry
of `(wangTransferMatrix (m + 1)) ^ (n + 1)` equals the independent-set count
`kingIndepCount m n`. -/
theorem pow_wangTransferMatrix_sharp_eq_wangTilingCount (m n : ℕ) : ((wangTransferMatrix (m + 1)) ^
    (n + 1)) (allSharpVert (m + 1)) (allSharpVert (m + 1)) = kingIndepCount m n := by
  rw [pow_wangTransferMatrix_sharp_eq_tilingCount, wangTilingCount_eq_kingIndepCount]

end TransferMatrix

end Papers.arxiv_2505_12776
