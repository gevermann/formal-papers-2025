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

public import Papers.arxiv_2505_12776.WeightedThreading

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bijection Between Weighted Wang Tilings and Pointed Independent Sets

Canonical equivalence between valid `(m + 1) \times (n + 1)` weighted Wang tilings and pointed
(two-colored) independent sets on the `m \times n` king graph (`arXiv:2505.12776v2`, Section 4.1).

## Main declarations

- `Papers.arxiv_2505_12776.weightedGridOfPointed`:
  constructs the valid weighted Wang tiling from a king independent set `S` and a distinguished
  black king `v ∈ S`.
- `Papers.arxiv_2505_12776.weightedWangTilingEquivPointed`:
  canonical bijection between valid `(m + 1) \times (n + 1)` weighted Wang tilings and
  `kingPointedIndepSets m n`.
- `Papers.arxiv_2505_12776.card_weightedWangTilings_eq_kingWeightedCount`:
  exact equality `(weightedWangTilings m n).card = kingWeightedCount m n`.

## Source correspondence

- Section 4.1 (`O4_til.tex`): equivalence between valid weighted Wang tilings over
  `(\mathcal{U}_{00}, \mathcal{U})` and two-colored king configurations with one black king,
  yielding `#(weightedWangTilings m n) = W(m, n)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

section WeightedBijection

/-- Constructs the `(m + 1) \times (n + 1)` weighted Wang grid from an independent set `S` and
a distinguished black-king vertex `v`, propagating the `'`-state in row-major order up to `v`. -/
def weightedGridOfPointed {m n : ℕ}
    (S : Finset (Combinatorics.Chessboard.rectBoard m n))
    (v : Combinatorics.Chessboard.rectBoard m n)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : WeightedWangTile :=
  let ib : Fin (m + 1) :=
    ⟨v.1.1.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
  let jb : Fin (n + 1) :=
    ⟨v.1.2.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
  let w := wangGridOfIndepSet S i j
  if (i, j) = (0, 0) then promoteTopLeft w
  else if rowMajorIndex i j < rowMajorIndex ib jb then promotePrimed w
  else if (i, j) = (ib, jb) then blackKingTile
  else promoteUnprimed w

private lemma weightedGridOfPointed_valid {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (hS : S ∈ kingIndepSets m n) {v : Combinatorics.Chessboard.rectBoard m n} (hv : v ∈ S) :
    IsValidWeightedWangTiling m n (weightedGridOfPointed S v) := by
  let base := wangGridOfIndepSet S
  have hbase : IsValidWangTiling m n base :=
    ((wangTilingEquivIndepSet m n).symm ⟨S, hS⟩).2
  have hvB := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
  let ib : Fin (m + 1) := ⟨v.1.1.toNat, by omega⟩
  let jb : Fin (n + 1) := ⟨v.1.2.toNat, by omega⟩
  have hib_pos : 1 ≤ ib.1 := by dsimp [ib]; omega
  have hk_idx_pos : 0 < rowMajorIndex ib jb := by
    rw [rowMajorIndex_def]
    have : 0 < ib.1 := hib_pos
    omega
  have hbase_king : base ib jb = wangKingTile := by
    have hind : indepSetOfWangGrid base = S := by
      have happ := congrArg Subtype.val ((wangTilingEquivIndepSet m n).apply_symm_apply ⟨S, hS⟩)
      rwa [wangTilingEquivIndepSet_def] at happ
    have hv_ind : v ∈ indepSetOfWangGrid base := hind ▸ hv
    rw [mem_indepSetOfWangGrid_iff] at hv_ind
    have hmem := hbase.1 ib jb
    rw [mem_kingWangTileSet_iff] at hmem
    rcases hmem with h | h | h | h <;> rw [h] at hv_ind ⊢ <;>
      (exfalso; revert hv_ind; decide)
  have htop_eq : ∀ i j, (weightedGridOfPointed S v i j).top = unprimeLabel (base i j).top := by
    intro i j
    rw [weightedGridOfPointed]
    split_ifs with h00 _ hibjb
    · have hi : i = 0 := congrArg Prod.fst h00
      have hj : j = 0 := congrArg Prod.snd h00
      rw [hi, hj, hbase.2.2.2.1 0]
      rfl
    · rfl
    · have hi : i = ib := congrArg Prod.fst hibjb
      have hj : j = jb := congrArg Prod.snd hibjb
      rw [hi, hj, hbase_king]
      rfl
    · rfl
  have hbot_eq : ∀ i j,
      (weightedGridOfPointed S v i j).bottom = unprimeLabel (base i j).bottom := by
    intro i j
    rw [weightedGridOfPointed]
    split_ifs with h00 _ hibjb
    · have hi : i = 0 := congrArg Prod.fst h00
      have hj : j = 0 := congrArg Prod.snd h00
      rw [hi, hj]
      have hmem := hbase.1 0 0
      have hl0 := hbase.2.1 0
      rw [mem_kingWangTileSet_iff] at hmem
      rcases hmem with h | h | h | h <;> rw [h] at hl0 ⊢ <;>
        first | rfl | (exfalso; revert hl0; decide)
    · rfl
    · have hi : i = ib := congrArg Prod.fst hibjb
      have hj : j = jb := congrArg Prod.snd hibjb
      rw [hi, hj, hbase_king]
      rfl
    · rfl
  have hleft_eq : ∀ i j, (weightedGridOfPointed S v i j).left =
      if 0 < rowMajorIndex i j ∧ rowMajorIndex i j ≤ rowMajorIndex ib jb then
        primeLabel (base i j).left
      else unprimeLabel (base i j).left := by
    intro i j
    rw [weightedGridOfPointed]
    by_cases h00 : (i, j) = (0, 0)
    · have hi : i = 0 := congrArg Prod.fst h00
      have hj : j = 0 := congrArg Prod.snd h00
      have hz : rowMajorIndex (0 : Fin (m + 1)) (0 : Fin (n + 1)) = 0 := by
        simp [rowMajorIndex_def]
      rw [ite_eq_left h00, hi, hj, ite_eq_right (by rw [hz]; intro h; omega), hbase.2.1 0]
      rfl
    · rw [ite_eq_right h00]
      have hij_pos : 0 < rowMajorIndex i j := by
        by_contra h0
        have hz : rowMajorIndex i j = 0 := by omega
        have h00' := rowMajorIndex_inj (i₂ := 0) (j₂ := 0) (by simpa [rowMajorIndex_def] using hz)
        exact h00 (Prod.ext h00'.1 h00'.2)
      by_cases hlt : rowMajorIndex i j < rowMajorIndex ib jb
      · rw [ite_eq_left hlt, ite_eq_left ⟨hij_pos, hlt.le⟩]
        rfl
      · rw [ite_eq_right hlt]
        by_cases hibjb : (i, j) = (ib, jb)
        · have hi : i = ib := congrArg Prod.fst hibjb
          have hj : j = jb := congrArg Prod.snd hibjb
          rw [ite_eq_left hibjb, hi, hj, hbase_king, ite_eq_left ⟨hk_idx_pos, le_rfl⟩]
          rfl
        · have hnot : ¬ (0 < rowMajorIndex i j ∧ rowMajorIndex i j ≤ rowMajorIndex ib jb) := by
            rintro ⟨_, hle⟩
            rcases hle.lt_or_eq with hlt' | hEq
            · exact hlt hlt'
            · have heq := rowMajorIndex_inj hEq
              exact hibjb (Prod.ext heq.1 heq.2)
          rw [ite_eq_right hibjb, ite_eq_right hnot]
          rfl
  have hright_eq : ∀ i j, (weightedGridOfPointed S v i j).right =
      if rowMajorIndex i j < rowMajorIndex ib jb then primeLabel (base i j).right
      else unprimeLabel (base i j).right := by
    intro i j
    rw [weightedGridOfPointed]
    by_cases h00 : (i, j) = (0, 0)
    · have hi : i = 0 := congrArg Prod.fst h00
      have hj : j = 0 := congrArg Prod.snd h00
      have hz : rowMajorIndex (0 : Fin (m + 1)) (0 : Fin (n + 1)) = 0 := by
        simp [rowMajorIndex_def]
      rw [ite_eq_left h00, hi, hj, ite_eq_left (by rw [hz]; exact hk_idx_pos)]
      rfl
    · rw [ite_eq_right h00]
      by_cases hlt : rowMajorIndex i j < rowMajorIndex ib jb
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        rfl
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        by_cases hibjb : (i, j) = (ib, jb)
        · have hi : i = ib := congrArg Prod.fst hibjb
          have hj : j = jb := congrArg Prod.snd hibjb
          rw [ite_eq_left hibjb, hi, hj, hbase_king]
          rfl
        · rw [ite_eq_right hibjb]
          rfl
  rw [isValidWeightedWangTiling_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [weightedGridOfPointed, ite_eq_left rfl]
    exact promoteTopLeft_mem (hbase.1 0 0) (hbase.2.1 0)
  · intro i j hij
    rw [weightedGridOfPointed, ite_eq_right hij]
    split_ifs
    · exact promotePrimed_mem (hbase.1 i j)
    · exact blackKingTile_mem
    · exact promoteUnprimed_mem (hbase.1 i j)
  · intro i; rw [htop_eq, hbase.2.2.2.1 i]; rfl
  · intro i; rw [hbot_eq, hbase.2.2.2.2.1 i]; rfl
  · intro i j; rw [hbot_eq, htop_eq, hbase.2.2.2.2.2.2 i j]
  · rw [weightedGridOfPointed]; rfl
  · intro i j
    rw [hright_eq, hleft_eq, hbase.2.2.2.2.2.1 i j]
    have hidx : rowMajorIndex i.succ j = rowMajorIndex i.castSucc j + 1 := by
      simp [rowMajorIndex_def]; ring
    rw [hidx]
    by_cases hlt : rowMajorIndex i.castSucc j < rowMajorIndex ib jb
    · rw [ite_eq_left hlt, ite_eq_left ⟨Nat.succ_pos _, hlt⟩]
    · rw [ite_eq_right hlt, ite_eq_right (by intro h; omega)]
  · intro j
    have hrm : (base (Fin.last m) j.castSucc).right = .sharp := hbase.2.2.1 j.castSucc
    have hl0 : (base 0 j.succ).left = .sharp := hbase.2.1 j.succ
    have hright_val := hright_eq (Fin.last m) j.castSucc
    have hleft_val := hleft_eq 0 j.succ
    rw [hrm] at hright_val
    rw [hl0] at hleft_val
    have hidx : rowMajorIndex (0 : Fin (m + 1)) j.succ =
        rowMajorIndex (Fin.last m) j.castSucc + 1 := by
      simp [rowMajorIndex_def, Fin.val_last]; ring
    rw [hidx] at hleft_val
    refine ⟨?_, ?_⟩
    · rw [hright_val]
      split_ifs
      · right; rfl
      · left; rfl
    · rw [hleft_val, hright_val]
      by_cases hlt : rowMajorIndex (Fin.last m) j.castSucc < rowMajorIndex ib jb
      · rw [ite_eq_left ⟨Nat.succ_pos _, hlt⟩, ite_eq_left hlt]
      · rw [ite_eq_right (by intro h; omega), ite_eq_right hlt]
  · have hle : rowMajorIndex ib jb ≤ rowMajorIndex (Fin.last m) (Fin.last n) := by
      rw [rowMajorIndex_def, rowMajorIndex_def, Fin.val_last, Fin.val_last]
      have := ib.isLt; have := jb.isLt
      nlinarith
    rw [hright_eq, ite_eq_right (not_lt.mpr hle), hbase.2.2.1 (Fin.last n)]
    rfl

private lemma weightedGridOfPointed_toWangTile {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} (hS : S ∈ kingIndepSets m n)
    {v : Combinatorics.Chessboard.rectBoard m n} (hv : v ∈ S)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    toWangTile (weightedGridOfPointed S v i j) = wangGridOfIndepSet S i j := by
  let base := wangGridOfIndepSet S
  have hbase : IsValidWangTiling m n base :=
    ((wangTilingEquivIndepSet m n).symm ⟨S, hS⟩).2
  change toWangTile (weightedGridOfPointed S v i j) = base i j
  rw [weightedGridOfPointed]
  split_ifs with h00 _ hibjb
  · have hi : i = 0 := congrArg Prod.fst h00
    have hj : j = 0 := congrArg Prod.snd h00
    rw [hi, hj]
    exact toWangTile_promoteTopLeft (hbase.1 0 0) (hbase.2.1 0)
  · exact toWangTile_promotePrimed (hbase.1 i j)
  · have hi : i = ⟨v.1.1.toNat, by
        have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩ :=
      congrArg Prod.fst hibjb
    have hj : j = ⟨v.1.2.toNat, by
        have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩ :=
      congrArg Prod.snd hibjb
    rw [hi, hj]
    have hib_eq : base
        ⟨v.1.1.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
        ⟨v.1.2.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩ =
        wangKingTile := by
      have hind : indepSetOfWangGrid base = S := by
        have happ := congrArg Subtype.val ((wangTilingEquivIndepSet m n).apply_symm_apply ⟨S, hS⟩)
        rwa [wangTilingEquivIndepSet_def] at happ
      have hv_ind : v ∈ indepSetOfWangGrid base := hind ▸ hv
      rw [mem_indepSetOfWangGrid_iff] at hv_ind
      have hmem := hbase.1
        ⟨v.1.1.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
        ⟨v.1.2.toNat, by have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩
      rw [mem_kingWangTileSet_iff] at hmem
      rcases hmem with h | h | h | h <;> rw [h] at hv_ind ⊢ <;>
        (exfalso; revert hv_ind; decide)
    rw [hib_eq, toWangTile_blackKingTile]
  · exact toWangTile_promoteUnprimed (hbase.1 i j)

private lemma weightedGridOfPointed_black_iff {m n : ℕ}
    (S : Finset (Combinatorics.Chessboard.rectBoard m n))
    (v : Combinatorics.Chessboard.rectBoard m n)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (weightedGridOfPointed S v i j).kingMark = .black ↔
      i = ⟨v.1.1.toNat, by
        have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩ ∧
      j = ⟨v.1.2.toNat, by
        have := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2; omega⟩ := by
  rw [weightedGridOfPointed]
  split_ifs with h00 hlt hibjb
  · constructor
    · intro h; rw [promoteTopLeft_kingMark] at h; cases h
    · rintro ⟨hi, _⟩
      have hvB := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
      have h0 : i.1 = 0 := congrArg (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.1.1) h00
      have hi_val := congrArg Fin.val hi
      simp at hi_val; omega
  · constructor
    · intro h; rw [promotePrimed_kingMark] at h; split_ifs at h
    · rintro ⟨hi, hj⟩
      rw [hi, hj] at hlt
      omega
  · exact ⟨fun _ ↦ ⟨congrArg Prod.fst hibjb, congrArg Prod.snd hibjb⟩, fun _ ↦ rfl⟩
  · constructor
    · intro h; rw [promoteUnprimed_kingMark] at h; split_ifs at h
    · rintro ⟨hi, hj⟩
      exact absurd (Prod.ext hi hj) hibjb

private lemma weightedToPointed_mem {m n : ℕ}
    {g : Fin (m + 1) → Fin (n + 1) → WeightedWangTile}
    (hg : IsValidWeightedWangTiling m n g) :
    (indepSetOfWeightedGrid g, blackVertexOfGrid g hg) ∈ kingPointedIndepSets m n := by
  rw [mem_kingPointedIndepSets_iff]
  refine ⟨?_, blackVertexOfGrid_mem hg⟩
  rw [indepSetOfWeightedGrid_eq]
  exact ((wangTilingEquivIndepSet m n)
    ⟨fun i j ↦ toWangTile (g i j), toWangTile_grid_valid hg⟩).2

end WeightedBijection

end Papers.arxiv_2505_12776

end

public section

namespace Papers.arxiv_2505_12776

private lemma weightedWangTilingEquivPointed_left_inv {m n : ℕ}
    (g : {g : Fin (m + 1) → Fin (n + 1) → WeightedWangTile // IsValidWeightedWangTiling m n g}) :
    weightedGridOfPointed (indepSetOfWeightedGrid g.1) (blackVertexOfGrid g.1 g.2) = g.1 := by
  have hp := mem_kingPointedIndepSets_iff.mp (weightedToPointed_mem g.2)
  funext i j
  have hg := g.2
  have hS : indepSetOfWeightedGrid g.1 ∈ kingIndepSets m n := hp.1
  have hv : blackVertexOfGrid g.1 hg ∈ indepSetOfWeightedGrid g.1 := hp.2
  have hv_valid := weightedGridOfPointed_valid hS hv
  have hw_eq : wangGridOfIndepSet (indepSetOfWeightedGrid g.1) =
      fun a b ↦ toWangTile (g.1 a b) := by
    have happ :
        (wangTilingEquivIndepSet m n)
          ⟨fun a b ↦ toWangTile (g.1 a b), toWangTile_grid_valid hg⟩ =
          ⟨indepSetOfWeightedGrid g.1, hS⟩ := by
      apply Subtype.ext
      calc
        ((wangTilingEquivIndepSet m n)
            ⟨fun a b ↦ toWangTile (g.1 a b), toWangTile_grid_valid hg⟩).1
            = indepSetOfWangGrid (fun a b ↦ toWangTile (g.1 a b)) :=
          wangTilingEquivIndepSet_def m n _
        _ = indepSetOfWeightedGrid g.1 := (indepSetOfWeightedGrid_eq g.1).symm
    have hsym :
        ((wangTilingEquivIndepSet m n).symm
          ((wangTilingEquivIndepSet m n)
            ⟨fun a b ↦ toWangTile (g.1 a b), toWangTile_grid_valid hg⟩)).1 =
          fun a b ↦ toWangTile (g.1 a b) :=
      congrArg Subtype.val ((wangTilingEquivIndepSet m n).symm_apply_apply
        ⟨fun a b ↦ toWangTile (g.1 a b), toWangTile_grid_valid hg⟩)
    exact (congrArg (fun s ↦ ((wangTilingEquivIndepSet m n).symm s).1) happ.symm).trans hsym
  have htoWang : toWangTile (weightedGridOfPointed (indepSetOfWeightedGrid g.1)
      (blackVertexOfGrid g.1 hg) i j) = toWangTile (g.1 i j) := by
    rw [weightedGridOfPointed_toWangTile hS hv i j, hw_eq]
  by_cases h00 : (i, j) = (0, 0)
  · have hi : i = 0 := congrArg Prod.fst h00
    have hj : j = 0 := congrArg Prod.snd h00
    rw [hi, hj] at htoWang ⊢
    exact eq_of_mem_topLeft_toWangTile hv_valid.1.1 hg.1.1 htoWang
  · obtain ⟨_, huniq_g, hprim_g⟩ := blackVertexOfGrid_spec hg
    obtain ⟨hblk_v, huniq_v, hprim_v⟩ := blackVertexOfGrid_spec hv_valid
    have hvb := Combinatorics.Chessboard.mem_rectBoard_iff.mp (blackVertexOfGrid g.1 hg).2
    have hcoord := (weightedGridOfPointed_black_iff (indepSetOfWeightedGrid g.1)
      (blackVertexOfGrid g.1 hg) _ _).mp hblk_v
    have hidx_eq :
        rowMajorIndex
          (⟨(blackVertexOfGrid (weightedGridOfPointed (indepSetOfWeightedGrid g.1)
              (blackVertexOfGrid g.1 hg)) hv_valid).1.1.toNat, by
            have := Combinatorics.Chessboard.mem_rectBoard_iff.mp
              (blackVertexOfGrid _ hv_valid).2
            omega⟩ : Fin (m + 1))
          (⟨(blackVertexOfGrid (weightedGridOfPointed (indepSetOfWeightedGrid g.1)
              (blackVertexOfGrid g.1 hg)) hv_valid).1.2.toNat, by
            have := Combinatorics.Chessboard.mem_rectBoard_iff.mp
              (blackVertexOfGrid _ hv_valid).2
            omega⟩ : Fin (n + 1)) =
        rowMajorIndex
          (⟨(blackVertexOfGrid g.1 hg).1.1.toNat, by omega⟩ : Fin (m + 1))
          (⟨(blackVertexOfGrid g.1 hg).1.2.toNat, by omega⟩ : Fin (n + 1)) := by
      rw [hcoord.1, hcoord.2]
    have hblk_iff :
        ((weightedGridOfPointed (indepSetOfWeightedGrid g.1)
            (blackVertexOfGrid g.1 hg) i j).kingMark = .black) ↔
          (g.1 i j).kingMark = .black := by
      rw [huniq_v i j, huniq_g i j, hidx_eq]
    have hleft_iff :
        weightedLabelIsPrimed (weightedGridOfPointed (indepSetOfWeightedGrid g.1)
          (blackVertexOfGrid g.1 hg) i j).left = weightedLabelIsPrimed (g.1 i j).left := by
      rw [hprim_v i j h00, hprim_g i j h00, hidx_eq]
    exact eq_of_mem_tileSet_inv (hv_valid.1.2 i j h00) (hg.1.2 i j h00)
      hleft_iff hblk_iff htoWang

private lemma weightedWangTilingEquivPointed_right_inv {m n : ℕ}
    (p : {p : Finset (Combinatorics.Chessboard.rectBoard m n) ×
      Combinatorics.Chessboard.rectBoard m n // p ∈ kingPointedIndepSets m n}) :
    let hp := mem_kingPointedIndepSets_iff.mp p.2
    (indepSetOfWeightedGrid (weightedGridOfPointed p.1.1 p.1.2),
      blackVertexOfGrid (weightedGridOfPointed p.1.1 p.1.2)
        (weightedGridOfPointed_valid hp.1 hp.2)) = p.1 := by
  intro hp
  have hvalid := weightedGridOfPointed_valid hp.1 hp.2
  ext1
  · change indepSetOfWeightedGrid (weightedGridOfPointed p.1.1 p.1.2) = p.1.1
    rw [indepSetOfWeightedGrid_eq]
    have hw : (fun i j ↦ toWangTile (weightedGridOfPointed p.1.1 p.1.2 i j)) =
        wangGridOfIndepSet p.1.1 :=
      funext fun i ↦ funext fun j ↦ weightedGridOfPointed_toWangTile hp.1 hp.2 i j
    rw [hw]
    have happ := congrArg Subtype.val ((wangTilingEquivIndepSet m n).apply_symm_apply
      ⟨p.1.1, hp.1⟩)
    rwa [wangTilingEquivIndepSet_def] at happ
  · change blackVertexOfGrid (weightedGridOfPointed p.1.1 p.1.2) hvalid = p.1.2
    have hblk := (blackVertexOfGrid_spec hvalid).1
    have hcoord := (weightedGridOfPointed_black_iff p.1.1 p.1.2 _ _).mp hblk
    have hvB := Combinatorics.Chessboard.mem_rectBoard_iff.mp p.1.2.2
    have hbvB := Combinatorics.Chessboard.mem_rectBoard_iff.mp
      (blackVertexOfGrid (weightedGridOfPointed p.1.1 p.1.2) hvalid).2
    have h1 := congrArg Fin.val hcoord.1
    have h2 := congrArg Fin.val hcoord.2
    dsimp at h1 h2
    ext <;> omega

/-- Canonical bijection between valid `(m + 1) \times (n + 1)` weighted Wang tilings and
pointed independent sets (two-colored non-attacking kings with one black king) on `rectBoard m n`.
Tiles strictly preceding the black king in row-major order carry the `'`-tag on horizontal edges;
the black king clears the `'`-tag; tiles strictly following it are unprimed. -/
noncomputable def weightedWangTilingEquivPointed (m n : ℕ) :
    {g : Fin (m + 1) → Fin (n + 1) → WeightedWangTile // IsValidWeightedWangTiling m n g} ≃
      {p : Finset (Combinatorics.Chessboard.rectBoard m n) ×
        Combinatorics.Chessboard.rectBoard m n // p ∈ kingPointedIndepSets m n} where
  toFun g := ⟨(indepSetOfWeightedGrid g.1, blackVertexOfGrid g.1 g.2), weightedToPointed_mem g.2⟩
  invFun p :=
    ⟨weightedGridOfPointed p.1.1 p.1.2,
      let hp := mem_kingPointedIndepSets_iff.mp p.2
      weightedGridOfPointed_valid hp.1 hp.2⟩
  left_inv g := Subtype.ext (weightedWangTilingEquivPointed_left_inv g)
  right_inv p := Subtype.ext (weightedWangTilingEquivPointed_right_inv p)

/-- Exact equality between the number of valid `(m + 1) \times (n + 1)` weighted Wang tilings
and the vertex-weighted independent set count `W(m, n)`. -/
theorem card_weightedWangTilings_eq_kingWeightedCount (m n : ℕ) :
    (weightedWangTilings m n).card = kingWeightedCount m n := by
  rw [← card_kingPointedIndepSets_eq, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (({
    toFun := fun g ↦ ⟨g.1, mem_weightedWangTilings_iff.mp g.2⟩
    invFun := fun g ↦ ⟨g.1, mem_weightedWangTilings_iff.mpr g.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl } :
      ↥(weightedWangTilings m n) ≃
        {g : Fin (m + 1) → Fin (n + 1) → WeightedWangTile //
          IsValidWeightedWangTiling m n g}).trans
    (weightedWangTilingEquivPointed m n))

end Papers.arxiv_2505_12776

end
