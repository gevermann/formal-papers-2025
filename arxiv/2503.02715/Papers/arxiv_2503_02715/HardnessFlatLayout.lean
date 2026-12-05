module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02715.HardnessEncoding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flat Constant-Block `ThreeChainInstance` Layout and Reduction Correctness

Constructs the explicit bijection `gridSlotEquiv` between `GridSlot G` and
`Fin (planarGridNumStores G)`, defines `planarGridToThreeChain` and `exactThreeSATToThreeChain`,
and proves pairwise `20`-satisfiability (`exactThreeSATToThreeChain_pairwiseSatisfiable`) and
exact YES/NO equivalence (`exactThreeSATToThreeChain_mem_iff`) with
`Cslib.Complexity.ExactThreeSAT`.
-/

public section

namespace Papers.arxiv_2503_02715

open Cslib.Complexity

section ReindexInvariance

/-- Reindexing store positions by an equivalence `e : Fin m₁ ≃ Fin m₂` preserves `SatisfiesChain`.
-/
private lemma satisfiesChain_of_reindex {X : Type*} [PseudoMetricSpace X] {m₁ m₂ : ℕ} {δ : ℝ}
    {r : Fin m₁ → X} {s : Fin m₁ → X} (e : Fin m₁ ≃ Fin m₂)
    (h : SatisfiesChain δ r s) : SatisfiesChain δ (r ∘ e.symm) (s ∘ e.symm) := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨e.symm.trans (π.trans e), fun j ↦ ?_⟩
  simpa [Function.comp_apply] using hπ (e.symm j)

/-- Reindexing stores preserves `PairwiseSatisfiable`. -/
private lemma pairwiseSatisfiable_of_reindex {X : Type*} [PseudoMetricSpace X] {n m₁ m₂ : ℕ}
    {δ : ℝ} {R : Fin n → Fin m₁ → X} (e : Fin m₁ ≃ Fin m₂)
    (h : PairwiseSatisfiable δ R) : PairwiseSatisfiable δ (fun c ↦ R c ∘ e.symm) := by
  intro c₁ c₂
  obtain ⟨s, h1, h2⟩ := h c₁ c₂
  exact ⟨s ∘ e.symm, satisfiesChain_of_reindex e h1, satisfiesChain_of_reindex e h2⟩

/-- Reindexing stores preserves `SatisfiableByOne`. -/
private lemma satisfiableByOne_of_reindex {X : Type*} [PseudoMetricSpace X] {n m₁ m₂ : ℕ} {δ : ℝ}
    {R : Fin n → Fin m₁ → X} (e : Fin m₁ ≃ Fin m₂)
    (h : SatisfiableByOne δ R) : SatisfiableByOne δ (fun c ↦ R c ∘ e.symm) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s ∘ e.symm, fun c ↦ satisfiesChain_of_reindex e (hs c)⟩

end ReindexInvariance

section PlanarGridFlatLayout

/-- Number of stores in the horizontal boundary (`H`) block for `(C, V)`. -/
@[expose]
def hBlockStores (C V : ℕ) : ℕ := 136 * ((3 * C + 1) * V)

/-- Number of stores in the vertical boundary (`U`) block for `(C, V)`. -/
@[expose]
def uBlockStores (C V : ℕ) : ℕ := 158 * ((3 * C) * (V + 1))

/-- Number of stores in the cell-interior block for `(C, V)` (`378` per cell regardless of kind).
-/
@[expose]
def cellBlockStores (C V : ℕ) : ℕ := 378 * ((3 * C) * V)

/-- Number of stores in the top-clause block for `C`. -/
@[expose]
def topBlockStores (C : ℕ) : ℕ := 538 * C

/-- Closed-form total number of stores per chain in `planarGridToThreeChain G`. -/
@[expose]
def planarGridNumStores (G : PlanarGrid) : ℕ :=
  hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
    cellBlockStores G.numClauses G.numRows + topBlockStores G.numClauses

/-- Encode a `GridSlot G` into `Fin (planarGridNumStores G)`. -/
@[expose]
def gridSlotToFlat (G : PlanarGrid) (x : GridSlot G) : Fin (planarGridNumStores G) :=
  let C := G.numClauses
  let V := G.numRows
  let nH := hBlockStores C V
  let nU := uBlockStores C V
  let nC := cellBlockStores C V
  match x with
  | ⟨.h col row, r⟩ =>
    ⟨136 * (col.1 * V + row.1) + r.1, by
      have hr : r.1 < 136 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_h]; exact templateHalfLen_h)
      have h1 : col.1 * V + row.1 < (3 * C + 1) * V := by nlinarith [col.2, row.2]
      dsimp only [C, V] at h1
      dsimp only [planarGridNumStores, nH, hBlockStores, C, V]; omega⟩
  | ⟨.u col row, r⟩ =>
    ⟨nH + (158 * (col.1 * (V + 1) + row.1) + r.1), by
      have hr : r.1 < 158 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_u]; exact templateHalfLen_u)
      have h1 : col.1 * (V + 1) + row.1 < (3 * C) * (V + 1) := by nlinarith [col.2, row.2]
      dsimp only [C, V] at h1
      dsimp only [planarGridNumStores, nH, nU, uBlockStores, C, V]; omega⟩
  | ⟨.a1 col row, r⟩ =>
    ⟨nH + nU + (378 * (col.1 * V + row.1) + r.1), by
      have hr : r.1 < 378 := by
        have h := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a1])
        cases hk : G.cell col row <;>
          simp only [hk, templateHalfLen_a1, templateHalfLen_d1] at h <;> omega
      have h1 : col.1 * V + row.1 < (3 * C) * V := by nlinarith [col.2, row.2]
      dsimp only [C, V] at h1
      dsimp only [planarGridNumStores, nH, nU, nC, cellBlockStores, C, V]; omega⟩
  | ⟨.a2 col row, r⟩ =>
    let off := match G.cell col row with | .cross => 88 | _ => 55
    ⟨nH + nU + (378 * (col.1 * V + row.1) + (off + r.1)), by
      have hr : off + r.1 < 378 := by
        have h := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a2])
        cases hk : G.cell col row <;>
          simp only [hk, off, templateHalfLen_a2, templateHalfLen_d2] at h ⊢ <;> omega
      have h1 : col.1 * V + row.1 < (3 * C) * V := by nlinarith [col.2, row.2]
      dsimp only [C, V] at h1
      dsimp only [planarGridNumStores, nH, nU, nC, cellBlockStores, C, V]; omega⟩
  | ⟨.a3 col row, r⟩ =>
    let off := match G.cell col row with | .cross => 176 | _ => 110
    ⟨nH + nU + (378 * (col.1 * V + row.1) + (off + r.1)), by
      have hr : off + r.1 < 378 := by
        have h := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a3])
        cases hk : G.cell col row <;>
          simp only [hk, off, templateHalfLen_a3, templateHalfLen_d3] at h ⊢ <;> omega
      have h1 : col.1 * V + row.1 < (3 * C) * V := by nlinarith [col.2, row.2]
      dsimp only [C, V] at h1
      dsimp only [planarGridNumStores, nH, nU, nC, cellBlockStores, C, V]; omega⟩
  | ⟨.a4 col row, r⟩ =>
    let off := match G.cell col row with | .cross => 264 | _ => 165
    ⟨nH + nU + (378 * (col.1 * V + row.1) + (off + r.1)), by
      have hr : off + r.1 < 378 := by
        have h := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a4])
        cases hk : G.cell col row <;>
          simp only [hk, off, templateHalfLen_a4, templateHalfLen_d4] at h ⊢ <;> omega
      have h1 : col.1 * V + row.1 < (3 * C) * V := by nlinarith [col.2, row.2]
      dsimp only [C, V] at h1
      dsimp only [planarGridNumStores, nH, nU, nC, cellBlockStores, C, V]; omega⟩
  | ⟨.mid col row, r⟩ =>
    let off := match G.cell col row with | .cross => 352 | _ => 215
    ⟨nH + nU + (378 * (col.1 * V + row.1) + (off + r.1)), by
      have hr : off + r.1 < 378 := by
        have h := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_mid])
        cases hk : G.cell col row <;>
          simp only [hk, off, templateHalfLen_uCross, templateHalfLen_uTapPos,
            templateHalfLen_uTapNeg] at h ⊢ <;> omega
      have h1 : col.1 * V + row.1 < (3 * C) * V := by nlinarith [col.2, row.2]
      dsimp only [C, V] at h1
      dsimp only [planarGridNumStores, nH, nU, nC, cellBlockStores, C, V]; omega⟩
  | ⟨.topBLBot c, r⟩ =>
    ⟨nH + nU + nC + (538 * c.1 + r.1), by
      have hr : r.1 < 93 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBLBot]; exact templateHalfLen_blBot)
      have hc := c.2
      dsimp only [planarGridNumStores, nH, nU, nC, topBlockStores, C, V]; omega⟩
  | ⟨.topBLTop c, r⟩ =>
    ⟨nH + nU + nC + (538 * c.1 + (93 + r.1)), by
      have hr : r.1 < 128 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBLTop]; exact templateHalfLen_blTop)
      have hc := c.2
      dsimp only [planarGridNumStores, nH, nU, nC, topBlockStores, C, V]; omega⟩
  | ⟨.topBM c, r⟩ =>
    ⟨nH + nU + nC + (538 * c.1 + (221 + r.1)), by
      have hr : r.1 < 96 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBM]; exact templateHalfLen_bm)
      have hc := c.2
      dsimp only [planarGridNumStores, nH, nU, nC, topBlockStores, C, V]; omega⟩
  | ⟨.topBRBot c, r⟩ =>
    ⟨nH + nU + nC + (538 * c.1 + (317 + r.1)), by
      have hr : r.1 < 93 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBRBot]; exact templateHalfLen_brBot)
      have hc := c.2
      dsimp only [planarGridNumStores, nH, nU, nC, topBlockStores, C, V]; omega⟩
  | ⟨.topBRTop c, r⟩ =>
    ⟨nH + nU + nC + (538 * c.1 + (410 + r.1)), by
      have hr : r.1 < 128 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBRTop]; exact templateHalfLen_brTop)
      have hc := c.2
      dsimp only [planarGridNumStores, nH, nU, nC, topBlockStores, C, V]; omega⟩

/-- Decode a cell-interior offset `off < 378` into its corresponding `GridSlot G`. -/
@[expose]
def flatCellSlot (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
    (off : ℕ) (hoff : off < 378) : GridSlot G :=
  if hk : G.cell col row = .cross then
    if hA1 : off < 88 then
      ⟨.a1 col row, ⟨off, by
        rw [gridVarLen_eq, gridVarTemplate_a1, hk, templateHalfLen_a1]; exact hA1⟩⟩
    else if hA2 : off < 176 then
      ⟨.a2 col row, ⟨off - 88, by
        rw [gridVarLen_eq, gridVarTemplate_a2, hk, templateHalfLen_a2]; omega⟩⟩
    else if hA3 : off < 264 then
      ⟨.a3 col row, ⟨off - 176, by
        rw [gridVarLen_eq, gridVarTemplate_a3, hk, templateHalfLen_a3]; omega⟩⟩
    else if hA4 : off < 352 then
      ⟨.a4 col row, ⟨off - 264, by
        rw [gridVarLen_eq, gridVarTemplate_a4, hk, templateHalfLen_a4]; omega⟩⟩
    else
      ⟨.mid col row, ⟨off - 352, by
        rw [gridVarLen_eq, gridVarTemplate_mid, hk, templateHalfLen_uCross]; omega⟩⟩
  else
    if hD1 : off < 55 then
      ⟨.a1 col row, ⟨off, by
        rw [gridVarLen_eq, gridVarTemplate_a1]
        cases hck : G.cell col row with
        | cross => exact absurd hck hk
        | _ => rw [templateHalfLen_d1]; omega⟩⟩
    else if hD2 : off < 110 then
      ⟨.a2 col row, ⟨off - 55, by
        rw [gridVarLen_eq, gridVarTemplate_a2]
        cases hck : G.cell col row with
        | cross => exact absurd hck hk
        | _ => rw [templateHalfLen_d2]; omega⟩⟩
    else if hD3 : off < 165 then
      ⟨.a3 col row, ⟨off - 110, by
        rw [gridVarLen_eq, gridVarTemplate_a3]
        cases hck : G.cell col row with
        | cross => exact absurd hck hk
        | _ => rw [templateHalfLen_d3]; omega⟩⟩
    else if hD4 : off < 215 then
      ⟨.a4 col row, ⟨off - 165, by
        rw [gridVarLen_eq, gridVarTemplate_a4]
        cases hck : G.cell col row with
        | cross => exact absurd hck hk
        | _ => rw [templateHalfLen_d4]; omega⟩⟩
    else
      ⟨.mid col row, ⟨off - 215, by
        rw [gridVarLen_eq, gridVarTemplate_mid]
        cases hck : G.cell col row with
        | cross => exact absurd hck hk
        | tapNeg => rw [templateHalfLen_uTapNeg]; omega
        | _ => rw [templateHalfLen_uTapPos]; omega⟩⟩

/-- Decode a flat index `j : Fin (planarGridNumStores G)` back into `GridSlot G`. -/
@[expose]
def flatToGridSlot (G : PlanarGrid) (j : Fin (planarGridNumStores G)) : GridSlot G :=
  let C := G.numClauses
  let V := G.numRows
  let nH := hBlockStores C V
  let nU := uBlockStores C V
  let nC := cellBlockStores C V
  if h0 : j.1 < nH then
    have hV : 0 < V := by
      by_contra h; have hV0 : V = 0 := by omega
      simp [nH, hBlockStores, hV0] at h0
    let idx := j.1 / 136
    let r := j.1 % 136
    have hidx : idx < (3 * C + 1) * V := by
      dsimp only [nH, hBlockStores] at h0; dsimp only [idx]; omega
    have hcol : idx / V < 3 * C + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    ⟨.h ⟨idx / V, hcol⟩ ⟨idx % V, Nat.mod_lt _ hV⟩, ⟨r, by
      rw [gridVarLen_eq, gridVarTemplate_h, templateHalfLen_h]
      dsimp only [r]; omega⟩⟩
  else if h1 : j.1 < nH + nU then
    let j1 := j.1 - nH
    let idx := j1 / 158
    let r := j1 % 158
    have hidx : idx < (3 * C) * (V + 1) := by
      dsimp only [nU, uBlockStores] at h1; dsimp only [idx, j1]; omega
    have hcol : idx / (V + 1) < 3 * C := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    ⟨.u ⟨idx / (V + 1), hcol⟩ ⟨idx % (V + 1), Nat.mod_lt _ (Nat.succ_pos V)⟩,
      ⟨r, by
        rw [gridVarLen_eq, gridVarTemplate_u, templateHalfLen_u]
        dsimp only [r]; omega⟩⟩
  else if h2 : j.1 < nH + nU + nC then
    have hV : 0 < V := by
      by_contra h; have hV0 : V = 0 := by omega
      simp [nC, cellBlockStores, hV0] at h2; omega
    let j2 := j.1 - (nH + nU)
    let idx := j2 / 378
    let off := j2 % 378
    have hidx : idx < (3 * C) * V := by
      dsimp only [nC, cellBlockStores] at h2; dsimp only [idx, j2]; omega
    let col : Fin (3 * C) := ⟨idx / V, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let row : Fin V := ⟨idx % V, Nat.mod_lt _ hV⟩
    flatCellSlot G col row off (Nat.mod_lt _ (by decide))
  else
    let j3 := j.1 - (nH + nU + nC)
    let c : Fin C := ⟨j3 / 538, by
      have hj := j.2; dsimp only [planarGridNumStores, topBlockStores] at hj
      dsimp only [j3, nH, nU, nC, C, V] at *; omega⟩
    let off := j3 % 538
    if hB1 : off < 93 then ⟨.topBLBot c, ⟨off, by
      rw [gridVarLen_eq, gridVarTemplate_topBLBot, templateHalfLen_blBot]; exact hB1⟩⟩
    else if hB2 : off < 221 then ⟨.topBLTop c, ⟨off - 93, by
      rw [gridVarLen_eq, gridVarTemplate_topBLTop, templateHalfLen_blTop]; omega⟩⟩
    else if hB3 : off < 317 then ⟨.topBM c, ⟨off - 221, by
      rw [gridVarLen_eq, gridVarTemplate_topBM, templateHalfLen_bm]; omega⟩⟩
    else if hB4 : off < 410 then ⟨.topBRBot c, ⟨off - 317, by
      rw [gridVarLen_eq, gridVarTemplate_topBRBot, templateHalfLen_brBot]; omega⟩⟩
    else ⟨.topBRTop c, ⟨off - 410, by
      rw [gridVarLen_eq, gridVarTemplate_topBRTop, templateHalfLen_brTop]
      dsimp only [off]; omega⟩⟩

/-- Quotient and remainder of `a * B + b` with `b < B`. -/
theorem div_mod_pair {a b B : ℕ} (hb : b < B) :
    (a * B + b) / B = a ∧ (a * B + b) % B = b := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have heq : a * B + b = b + B * a := by ring
  rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hb, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

/-- Helper decoding lemma for the cell-interior block of `flatToGridSlot`. -/
private lemma flatToGridSlot_cell_eq (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (off : ℕ) (hoff : off < 378)
    (hj : hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
        (378 * (col.1 * G.numRows + row.1) + off) < planarGridNumStores G) :
    flatToGridSlot G
      ⟨hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
        (378 * (col.1 * G.numRows + row.1) + off), hj⟩ =
      flatCellSlot G col row off hoff := by
  dsimp only [flatToGridSlot]
  have h1 : col.1 * G.numRows + row.1 < (3 * G.numClauses) * G.numRows := by
    nlinarith [col.2, row.2]
  have hlt : hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      (378 * (col.1 * G.numRows + row.1) + off) <
      hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
        cellBlockStores G.numClauses G.numRows := by
    dsimp only [cellBlockStores]; omega
  have hge1 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      (378 * (col.1 * G.numRows + row.1) + off) < hBlockStores G.numClauses G.numRows) := by omega
  have hge2 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      (378 * (col.1 * G.numRows + row.1) + off) <
      hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows) := by omega
  simp only [hge1, hge2, hlt, ↓reduceDIte]
  have hsub : hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      (378 * (col.1 * G.numRows + row.1) + off) -
      (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows) =
      378 * (col.1 * G.numRows + row.1) + off := Nat.add_sub_cancel_left _ _
  have hdm1 : (378 * (col.1 * G.numRows + row.1) + off) / 378 = col.1 * G.numRows + row.1 ∧
      (378 * (col.1 * G.numRows + row.1) + off) % 378 = off := by omega
  have hdm2 := div_mod_pair row.2 (a := col.1)
  have hcol : ∀ h, (⟨(hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      (378 * (col.1 * G.numRows + row.1) + off) -
      (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows)) / 378 /
      G.numRows, h⟩ : Fin (3 * G.numClauses)) = col := fun _ ↦
    Fin.ext (by dsimp only; rw [hsub, hdm1.1, hdm2.1])
  have hrow : ∀ h, (⟨(hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      (378 * (col.1 * G.numRows + row.1) + off) -
      (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows)) / 378 %
      G.numRows, h⟩ : Fin G.numRows) = row := fun _ ↦
    Fin.ext (by dsimp only; rw [hsub, hdm1.1, hdm2.2])
  have hoff' : (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      (378 * (col.1 * G.numRows + row.1) + off) -
      (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows)) % 378 = off := by
    rw [hsub, hdm1.2]
  simp only [hcol, hrow, hoff']

/-- Explicit bijection `gridSlotEquiv G : GridSlot G ≃ Fin (planarGridNumStores G)`. -/
def gridSlotEquiv (G : PlanarGrid) : GridSlot G ≃ Fin (planarGridNumStores G) where
  toFun := gridSlotToFlat G
  invFun := flatToGridSlot G
  left_inv x := by
    rcases x with ⟨v, r⟩
    cases v with
    | h col row =>
      dsimp only [flatToGridSlot, gridSlotToFlat]
      have hr : r.1 < 136 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_h]; exact templateHalfLen_h)
      have hlt : 136 * (col.1 * G.numRows + row.1) + r.1 < hBlockStores G.numClauses G.numRows := by
        have h1 : col.1 * G.numRows + row.1 < (3 * G.numClauses + 1) * G.numRows := by
          nlinarith [col.2, row.2]
        dsimp only [hBlockStores]; omega
      simp only [hlt, ↓reduceDIte]
      have hdm1 : (136 * (col.1 * G.numRows + row.1) + r.1) / 136 = col.1 * G.numRows + row.1 ∧
          (136 * (col.1 * G.numRows + row.1) + r.1) % 136 = r.1 := by omega
      have hdm2 := div_mod_pair row.2 (a := col.1)
      have hv : ∀ h1 h2, GridVar.h
          ⟨(136 * (col.1 * G.numRows + row.1) + r.1) / 136 / G.numRows, h1⟩
          ⟨(136 * (col.1 * G.numRows + row.1) + r.1) / 136 % G.numRows, h2⟩ =
          GridVar.h col row := fun _ _ ↦ by
        congr 1
        · exact Fin.ext (by dsimp only; rw [hdm1.1, hdm2.1])
        · exact Fin.ext (by dsimp only; rw [hdm1.1, hdm2.2])
      exact Sigma.ext (hv _ _) ((Fin.heq_ext_iff (congrArg (gridVarLen G) (hv _ _))).mpr hdm1.2)
    | u col row =>
      dsimp only [flatToGridSlot, gridSlotToFlat]
      have hr : r.1 < 158 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_u]; exact templateHalfLen_u)
      have hge : ¬ (hBlockStores G.numClauses G.numRows +
          (158 * (col.1 * (G.numRows + 1) + row.1) + r.1) <
          hBlockStores G.numClauses G.numRows) := by omega
      have hlt : hBlockStores G.numClauses G.numRows +
          (158 * (col.1 * (G.numRows + 1) + row.1) + r.1) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows := by
        have h1 : col.1 * (G.numRows + 1) + row.1 < (3 * G.numClauses) * (G.numRows + 1) := by
          nlinarith [col.2, row.2]
        dsimp only [uBlockStores]; omega
      simp only [hge, hlt, ↓reduceDIte]
      have hsub : hBlockStores G.numClauses G.numRows +
          (158 * (col.1 * (G.numRows + 1) + row.1) + r.1) -
          hBlockStores G.numClauses G.numRows =
          158 * (col.1 * (G.numRows + 1) + row.1) + r.1 := Nat.add_sub_cancel_left _ _
      have hdm1 : (158 * (col.1 * (G.numRows + 1) + row.1) + r.1) / 158 =
          col.1 * (G.numRows + 1) + row.1 ∧
          (158 * (col.1 * (G.numRows + 1) + row.1) + r.1) % 158 = r.1 := by omega
      have hdm2 := div_mod_pair row.2 (a := col.1)
      have hv : ∀ h1 h2, GridVar.u
          ⟨(hBlockStores G.numClauses G.numRows +
            (158 * (col.1 * (G.numRows + 1) + row.1) + r.1) -
            hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1), h1⟩
          ⟨(hBlockStores G.numClauses G.numRows +
            (158 * (col.1 * (G.numRows + 1) + row.1) + r.1) -
            hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1), h2⟩ =
          GridVar.u col row := fun _ _ ↦ by
        congr 1
        · exact Fin.ext (by dsimp only; rw [hsub, hdm1.1, hdm2.1])
        · exact Fin.ext (by dsimp only; rw [hsub, hdm1.1, hdm2.2])
      exact Sigma.ext (hv _ _)
        ((Fin.heq_ext_iff (congrArg (gridVarLen G) (hv _ _))).mpr
          (by dsimp only; rw [hsub, hdm1.2]))
    | a1 col row =>
      have hr := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a1])
      dsimp only [gridSlotToFlat]
      cases hk : G.cell col row <;>
        simp only [hk, templateHalfLen_a1, templateHalfLen_d1] at hr
      · rw [flatToGridSlot_cell_eq G col row r.1 (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.pass = .cross) by decide, show r.1 < 55 by omega,
          ↓reduceDIte]
      · rw [flatToGridSlot_cell_eq G col row r.1 (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapPos = .cross) by decide, show r.1 < 55 by omega,
          ↓reduceDIte]
      · rw [flatToGridSlot_cell_eq G col row r.1 (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapNeg = .cross) by decide, show r.1 < 55 by omega,
          ↓reduceDIte]
      · rw [flatToGridSlot_cell_eq G col row r.1 (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show r.1 < 88 by omega, ↓reduceDIte]
    | a2 col row =>
      have hr := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a2])
      dsimp only [gridSlotToFlat]
      have hcell : G.cell col row = .pass ∨ G.cell col row = .tapPos ∨
          G.cell col row = .tapNeg ∨ G.cell col row = .cross := by
        cases G.cell col row <;> simp
      rcases hcell with hk | hk | hk | hk
      · simp only [hk, templateHalfLen_d2] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (55 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.pass = .cross) by decide,
          show ¬ (55 + r.1 < 55) by omega, show 55 + r.1 < 110 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_d2] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (55 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapPos = .cross) by decide,
          show ¬ (55 + r.1 < 55) by omega, show 55 + r.1 < 110 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_d2] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (55 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapNeg = .cross) by decide,
          show ¬ (55 + r.1 < 55) by omega, show 55 + r.1 < 110 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_a2] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (88 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (88 + r.1 < 88) by omega, show 88 + r.1 < 176 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | a3 col row =>
      have hr := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a3])
      dsimp only [gridSlotToFlat]
      have hcell : G.cell col row = .pass ∨ G.cell col row = .tapPos ∨
          G.cell col row = .tapNeg ∨ G.cell col row = .cross := by
        cases G.cell col row <;> simp
      rcases hcell with hk | hk | hk | hk
      · simp only [hk, templateHalfLen_d3] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (110 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.pass = .cross) by decide,
          show ¬ (110 + r.1 < 55) by omega, show ¬ (110 + r.1 < 110) by omega,
          show 110 + r.1 < 165 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_d3] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (110 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapPos = .cross) by decide,
          show ¬ (110 + r.1 < 55) by omega, show ¬ (110 + r.1 < 110) by omega,
          show 110 + r.1 < 165 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_d3] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (110 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapNeg = .cross) by decide,
          show ¬ (110 + r.1 < 55) by omega, show ¬ (110 + r.1 < 110) by omega,
          show 110 + r.1 < 165 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_a3] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (176 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (176 + r.1 < 88) by omega, show ¬ (176 + r.1 < 176) by omega,
          show 176 + r.1 < 264 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | a4 col row =>
      have hr := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_a4])
      dsimp only [gridSlotToFlat]
      have hcell : G.cell col row = .pass ∨ G.cell col row = .tapPos ∨
          G.cell col row = .tapNeg ∨ G.cell col row = .cross := by
        cases G.cell col row <;> simp
      rcases hcell with hk | hk | hk | hk
      · simp only [hk, templateHalfLen_d4] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (165 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.pass = .cross) by decide,
          show ¬ (165 + r.1 < 55) by omega, show ¬ (165 + r.1 < 110) by omega,
          show ¬ (165 + r.1 < 165) by omega, show 165 + r.1 < 215 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_d4] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (165 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapPos = .cross) by decide,
          show ¬ (165 + r.1 < 55) by omega, show ¬ (165 + r.1 < 110) by omega,
          show ¬ (165 + r.1 < 165) by omega, show 165 + r.1 < 215 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_d4] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (165 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapNeg = .cross) by decide,
          show ¬ (165 + r.1 < 55) by omega, show ¬ (165 + r.1 < 110) by omega,
          show ¬ (165 + r.1 < 165) by omega, show 165 + r.1 < 215 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_a4] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (264 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (264 + r.1 < 88) by omega, show ¬ (264 + r.1 < 176) by omega,
          show ¬ (264 + r.1 < 264) by omega, show 264 + r.1 < 352 by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | mid col row =>
      have hr := Nat.lt_of_lt_of_eq r.2 (by rw [gridVarLen_eq, gridVarTemplate_mid])
      dsimp only [gridSlotToFlat]
      have hcell : G.cell col row = .pass ∨ G.cell col row = .tapPos ∨
          G.cell col row = .tapNeg ∨ G.cell col row = .cross := by
        cases G.cell col row <;> simp
      rcases hcell with hk | hk | hk | hk
      · simp only [hk, templateHalfLen_uTapPos] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (215 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.pass = .cross) by decide,
          show ¬ (215 + r.1 < 55) by omega, show ¬ (215 + r.1 < 110) by omega,
          show ¬ (215 + r.1 < 165) by omega, show ¬ (215 + r.1 < 215) by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_uTapPos] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (215 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapPos = .cross) by decide,
          show ¬ (215 + r.1 < 55) by omega, show ¬ (215 + r.1 < 110) by omega,
          show ¬ (215 + r.1 < 165) by omega, show ¬ (215 + r.1 < 215) by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_uTapNeg] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (215 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (CellKind.tapNeg = .cross) by decide,
          show ¬ (215 + r.1 < 55) by omega, show ¬ (215 + r.1 < 110) by omega,
          show ¬ (215 + r.1 < 165) by omega, show ¬ (215 + r.1 < 215) by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · simp only [hk, templateHalfLen_uCross] at hr ⊢
        rw [flatToGridSlot_cell_eq G col row (352 + r.1) (by omega)]
        dsimp only [flatCellSlot]
        simp only [hk, show ¬ (352 + r.1 < 88) by omega, show ¬ (352 + r.1 < 176) by omega,
          show ¬ (352 + r.1 < 264) by omega, show ¬ (352 + r.1 < 352) by omega, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    | topBLBot c =>
      have hr : r.1 < 93 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBLBot]; exact templateHalfLen_blBot)
      dsimp only [flatToGridSlot, gridSlotToFlat]
      have hge1 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + r.1) <
          hBlockStores G.numClauses G.numRows) := by omega
      have hge2 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + r.1) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows) := by omega
      have hge3 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + r.1) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
            cellBlockStores G.numClauses G.numRows) := by omega
      simp only [hge1, hge2, hge3, Nat.add_sub_cancel_left,
        show (538 * c.1 + r.1) % 538 = r.1 by omega, hr, ↓reduceDIte]
      have hv : ∀ h1, GridVar.topBLBot ⟨(hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows +
          (538 * c.1 + r.1) - (hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows)) / 538,
            h1⟩ =
          GridVar.topBLBot c := fun _ ↦ congrArg GridVar.topBLBot (Fin.ext (by
        dsimp only; rw [Nat.add_sub_cancel_left]; omega))
      exact Sigma.ext (hv _) ((Fin.heq_ext_iff (congrArg (gridVarLen G) (hv _))).mpr rfl)
    | topBLTop c =>
      have hr : r.1 < 128 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBLTop]; exact templateHalfLen_blTop)
      dsimp only [flatToGridSlot, gridSlotToFlat]
      have hge1 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (93 + r.1)) <
          hBlockStores G.numClauses G.numRows) := by omega
      have hge2 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (93 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows) := by omega
      have hge3 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (93 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
            cellBlockStores G.numClauses G.numRows) := by omega
      simp only [hge1, hge2, hge3, Nat.add_sub_cancel_left,
        show (538 * c.1 + (93 + r.1)) % 538 = 93 + r.1 by omega,
        show ¬ (93 + r.1 < 93) by omega, show 93 + r.1 < 221 by omega, ↓reduceDIte]
      have hv : ∀ h1, GridVar.topBLTop ⟨(hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows +
          (538 * c.1 + (93 + r.1)) - (hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows)) / 538,
            h1⟩ =
          GridVar.topBLTop c := fun _ ↦ congrArg GridVar.topBLTop (Fin.ext (by
        dsimp only; rw [Nat.add_sub_cancel_left]; omega))
      exact Sigma.ext (hv _)
        ((Fin.heq_ext_iff (congrArg (gridVarLen G) (hv _))).mpr rfl)
    | topBM c =>
      have hr : r.1 < 96 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBM]; exact templateHalfLen_bm)
      dsimp only [flatToGridSlot, gridSlotToFlat]
      have hge1 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (221 + r.1)) <
          hBlockStores G.numClauses G.numRows) := by omega
      have hge2 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (221 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows) := by omega
      have hge3 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (221 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
            cellBlockStores G.numClauses G.numRows) := by omega
      simp only [hge1, hge2, hge3, Nat.add_sub_cancel_left,
        show (538 * c.1 + (221 + r.1)) % 538 = 221 + r.1 by omega,
        show ¬ (221 + r.1 < 93) by omega, show ¬ (221 + r.1 < 221) by omega,
        show 221 + r.1 < 317 by omega, ↓reduceDIte]
      have hv : ∀ h1, GridVar.topBM ⟨(hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows +
          (538 * c.1 + (221 + r.1)) - (hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows)) / 538,
            h1⟩ =
          GridVar.topBM c := fun _ ↦ congrArg GridVar.topBM (Fin.ext (by
        dsimp only; rw [Nat.add_sub_cancel_left]; omega))
      exact Sigma.ext (hv _)
        ((Fin.heq_ext_iff (congrArg (gridVarLen G) (hv _))).mpr rfl)
    | topBRBot c =>
      have hr : r.1 < 93 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBRBot]; exact templateHalfLen_brBot)
      dsimp only [flatToGridSlot, gridSlotToFlat]
      have hge1 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (317 + r.1)) <
          hBlockStores G.numClauses G.numRows) := by omega
      have hge2 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (317 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows) := by omega
      have hge3 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (317 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
            cellBlockStores G.numClauses G.numRows) := by omega
      simp only [hge1, hge2, hge3, Nat.add_sub_cancel_left,
        show (538 * c.1 + (317 + r.1)) % 538 = 317 + r.1 by omega,
        show ¬ (317 + r.1 < 93) by omega, show ¬ (317 + r.1 < 221) by omega,
        show ¬ (317 + r.1 < 317) by omega, show 317 + r.1 < 410 by omega, ↓reduceDIte]
      have hv : ∀ h1, GridVar.topBRBot ⟨(hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows +
          (538 * c.1 + (317 + r.1)) - (hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows)) / 538,
            h1⟩ =
          GridVar.topBRBot c := fun _ ↦ congrArg GridVar.topBRBot (Fin.ext (by
        dsimp only; rw [Nat.add_sub_cancel_left]; omega))
      exact Sigma.ext (hv _)
        ((Fin.heq_ext_iff (congrArg (gridVarLen G) (hv _))).mpr rfl)
    | topBRTop c =>
      have hr : r.1 < 128 := Nat.lt_of_lt_of_eq r.2 (by
        rw [gridVarLen_eq, gridVarTemplate_topBRTop]; exact templateHalfLen_brTop)
      dsimp only [flatToGridSlot, gridSlotToFlat]
      have hge1 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (410 + r.1)) <
          hBlockStores G.numClauses G.numRows) := by omega
      have hge2 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (410 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows) := by omega
      have hge3 : ¬ (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
          cellBlockStores G.numClauses G.numRows + (538 * c.1 + (410 + r.1)) <
          hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
            cellBlockStores G.numClauses G.numRows) := by omega
      simp only [hge1, hge2, hge3, Nat.add_sub_cancel_left,
        show (538 * c.1 + (410 + r.1)) % 538 = 410 + r.1 by omega,
        show ¬ (410 + r.1 < 93) by omega, show ¬ (410 + r.1 < 221) by omega,
        show ¬ (410 + r.1 < 317) by omega, show ¬ (410 + r.1 < 410) by omega, ↓reduceDIte]
      have hv : ∀ h1, GridVar.topBRTop ⟨(hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows +
          (538 * c.1 + (410 + r.1)) - (hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows)) / 538,
            h1⟩ =
          GridVar.topBRTop c := fun _ ↦ congrArg GridVar.topBRTop (Fin.ext (by
        dsimp only; rw [Nat.add_sub_cancel_left]; omega))
      exact Sigma.ext (hv _)
        ((Fin.heq_ext_iff (congrArg (gridVarLen G) (hv _))).mpr rfl)
  right_inv j := by
    apply Fin.ext
    dsimp only [flatToGridSlot, flatCellSlot]
    split_ifs with h0 h1 h2 hk hA1 hA2 hA3 hA4 hD1 hD2 hD3 hD4 hB1 hB2 hB3 hB4
    all_goals dsimp only [gridSlotToFlat]
    · have hdm := Nat.div_add_mod (j.1 / 136) G.numRows
      rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - hBlockStores G.numClauses G.numRows) / 158)
        (G.numRows + 1)
      rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      simp only [hk]; rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      simp only [hk]; rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      simp only [hk]; rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      simp only [hk]; rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      rw [mul_comm] at hdm; omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      cases hck : G.cell _ _ <;> (try exact absurd hck hk) <;>
        dsimp only <;> rw [mul_comm] at hdm <;> omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      cases hck : G.cell _ _ <;> (try exact absurd hck hk) <;>
        dsimp only <;> rw [mul_comm] at hdm <;> omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      cases hck : G.cell _ _ <;> (try exact absurd hck hk) <;>
        dsimp only <;> rw [mul_comm] at hdm <;> omega
    · have hdm := Nat.div_add_mod ((j.1 - (hBlockStores G.numClauses G.numRows +
        uBlockStores G.numClauses G.numRows)) / 378) G.numRows
      cases hck : G.cell _ _ <;> (try exact absurd hck hk) <;>
        dsimp only <;> rw [mul_comm] at hdm <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega

/-- Flat `ThreeChainInstance` realizing `planarGridCycleSystem G` with `radius = 20`. -/
@[expose]
def planarGridToThreeChain (G : PlanarGrid) : ThreeChainInstance where
  numStores := planarGridNumStores G
  radius := 20
  coords c j :=
    let x := flatToGridSlot G j
    match c.1 with
    | 0 => gridVarPtNat G x.1 (2 * x.2.1)
    | 1 => gridVarPtNat G x.1 (2 * x.2.1 + 1)
    | _ => gridVarDirectOrangeNat G x.1 x.2

private lemma planarGridToThreeChain_eq_reindex (G : PlanarGrid) :
    (planarGridToThreeChain G).toRealChains =
      fun c ↦ (planarGridCycleSystem G).toRealChains c ∘
        ((Fintype.equivFin (GridSlot G)).symm.trans (gridSlotEquiv G)).symm := by
  funext c j
  rw [ThreeChainInstance.toRealChains_eq]
  change Fin (planarGridNumStores G) at j
  let x := flatToGridSlot G j
  have hor := planarGridOrangeMap_eq_direct G x
  dsimp only [planarGridToThreeChain]
  refine Eq.trans ?_
    (planarGridCycleSystem_toRealChains_eq G c (Fintype.equivFin (GridSlot G) x)).symm
  rw [Equiv.symm_apply_apply]
  fin_cases c
  · simp only [gridVarGreen_eq, Int.cast_natCast]; rfl
  · simp only [gridVarBlue_eq, Int.cast_natCast]; rfl
  · dsimp only; rw [hor]; simp only [Int.cast_natCast]; rfl

/-- Every `planarGridToThreeChain G` is pairwise `20`-satisfiable. -/
theorem planarGridToThreeChain_pairwiseSatisfiable (G : PlanarGrid) :
    PairwiseSatisfiable (20 : ℝ) (planarGridToThreeChain G).toRealChains := by
  rw [planarGridToThreeChain_eq_reindex G]
  exact pairwiseSatisfiable_of_reindex _ (planarGridCycleSystem_pairwiseSatisfiable G)

/-- `planarGridToThreeChain G` is `20`-satisfiable by one supermarket chain iff `G.Satisfiable`. -/
theorem planarGridToThreeChain_satisfiableByOne_iff (G : PlanarGrid) :
    SatisfiableByOne (20 : ℝ) (planarGridToThreeChain G).toRealChains ↔ G.Satisfiable := by
  rw [planarGridToThreeChain_eq_reindex G]
  constructor
  · intro h
    rw [← planarGridCycleSystem_satisfiableByOne_iff G]
    have hback := satisfiableByOne_of_reindex
      ((Fintype.equivFin (GridSlot G)).symm.trans (gridSlotEquiv G)).symm h
    have hfun : (fun c ↦ ((planarGridCycleSystem G).toRealChains c ∘
        ⇑((Fintype.equivFin (GridSlot G)).symm.trans (gridSlotEquiv G)).symm) ∘
        ⇑((Fintype.equivFin (GridSlot G)).symm.trans (gridSlotEquiv G)).symm.symm) =
        (planarGridCycleSystem G).toRealChains := by
      funext c j
      exact congrArg ((planarGridCycleSystem G).toRealChains c)
        (Equiv.symm_apply_apply ((Fintype.equivFin (GridSlot G)).symm.trans (gridSlotEquiv G)) j)
    rwa [hfun] at hback
  · intro h
    exact satisfiableByOne_of_reindex _ ((planarGridCycleSystem_satisfiableByOne_iff G).mpr h)

end PlanarGridFlatLayout

section FullReductionAndHardness

/-- Trivial 1-store pairwise-`20`-satisfiable YES 3-chain instance (used when `φ = []`). -/
@[expose]
def yesThreeChain : ThreeChainInstance where
  numStores := 1
  radius := 20
  coords _ _ := (0, 0)

/-- Concrete 2-store shifted $C_6$ pairwise-`20`-satisfiable NO 3-chain instance (used when
some clause of `φ` does not have length `3`). -/
@[expose]
def noThreeChain : ThreeChainInstance where
  numStores := 2
  radius := 20
  coords c j :=
    match c.1, j.1 with
    | 0, 0 => (100, 140)
    | 0, _ => (100, 60)
    | 1, 0 => (140, 120)
    | 1, _ => (60, 80)
    | _, 0 => (140, 80)
    | _, _ => (60, 120)

/-- `yesThreeChain` is pairwise `20`-satisfiable and jointly `20`-satisfiable. -/
theorem yesThreeChain_mem : yesThreeChain ∈ threeChainLanguage := by
  rw [mem_threeChainLanguage_iff]
  refine ⟨fun _ ↦ ((0 : ℝ), (0 : ℝ)), fun c ↦ ⟨Equiv.refl _, fun j ↦ ?_⟩⟩
  simp [ThreeChainInstance.toRealChains_eq, yesThreeChain]

/-- `noThreeChain` is pairwise `20`-satisfiable. -/
theorem noThreeChain_pairwiseSatisfiable :
    PairwiseSatisfiable (20 : ℝ) noThreeChain.toRealChains := by
  have hpair : ∀ (c₁ c₂ : Fin 3) (τ : Equiv.Perm (Fin 2)),
      (∀ j : Fin 2, dist (noThreeChain.toRealChains c₁ j)
        (noThreeChain.toRealChains c₂ (τ j)) ≤ 2 * (20 : ℝ)) →
      ∃ s, SatisfiesChain (20 : ℝ) (noThreeChain.toRealChains c₁) s ∧
           SatisfiesChain (20 : ℝ) (noThreeChain.toRealChains c₂) s := by
    intro c₁ c₂ τ hτ
    have hmid : ∀ j : Fin 2, ∃ pt : ℝ × ℝ,
        dist pt (noThreeChain.toRealChains c₁ j) ≤ 20 ∧
        dist pt (noThreeChain.toRealChains c₂ (τ j)) ≤ 20 := fun j ↦ by
      obtain ⟨pt, h1, h2⟩ := closedBall_plane_inter_nonempty_iff.mpr (hτ j)
      exact ⟨pt, Metric.mem_closedBall.mp h1, Metric.mem_closedBall.mp h2⟩
    choose s hs1 hs2 using hmid
    exact ⟨s, ⟨Equiv.refl _, hs1⟩, ⟨τ, hs2⟩⟩
  have h01 : ∀ j : Fin 2, dist (noThreeChain.toRealChains 0 j)
      (noThreeChain.toRealChains 1 j) ≤ 2 * (20 : ℝ) := fun j ↦ by
    fin_cases j <;> simp [ThreeChainInstance.toRealChains_eq, noThreeChain, dist_plane_le_iff] <;>
      norm_num
  have h12 : ∀ j : Fin 2, dist (noThreeChain.toRealChains 1 j)
      (noThreeChain.toRealChains 2 j) ≤ 2 * (20 : ℝ) := fun j ↦ by
    fin_cases j <;> simp [ThreeChainInstance.toRealChains_eq, noThreeChain, Real.dist_eq] <;>
      norm_num
  have h02 : ∀ j : Fin 2, dist (noThreeChain.toRealChains 0 j)
      (noThreeChain.toRealChains 2 (Equiv.swap (0 : Fin 2) 1 j)) ≤ 2 * (20 : ℝ) := fun j ↦ by
    fin_cases j <;>
      simp [ThreeChainInstance.toRealChains_eq, noThreeChain, dist_plane_le_iff,
        Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      norm_num
  have hsymm : ∀ a b : Fin 3,
      (∃ s, SatisfiesChain (20 : ℝ) (noThreeChain.toRealChains a) s ∧
            SatisfiesChain (20 : ℝ) (noThreeChain.toRealChains b) s) →
      (∃ s, SatisfiesChain (20 : ℝ) (noThreeChain.toRealChains b) s ∧
            SatisfiesChain (20 : ℝ) (noThreeChain.toRealChains a) s) :=
    fun _ _ ⟨s, h1, h2⟩ ↦ ⟨s, h2, h1⟩
  intro c₁ c₂
  fin_cases c₁ <;> fin_cases c₂
  · exact ⟨noThreeChain.toRealChains 0,
      ⟨Equiv.refl _, fun j ↦ by simp⟩, ⟨Equiv.refl _, fun j ↦ by simp⟩⟩
  · exact hpair 0 1 (Equiv.refl _) h01
  · exact hpair 0 2 (Equiv.swap (0 : Fin 2) 1) h02
  · exact hsymm 0 1 (hpair 0 1 (Equiv.refl _) h01)
  · exact ⟨noThreeChain.toRealChains 1,
      ⟨Equiv.refl _, fun j ↦ by simp⟩, ⟨Equiv.refl _, fun j ↦ by simp⟩⟩
  · exact hpair 1 2 (Equiv.refl _) h12
  · exact hsymm 0 2 (hpair 0 2 (Equiv.swap (0 : Fin 2) 1) h02)
  · exact hsymm 1 2 (hpair 1 2 (Equiv.refl _) h12)
  · exact ⟨noThreeChain.toRealChains 2,
      ⟨Equiv.refl _, fun j ↦ by simp⟩, ⟨Equiv.refl _, fun j ↦ by simp⟩⟩

/-- `noThreeChain` is NOT `20`-satisfiable by a single supermarket chain. -/
theorem noThreeChain_not_mem : noThreeChain ∉ threeChainLanguage := by
  rw [mem_threeChainLanguage_iff,
    satisfiableByOne_iff_hasColorfulCliquePartition (by norm_num),
    hasColorfulCliquePartition_iff_exists_perm]
  rintro ⟨σ, hσ⟩
  let z : Fin noThreeChain.numStores := ⟨0, by decide⟩
  have h01 := (hσ z 0 1 (by decide)).2
  have h02 := (hσ z 0 2 (by decide)).2
  have h12 := (hσ z 1 2 (by decide)).2
  generalize σ 0 z = a at h01 h02
  generalize σ 1 z = b at h01 h12
  generalize σ 2 z = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [ThreeChainInstance.toRealChains_eq, noThreeChain, dist_plane_le_iff,
      abs_le, Fin.val_zero, Fin.val_one, Fin.val_two] at h01 h02 h12 <;>
    solve | norm_num at h01 | norm_num at h02 | norm_num at h12

/-- Full polynomial-time many-one reduction from `Cslib.Logic.PL.CNF ℕ` (`ExactThreeSAT`) to
`ThreeChainInstance`. -/
def exactThreeSATToThreeChain (φ : Cslib.Logic.PL.CNF ℕ) : ThreeChainInstance :=
  if !(φ.all fun c ↦ decide (c.length = 3)) then noThreeChain
  else if φ.isEmpty then yesThreeChain
  else planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ))

/-- Every instance produced by `exactThreeSATToThreeChain` is pairwise satisfiable
(`main.tex:183`). -/
theorem exactThreeSATToThreeChain_pairwiseSatisfiable (φ : Cslib.Logic.PL.CNF ℕ) :
    PairwiseSatisfiable ((exactThreeSATToThreeChain φ).radius : ℝ)
      (exactThreeSATToThreeChain φ).toRealChains := by
  by_cases hval : (φ.all fun c ↦ decide (c.length = 3)) = true
  · by_cases hemp : φ.isEmpty = true
    · have h : exactThreeSATToThreeChain φ = yesThreeChain := by
        simp [exactThreeSATToThreeChain, hval, hemp]
      rw [h]; exact yesThreeChain_mem.1
    · have h : exactThreeSATToThreeChain φ =
          planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ)) := by
        simp [exactThreeSATToThreeChain, hval, hemp]
      rw [h]; exact planarGridToThreeChain_pairwiseSatisfiable _
  · have h : exactThreeSATToThreeChain φ = noThreeChain := by
      simp [exactThreeSATToThreeChain, hval]
    rw [h]; exact noThreeChain_pairwiseSatisfiable

/-- Exact reduction correctness:
`exactThreeSATToThreeChain φ ∈ threeChainLanguage ↔ φ ∈ ExactThreeSAT`. -/
theorem exactThreeSATToThreeChain_mem_iff (φ : Cslib.Logic.PL.CNF ℕ) :
    exactThreeSATToThreeChain φ ∈ threeChainLanguage ↔ φ ∈ ExactThreeSAT := by
  dsimp only [exactThreeSATToThreeChain]
  split_ifs with hinv hemp
  · have hnot : φ ∉ ExactThreeSAT := by
      rintro ⟨hlen, _⟩
      have hall : (φ.all fun c ↦ decide (c.length = 3)) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact hlen
      simp [hall] at hinv
    exact ⟨fun h ↦ absurd h noThreeChain_not_mem, fun h ↦ absurd h hnot⟩
  · have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    have hmem : ([] : Cslib.Logic.PL.CNF ℕ) ∈ ExactThreeSAT :=
      ⟨fun _ h ↦ by simp at h, ⟨fun _ ↦ false, rfl⟩⟩
    exact ⟨fun _ ↦ hmem, fun _ ↦ yesThreeChain_mem⟩
  · have hlen : ∀ c ∈ φ, c.length = 3 := by
      have hall : (φ.all fun c ↦ decide (c.length = 3)) = true := by
        cases h : (φ.all fun c ↦ decide (c.length = 3)) <;> simp_all
      simpa only [List.all_eq_true, decide_eq_true_eq] using hall
    rw [mem_threeChainLanguage_iff]
    change SatisfiableByOne (20 : ℝ) _ ↔ (∀ c ∈ φ, c.length = 3) ∧ φ.Satisfiable
    rw [planarGridToThreeChain_satisfiableByOne_iff,
      threeCNFToPlanarGrid_sat_iff (cnfToThreeCNF_isBounded hlen),
      cnfToThreeCNF_sat_iff hlen]
    exact ⟨fun h ↦ ⟨hlen, h⟩, fun h ↦ h.2⟩


end FullReductionAndHardness

section HardnessFlatLayoutAPI

/-- Closed-form equation for `hBlockStores`. -/
theorem hBlockStores_eq (C V : ℕ) : hBlockStores C V = 136 * ((3 * C + 1) * V) := rfl
/-- Closed-form equation for `uBlockStores`. -/
theorem uBlockStores_eq (C V : ℕ) : uBlockStores C V = 158 * ((3 * C) * (V + 1)) := rfl
/-- Closed-form equation for `cellBlockStores`. -/
theorem cellBlockStores_eq (C V : ℕ) : cellBlockStores C V = 378 * ((3 * C) * V) := rfl
/-- Closed-form equation for `topBlockStores`. -/
theorem topBlockStores_eq (C : ℕ) : topBlockStores C = 538 * C := rfl

/-- Store-count expansion for `planarGridNumStores`. -/
theorem planarGridNumStores_eq (G : PlanarGrid) :
    planarGridNumStores G =
      hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
        cellBlockStores G.numClauses G.numRows + topBlockStores G.numClauses := rfl

/-- Store-count projection for `planarGridToThreeChain`. -/
theorem planarGridToThreeChain_numStores (G : PlanarGrid) :
    (planarGridToThreeChain G).numStores = planarGridNumStores G := rfl

/-- Radius projection for `planarGridToThreeChain`. -/
theorem planarGridToThreeChain_radius (G : PlanarGrid) :
    (planarGridToThreeChain G).radius = 20 := rfl

/-- Coordinate projection for `planarGridToThreeChain`. -/
theorem planarGridToThreeChain_coords_eq (G : PlanarGrid) (c : Fin 3)
    (j : Fin (planarGridToThreeChain G).numStores) :
    (planarGridToThreeChain G).coords c j =
      let x := flatToGridSlot G j
      match c.1 with
      | 0 => gridVarPtNat G x.1 (2 * x.2.1)
      | 1 => gridVarPtNat G x.1 (2 * x.2.1 + 1)
      | _ => gridVarDirectOrangeNat G x.1 x.2 := rfl

/-- Branch equation for `flatToGridSlot` in the `H` block. -/
theorem flatToGridSlot_lt_hBlock (G : PlanarGrid) (j : Fin (planarGridNumStores G))
    (h0 : j.1 < hBlockStores G.numClauses G.numRows)
    (hV : 0 < G.numRows)
    (hcol : (j.1 / 136) / G.numRows < 3 * G.numClauses + 1) :
    flatToGridSlot G j =
      ⟨.h ⟨(j.1 / 136) / G.numRows, hcol⟩ ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hV⟩,
        ⟨j.1 % 136, by
          rw [gridVarLen_eq, gridVarTemplate_h, templateHalfLen_h]
          exact Nat.mod_lt _ (by decide)⟩⟩ := by
  dsimp only [flatToGridSlot]; simp only [h0, ↓reduceDIte]

/-- Branch equation for `flatToGridSlot` in the `U` block. -/
theorem flatToGridSlot_lt_uBlock (G : PlanarGrid) (j : Fin (planarGridNumStores G))
    (h0 : ¬ (j.1 < hBlockStores G.numClauses G.numRows))
    (h1 : j.1 < hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows)
    (hcol : ((j.1 - hBlockStores G.numClauses G.numRows) / 158) / (G.numRows + 1) <
      3 * G.numClauses) :
    let j1 := j.1 - hBlockStores G.numClauses G.numRows
    flatToGridSlot G j =
      ⟨.u ⟨(j1 / 158) / (G.numRows + 1), hcol⟩
        ⟨(j1 / 158) % (G.numRows + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
        ⟨j1 % 158, by
          rw [gridVarLen_eq, gridVarTemplate_u, templateHalfLen_u]
          exact Nat.mod_lt _ (by decide)⟩⟩ := by
  dsimp only [flatToGridSlot]; simp only [h0, h1, ↓reduceDIte]

/-- Branch equation for `flatToGridSlot` in the cell-interior block. -/
theorem flatToGridSlot_lt_cellBlock (G : PlanarGrid) (j : Fin (planarGridNumStores G))
    (h0 : ¬ (j.1 < hBlockStores G.numClauses G.numRows))
    (h1 : ¬ (j.1 < hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows))
    (h2 : j.1 < hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      cellBlockStores G.numClauses G.numRows)
    (hV : 0 < G.numRows)
    (hcol : ((j.1 - (hBlockStores G.numClauses G.numRows +
      uBlockStores G.numClauses G.numRows)) / 378) / G.numRows < 3 * G.numClauses) :
    let j2 := j.1 - (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows)
    let col : Fin (3 * G.numClauses) := ⟨(j2 / 378) / G.numRows, hcol⟩
    let row : Fin G.numRows := ⟨(j2 / 378) % G.numRows, Nat.mod_lt _ hV⟩
    let off := j2 % 378
    flatToGridSlot G j =
      if hk : G.cell col row = .cross then
        if hA1 : off < 88 then
          ⟨.a1 col row, ⟨off, by
            rw [gridVarLen_eq, gridVarTemplate_a1, hk, templateHalfLen_a1]; exact hA1⟩⟩
        else if hA2 : off < 176 then
          ⟨.a2 col row, ⟨off - 88, by
            rw [gridVarLen_eq, gridVarTemplate_a2, hk, templateHalfLen_a2]; omega⟩⟩
        else if hA3 : off < 264 then
          ⟨.a3 col row, ⟨off - 176, by
            rw [gridVarLen_eq, gridVarTemplate_a3, hk, templateHalfLen_a3]; omega⟩⟩
        else if hA4 : off < 352 then
          ⟨.a4 col row, ⟨off - 264, by
            rw [gridVarLen_eq, gridVarTemplate_a4, hk, templateHalfLen_a4]; omega⟩⟩
        else
          ⟨.mid col row, ⟨off - 352, by
            rw [gridVarLen_eq, gridVarTemplate_mid, hk, templateHalfLen_uCross]
            have : off < 378 := Nat.mod_lt _ (by decide); omega⟩⟩
      else
        if hD1 : off < 55 then
          ⟨.a1 col row, ⟨off, by
            rw [gridVarLen_eq, gridVarTemplate_a1]
            cases hck : G.cell col row with
            | cross => exact absurd hck hk
            | _ => rw [templateHalfLen_d1]; omega⟩⟩
        else if hD2 : off < 110 then
          ⟨.a2 col row, ⟨off - 55, by
            rw [gridVarLen_eq, gridVarTemplate_a2]
            cases hck : G.cell col row with
            | cross => exact absurd hck hk
            | _ => rw [templateHalfLen_d2]; omega⟩⟩
        else if hD3 : off < 165 then
          ⟨.a3 col row, ⟨off - 110, by
            rw [gridVarLen_eq, gridVarTemplate_a3]
            cases hck : G.cell col row with
            | cross => exact absurd hck hk
            | _ => rw [templateHalfLen_d3]; omega⟩⟩
        else if hD4 : off < 215 then
          ⟨.a4 col row, ⟨off - 165, by
            rw [gridVarLen_eq, gridVarTemplate_a4]
            cases hck : G.cell col row with
            | cross => exact absurd hck hk
            | _ => rw [templateHalfLen_d4]; omega⟩⟩
        else
          ⟨.mid col row, ⟨off - 215, by
            rw [gridVarLen_eq, gridVarTemplate_mid]
            have : off < 378 := Nat.mod_lt _ (by decide)
            cases hck : G.cell col row with
            | cross => exact absurd hck hk
            | tapNeg => rw [templateHalfLen_uTapNeg]; omega
            | _ => rw [templateHalfLen_uTapPos]; omega⟩⟩ := by
  dsimp only [flatToGridSlot, flatCellSlot]; simp only [h0, h1, h2, ↓reduceDIte]

/-- Branch equation for `flatToGridSlot` in the top-clause block. -/
theorem flatToGridSlot_ge_cellBlock (G : PlanarGrid) (j : Fin (planarGridNumStores G))
    (h0 : ¬ (j.1 < hBlockStores G.numClauses G.numRows))
    (h1 : ¬ (j.1 < hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows))
    (h2 : ¬ (j.1 < hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      cellBlockStores G.numClauses G.numRows))
    (hc : (j.1 - (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      cellBlockStores G.numClauses G.numRows)) / 538 < G.numClauses) :
    let j3 := j.1 - (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows +
      cellBlockStores G.numClauses G.numRows)
    let c : Fin G.numClauses := ⟨j3 / 538, hc⟩
    let off := j3 % 538
    flatToGridSlot G j =
      if hB1 : off < 93 then ⟨.topBLBot c, ⟨off, by
        rw [gridVarLen_eq, gridVarTemplate_topBLBot, templateHalfLen_blBot]; exact hB1⟩⟩
      else if hB2 : off < 221 then ⟨.topBLTop c, ⟨off - 93, by
        rw [gridVarLen_eq, gridVarTemplate_topBLTop, templateHalfLen_blTop]; omega⟩⟩
      else if hB3 : off < 317 then ⟨.topBM c, ⟨off - 221, by
        rw [gridVarLen_eq, gridVarTemplate_topBM, templateHalfLen_bm]; omega⟩⟩
      else if hB4 : off < 410 then ⟨.topBRBot c, ⟨off - 317, by
        rw [gridVarLen_eq, gridVarTemplate_topBRBot, templateHalfLen_brBot]; omega⟩⟩
      else ⟨.topBRTop c, ⟨off - 410, by
        rw [gridVarLen_eq, gridVarTemplate_topBRTop, templateHalfLen_brTop]
        have : off < 538 := Nat.mod_lt _ (by decide); omega⟩⟩ := by
  dsimp only [flatToGridSlot]; simp only [h0, h1, h2, ↓reduceDIte]

/-- Invalid-width branch equation for `exactThreeSATToThreeChain`. -/
theorem exactThreeSATToThreeChain_of_invalid {φ : Cslib.Logic.PL.CNF ℕ}
    (hinv : (φ.all fun c ↦ decide (c.length = 3)) = false) :
    exactThreeSATToThreeChain φ = noThreeChain := by
  simp [exactThreeSATToThreeChain, hinv]

/-- Empty-formula branch equation for `exactThreeSATToThreeChain`. -/
theorem exactThreeSATToThreeChain_of_empty {φ : Cslib.Logic.PL.CNF ℕ}
    (hval : (φ.all fun c ↦ decide (c.length = 3)) = true) (hemp : φ.isEmpty = true) :
    exactThreeSATToThreeChain φ = yesThreeChain := by
  simp [exactThreeSATToThreeChain, hval, hemp]

/-- Main-branch equation for `exactThreeSATToThreeChain`. -/
theorem exactThreeSATToThreeChain_of_main {φ : Cslib.Logic.PL.CNF ℕ}
    (hval : (φ.all fun c ↦ decide (c.length = 3)) = true) (hemp : φ.isEmpty = false) :
    exactThreeSATToThreeChain φ =
      planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ)) := by
  simp [exactThreeSATToThreeChain, hval, hemp]

end HardnessFlatLayoutAPI

end Papers.arxiv_2503_02715
