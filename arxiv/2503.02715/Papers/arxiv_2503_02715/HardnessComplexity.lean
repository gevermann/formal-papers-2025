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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2503_02715.HardnessFlatLayout

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases

/-!
# Theorem 4.4: $\mathrm{NP}$-Completeness of 3-Chain Supply Under $L_\infty$-Bottleneck Distance

Proves Turing-machine polynomial-time computability of `exactThreeSATToThreeChain`
(`computableInPolyTime_exactThreeSATToThreeChain`) using constant-size table lookups
(`poly_constTable`) and establishes unconditional $\mathrm{NP}$-hardness and
$\mathrm{NP}$-completeness (**Theorem 4.4**, `main.tex:182-184`):

## Main results

- `computableInPolyTime_exactThreeSATToThreeChain`: polynomial-time computability of the
  reduction from `Cslib.Complexity.ExactThreeSAT`.
- `polyTimeReducible_exactThreeSAT_threeChain`: polynomial-time many-one reduction from
  `Cslib.Complexity.ExactThreeSAT` to `threeChainLanguage`.
- `threeChainLanguage_isNPHard`, `threeChainLanguage_isNPComplete`: unconditional
  $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness under standard Lean axioms.
- `exists_threeChainLanguage_witness`: concrete positive and negative pairwise-satisfiable
  3-chain witnesses.
-/

public section

namespace Papers.arxiv_2503_02715

open Cslib.Complexity Turing.MultiTapeTM

section FullReductionAndHardness

/-! ### Polynomial-Time Computability of `exactThreeSATToThreeChain` -/

section PolyTimeHelpers

private lemma poly_constTable {α : Type} {encIn : α ↪ List Bool} (n : ℕ) (f : ℕ → ℕ)
    {fi : α → ℕ} (hi : ComputableInPolyTime fi encIn encUnary) (hlt : ∀ x, fi x < n) :
    ComputableInPolyTime (fun x ↦ f (fi x)) encIn encUnary :=
  (ComputableInPolyTime.listGetDWithInput (encA := encUnary)
    (ComputableInPolyTime.const ((List.range n).map f)) hi 0).of_enc_eq fun x ↦ by
      have hlt' : fi x < ((List.range n).map f).length := by simpa using hlt x
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
        List.getElem_map, List.getElem_range]

private lemma poly_constBoolTable {α : Type} {encIn : α ↪ List Bool} (n : ℕ) (f : ℕ → Bool)
    {fi : α → ℕ} (hi : ComputableInPolyTime fi encIn encUnary) (hlt : ∀ x, fi x < n) :
    ComputableInPolyTime (fun x ↦ f (fi x)) encIn encBool :=
  (ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.const ((List.range n).map f)) hi false).of_enc_eq fun x ↦ by
      have hlt' : fi x < ((List.range n).map f).length := by simpa using hlt x
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
        List.getElem_map, List.getElem_range]

private def cellKindToCode : CellKind → ℕ
  | .pass => 0
  | .tapPos => 1
  | .tapNeg => 2
  | .cross => 3

private def codeToCellKind : ℕ → CellKind
  | 0 => .pass
  | 1 => .tapPos
  | 2 => .tapNeg
  | _ => .cross

/-- Closed-form literal `(var, pos)` for column `col` of `cnfToThreeCNF φ`. -/
private def cnfColLit (φ : Cslib.Logic.PL.CNF ℕ) (col : ℕ) : Literal :=
  let c := φ.getD (col / 3) []
  let raw := c.getD (col % 3) (0, true)
  ⟨φ.vars.idxOf raw.1, raw.2⟩

private lemma cnfColLit_eq_threeCNFColLiteral (φ : Cslib.Logic.PL.CNF ℕ) {col : ℕ}
    (hcol : col < 3 * φ.length) :
    cnfColLit φ col = threeCNFColLiteral (cnfToThreeCNF φ) col := by
  have hidx : col / 3 < φ.length := by omega
  rw [threeCNFColLiteral_eq, cnfToThreeCNF_clauses_getD φ hidx]
  dsimp only [cnfColLit]
  have hm3 : col % 3 = 0 ∨ col % 3 = 1 ∨ col % 3 = 2 := by omega
  rcases hm3 with hm | hm | hm <;> simp [hm]

/-- Poly-time computability of `(cnfColLit φ col).var` and `(cnfColLit φ col).pos`. -/
private lemma computableInPolyTime_cnfColLit :
    ComputableInPolyTime (fun q : Cslib.Logic.PL.CNF ℕ × ℕ ↦ (cnfColLit q.1 q.2).var)
      (encPair encCNF encUnary) encUnary ∧
    ComputableInPolyTime (fun q : Cslib.Logic.PL.CNF ℕ × ℕ ↦ (cnfColLit q.1 q.2).pos)
      (encPair encCNF encUnary) encBool := by
  let enc := encPair encCNF encUnary
  let encLit : Cslib.Logic.PL.Literal ℕ ↪ List Bool := encPair encNat encBool
  let encCl : Cslib.Logic.PL.Clause ℕ ↪ List Bool := encList encLit
  have hφ : ComputableInPolyTime (fun q : Cslib.Logic.PL.CNF ℕ × ℕ ↦ q.1)
      enc (encList encCl) :=
    ComputableInPolyTime.fst encCNF encUnary
  have hcol : ComputableInPolyTime (fun q : Cslib.Logic.PL.CNF ℕ × ℕ ↦ q.2) enc encUnary :=
    ComputableInPolyTime.snd encCNF encUnary
  have hcl : ComputableInPolyTime (fun q : Cslib.Logic.PL.CNF ℕ × ℕ ↦ q.1.getD (q.2 / 3) [])
      enc encCl :=
    ComputableInPolyTime.listGetDWithInput hφ
      (ComputableInPolyTime.unary_div' hcol (ComputableInPolyTime.const 3)) []
  have hraw : ComputableInPolyTime
      (fun q : Cslib.Logic.PL.CNF ℕ × ℕ ↦ (q.1.getD (q.2 / 3) []).getD (q.2 % 3) (0, true))
      enc encLit :=
    ComputableInPolyTime.listGetDWithInput hcl
      (ComputableInPolyTime.unary_mod' hcol (ComputableInPolyTime.const 3)) (0, true)
  have hvars : ComputableInPolyTime (fun q : Cslib.Logic.PL.CNF ℕ × ℕ ↦ q.1.vars)
      enc (encList encNat) :=
    SAT.computableInPolyTime_vars.comp (ComputableInPolyTime.fst encCNF encUnary)
  exact ⟨ComputableInPolyTime.idxOfWithInput hvars hraw.fst', hraw.snd'⟩

/-- Closed-form cell kind code (`0..3`) for cell `(col, row)` of `cnfToThreeCNF φ`. -/
private def cnfCellCode (φ : Cslib.Logic.PL.CNF ℕ) (col row : ℕ) : ℕ :=
  let lit := cnfColLit φ col
  if row < lit.var then 0
  else if row = lit.var then (if lit.pos then 1 else 2)
  else 3

private lemma cnfCellCode_lt (φ : Cslib.Logic.PL.CNF ℕ) (col row : ℕ) :
    cnfCellCode φ col row < 4 := by
  dsimp only [cnfCellCode]; split_ifs <;> omega

private lemma codeToCellKind_cnfCellCode (φ : Cslib.Logic.PL.CNF ℕ)
    (col : Fin (3 * (cnfToThreeCNF φ).clauses.length))
    (row : Fin (cnfToThreeCNF φ).numVars) :
    codeToCellKind (cnfCellCode φ col.1 row.1) =
      (threeCNFToPlanarGrid (cnfToThreeCNF φ)).cell col row := by
  have hC : (cnfToThreeCNF φ).clauses.length = φ.length := cnfToThreeCNF_clauses_length φ
  have hlit := cnfColLit_eq_threeCNFColLiteral φ (by omega : col.1 < 3 * φ.length)
  rw [threeCNFToPlanarGrid_cell]
  dsimp only [cnfCellCode]
  rw [hlit]
  split_ifs <;> rfl

/-- Constant local lookup for cell-interior coordinates `(k : CellKind, c : Fin 3, off < 378)`
(before adding `(3200 * col, 4000 * row)`). -/
private def cellIntBasePt (idx : ℕ) : ℕ × ℕ :=
  let off := idx % 378
  let q := idx / 378
  let c := q % 3
  let k := codeToCellKind (q / 3)
  let cHL s := templateHalfLen (cellSlotTemplate k s)
  let (slot, r) : CellSlot × ℕ :=
    match k with
    | .cross =>
      if off < 88 then (.i1, off)
      else if off < 176 then (.i2, off - 88)
      else if off < 264 then (.i3, off - 176)
      else if off < 352 then (.i4, off - 264)
      else (.mid, off - 352)
    | _ =>
      if off < 55 then (.i1, off)
      else if off < 110 then (.i2, off - 55)
      else if off < 165 then (.i3, off - 110)
      else if off < 215 then (.i4, off - 165)
      else (.mid, off - 215)
  let t := cellSlotTemplate k slot
  match c with
  | 0 => getPtAt (templatePieces t) (2 * r)
  | 1 => getPtAt (templatePieces t) (2 * r + 1)
  | _ =>
    match lookupLocalOrange cHL slot r (cellClauses k) with
    | some p => p
    | none => getPtAt (templatePieces t) (2 * r + 1)

/-- Constant local lookup for top-clause coordinates `(c : Fin 3, off < 538)` (before adding
`(9600 * cIdx, 4000 * V)`). -/
private def topIntBasePt (idx : ℕ) : ℕ × ℕ :=
  let off := idx % 538
  let c := idx / 538
  let tHL s := templateHalfLen (topSlotTemplate s)
  let (slot, r) : TopSlot × ℕ :=
    if off < 93 then (.blBot, off)
    else if off < 221 then (.blTop, off - 93)
    else if off < 317 then (.bm, off - 221)
    else if off < 410 then (.brBot, off - 317)
    else (.brTop, off - 410)
  let t := topSlotTemplate slot
  match c with
  | 0 => getPtAt (templatePieces t) (2 * r)
  | 1 => getPtAt (templatePieces t) (2 * r + 1)
  | _ =>
    match lookupLocalOrange tHL slot r topClauses with
    | some p => p
    | none => getPtAt (templatePieces t) (2 * r + 1)

/-- `H` East/West local orange lookup indexed by `k * 136 + r < 544`. -/
private def hLocalOrange (slot : CellSlot) (idx : ℕ) : Option (ℕ × ℕ) :=
  let k := codeToCellKind (idx / 136)
  let r := idx % 136
  lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate k s)) slot r (cellClauses k)

/-- `U` North/South local orange lookup indexed by `k * 158 + r < 632`. -/
private def uLocalOrange (slot : CellSlot) (idx : ℕ) : Option (ℕ × ℕ) :=
  let k := codeToCellKind (idx / 158)
  let r := idx % 158
  lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate k s)) slot r (cellClauses k)

/-- `U` Top-row local orange lookup indexed by `t * 158 + r < 474`. -/
private def uTopLocalOrange (idx : ℕ) : Option (ℕ × ℕ) :=
  let slot : TopSlot := match idx / 158 with | 0 => .u0 | 1 => .u1 | _ => .u2
  let r := idx % 158
  lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s)) slot r topClauses

private lemma option_match_shift_elim (o : Option (ℕ × ℕ)) (d : ℕ × ℕ) (dx dy : ℕ) :
    ((match o with | some p => p | none => d).1 + dx,
     (match o with | some p => p | none => d).2 + dy) =
    o.elim (d.1 + dx, d.2 + dy) (fun p ↦ (p.1 + dx, p.2 + dy)) := by
  cases o <;> rfl

/-- Closed-form `(x, y)` coordinate for the `H` block. -/
private def hBlockCoord (φ : Cslib.Logic.PL.CNF ℕ) (c j : ℕ) : ℕ × ℕ :=
  let C := φ.length
  let V := φ.vars.length
  let idx := j / 136; let r := j % 136
  let col := idx / V; let row := idx % V
  if c = 0 then
    let p := getPtAt (templatePieces .h) (2 * r)
    (p.1 + 3200 * col, p.2 + 4000 * row)
  else if c = 1 then
    let p := getPtAt (templatePieces .h) (2 * r + 1)
    (p.1 + 3200 * col, p.2 + 4000 * row)
  else
    let eIdx := cnfCellCode φ col row * 136 + r
    let wIdx := cnfCellCode φ (col - 1) row * 136 + r
    if col < 3 * C ∧ (hLocalOrange .hL eIdx).isSome then
      let p := (hLocalOrange .hL eIdx).getD (0, 0)
      (p.1 + 3200 * col, p.2 + 4000 * row)
    else if 0 < col ∧ (hLocalOrange .hR wIdx).isSome then
      let p := (hLocalOrange .hR wIdx).getD (0, 0)
      (p.1 + 3200 * (col - 1), p.2 + 4000 * row)
    else
      let p := getPtAt (templatePieces .h) (2 * r + 1)
      (p.1 + 3200 * col, p.2 + 4000 * row)

/-- Closed-form `(x, y)` coordinate for the `U` block. -/
private def uBlockCoord (φ : Cslib.Logic.PL.CNF ℕ) (c j : ℕ) : ℕ × ℕ :=
  let C := φ.length
  let V := φ.vars.length
  let j1 := j - hBlockStores C V; let idx := j1 / 158; let r := j1 % 158
  let col := idx / (V + 1); let row := idx % (V + 1)
  if c = 0 then
    let p := getPtAt (templatePieces .u) (2 * r)
    (p.1 + 3200 * col, p.2 + 4000 * row)
  else if c = 1 then
    let p := getPtAt (templatePieces .u) (2 * r + 1)
    (p.1 + 3200 * col, p.2 + 4000 * row)
  else
    let nIdx := cnfCellCode φ col row * 158 + r
    let tIdx := (col % 3) * 158 + r
    let sIdx := cnfCellCode φ col (row - 1) * 158 + r
    if row < V ∧ (uLocalOrange .uB nIdx).isSome then
      let p := (uLocalOrange .uB nIdx).getD (0, 0)
      (p.1 + 3200 * col, p.2 + 4000 * row)
    else if ¬ (row < V) ∧ (uTopLocalOrange tIdx).isSome then
      let p := (uTopLocalOrange tIdx).getD (0, 0)
      (p.1 + 9600 * (col / 3), p.2 + 4000 * V)
    else if 0 < row ∧ (uLocalOrange .uT sIdx).isSome then
      let p := (uLocalOrange .uT sIdx).getD (0, 0)
      (p.1 + 3200 * col, p.2 + 4000 * (row - 1))
    else
      let p := getPtAt (templatePieces .u) (2 * r + 1)
      (p.1 + 3200 * col, p.2 + 4000 * row)

/-- Closed-form `(x, y)` coordinate for the cell-interior block. -/
private def cellBlockCoord (φ : Cslib.Logic.PL.CNF ℕ) (c j : ℕ) : ℕ × ℕ :=
  let C := φ.length
  let V := φ.vars.length
  let j2 := j - (hBlockStores C V + uBlockStores C V)
  let idx := j2 / 378; let off := j2 % 378
  let col := idx / V; let row := idx % V
  let tIdx := (cnfCellCode φ col row * 3 + c % 3) * 378 + off
  let p := cellIntBasePt tIdx
  (p.1 + 3200 * col, p.2 + 4000 * row)

/-- Closed-form `(x, y)` coordinate for the top-clause block. -/
private def topBlockCoord (φ : Cslib.Logic.PL.CNF ℕ) (c j : ℕ) : ℕ × ℕ :=
  let C := φ.length
  let V := φ.vars.length
  let j3 := j - (hBlockStores C V + uBlockStores C V + cellBlockStores C V)
  let cIdx := j3 / 538; let off := j3 % 538
  let p := topIntBasePt ((c % 3) * 538 + off)
  (p.1 + 9600 * cIdx, p.2 + 4000 * V)

/-- Explicit closed-form `(x, y)` coordinate of store `(c, j)` in the main branch. -/
private def mainBranchCoord (φ : Cslib.Logic.PL.CNF ℕ) (c j : ℕ) : ℕ × ℕ :=
  let C := φ.length
  let V := φ.vars.length
  let nH := hBlockStores C V
  let nU := uBlockStores C V
  let nC := cellBlockStores C V
  if j < nH then hBlockCoord φ c j
  else if j < nH + nU then uBlockCoord φ c j
  else if j < nH + nU + nC then cellBlockCoord φ c j
  else topBlockCoord φ c j

/-- Pointwise agreement between `mainBranchCoord` and `planarGridToThreeChain G` for any grid `G`
matching `φ`'s clause count, variable count, and cell kinds. -/
private lemma mainBranchCoord_eq_grid (φ : Cslib.Logic.PL.CNF ℕ) (G : PlanarGrid)
    (hC : G.numClauses = φ.length) (hV : G.numRows = φ.vars.length) (hVpos : 0 < G.numRows)
    (hcell : ∀ (col : Fin (3 * G.numClauses)) (row : Fin G.numRows),
      codeToCellKind (cnfCellCode φ col.1 row.1) = G.cell col row)
    (c : Fin 3) (j : Fin (planarGridToThreeChain G).numStores) :
    mainBranchCoord φ c.1 j.1 = (planarGridToThreeChain G).coords c j := by
  rw [planarGridToThreeChain_coords_eq]
  dsimp only [mainBranchCoord]
  rw [← hC, ← hV]
  by_cases h0 : j.1 < hBlockStores G.numClauses G.numRows
  · -- H block
    simp only [h0, ↓reduceIte]
    dsimp only [hBlockCoord]
    rw [← hC, ← hV]
    have hidx : j.1 / 136 < (3 * G.numClauses + 1) * G.numRows := by
      rw [hBlockStores_eq] at h0; omega
    have hcol : (j.1 / 136) / G.numRows < 3 * G.numClauses + 1 :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rw [flatToGridSlot_lt_hBlock G j h0 hVpos hcol]
    let col : Fin (3 * G.numClauses + 1) := ⟨(j.1 / 136) / G.numRows, hcol⟩
    let row : Fin G.numRows := ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hVpos⟩
    let r := j.1 % 136
    have hr : r < 136 := Nat.mod_lt _ (by decide)
    fin_cases c <;> dsimp only
    · simp only [↓reduceIte, gridVarPtNat_eq, gridVarTemplate_h, gridVarShift_h]
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, gridVarPtNat_eq, gridVarTemplate_h,
        gridVarShift_h]
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [gridVarDirectOrangeNat_h]
      have he_eq : ∀ hc : col.1 < 3 * G.numClauses,
          hLocalOrange .hL (cnfCellCode φ col.1 row.1 * 136 + r) =
            lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell ⟨col.1,
              hc⟩ row) s))
              .hL r (cellClauses (G.cell ⟨col.1, hc⟩ row)) := fun hc ↦ by
        have hdm := div_mod_pair hr (a := cnfCellCode φ col.1 row.1)
        dsimp only [hLocalOrange]
        rw [hdm.1, hdm.2, hcell ⟨col.1, hc⟩ row]
      have hw_eq : ∀ hc : 0 < col.1,
          hLocalOrange .hR (cnfCellCode φ (col.1 - 1) row.1 * 136 + r) =
            lookupLocalOrange
              (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell ⟨col.1 - 1,
                by have := col.2; omega⟩ row) s))
              .hR r (cellClauses (G.cell ⟨col.1 - 1, by have := col.2; omega⟩ row)) := fun hc ↦ by
        let colW : Fin (3 * G.numClauses) := ⟨col.1 - 1, by have := col.2; omega⟩
        have hdm := div_mod_pair hr (a := cnfCellCode φ colW.1 row.1)
        dsimp only [hLocalOrange]
        rw [hdm.1, hdm.2, hcell colW row]
      dsimp only [col, row, r] at he_eq hw_eq
      by_cases hc : (j.1 / 136) / G.numRows < 3 * G.numClauses
      · simp only [hc, ↓reduceDIte, true_and]
        rw [he_eq hc]
        cases lookupLocalOrange
            (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell ⟨(j.1 / 136) / G.numRows, hc⟩
              ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hVpos⟩) s))
            .hL (j.1 % 136) (cellClauses (G.cell ⟨(j.1 / 136) / G.numRows, hc⟩
              ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hVpos⟩)) with
        | some p => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          by_cases hc0 : 0 < (j.1 / 136) / G.numRows
          · simp only [hc0, ↓reduceDIte, true_and]; rw [hw_eq hc0]
            cases lookupLocalOrange
                (fun s ↦ templateHalfLen (cellSlotTemplate
                  (G.cell ⟨(j.1 / 136) / G.numRows - 1, by omega⟩
                    ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hVpos⟩) s))
                .hR (j.1 % 136) (cellClauses (G.cell ⟨(j.1 / 136) / G.numRows - 1, by omega⟩
                  ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hVpos⟩)) with
            | some p => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, gridVarPtNat_eq,
                gridVarTemplate_h, gridVarShift_h]
          · simp only [hc0, ↓reduceDIte, false_and, ↓reduceIte, gridVarPtNat_eq,
              gridVarTemplate_h, gridVarShift_h]
      · simp only [hc, ↓reduceDIte, false_and, ↓reduceIte]
        by_cases hc0 : 0 < (j.1 / 136) / G.numRows
        · simp only [hc0, ↓reduceDIte, true_and]; rw [hw_eq hc0]
          cases lookupLocalOrange
              (fun s ↦ templateHalfLen (cellSlotTemplate
                (G.cell ⟨(j.1 / 136) / G.numRows - 1, by omega⟩
                  ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hVpos⟩) s))
              .hR (j.1 % 136) (cellClauses (G.cell ⟨(j.1 / 136) / G.numRows - 1, by omega⟩
                ⟨(j.1 / 136) % G.numRows, Nat.mod_lt _ hVpos⟩)) with
          | some p => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, gridVarPtNat_eq,
              gridVarTemplate_h, gridVarShift_h]
        · simp only [hc0, ↓reduceDIte, false_and, ↓reduceIte, gridVarPtNat_eq,
            gridVarTemplate_h, gridVarShift_h]
  · by_cases h1 : j.1 < hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows
    · -- U block
      simp only [h0, h1, ↓reduceIte]
      dsimp only [uBlockCoord]
      rw [← hC, ← hV]
      let j1 := j.1 - hBlockStores G.numClauses G.numRows
      have hidx : j1 / 158 < (3 * G.numClauses) * (G.numRows + 1) := by
        rw [uBlockStores_eq] at h1; dsimp only [j1]; omega
      have hcol : (j1 / 158) / (G.numRows + 1) < 3 * G.numClauses :=
        Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      rw [flatToGridSlot_lt_uBlock G j h0 h1 hcol]
      let col : Fin (3 * G.numClauses) := ⟨(j1 / 158) / (G.numRows + 1), hcol⟩
      let row : Fin (G.numRows + 1) :=
        ⟨(j1 / 158) % (G.numRows + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      let r := j1 % 158
      have hr : r < 158 := Nat.mod_lt _ (by decide)
      fin_cases c <;> dsimp only
      · simp only [↓reduceIte, gridVarPtNat_eq, gridVarTemplate_u, gridVarShift_u]
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, gridVarPtNat_eq, gridVarTemplate_u,
          gridVarShift_u]
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [gridVarDirectOrangeNat_u]
        have hn_eq : ∀ hrow : row.1 < G.numRows,
            uLocalOrange .uB (cnfCellCode φ col.1 row.1 * 158 + r) =
              lookupLocalOrange (fun s ↦ templateHalfLen (cellSlotTemplate (G.cell col ⟨row.1,
                hrow⟩) s))
                .uB r (cellClauses (G.cell col ⟨row.1, hrow⟩)) := fun hrow ↦ by
          have hdm := div_mod_pair hr (a := cnfCellCode φ col.1 row.1)
          dsimp only [uLocalOrange]
          rw [hdm.1, hdm.2, hcell col ⟨row.1, hrow⟩]
        have hs_eq : ∀ hrow : 0 < row.1,
            uLocalOrange .uT (cnfCellCode φ col.1 (row.1 - 1) * 158 + r) =
              lookupLocalOrange
                (fun s ↦ templateHalfLen (cellSlotTemplate
                  (G.cell col ⟨row.1 - 1, by have := row.2; omega⟩) s))
                .uT r (cellClauses (G.cell col ⟨row.1 - 1, by have := row.2; omega⟩)) :=
          fun hrow ↦ by
            let rowS : Fin G.numRows := ⟨row.1 - 1, by have := row.2; omega⟩
            have hdm := div_mod_pair hr (a := cnfCellCode φ col.1 rowS.1)
            dsimp only [uLocalOrange]
            rw [hdm.1, hdm.2, hcell col rowS]
        have ht_eq : uTopLocalOrange ((col.1 % 3) * 158 + r) =
            lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s))
              (match col.1 % 3 with | 0 => .u0 | 1 => .u1 | _ => .u2) r topClauses := by
          have hdm := div_mod_pair hr (a := col.1 % 3)
          dsimp only [uTopLocalOrange]; rw [hdm.1, hdm.2]
        have hrm : (j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) <
            G.numRows + 1 := Nat.mod_lt _ (Nat.succ_pos _)
        dsimp only [col, row, r, j1] at hn_eq hs_eq ht_eq
        by_cases hrow : (j.1 - hBlockStores G.numClauses G.numRows) / 158 %
            (G.numRows + 1) < G.numRows
        · simp only [hrow, ↓reduceDIte, true_and, not_true_eq_false, false_and, ↓reduceIte]
          rw [hn_eq hrow]
          cases lookupLocalOrange
              (fun s ↦ templateHalfLen (cellSlotTemplate
                (G.cell ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1), hcol⟩
                  ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1), hrow⟩) s))
              .uB ((j.1 - hBlockStores G.numClauses G.numRows) % 158)
              (cellClauses (G.cell
                ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1), hcol⟩
                ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1), hrow⟩)) with
          | some p => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            by_cases hrow0 : 0 < (j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1)
            · simp only [hrow0, ↓reduceDIte, true_and]; rw [hs_eq hrow0]
              cases lookupLocalOrange
                  (fun s ↦ templateHalfLen (cellSlotTemplate
                    (G.cell ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1),
                      hcol⟩
                      ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) - 1,
                        by omega⟩) s))
                  .uT ((j.1 - hBlockStores G.numClauses G.numRows) % 158)
                  (cellClauses (G.cell
                    ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1), hcol⟩
                    ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) - 1,
                      by omega⟩)) with
              | some p => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
              | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, gridVarPtNat_eq,
                  gridVarTemplate_u, gridVarShift_u]
            · simp only [hrow0, ↓reduceDIte, false_and, ↓reduceIte, gridVarPtNat_eq,
                gridVarTemplate_u, gridVarShift_u]
        · simp only [hrow, ↓reduceDIte, false_and, ↓reduceIte, not_false_eq_true, true_and]
          have htopStep : ∀ (k : ℕ) (slot : TopSlot),
              uTopLocalOrange (k * 158 + (j.1 - hBlockStores G.numClauses G.numRows) % 158) =
                lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s)) slot
                  ((j.1 - hBlockStores G.numClauses G.numRows) % 158) topClauses →
              (if (uTopLocalOrange (k * 158 +
                  (j.1 - hBlockStores G.numClauses G.numRows) % 158)).isSome = true then
                (((uTopLocalOrange (k * 158 +
                    (j.1 - hBlockStores G.numClauses G.numRows) % 158)).getD (0, 0)).1 +
                  9600 * ((j.1 - hBlockStores G.numClauses G.numRows) / 158 /
                    (G.numRows + 1) / 3),
                 ((uTopLocalOrange (k * 158 +
                    (j.1 - hBlockStores G.numClauses G.numRows) % 158)).getD (0, 0)).2 +
                  4000 * G.numRows)
              else if 0 < (j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) ∧
                  (uLocalOrange CellSlot.uT (cnfCellCode φ
                    ((j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1))
                    ((j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) - 1) *
                    158 + (j.1 - hBlockStores G.numClauses G.numRows) % 158)).isSome = true then
                (((uLocalOrange CellSlot.uT (cnfCellCode φ
                    ((j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1))
                    ((j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) - 1) *
                    158 + (j.1 - hBlockStores G.numClauses G.numRows) % 158)).getD (0, 0)).1 +
                  3200 * ((j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1)),
                 ((uLocalOrange CellSlot.uT (cnfCellCode φ
                    ((j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1))
                    ((j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) - 1) *
                    158 + (j.1 - hBlockStores G.numClauses G.numRows) % 158)).getD (0, 0)).2 +
                  4000 * ((j.1 - hBlockStores G.numClauses G.numRows) / 158 %
                    (G.numRows + 1) - 1))
              else
                ((getPtAt (templatePieces TemplateId.u)
                  (2 * ((j.1 - hBlockStores G.numClauses G.numRows) % 158) + 1)).1 +
                  3200 * ((j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1)),
                 (getPtAt (templatePieces TemplateId.u)
                  (2 * ((j.1 - hBlockStores G.numClauses G.numRows) % 158) + 1)).2 +
                  4000 * ((j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1)))) =
              match match lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s)) slot
                  ((j.1 - hBlockStores G.numClauses G.numRows) % 158) topClauses with
                | some p => some (p.1 + 9600 * ((j.1 - hBlockStores G.numClauses G.numRows) /
                    158 / (G.numRows + 1) / 3), p.2 + 4000 * G.numRows)
                | none => none with
              | some q => q
              | none =>
                if hr : 0 < (j.1 - hBlockStores G.numClauses G.numRows) / 158 %
                    (G.numRows + 1) then
                  match lookupLocalOrange
                      (fun s ↦ templateHalfLen (cellSlotTemplate
                        (G.cell ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 /
                          (G.numRows + 1), hcol⟩
                          ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 %
                            (G.numRows + 1) - 1, by omega⟩) s))
                      .uT ((j.1 - hBlockStores G.numClauses G.numRows) % 158)
                      (cellClauses (G.cell
                        ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 /
                          (G.numRows + 1), hcol⟩
                        ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 %
                          (G.numRows + 1) - 1, by omega⟩)) with
                  | some p => (p.1 + 3200 * ((j.1 - hBlockStores G.numClauses G.numRows) /
                      158 / (G.numRows + 1)), p.2 + 4000 * ((j.1 - hBlockStores G.numClauses
                        G.numRows) / 158 % (G.numRows + 1) - 1))
                  | none => gridVarPtNat G (.u
                      ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1), hcol⟩
                      ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1),
                        hrm⟩) (2 * ((j.1 - hBlockStores G.numClauses G.numRows) % 158) + 1)
                else gridVarPtNat G (.u
                    ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1), hcol⟩
                    ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1),
                      hrm⟩) (2 * ((j.1 - hBlockStores G.numClauses G.numRows) % 158) + 1) := by
            intro k slot hslot
            rw [hslot]
            cases lookupLocalOrange (fun s ↦ templateHalfLen (topSlotTemplate s)) slot
                ((j.1 - hBlockStores G.numClauses G.numRows) % 158) topClauses with
            | some p => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              by_cases hrow0 : 0 < (j.1 - hBlockStores G.numClauses G.numRows) / 158 %
                  (G.numRows + 1)
              · simp only [hrow0, ↓reduceDIte, true_and]; rw [hs_eq hrow0]
                cases lookupLocalOrange
                    (fun s ↦ templateHalfLen (cellSlotTemplate
                      (G.cell ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1),
                        hcol⟩
                        ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) - 1,
                          by omega⟩) s))
                    .uT ((j.1 - hBlockStores G.numClauses G.numRows) % 158)
                    (cellClauses (G.cell
                      ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1), hcol⟩
                      ⟨(j.1 - hBlockStores G.numClauses G.numRows) / 158 % (G.numRows + 1) - 1,
                        by omega⟩)) with
                | some p => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
                | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, gridVarPtNat_eq,
                    gridVarTemplate_u, gridVarShift_u]
              · simp only [hrow0, ↓reduceDIte, false_and, ↓reduceIte, gridVarPtNat_eq,
                  gridVarTemplate_u, gridVarShift_u]
          have hm3 : (j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1) % 3 = 0 ∨
              (j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1) % 3 = 1 ∨
              (j.1 - hBlockStores G.numClauses G.numRows) / 158 / (G.numRows + 1) % 3 = 2 := by
            omega
          rcases hm3 with hm | hm | hm
          · rw [hm] at ht_eq; simp only [hm]
            exact htopStep 0 .u0 ht_eq
          · rw [hm] at ht_eq; simp only [hm]
            exact htopStep 1 .u1 ht_eq
          · rw [hm] at ht_eq; simp only [hm]
            exact htopStep 2 .u2 ht_eq
    · by_cases h2 : j.1 < hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows
      · -- Cell interior block
        simp only [h0, h1, h2, ↓reduceIte]
        dsimp only [cellBlockCoord]
        rw [← hC, ← hV]
        let j2 := j.1 - (hBlockStores G.numClauses G.numRows + uBlockStores G.numClauses G.numRows)
        have hidx : j2 / 378 < (3 * G.numClauses) * G.numRows := by
          rw [cellBlockStores_eq] at h2; dsimp only [j2]; omega
        have hcol : (j2 / 378) / G.numRows < 3 * G.numClauses :=
          Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        let col : Fin (3 * G.numClauses) := ⟨(j2 / 378) / G.numRows, hcol⟩
        let row : Fin G.numRows := ⟨(j2 / 378) % G.numRows, Nat.mod_lt _ hVpos⟩
        let off := j2 % 378
        have hoff : off < 378 := Nat.mod_lt _ (by decide)
        have hdm1 := div_mod_pair hoff (a := cnfCellCode φ col.1 row.1 * 3 + c.1 % 3)
        have hdm2 := div_mod_pair (Nat.mod_lt c.1 (by decide : 0 < 3))
          (a := cnfCellCode φ col.1 row.1)
        have hkc := hcell col row
        have hcmod : c.1 % 3 = c.1 := Nat.mod_eq_of_lt c.2
        dsimp only [col, row, off, j2] at hdm1 hdm2 hkc
        dsimp only [cellIntBasePt]
        rw [hdm1.1, hdm1.2, hdm2.1, hdm2.2, hkc, hcmod]
        have hck4 : G.cell col row = .cross ∨ G.cell col row = .pass ∨
            G.cell col row = .tapPos ∨ G.cell col row = .tapNeg := by
          cases G.cell col row <;> simp
        rcases hck4 with hck | hck | hck | hck
        · dsimp only [col, row, j2] at hck
          by_cases hA1 : off < 88
          · dsimp only [off, j2] at hA1
            have hslot : flatToGridSlot G j = ⟨.a1 col row, ⟨off, by
                dsimp only [col, row, off, j2]
                rw [gridVarLen_eq, gridVarTemplate_a1, hck, templateHalfLen_a1]; omega⟩⟩ := by
              rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
              dsimp only [col, row, off, j2]; simp only [hck, hA1, ↓reduceDIte]
            rw [hslot]; dsimp only [col, row, off, j2]; simp only [hck, hA1, ↓reduceIte]
            fin_cases c
            · simp only [gridVarPtNat_eq, gridVarTemplate_a1, gridVarShift_a1, cellSlotTemplate_i1,
                hck]
            · simp only [gridVarPtNat_eq, gridVarTemplate_a1, gridVarShift_a1, cellSlotTemplate_i1,
                hck]
            · simp only [gridVarDirectOrangeNat_a1, gridVarPtNat_eq, gridVarTemplate_a1,
                gridVarShift_a1, cellSlotTemplate_i1, hck, option_match_shift_elim]
              split <;> (rename_i heq; rw [heq]; rfl)
          · by_cases hA2 : off < 176
            · dsimp only [off, j2] at hA1 hA2
              have hslot : flatToGridSlot G j = ⟨.a2 col row, ⟨off - 88, by
                  dsimp only [col, row, off, j2]
                  rw [gridVarLen_eq, gridVarTemplate_a2, hck, templateHalfLen_a2]; omega⟩⟩ := by
                rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                dsimp only [col, row, off, j2]; simp only [hck, hA1, hA2, ↓reduceDIte]
              rw [hslot]; dsimp only [col, row, off, j2]; simp only [hck, hA1, hA2, ↓reduceIte]
              fin_cases c
              · simp only [gridVarPtNat_eq, gridVarTemplate_a2, gridVarShift_a2,
                  cellSlotTemplate_i2, hck]
              · simp only [gridVarPtNat_eq, gridVarTemplate_a2, gridVarShift_a2,
                  cellSlotTemplate_i2, hck]
              · simp only [gridVarDirectOrangeNat_a2, gridVarPtNat_eq, gridVarTemplate_a2,
                  gridVarShift_a2, cellSlotTemplate_i2, hck, option_match_shift_elim]
                split <;> (rename_i heq; rw [heq]; rfl)
            · by_cases hA3 : off < 264
              · dsimp only [off, j2] at hA1 hA2 hA3
                have hslot : flatToGridSlot G j = ⟨.a3 col row, ⟨off - 176, by
                    dsimp only [col, row, off, j2]
                    rw [gridVarLen_eq, gridVarTemplate_a3, hck, templateHalfLen_a3]; omega⟩⟩ := by
                  rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                  dsimp only [col, row, off, j2]; simp only [hck, hA1, hA2, hA3, ↓reduceDIte]
                rw [hslot]; dsimp only [col, row, off, j2]
                simp only [hck, hA1, hA2, hA3, ↓reduceIte]
                fin_cases c
                · simp only [gridVarPtNat_eq, gridVarTemplate_a3, gridVarShift_a3,
                    cellSlotTemplate_i3, hck]
                · simp only [gridVarPtNat_eq, gridVarTemplate_a3, gridVarShift_a3,
                    cellSlotTemplate_i3, hck]
                · simp only [gridVarDirectOrangeNat_a3, gridVarPtNat_eq, gridVarTemplate_a3,
                    gridVarShift_a3, cellSlotTemplate_i3, hck, option_match_shift_elim]
                  split <;> (rename_i heq; rw [heq]; rfl)
              · by_cases hA4 : off < 352
                · dsimp only [off, j2] at hA1 hA2 hA3 hA4
                  have hslot : flatToGridSlot G j = ⟨.a4 col row, ⟨off - 264, by
                      dsimp only [col, row, off, j2]
                      rw [gridVarLen_eq, gridVarTemplate_a4, hck, templateHalfLen_a4]
                      omega⟩⟩ := by
                    rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                    dsimp only [col, row, off, j2]
                    simp only [hck, hA1, hA2, hA3, hA4, ↓reduceDIte]
                  rw [hslot]; dsimp only [col, row, off, j2]
                  simp only [hck, hA1, hA2, hA3, hA4, ↓reduceIte]
                  fin_cases c
                  · simp only [gridVarPtNat_eq, gridVarTemplate_a4, gridVarShift_a4,
                      cellSlotTemplate_i4, hck]
                  · simp only [gridVarPtNat_eq, gridVarTemplate_a4, gridVarShift_a4,
                      cellSlotTemplate_i4, hck]
                  · simp only [gridVarDirectOrangeNat_a4, gridVarPtNat_eq, gridVarTemplate_a4,
                      gridVarShift_a4, cellSlotTemplate_i4, hck, option_match_shift_elim]
                    split <;> (rename_i heq; rw [heq]; rfl)
                · dsimp only [off, j2] at hoff hA1 hA2 hA3 hA4
                  have hslot : flatToGridSlot G j = ⟨.mid col row, ⟨off - 352, by
                      dsimp only [col, row, off, j2]
                      rw [gridVarLen_eq, gridVarTemplate_mid, hck, templateHalfLen_uCross]
                      omega⟩⟩ := by
                    rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                    dsimp only [col, row, off, j2]
                    simp only [hck, hA1, hA2, hA3, hA4, ↓reduceDIte]
                  rw [hslot]; dsimp only [col, row, off, j2]
                  simp only [hck, hA1, hA2, hA3, hA4, ↓reduceIte]
                  fin_cases c
                  · simp only [gridVarPtNat_eq, gridVarTemplate_mid, gridVarShift_mid,
                      cellSlotTemplate_mid, hck]
                  · simp only [gridVarPtNat_eq, gridVarTemplate_mid, gridVarShift_mid,
                      cellSlotTemplate_mid, hck]
                  · simp only [gridVarDirectOrangeNat_mid, gridVarPtNat_eq, gridVarTemplate_mid,
                      gridVarShift_mid, cellSlotTemplate_mid, hck, option_match_shift_elim]
                    split <;> (rename_i heq; rw [heq]; rfl)
        all_goals
          dsimp only [col, row, j2] at hck
          by_cases hD1 : off < 55
          · dsimp only [off, j2] at hD1
            have hslot : flatToGridSlot G j = ⟨.a1 col row, ⟨off, by
                dsimp only [col, row, off, j2]
                rw [gridVarLen_eq, gridVarTemplate_a1, hck, templateHalfLen_d1]; omega⟩⟩ := by
              rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
              dsimp only [col, row, off, j2]
              simp only [hck, reduceCtorEq, hD1, ↓reduceDIte]
            rw [hslot]; dsimp only [col, row, off, j2]; simp only [hck, hD1, ↓reduceIte]
            fin_cases c
            · simp only [gridVarPtNat_eq, gridVarTemplate_a1, gridVarShift_a1, cellSlotTemplate_i1,
                hck]
            · simp only [gridVarPtNat_eq, gridVarTemplate_a1, gridVarShift_a1, cellSlotTemplate_i1,
                hck]
            · simp only [gridVarDirectOrangeNat_a1, gridVarPtNat_eq, gridVarTemplate_a1,
                gridVarShift_a1, cellSlotTemplate_i1, hck, option_match_shift_elim]
              split <;> (rename_i heq; rw [heq]; rfl)
          · by_cases hD2 : off < 110
            · dsimp only [off, j2] at hD1 hD2
              have hslot : flatToGridSlot G j = ⟨.a2 col row, ⟨off - 55, by
                  dsimp only [col, row, off, j2]
                  rw [gridVarLen_eq, gridVarTemplate_a2, hck, templateHalfLen_d2]; omega⟩⟩ := by
                rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                dsimp only [col, row, off, j2]
                simp only [hck, reduceCtorEq, hD1, hD2, ↓reduceDIte]
              rw [hslot]; dsimp only [col, row, off, j2]; simp only [hck, hD1, hD2, ↓reduceIte]
              fin_cases c
              · simp only [gridVarPtNat_eq, gridVarTemplate_a2, gridVarShift_a2,
                  cellSlotTemplate_i2, hck]
              · simp only [gridVarPtNat_eq, gridVarTemplate_a2, gridVarShift_a2,
                  cellSlotTemplate_i2, hck]
              · simp only [gridVarDirectOrangeNat_a2, gridVarPtNat_eq, gridVarTemplate_a2,
                  gridVarShift_a2, cellSlotTemplate_i2, hck, option_match_shift_elim]
                split <;> (rename_i heq; rw [heq]; rfl)
            · by_cases hD3 : off < 165
              · dsimp only [off, j2] at hD1 hD2 hD3
                have hslot : flatToGridSlot G j = ⟨.a3 col row, ⟨off - 110, by
                    dsimp only [col, row, off, j2]
                    rw [gridVarLen_eq, gridVarTemplate_a3, hck, templateHalfLen_d3]; omega⟩⟩ := by
                  rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                  dsimp only [col, row, off, j2]
                  simp only [hck, reduceCtorEq, hD1, hD2, hD3, ↓reduceDIte]
                rw [hslot]; dsimp only [col, row, off, j2]
                simp only [hck, hD1, hD2, hD3, ↓reduceIte]
                fin_cases c
                · simp only [gridVarPtNat_eq, gridVarTemplate_a3, gridVarShift_a3,
                    cellSlotTemplate_i3, hck]
                · simp only [gridVarPtNat_eq, gridVarTemplate_a3, gridVarShift_a3,
                    cellSlotTemplate_i3, hck]
                · simp only [gridVarDirectOrangeNat_a3, gridVarPtNat_eq, gridVarTemplate_a3,
                    gridVarShift_a3, cellSlotTemplate_i3, hck, option_match_shift_elim]
                  split <;> (rename_i heq; rw [heq]; rfl)
              · by_cases hD4 : off < 215
                · dsimp only [off, j2] at hD1 hD2 hD3 hD4
                  have hslot : flatToGridSlot G j = ⟨.a4 col row, ⟨off - 165, by
                      dsimp only [col, row, off, j2]
                      rw [gridVarLen_eq, gridVarTemplate_a4, hck, templateHalfLen_d4]
                      omega⟩⟩ := by
                    rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                    dsimp only [col, row, off, j2]
                    simp only [hck, reduceCtorEq, hD1, hD2, hD3, hD4, ↓reduceDIte]
                  rw [hslot]; dsimp only [col, row, off, j2]
                  simp only [hck, hD1, hD2, hD3, hD4, ↓reduceIte]
                  fin_cases c
                  · simp only [gridVarPtNat_eq, gridVarTemplate_a4, gridVarShift_a4,
                      cellSlotTemplate_i4, hck]
                  · simp only [gridVarPtNat_eq, gridVarTemplate_a4, gridVarShift_a4,
                      cellSlotTemplate_i4, hck]
                  · simp only [gridVarDirectOrangeNat_a4, gridVarPtNat_eq, gridVarTemplate_a4,
                      gridVarShift_a4, cellSlotTemplate_i4, hck, option_match_shift_elim]
                    split <;> (rename_i heq; rw [heq]; rfl)
                · dsimp only [off, j2] at hoff hD1 hD2 hD3 hD4
                  have hslot : flatToGridSlot G j = ⟨.mid col row, ⟨off - 215, by
                      dsimp only [col, row, off, j2]
                      rw [gridVarLen_eq, gridVarTemplate_mid, hck]
                      solve
                      | (rw [templateHalfLen_uTapPos]; omega)
                      | (rw [templateHalfLen_uTapNeg]; omega)⟩⟩ := by
                    rw [flatToGridSlot_lt_cellBlock G j h0 h1 h2 hVpos hcol]
                    dsimp only [col, row, off, j2]
                    simp only [hck, reduceCtorEq, hD1, hD2, hD3, hD4, ↓reduceDIte]
                  rw [hslot]; dsimp only [col, row, off, j2]
                  simp only [hck, hD1, hD2, hD3, hD4, ↓reduceIte]
                  fin_cases c
                  · simp only [gridVarPtNat_eq, gridVarTemplate_mid, gridVarShift_mid,
                      cellSlotTemplate_mid, hck]
                  · simp only [gridVarPtNat_eq, gridVarTemplate_mid, gridVarShift_mid,
                      cellSlotTemplate_mid, hck]
                  · simp only [gridVarDirectOrangeNat_mid, gridVarPtNat_eq, gridVarTemplate_mid,
                      gridVarShift_mid, cellSlotTemplate_mid, hck, option_match_shift_elim]
                    split <;> (rename_i heq; rw [heq]; rfl)
      · -- Top block
        simp only [h0, h1, h2, ↓reduceIte]
        dsimp only [topBlockCoord]
        rw [← hC, ← hV]
        let j3 := j.1 - (hBlockStores G.numClauses G.numRows +
          uBlockStores G.numClauses G.numRows + cellBlockStores G.numClauses G.numRows)
        have hc : j3 / 538 < G.numClauses := by
          have hj := Nat.lt_of_lt_of_eq j.2
            (by rw [planarGridToThreeChain_numStores, planarGridNumStores_eq, topBlockStores_eq])
          dsimp only [j3]; omega
        let c0 : Fin G.numClauses := ⟨j3 / 538, hc⟩
        let off := j3 % 538
        have hoff : off < 538 := Nat.mod_lt _ (by decide)
        have hdm := div_mod_pair hoff (a := c.1 % 3)
        have hcmod : c.1 % 3 = c.1 := Nat.mod_eq_of_lt c.2
        dsimp only [off, j3] at hdm
        dsimp only [topIntBasePt]
        rw [hdm.1, hdm.2, hcmod]
        by_cases hB1 : off < 93
        · dsimp only [off, j3] at hB1
          have hslot : flatToGridSlot G j = ⟨.topBLBot c0, ⟨off, by
              dsimp only [off, j3]; rw [gridVarLen_eq, gridVarTemplate_topBLBot,
                templateHalfLen_blBot]; omega⟩⟩ := by
            rw [flatToGridSlot_ge_cellBlock G j h0 h1 h2 hc]
            dsimp only [c0, off, j3]; simp only [hB1, ↓reduceDIte]
          rw [hslot]; dsimp only [c0, off, j3]; simp only [hB1, ↓reduceIte]
          fin_cases c
          · simp only [gridVarPtNat_eq, gridVarTemplate_topBLBot, gridVarShift_topBLBot,
              topSlotTemplate_blBot]
          · simp only [gridVarPtNat_eq, gridVarTemplate_topBLBot, gridVarShift_topBLBot,
              topSlotTemplate_blBot]
          · simp only [gridVarDirectOrangeNat_topBLBot, gridVarPtNat_eq, gridVarTemplate_topBLBot,
              gridVarShift_topBLBot, topSlotTemplate_blBot, option_match_shift_elim]
            split <;> (rename_i heq; rw [heq]; rfl)
        · by_cases hB2 : off < 221
          · dsimp only [off, j3] at hB1 hB2
            have hslot : flatToGridSlot G j = ⟨.topBLTop c0, ⟨off - 93, by
                dsimp only [off, j3]; rw [gridVarLen_eq, gridVarTemplate_topBLTop,
                  templateHalfLen_blTop]; omega⟩⟩ := by
              rw [flatToGridSlot_ge_cellBlock G j h0 h1 h2 hc]
              dsimp only [c0, off, j3]; simp only [hB1, hB2, ↓reduceDIte]
            rw [hslot]; dsimp only [c0, off, j3]; simp only [hB1, hB2, ↓reduceIte]
            fin_cases c
            · simp only [gridVarPtNat_eq, gridVarTemplate_topBLTop, gridVarShift_topBLTop,
                topSlotTemplate_blTop]
            · simp only [gridVarPtNat_eq, gridVarTemplate_topBLTop, gridVarShift_topBLTop,
                topSlotTemplate_blTop]
            · simp only [gridVarDirectOrangeNat_topBLTop, gridVarPtNat_eq, gridVarTemplate_topBLTop,
                gridVarShift_topBLTop, topSlotTemplate_blTop, option_match_shift_elim]
              split <;> (rename_i heq; rw [heq]; rfl)
          · by_cases hB3 : off < 317
            · dsimp only [off, j3] at hB1 hB2 hB3
              have hslot : flatToGridSlot G j = ⟨.topBM c0, ⟨off - 221, by
                  dsimp only [off, j3]; rw [gridVarLen_eq, gridVarTemplate_topBM,
                    templateHalfLen_bm]; omega⟩⟩ := by
                rw [flatToGridSlot_ge_cellBlock G j h0 h1 h2 hc]
                dsimp only [c0, off, j3]; simp only [hB1, hB2, hB3, ↓reduceDIte]
              rw [hslot]; dsimp only [c0, off, j3]; simp only [hB1, hB2, hB3, ↓reduceIte]
              fin_cases c
              · simp only [gridVarPtNat_eq, gridVarTemplate_topBM, gridVarShift_topBM,
                  topSlotTemplate_bm]
              · simp only [gridVarPtNat_eq, gridVarTemplate_topBM, gridVarShift_topBM,
                  topSlotTemplate_bm]
              · simp only [gridVarDirectOrangeNat_topBM, gridVarPtNat_eq, gridVarTemplate_topBM,
                  gridVarShift_topBM, topSlotTemplate_bm, option_match_shift_elim]
                split <;> (rename_i heq; rw [heq]; rfl)
            · by_cases hB4 : off < 410
              · dsimp only [off, j3] at hB1 hB2 hB3 hB4
                have hslot : flatToGridSlot G j = ⟨.topBRBot c0, ⟨off - 317, by
                    dsimp only [off, j3]; rw [gridVarLen_eq, gridVarTemplate_topBRBot,
                      templateHalfLen_brBot]; omega⟩⟩ := by
                  rw [flatToGridSlot_ge_cellBlock G j h0 h1 h2 hc]
                  dsimp only [c0, off, j3]; simp only [hB1, hB2, hB3, hB4, ↓reduceDIte]
                rw [hslot]; dsimp only [c0, off, j3]; simp only [hB1, hB2, hB3, hB4, ↓reduceIte]
                fin_cases c
                · simp only [gridVarPtNat_eq, gridVarTemplate_topBRBot, gridVarShift_topBRBot,
                    topSlotTemplate_brBot]
                · simp only [gridVarPtNat_eq, gridVarTemplate_topBRBot, gridVarShift_topBRBot,
                    topSlotTemplate_brBot]
                · simp only [gridVarDirectOrangeNat_topBRBot, gridVarPtNat_eq,
                    gridVarTemplate_topBRBot, gridVarShift_topBRBot, topSlotTemplate_brBot,
                    option_match_shift_elim]
                  split <;> (rename_i heq; rw [heq]; rfl)
              · dsimp only [off, j3] at hoff hB1 hB2 hB3 hB4
                have hslot : flatToGridSlot G j = ⟨.topBRTop c0, ⟨off - 410, by
                    dsimp only [off, j3]; rw [gridVarLen_eq, gridVarTemplate_topBRTop,
                      templateHalfLen_brTop]; omega⟩⟩ := by
                  rw [flatToGridSlot_ge_cellBlock G j h0 h1 h2 hc]
                  dsimp only [c0, off, j3]; simp only [hB1, hB2, hB3, hB4, ↓reduceDIte]
                rw [hslot]; dsimp only [c0, off, j3]; simp only [hB1, hB2, hB3, hB4, ↓reduceIte]
                fin_cases c
                · simp only [gridVarPtNat_eq, gridVarTemplate_topBRTop, gridVarShift_topBRTop,
                    topSlotTemplate_brTop]
                · simp only [gridVarPtNat_eq, gridVarTemplate_topBRTop, gridVarShift_topBRTop,
                    topSlotTemplate_brTop]
                · simp only [gridVarDirectOrangeNat_topBRTop, gridVarPtNat_eq,
                    gridVarTemplate_topBRTop, gridVarShift_topBRTop, topSlotTemplate_brTop,
                    option_match_shift_elim]
                  split <;> (rename_i heq; rw [heq]; rfl)

/-- Pointwise agreement between `mainBranchCoord` and `planarGridToThreeChain` in the main branch.
-/
private lemma mainBranchCoord_eq {φ : Cslib.Logic.PL.CNF ℕ}
    (hlen : ∀ c ∈ φ, c.length = 3) (hne : φ ≠ []) (c : Fin 3)
    (j : Fin (planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ))).numStores) :
    mainBranchCoord φ c.1 j.1 =
      (planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ))).coords c j :=
  mainBranchCoord_eq_grid φ (threeCNFToPlanarGrid (cnfToThreeCNF φ))
    (by rw [threeCNFToPlanarGrid_numClauses, cnfToThreeCNF_clauses_length])
    (by rw [threeCNFToPlanarGrid_numRows, cnfToThreeCNF_numVars])
    (by rw [threeCNFToPlanarGrid_numRows]; exact cnfToThreeCNF_numVars_pos hne hlen)
    (fun col row ↦ codeToCellKind_cnfCellCode φ col row) c j

private lemma mul_add_mod_lt {a b n k : ℕ} (ha : a < k) (hb : 0 < n) :
    a * n + b % n < k * n := by
  have := Nat.mod_lt b hb
  nlinarith

private lemma ite_fst {P : Prop} [Decidable P] {a b : ℕ × ℕ} :
    (if P then a else b).1 = if decide P = true then a.1 else b.1 := by
  by_cases h : P <;> simp [h]

private lemma ite_snd {P : Prop} [Decidable P] {a b : ℕ × ℕ} :
    (if P then a else b).2 = if decide P = true then a.2 else b.2 := by
  by_cases h : P <;> simp [h]

private lemma decide_and_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma decide_not_eq (P : Prop) [Decidable P] :
    decide (¬ P) = !decide P := by
  by_cases hP : P <;> simp [hP]

private lemma decide_bool_eq_true (b : Bool) : decide (b = true) = b := by
  cases b <;> rfl

private lemma poly_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a ↦ congrArg encOut (h a)

private lemma poly_cnfCellCode :
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ cnfCellCode q.1.1 q.1.2 q.2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary := by
  have hlitV := computableInPolyTime_cnfColLit.1.comp
    (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)
  have hlitP := computableInPolyTime_cnfColLit.2.comp
    (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)
  have hrow := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hrow hlitV)
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_eq' hrow hlitV)
      (ComputableInPolyTime.ite hlitP
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 3))

private lemma poly_enc2_base :
    let enc2 := encPair (encPair encCNF encUnary) encUnary
    ComputableInPolyTime (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ q.1.1) enc2 encCNF ∧
    ComputableInPolyTime (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ q.1.2) enc2 encUnary ∧
    ComputableInPolyTime (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ q.2) enc2 encUnary ∧
    ComputableInPolyTime (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ q.1.1.length) enc2 encUnary ∧
    ComputableInPolyTime (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ q.1.1.vars.length)
      enc2 encUnary := by
  let enc1 := encPair encCNF encUnary
  let enc2 := encPair enc1 encUnary
  have hφ2 : ComputableInPolyTime (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ q.1.1)
      enc2 encCNF :=
    (ComputableInPolyTime.fst encCNF encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)
  exact ⟨hφ2,
    (ComputableInPolyTime.snd encCNF encUnary).comp (ComputableInPolyTime.fst enc1 encUnary),
    ComputableInPolyTime.snd enc1 encUnary,
    (SAT.computableInPolyTime_length ComputableInPolyTime.id').comp hφ2,
    (SAT.computableInPolyTime_vars_length ComputableInPolyTime.id').comp hφ2⟩

private lemma poly_hBlockCoord :
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (hBlockCoord q.1.1 q.1.2 q.2).1)
      (encPair (encPair encCNF encUnary) encUnary) encUnary ∧
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (hBlockCoord q.1.1 q.1.2 q.2).2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary := by
  obtain ⟨hφ2, hc2, hj2, hC2, hV2⟩ := poly_enc2_base
  let enc2 := encPair (encPair encCNF encUnary) encUnary
  have h3C2 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hC2
  have mkCC : ∀ (fcol frow : ((Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ) → ℕ),
      ComputableInPolyTime fcol enc2 encUnary → ComputableInPolyTime frow enc2 encUnary →
      ComputableInPolyTime (fun q ↦ cnfCellCode q.1.1 (fcol q) (frow q)) enc2 encUnary :=
    fun _ _ hfc hfr ↦ poly_cnfCellCode.comp ((hφ2.prod hfc).prod hfr)
  have hH_idx := ComputableInPolyTime.unary_div' hj2 (ComputableInPolyTime.const 136)
  have hH_r := ComputableInPolyTime.unary_mod' hj2 (ComputableInPolyTime.const 136)
  have hH_col := ComputableInPolyTime.unary_div' hH_idx hV2
  have hH_row := ComputableInPolyTime.unary_mod' hH_idx hV2
  have hH_eIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (mkCC _ _ hH_col hH_row) (ComputableInPolyTime.const 136))
    hH_r
  have hH_wIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (mkCC _ _ (ComputableInPolyTime.unary_sub' hH_col (ComputableInPolyTime.const 1)) hH_row)
      (ComputableInPolyTime.const 136)) hH_r
  have hH_eHit := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_lt' hH_col h3C2)
    (poly_constBoolTable 544 (fun i ↦ (hLocalOrange .hL i).isSome) hH_eIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
  have hH_wHit := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hH_col)
    (poly_constBoolTable 544 (fun i ↦ (hLocalOrange .hR i).isSome) hH_wIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
  have hH_gX := ComputableInPolyTime.unary_add'
    (poly_constTable 136 (fun r ↦ (getPtAt (templatePieces .h) (2 * r)).1)
      hH_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hH_col)
  have hH_gY := ComputableInPolyTime.unary_add'
    (poly_constTable 136 (fun r ↦ (getPtAt (templatePieces .h) (2 * r)).2)
      hH_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hH_row)
  have hH_bX := ComputableInPolyTime.unary_add'
    (poly_constTable 136 (fun r ↦ (getPtAt (templatePieces .h) (2 * r + 1)).1)
      hH_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hH_col)
  have hH_bY := ComputableInPolyTime.unary_add'
    (poly_constTable 136 (fun r ↦ (getPtAt (templatePieces .h) (2 * r + 1)).2)
      hH_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hH_row)
  have hH_eX := ComputableInPolyTime.unary_add'
    (poly_constTable 544 (fun i ↦ ((hLocalOrange .hL i).getD (0, 0)).1) hH_eIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hH_col)
  have hH_eY := ComputableInPolyTime.unary_add'
    (poly_constTable 544 (fun i ↦ ((hLocalOrange .hL i).getD (0, 0)).2) hH_eIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hH_row)
  have hH_wX := ComputableInPolyTime.unary_add'
    (poly_constTable 544 (fun i ↦ ((hLocalOrange .hR i).getD (0, 0)).1) hH_wIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200)
      (ComputableInPolyTime.unary_sub' hH_col (ComputableInPolyTime.const 1)))
  have hH_wY := ComputableInPolyTime.unary_add'
    (poly_constTable 544 (fun i ↦ ((hLocalOrange .hR i).getD (0, 0)).2) hH_wIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hH_row)
  have hc0 := ComputableInPolyTime.unary_eq' hc2 (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.unary_eq' hc2 (ComputableInPolyTime.const 1)
  refine ⟨poly_eq (ComputableInPolyTime.ite hc0 hH_gX
      (ComputableInPolyTime.ite hc1 hH_bX
        (ComputableInPolyTime.ite hH_eHit hH_eX (ComputableInPolyTime.ite hH_wHit hH_wX hH_bX))))
      fun q ↦ by
        dsimp only [hBlockCoord]
        simp only [ite_fst, decide_and_eq, decide_bool_eq_true],
    poly_eq (ComputableInPolyTime.ite hc0 hH_gY
      (ComputableInPolyTime.ite hc1 hH_bY
        (ComputableInPolyTime.ite hH_eHit hH_eY (ComputableInPolyTime.ite hH_wHit hH_wY hH_bY))))
      fun q ↦ by
        dsimp only [hBlockCoord]
        simp only [ite_snd, decide_and_eq, decide_bool_eq_true]⟩

private lemma poly_uBlockCoord :
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (uBlockCoord q.1.1 q.1.2 q.2).1)
      (encPair (encPair encCNF encUnary) encUnary) encUnary ∧
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (uBlockCoord q.1.1 q.1.2 q.2).2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary := by
  obtain ⟨hφ2, hc2, hj2, hC2, hV2⟩ := poly_enc2_base
  let enc2 := encPair (encPair encCNF encUnary) encUnary
  have h3C2 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hC2
  have hnH2 : ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ hBlockStores q.1.1.length q.1.1.vars.length)
      enc2 encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 136)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' h3C2 (ComputableInPolyTime.const 1)) hV2)
  have mkCC : ∀ (fcol frow : ((Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ) → ℕ),
      ComputableInPolyTime fcol enc2 encUnary → ComputableInPolyTime frow enc2 encUnary →
      ComputableInPolyTime (fun q ↦ cnfCellCode q.1.1 (fcol q) (frow q)) enc2 encUnary :=
    fun _ _ hfc hfr ↦ poly_cnfCellCode.comp ((hφ2.prod hfc).prod hfr)
  have hU_j1 := ComputableInPolyTime.unary_sub' hj2 hnH2
  have hU_idx := ComputableInPolyTime.unary_div' hU_j1 (ComputableInPolyTime.const 158)
  have hU_r := ComputableInPolyTime.unary_mod' hU_j1 (ComputableInPolyTime.const 158)
  have hV1 := ComputableInPolyTime.unary_add' hV2 (ComputableInPolyTime.const 1)
  have hU_col := ComputableInPolyTime.unary_div' hU_idx hV1
  have hU_row := ComputableInPolyTime.unary_mod' hU_idx hV1
  have hU_nIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (mkCC _ _ hU_col hU_row) (ComputableInPolyTime.const 158))
    hU_r
  have hU_tIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mod' hU_col (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const 158)) hU_r
  have hU_sIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (mkCC _ _ hU_col (ComputableInPolyTime.unary_sub' hU_row (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 158)) hU_r
  have hU_nHit := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_lt' hU_row hV2)
    (poly_constBoolTable 632 (fun i ↦ (uLocalOrange .uB i).isSome) hU_nIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
  have hU_tHit := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_lt' hU_row hV2))
    (poly_constBoolTable 474 (fun i ↦ (uTopLocalOrange i).isSome) hU_tIdx fun _ ↦
      mul_add_mod_lt (Nat.mod_lt _ (by decide)) (by decide))
  have hU_sHit := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hU_row)
    (poly_constBoolTable 632 (fun i ↦ (uLocalOrange .uT i).isSome) hU_sIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
  have hU_gX := ComputableInPolyTime.unary_add'
    (poly_constTable 158 (fun r ↦ (getPtAt (templatePieces .u) (2 * r)).1)
      hU_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hU_col)
  have hU_gY := ComputableInPolyTime.unary_add'
    (poly_constTable 158 (fun r ↦ (getPtAt (templatePieces .u) (2 * r)).2)
      hU_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hU_row)
  have hU_bX := ComputableInPolyTime.unary_add'
    (poly_constTable 158 (fun r ↦ (getPtAt (templatePieces .u) (2 * r + 1)).1)
      hU_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hU_col)
  have hU_bY := ComputableInPolyTime.unary_add'
    (poly_constTable 158 (fun r ↦ (getPtAt (templatePieces .u) (2 * r + 1)).2)
      hU_r fun _ ↦ Nat.mod_lt _ (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hU_row)
  have hU_nX := ComputableInPolyTime.unary_add'
    (poly_constTable 632 (fun i ↦ ((uLocalOrange .uB i).getD (0, 0)).1) hU_nIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hU_col)
  have hU_nY := ComputableInPolyTime.unary_add'
    (poly_constTable 632 (fun i ↦ ((uLocalOrange .uB i).getD (0, 0)).2) hU_nIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hU_row)
  have hU_tX := ComputableInPolyTime.unary_add'
    (poly_constTable 474 (fun i ↦ ((uTopLocalOrange i).getD (0, 0)).1) hU_tIdx fun _ ↦
      mul_add_mod_lt (Nat.mod_lt _ (by decide)) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9600)
      (ComputableInPolyTime.unary_div' hU_col (ComputableInPolyTime.const 3)))
  have hU_tY := ComputableInPolyTime.unary_add'
    (poly_constTable 474 (fun i ↦ ((uTopLocalOrange i).getD (0, 0)).2) hU_tIdx fun _ ↦
      mul_add_mod_lt (Nat.mod_lt _ (by decide)) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hV2)
  have hU_sX := ComputableInPolyTime.unary_add'
    (poly_constTable 632 (fun i ↦ ((uLocalOrange .uT i).getD (0, 0)).1) hU_sIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hU_col)
  have hU_sY := ComputableInPolyTime.unary_add'
    (poly_constTable 632 (fun i ↦ ((uLocalOrange .uT i).getD (0, 0)).2) hU_sIdx fun _ ↦
      mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000)
      (ComputableInPolyTime.unary_sub' hU_row (ComputableInPolyTime.const 1)))
  have hc0 := ComputableInPolyTime.unary_eq' hc2 (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.unary_eq' hc2 (ComputableInPolyTime.const 1)
  refine ⟨poly_eq (ComputableInPolyTime.ite hc0 hU_gX
      (ComputableInPolyTime.ite hc1 hU_bX
        (ComputableInPolyTime.ite hU_nHit hU_nX
          (ComputableInPolyTime.ite hU_tHit hU_tX
            (ComputableInPolyTime.ite hU_sHit hU_sX hU_bX)))))
      fun q ↦ by
        dsimp only [uBlockCoord]
        simp only [ite_fst, decide_and_eq, decide_not_eq, decide_bool_eq_true, Function.comp_apply],
    poly_eq (ComputableInPolyTime.ite hc0 hU_gY
      (ComputableInPolyTime.ite hc1 hU_bY
        (ComputableInPolyTime.ite hU_nHit hU_nY
          (ComputableInPolyTime.ite hU_tHit hU_tY
            (ComputableInPolyTime.ite hU_sHit hU_sY hU_bY)))))
      fun q ↦ by
        dsimp only [uBlockCoord]
        simp only [ite_snd, decide_and_eq, decide_not_eq, decide_bool_eq_true,
          Function.comp_apply]⟩

private lemma poly_blockCounts :
    ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦ hBlockStores φ.length φ.vars.length) encCNF encUnary ∧
    ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦ uBlockStores φ.length φ.vars.length) encCNF encUnary ∧
    ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦ cellBlockStores φ.length φ.vars.length) encCNF encUnary ∧
    ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦ topBlockStores φ.length) encCNF encUnary := by
  have hC := SAT.computableInPolyTime_length (input := encCNF) ComputableInPolyTime.id'
  have hV := SAT.computableInPolyTime_vars_length (input := encCNF) ComputableInPolyTime.id'
  have h3C := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hC
  exact ⟨ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 136)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' h3C (ComputableInPolyTime.const 1)) hV),
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 158)
      (ComputableInPolyTime.unary_mul' h3C
        (ComputableInPolyTime.unary_add' hV (ComputableInPolyTime.const 1))),
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 378)
      (ComputableInPolyTime.unary_mul' h3C hV),
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 538) hC⟩

private lemma poly_cellBlockCoord :
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (cellBlockCoord q.1.1 q.1.2 q.2).1)
      (encPair (encPair encCNF encUnary) encUnary) encUnary ∧
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (cellBlockCoord q.1.1 q.1.2 q.2).2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary := by
  obtain ⟨hφ2, hc2, hj2, _, hV2⟩ := poly_enc2_base
  have hHU2 := ComputableInPolyTime.unary_add'
    (poly_blockCounts.1.comp hφ2) (poly_blockCounts.2.1.comp hφ2)
  have hC_j2 := ComputableInPolyTime.unary_sub' hj2 hHU2
  have hC_idx := ComputableInPolyTime.unary_div' hC_j2 (ComputableInPolyTime.const 378)
  have hC_off := ComputableInPolyTime.unary_mod' hC_j2 (ComputableInPolyTime.const 378)
  have hC_col := ComputableInPolyTime.unary_div' hC_idx hV2
  have hC_row := ComputableInPolyTime.unary_mod' hC_idx hV2
  have hC_cc := poly_cnfCellCode.comp ((hφ2.prod hC_col).prod hC_row)
  have hC_tIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hC_cc (ComputableInPolyTime.const 3))
        (ComputableInPolyTime.unary_mod' hc2 (ComputableInPolyTime.const 3)))
      (ComputableInPolyTime.const 378)) hC_off
  exact ⟨ComputableInPolyTime.unary_add'
      (poly_constTable 4536 (fun i ↦ (cellIntBasePt i).1) hC_tIdx fun _ ↦
        mul_add_mod_lt (mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide)) (by decide))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3200) hC_col),
    ComputableInPolyTime.unary_add'
      (poly_constTable 4536 (fun i ↦ (cellIntBasePt i).2) hC_tIdx fun _ ↦
        mul_add_mod_lt (mul_add_mod_lt (cnfCellCode_lt _ _ _) (by decide)) (by decide))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hC_row)⟩

private lemma poly_topBlockCoord :
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (topBlockCoord q.1.1 q.1.2 q.2).1)
      (encPair (encPair encCNF encUnary) encUnary) encUnary ∧
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (topBlockCoord q.1.1 q.1.2 q.2).2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary := by
  obtain ⟨hφ2, hc2, hj2, _, hV2⟩ := poly_enc2_base
  have hHUC2 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (poly_blockCounts.1.comp hφ2) (poly_blockCounts.2.1.comp hφ2))
    (poly_blockCounts.2.2.1.comp hφ2)
  have hT_j3 := ComputableInPolyTime.unary_sub' hj2 hHUC2
  have hT_cIdx := ComputableInPolyTime.unary_div' hT_j3 (ComputableInPolyTime.const 538)
  have hT_off := ComputableInPolyTime.unary_mod' hT_j3 (ComputableInPolyTime.const 538)
  have hT_tIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mod' hc2 (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const 538)) hT_off
  exact ⟨ComputableInPolyTime.unary_add'
      (poly_constTable 1614 (fun i ↦ (topIntBasePt i).1) hT_tIdx fun _ ↦
        mul_add_mod_lt (Nat.mod_lt _ (by decide)) (by decide))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9600) hT_cIdx),
    ComputableInPolyTime.unary_add'
      (poly_constTable 1614 (fun i ↦ (topIntBasePt i).2) hT_tIdx fun _ ↦
        mul_add_mod_lt (Nat.mod_lt _ (by decide)) (by decide))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4000) hV2)⟩

private lemma poly_mainBranchCoord :
    ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ mainBranchCoord q.1.1 q.1.2 q.2)
      (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encNat) := by
  obtain ⟨hφ2, _, hj2, _, _⟩ := poly_enc2_base
  let enc2 := encPair (encPair encCNF encUnary) encUnary
  have hnH2 := poly_blockCounts.1.comp hφ2
  have hHU2 := ComputableInPolyTime.unary_add' hnH2 (poly_blockCounts.2.1.comp hφ2)
  have hHUC2 := ComputableInPolyTime.unary_add' hHU2 (poly_blockCounts.2.2.1.comp hφ2)
  have hMainX : ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (mainBranchCoord q.1.1 q.1.2 q.2).1)
      enc2 encUnary :=
    poly_eq (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj2 hnH2) poly_hBlockCoord.1
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj2 hHU2) poly_uBlockCoord.1
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj2 hHUC2)
          poly_cellBlockCoord.1 poly_topBlockCoord.1)))
      fun q ↦ by dsimp only [mainBranchCoord]; simp only [ite_fst, Function.comp_apply]
  have hMainY : ComputableInPolyTime
      (fun q : (Cslib.Logic.PL.CNF ℕ × ℕ) × ℕ ↦ (mainBranchCoord q.1.1 q.1.2 q.2).2)
      enc2 encUnary :=
    poly_eq (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj2 hnH2) poly_hBlockCoord.2
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj2 hHU2) poly_uBlockCoord.2
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hj2 hHUC2)
          poly_cellBlockCoord.2 poly_topBlockCoord.2)))
      fun q ↦ by dsimp only [mainBranchCoord]; simp only [ite_snd, Function.comp_apply]
  exact (ComputableInPolyTime.unary_to_binary.comp hMainX).prod
    (ComputableInPolyTime.unary_to_binary.comp hMainY)

private def fullRep (φ : Cslib.Logic.PL.CNF ℕ) :
    ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  if !(φ.all fun c ↦ decide (c.length = 3)) then threeChainRep noThreeChain
  else if φ.isEmpty then threeChainRep yesThreeChain
  else
    (20, (List.range (hBlockStores φ.length φ.vars.length +
      uBlockStores φ.length φ.vars.length + cellBlockStores φ.length φ.vars.length +
      topBlockStores φ.length)).map
      fun j ↦ (mainBranchCoord φ 0 j, mainBranchCoord φ 1 j, mainBranchCoord φ 2 j))

private lemma poly_totalRange :
    ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦
        List.range (hBlockStores φ.length φ.vars.length + uBlockStores φ.length φ.vars.length +
          cellBlockStores φ.length φ.vars.length + topBlockStores φ.length))
      encCNF (encList encUnary) :=
  ComputableInPolyTime.unary_range'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' poly_blockCounts.1 poly_blockCounts.2.1)
        poly_blockCounts.2.2.1)
      poly_blockCounts.2.2.2)

private lemma poly_mainTriple :
    ComputableInPolyTime
      (fun p : Cslib.Logic.PL.CNF ℕ × ℕ ↦
        (mainBranchCoord p.1 0 p.2, mainBranchCoord p.1 1 p.2, mainBranchCoord p.1 2 p.2))
      (encPair encCNF encUnary)
      (encPair (encPair encNat encNat)
        (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
  have hPtAt (c : ℕ) : ComputableInPolyTime
      (fun p : Cslib.Logic.PL.CNF ℕ × ℕ ↦ mainBranchCoord p.1 c p.2)
      (encPair encCNF encUnary) (encPair encNat encNat) :=
    poly_eq
      (poly_mainBranchCoord.comp
        (((ComputableInPolyTime.fst encCNF encUnary).prod
          (ComputableInPolyTime.const (encOut := encUnary) c)).prod
          (ComputableInPolyTime.snd encCNF encUnary)))
      fun _ ↦ by simp only [Function.comp_apply]
  exact (hPtAt 0).prod ((hPtAt 1).prod (hPtAt 2))

private lemma poly_mainRep :
    ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦
        (20, (List.range (hBlockStores φ.length φ.vars.length +
          uBlockStores φ.length φ.vars.length + cellBlockStores φ.length φ.vars.length +
          topBlockStores φ.length)).map
          fun j ↦ (mainBranchCoord φ 0 j, mainBranchCoord φ 1 j, mainBranchCoord φ 2 j)))
      encCNF
      (encPair encNat (encList (encPair (encPair encNat encNat)
        (encPair (encPair encNat encNat) (encPair encNat encNat))))) :=
  (ComputableInPolyTime.const 20).prod
    (ComputableInPolyTime.mapWith poly_mainTriple ComputableInPolyTime.id' poly_totalRange)

private lemma poly_fullRep :
    ComputableInPolyTime fullRep encCNF
      (encPair encNat (encList (encPair (encPair encNat encNat)
        (encPair (encPair encNat encNat) (encPair encNat encNat))))) := by
  let encCl : Cslib.Logic.PL.Clause ℕ ↪ List Bool := encList (encPair encNat encBool)
  have hval : ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦ φ.all fun c ↦ decide (c.length = 3)) encCNF encBool :=
    ComputableInPolyTime.allWith (encP := encCNF) (encA := encCl)
      (ComputableInPolyTime.unary_eq'
        (SAT.computableInPolyTime_clause_length (ComputableInPolyTime.snd encCNF encCl))
        (ComputableInPolyTime.const 3))
      ComputableInPolyTime.id' ComputableInPolyTime.id'
  have hnotval : ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ ↦ !(φ.all fun c ↦ decide (c.length = 3))) encCNF encBool :=
    ComputableInPolyTime.bool_not.comp hval
  have hemp : ComputableInPolyTime (fun φ : Cslib.Logic.PL.CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' encCl
  exact ComputableInPolyTime.ite hnotval
    (ComputableInPolyTime.const (threeChainRep noThreeChain))
    (ComputableInPolyTime.ite hemp
      (ComputableInPolyTime.const (threeChainRep yesThreeChain)) poly_mainRep)

/-- **Polynomial-time computability of `exactThreeSATToThreeChain`**. -/
theorem computableInPolyTime_exactThreeSATToThreeChain :
    ComputableInPolyTime exactThreeSATToThreeChain encCNF encThreeChain := by
  refine poly_fullRep.of_enc_eq fun φ ↦ ?_
  rw [encThreeChain_apply]
  congr 1
  dsimp only [fullRep]
  cases hv : (φ.all fun c ↦ decide (c.length = 3))
  · rw [exactThreeSATToThreeChain_of_invalid hv]
    simp only [Bool.not_false, ↓reduceIte]
  · cases he : φ.isEmpty
    · rw [exactThreeSATToThreeChain_of_main hv he]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hlen : ∀ c ∈ φ, c.length = 3 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using hv
      have hne : φ ≠ [] := by intro hnil; simp [hnil] at he
      have hM : (planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ))).numStores =
          hBlockStores φ.length φ.vars.length + uBlockStores φ.length φ.vars.length +
            cellBlockStores φ.length φ.vars.length + topBlockStores φ.length := by
        rw [planarGridToThreeChain_numStores, planarGridNumStores_eq,
          threeCNFToPlanarGrid_numClauses, threeCNFToPlanarGrid_numRows,
          cnfToThreeCNF_clauses_length, cnfToThreeCNF_numVars]
      rw [threeChainRep_eq, planarGridToThreeChain_radius]
      congr 1
      have hfinM : (List.finRange
          (planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ))).numStores).map
          Fin.val = List.range
          (planarGridToThreeChain (threeCNFToPlanarGrid (cnfToThreeCNF φ))).numStores :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [← hM, ← hfinM, List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply]
      have h0 := mainBranchCoord_eq hlen hne 0 j
      have h1 := mainBranchCoord_eq hlen hne 1 j
      have h2 := mainBranchCoord_eq hlen hne 2 j
      exact Prod.ext h0.symm (Prod.ext h1.symm h2.symm)
    · rw [exactThreeSATToThreeChain_of_empty hv he]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

end PolyTimeHelpers

/-- Polynomial-time many-one reduction from `ExactThreeSAT` to `threeChainLanguage`. -/
theorem polyTimeReducible_exactThreeSAT_threeChain :
    PolyTimeReducible encCNF encThreeChain ExactThreeSAT threeChainLanguage :=
  ⟨exactThreeSATToThreeChain, computableInPolyTime_exactThreeSATToThreeChain,
    fun φ ↦ (exactThreeSATToThreeChain_mem_iff φ).symm⟩

/-- **$\mathrm{NP}$-hardness for Theorem 4.4** (`\label{thm:hardness}`, `main.tex:182-184`):
`threeChainLanguage` is unconditionally $\mathrm{NP}$-hard under `encThreeChain`. -/
theorem threeChainLanguage_isNPHard :
    NPHard encThreeChain threeChainLanguage :=
  ExactThreeSAT_npHard.trans polyTimeReducible_exactThreeSAT_threeChain

/-- **Theorem 4.4** (`\label{thm:hardness}`, `main.tex:182-184`): deciding whether 3 pairwise
satisfiable restaurant chains with `m` stores each in `(ℝ × ℝ, L_∞)` can be satisfied by a single
supermarket chain is unconditionally $\mathrm{NP}$-complete under standard Lean axioms. -/
theorem threeChainLanguage_isNPComplete :
    NPComplete encThreeChain threeChainLanguage :=
  ⟨threeChainLanguage_inNP, threeChainLanguage_isNPHard⟩

/-- Non-vacuity and non-triviality witnesses for Theorem 4.4: concrete positive (`yesThreeChain`)
and negative (`noThreeChain`) pairwise-`20`-satisfiable 3-chain instances. -/
theorem exists_threeChainLanguage_witness :
    ∃ I_yes I_no : ThreeChainInstance,
      PairwiseSatisfiable (I_yes.radius : ℝ) I_yes.toRealChains ∧
      I_yes ∈ threeChainLanguage ∧
      PairwiseSatisfiable (I_no.radius : ℝ) I_no.toRealChains ∧
      I_no ∉ threeChainLanguage :=
  ⟨yesThreeChain, noThreeChain, yesThreeChain_mem.1, yesThreeChain_mem,
    noThreeChain_pairwiseSatisfiable, noThreeChain_not_mem⟩

end FullReductionAndHardness

end Papers.arxiv_2503_02715
