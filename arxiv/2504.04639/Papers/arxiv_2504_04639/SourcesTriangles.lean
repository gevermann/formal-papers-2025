module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesBase
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FinEnum

/-!
# Undecidability of Triangular-Slice Homomorphism Problems

This module proves **Proposition `prop:triangles_undecidability` (1)–(3)** of Larrauri
(`arXiv:2504.04639`, `main.tex:1357-1360, 3216-3225`): for every strictly increasing sequence
`(a_n)` of positive integers, `Hom({∇_{a_n}}, ·)` (when `a_n ≥ 2`), `Hom_eg({∇_{a_n}}, ·)`, and
`Hom_io({∇_{a_n}}, ·)` are undecidable.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing StateTransition

/-! ### Proposition `prop:triangles_undecidability` (`main.tex:1357-1360, 3216-3225`) -/

section TrianglesUndecidability

/-- Non-absorbing tile for a one-sided TM `M` on finite input `w` (`main.tex:3218-3225`).
Stores a 3-cell window `(cL, cC, cR)`, a row-0 position tag (`some p` on row 0, `none` above),
and the `leftBlankTail`/`blankTail` bits tracking the untouched blank region `x ≥ |w| + t + 2`. -/
private structure TriTile (S Q : Type) (wLen : ℕ) where
  cL : WCell S Q
  cC : WCell S Q
  cR : WCell S Q
  row0 : Option (Fin (wLen + 3))
  leftBT : Bool
  bt : Bool
  deriving DecidableEq

private def triInitAt {S Q : Type} (M : OneSideTM S Q) (w : List S) (p : ℕ) : WCell S Q :=
  let s := w.getD p M.blank
  if p = 0 then .head M.start s else .plain s

private def triTileValid {S Q : Type} [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q)
    (w : List S) (t : TriTile S Q w.length) : Bool :=
  match t.row0 with
  | none => decide (t.cC ≠ .boundary ∧ t.cR ≠ .boundary)
  | some p =>
    let pL := if p.val = 0 then WCell.boundary else triInitAt M w (p.val - 1)
    let pC := triInitAt M w p.val
    let pR := triInitAt M w (p.val + 1)
    decide (t.cL = pL ∧ t.cC = pC ∧ t.cR = pR ∧
      t.bt = decide (p.val = w.length + 2))

private def triTileIsHalt {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q) {wLen : ℕ}
    (t : TriTile S Q wLen) : Bool :=
  match t.cC with
  | .head q _ => decide (q = M.halt)
  | _ => false

private def triTileNoNonHaltHead {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q) {wLen : ℕ}
    (t : TriTile S Q wLen) : Bool :=
  match t.cC with
  | .head q _ => decide (q = M.halt)
  | _ => true

private def triOriginTile {S Q : Type} (M : OneSideTM S Q) (w : List S) :
    TriTile S Q w.length where
  cL := .boundary
  cC := triInitAt M w 0
  cR := triInitAt M w 1
  row0 := some ⟨0, Nat.succ_pos _⟩
  leftBT := false
  bt := false

private def triE1 {S Q : Type} [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S) :
    Option (TriTile S Q w.length) → Option (TriTile S Q w.length) → Bool
  | none, none => true
  | none, some _ => false
  | some t, none =>
    triTileIsHalt M t || (t.bt && decide (t.cR = .plain M.blank))
  | some t, some t' =>
    decide (t.cC = t'.cL ∧ t.cR = t'.cC ∧ t'.leftBT = t.bt) &&
      match t.row0, t'.row0 with
      | none, none => true
      | some p, some p' => decide (p'.val = min (p.val + 1) (w.length + 2))
      | _, _ => false

private def triE2 {S Q : Type} [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S) :
    Option (TriTile S Q w.length) → Option (TriTile S Q w.length) → Bool
  | none, none => true
  | none, some _ => false
  | some t, none => triTileNoNonHaltHead M t
  | some t, some t' =>
    decide (t'.row0 = none ∧ t'.cC = localNext M t.cL t.cC t.cR ∧
      (t'.cL = .boundary ↔ t.cL = .boundary) ∧
      (t'.cL = .boundary → t'.leftBT = false) ∧
      t'.bt = t.leftBT)

private noncomputable def triAllTiles {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S) :
    List (Option (TriTile S Q w.length)) :=
  let allCells : List (WCell S Q) := (Finset.univ : Finset (WCell S Q)).toList
  let allRow0 : List (Option (Fin (w.length + 3))) :=
    none :: (List.finRange (w.length + 3)).map some
  none :: (allCells.flatMap fun cL => allCells.flatMap fun cC => allCells.flatMap fun cR =>
    allRow0.flatMap fun r0 => [false, true].flatMap fun lbt => [false, true].filterMap fun bt =>
      let t : TriTile S Q w.length := ⟨cL, cC, cR, r0, lbt, bt⟩
      if triTileValid M w t then some (some t) else none)

/-- Compute the finite `Σ_∇`-structure `S_{M, w}` for a fixed finite `OneSideTM M` and variable
input list `w : List S` (`main.tex:3218-3225`). -/
private noncomputable def triStructOfOneTM {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S) : FinRelStruct triangleSig :=
  let allTiles := triAllTiles M w
  { size := allTiles.length
    rels
      | .O =>
        ((List.finRange allTiles.length).filter fun i =>
          decide (allTiles[i.val] = some (triOriginTile M w))).map fin1Sing
      | .W =>
        ((List.finRange allTiles.length).filter fun i =>
          decide (allTiles[i.val] = none)).map fin1Sing
      | .E1 =>
        (List.finRange allTiles.length).flatMap fun i =>
          ((List.finRange allTiles.length).filter fun j =>
            triE1 M w allTiles[i.val] allTiles[j.val]).map fun j => fin2Pair i j
      | .E2 =>
        (List.finRange allTiles.length).flatMap fun i =>
          ((List.finRange allTiles.length).filter fun j =>
            triE2 M w allTiles[i.val] allTiles[j.val]).map fun j => fin2Pair i j }

private theorem triStructOfOneTM_O_iff {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S)
    (i : Fin (triAllTiles M w).length) :
    fin1Sing i ∈ ((List.finRange (triAllTiles M w).length).filter fun j =>
      decide ((triAllTiles M w)[j.val] = some (triOriginTile M w))).map fin1Sing ↔
      (triAllTiles M w)[i.val] = some (triOriginTile M w) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, hEq⟩
    have hij : j = i := congrFun hEq 0
    subst hij
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
    exact hj
  · intro h; exact ⟨i, by simp [h], rfl⟩

private theorem triStructOfOneTM_W_iff {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S)
    (i : Fin (triAllTiles M w).length) :
    fin1Sing i ∈ ((List.finRange (triAllTiles M w).length).filter fun j =>
      decide ((triAllTiles M w)[j.val] = none)).map fin1Sing ↔
      (triAllTiles M w)[i.val] = none := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, hEq⟩
    have hij : j = i := congrFun hEq 0
    subst hij
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
    exact hj
  · intro h; exact ⟨i, by simp [h], rfl⟩

private theorem triStructOfOneTM_E1_iff {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S)
    (i j : Fin (triAllTiles M w).length) :
    fin2Pair i j ∈ (List.finRange (triAllTiles M w).length).flatMap (fun a =>
      ((List.finRange (triAllTiles M w).length).filter fun b =>
        triE1 M w (triAllTiles M w)[a.val] (triAllTiles M w)[b.val]).map fun b =>
          fin2Pair a b) ↔
      triE1 M w (triAllTiles M w)[i.val] (triAllTiles M w)[j.val] = true := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, hm⟩
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hEq⟩ := hm
    have ha : a = i := congrFun hEq 0
    have hbEq : b = j := congrFun hEq 1
    subst ha; subst hbEq
    simp only [List.mem_filter, List.mem_finRange, true_and] at hb
    exact hb
  · intro h; exact ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, by simp [h], rfl⟩⟩

private theorem triStructOfOneTM_E2_iff {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S)
    (i j : Fin (triAllTiles M w).length) :
    fin2Pair i j ∈ (List.finRange (triAllTiles M w).length).flatMap (fun a =>
      ((List.finRange (triAllTiles M w).length).filter fun b =>
        triE2 M w (triAllTiles M w)[a.val] (triAllTiles M w)[b.val]).map fun b =>
          fin2Pair a b) ↔
      triE2 M w (triAllTiles M w)[i.val] (triAllTiles M w)[j.val] = true := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, hm⟩
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hEq⟩ := hm
    have ha : a = i := congrFun hEq 0
    have hbEq : b = j := congrFun hEq 1
    subst ha; subst hbEq
    simp only [List.mem_filter, List.mem_finRange, true_and] at hb
    exact hb
  · intro h; exact ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, by simp [h], rfl⟩⟩

/-- Canonical computation tile at `(x, t)` (`x ≥ 0, t ≥ 0`) for `M` on `w`. -/
private def triCompTile {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q) (w : List S)
    (x t : ℕ) : TriTile S Q w.length :=
  let initTape : ℕ → S := fun i => w.getD i M.blank
  let c := M.run initTape t
  { cL := c.cellAtLeft x
    cC := c.cellAt x
    cR := c.cellAt (x + 1)
    row0 := if t = 0 then some ⟨min x (w.length + 2), by omega⟩ else none
    leftBT := decide (w.length + t + 3 ≤ x)
    bt := decide (w.length + t + 2 ≤ x) }

private theorem triCompTile_valid {S Q : Type} [DecidableEq S] [DecidableEq Q]
    (M : OneSideTM S Q) (w : List S) (x t : ℕ) :
    triTileValid M w (triCompTile M w x t) = true := by
  dsimp only [triCompTile, triTileValid]
  cases t with
  | zero =>
    simp only [↓reduceIte, decide_eq_true_eq]
    have hcell : ∀ k, (M.run (fun i => w.getD i M.blank) 0).cellAt k = triInitAt M w k := fun _ =>
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases x with
      | zero => rfl
      | succ k =>
        by_cases h : k + 1 < w.length + 2
        · have h1 : min (k + 1) (w.length + 2) = k + 1 := by omega
          simp only [h1, OneCfg.cellAtLeft_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel]
          exact hcell k
        · have h1 : min (k + 1) (w.length + 2) = w.length + 2 := by omega
          have h2 : w.getD k M.blank = M.blank := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          have h3 : w.getD (w.length + 1) M.blank = M.blank := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          have hsub : w.length + 2 - 1 = w.length + 1 := by omega
          simp only [h1, OneCfg.cellAtLeft_succ, hcell, triInitAt, Nat.add_eq_zero_iff,
            OfNat.ofNat_ne_zero, and_false, ↓reduceIte, hsub, h2, h3,
            show k ≠ 0 by omega, show w.length + 1 ≠ 0 by omega]
    · by_cases h : x < w.length + 2
      · have h1 : min x (w.length + 2) = x := by omega
        simp only [h1]; exact hcell x
      · have h1 : min x (w.length + 2) = w.length + 2 := by omega
        have h2 : w.getD x M.blank = M.blank := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have h3 : w.getD (w.length + 2) M.blank = M.blank := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        simp only [h1, hcell, triInitAt, h2, h3, show x ≠ 0 by omega,
          show w.length + 2 ≠ 0 by omega, ↓reduceIte]
    · by_cases h : x < w.length + 2
      · have h1 : min x (w.length + 2) = x := by omega
        simp only [h1]; exact hcell (x + 1)
      · have h1 : min x (w.length + 2) = w.length + 2 := by omega
        have h2 : w.getD (x + 1) M.blank = M.blank := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have h3 : w.getD (w.length + 2 + 1) M.blank = M.blank := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        simp only [h1, hcell, triInitAt, h2, h3, show x + 1 ≠ 0 by omega,
          show w.length + 2 + 1 ≠ 0 by omega, ↓reduceIte]
    · apply Bool.eq_iff_iff.mpr; simp
  | succ t =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, decide_eq_true_eq]
    exact ⟨OneCfg.cellAt_ne_boundary _ _, OneCfg.cellAt_ne_boundary _ _⟩

private theorem triStructOfOneTM_forward {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S) (T : ℕ)
    (hHalt : (M.run (fun i => w.getD i M.blank) T).state = M.halt)
    (m : ℕ+) (hm : 2 * T + w.length + 6 ≤ m.val) :
    HasHom (triangleStruct m) (triStructOfOneTM M w).toRelStruct := by
  have hmem_none : none ∈ triAllTiles M w := List.mem_cons_self
  have hmem_some : ∀ t : TriTile S Q w.length,
      triTileValid M w t = true → some t ∈ triAllTiles M w := by
    intro t ht
    refine List.mem_cons_of_mem _ ?_
    simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList,
      Finset.mem_univ, true_and, List.mem_cons, List.mem_map, List.mem_finRange]
    refine ⟨t.cL, t.cC, t.cR, t.row0, ?_, t.leftBT, by cases t.leftBT <;> simp, t.bt,
      by cases t.bt <;> simp, ?_⟩
    · cases t.row0 with
      | none => exact Or.inl rfl
      | some p => exact Or.inr ⟨p, rfl⟩
    · simp [ht]
  let tileAt (p : (triangleStruct m).Dom) : Option (TriTile S Q w.length) :=
    let x := p.val.fst.val - 1
    let t := p.val.snd.val - 1
    if t ≤ T ∧ x ≤ w.length + T + 2 then some (triCompTile M w x t) else none
  have htileAt_mem : ∀ p, tileAt p ∈ triAllTiles M w := by
    intro p; dsimp only [tileAt]; split_ifs
    · exact hmem_some _ (triCompTile_valid M w _ _)
    · exact hmem_none
  let f : (triangleStruct m).Dom → Fin (triAllTiles M w).length := fun p =>
    ⟨(triAllTiles M w).idxOf (tileAt p), List.idxOf_lt_length_iff.mpr (htileAt_mem p)⟩
  have hf_spec : ∀ p, (triAllTiles M w)[(f p).val] = tileAt p := fun p => List.getElem_idxOf _
  refine ⟨⟨f, fun R u hu => ?_⟩⟩
  cases R with
  | O =>
    have hfun : (fun i : Fin 1 => f (u i)) = fin1Sing (f (u 0)) := by
      funext i; fin_cases i; rfl
    change (fun i : Fin 1 => f (u i)) ∈
      ((List.finRange (triAllTiles M w).length).filter fun j =>
        decide ((triAllTiles M w)[j.val] = some (triOriginTile M w))).map fin1Sing
    rw [hfun, triStructOfOneTM_O_iff, hf_spec]
    have hu0 : (u 0).val = ⟨1, 1⟩ := hu
    simp only [tileAt, hu0, PNat.val_ofNat, Nat.sub_self, Nat.zero_le, true_and, ↓reduceIte]
    rfl
  | W =>
    have hfun : (fun i : Fin 1 => f (u i)) = fin1Sing (f (u 0)) := by
      funext i; fin_cases i; rfl
    change (fun i : Fin 1 => f (u i)) ∈
      ((List.finRange (triAllTiles M w).length).filter fun j =>
        decide ((triAllTiles M w)[j.val] = none)).map fin1Sing
    rw [hfun, triStructOfOneTM_W_iff, hf_spec]
    have hu0 : (u 0).val.fst.val + (u 0).val.snd.val = m.val := hu
    have h1 := (u 0).val.fst.pos
    have h2 := (u 0).val.snd.pos
    dsimp only [tileAt]
    split_ifs with hbox
    · omega
    · rfl
  | E1 =>
    have hfun : (fun i : Fin 2 => f (u i)) = fin2Pair (f (u 0)) (f (u 1)) := by
      funext i; fin_cases i <;> rfl
    change (fun i : Fin 2 => f (u i)) ∈
      (List.finRange (triAllTiles M w).length).flatMap (fun a =>
        ((List.finRange (triAllTiles M w).length).filter fun b =>
          triE1 M w (triAllTiles M w)[a.val] (triAllTiles M w)[b.val]).map fun b =>
            fin2Pair a b)
    rw [hfun, triStructOfOneTM_E1_iff, hf_spec, hf_spec]
    have hu1 : (u 1).val = ⟨(u 0).val.fst + 1, (u 0).val.snd⟩ := hu
    set x := (u 0).val.fst.val - 1 with hx0
    set t := (u 0).val.snd.val - 1 with ht0
    have hx1 : (u 1).val.fst.val - 1 = x + 1 := by
      have hp := (u 0).val.fst.pos; rw [hu1]; change ((u 0).val.fst.val + 1) - 1 = _; omega
    have ht1 : (u 1).val.snd.val - 1 = t := by rw [hu1]
    dsimp only [tileAt]
    rw [← hx0, ← ht0, hx1, ht1]
    split_ifs with h0 h1 h2
    · simp only [triE1, triCompTile, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨rfl, trivial, ?_⟩, ?_⟩
      · apply Bool.eq_iff_iff.mpr; simp
      · cases t with
        | zero => simp only [↓reduceIte, decide_eq_true_eq]; omega
        | succ k => simp
    · have hxEq : x = w.length + T + 2 := by omega
      simp only [triE1, triCompTile, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right
      refine ⟨by omega, ?_⟩
      have hhd := M.run_head_le (fun i => w.getD i M.blank) t
      have hne : x + 1 ≠ (M.run (fun i => w.getD i M.blank) t).head := by omega
      have htp := M.run_tape_eq_of_gt (fun i => w.getD i M.blank) t (x + 1) (by omega)
      have hbl : w.getD (x + 1) M.blank = M.blank := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      simp only [OneCfg.cellAt_of_ne _ hne, htp, hbl, decide_true]
    · omega
    · rfl
  | E2 =>
    have hfun : (fun i : Fin 2 => f (u i)) = fin2Pair (f (u 0)) (f (u 1)) := by
      funext i; fin_cases i <;> rfl
    change (fun i : Fin 2 => f (u i)) ∈
      (List.finRange (triAllTiles M w).length).flatMap (fun a =>
        ((List.finRange (triAllTiles M w).length).filter fun b =>
          triE2 M w (triAllTiles M w)[a.val] (triAllTiles M w)[b.val]).map fun b =>
            fin2Pair a b)
    rw [hfun, triStructOfOneTM_E2_iff, hf_spec, hf_spec]
    have hu1 : (u 1).val = ⟨(u 0).val.fst, (u 0).val.snd + 1⟩ := hu
    set x := (u 0).val.fst.val - 1 with hx0
    set t := (u 0).val.snd.val - 1 with ht0
    have hx1 : (u 1).val.fst.val - 1 = x := by rw [hu1]
    have ht1 : (u 1).val.snd.val - 1 = t + 1 := by
      have hp := (u 0).val.snd.pos; rw [hu1]; change ((u 0).val.snd.val + 1) - 1 = _; omega
    dsimp only [tileAt]
    rw [← hx0, ← ht0, hx1, ht1]
    split_ifs with h0 h1 h2
    · dsimp only [triE2, triCompTile]
      rw [decide_eq_true_eq]
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · exact (localNext_eq_cellAt_nextCfg M (M.run (fun i => w.getD i M.blank) t) x).symm
      · cases x with
        | zero => simp
        | succ k => simp
      · cases x with
        | zero => intro _; simp
        | succ k =>
          intro hb
          simp only [OneCfg.cellAtLeft_succ] at hb
          exact absurd hb (OneCfg.cellAt_ne_boundary _ _)
      · apply Bool.eq_iff_iff.mpr; simp; omega
    · have htEq : t = T := by omega
      subst htEq
      dsimp only [triE2, triTileNoNonHaltHead, triCompTile]
      rcases OneCfg.cellAt_cases (M.run (fun i => w.getD i M.blank) t) x with ⟨_, heq⟩ | ⟨_, heq⟩
      · rw [heq]; exact decide_eq_true hHalt
      · rw [heq]
    · omega
    · rfl

private theorem triStructOfOneTM_backward {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (_hsh : M.start ≠ M.halt)
    (w : List S) (m : ℕ+) (hm : 2 ≤ m.val)
    (hHom : HasHom (triangleStruct m) (triStructOfOneTM M w).toRelStruct) :
    ∃ T, (M.run (fun i => w.getD i M.blank) T).state = M.halt := by
  by_contra hNoHalt
  push Not at hNoHalt
  obtain ⟨F⟩ := hHom
  let initTape : ℕ → S := fun i => w.getD i M.blank
  let toIdx (p : (triangleStruct m).Dom) : Fin (triAllTiles M w).length := F p
  let tile (x t : ℕ) (h : x + t + 2 ≤ m.val) : Option (TriTile S Q w.length) :=
    (triAllTiles M w)[(toIdx ⟨⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩,
      by dsimp; omega⟩).val]
  have hO : tile 0 0 (by omega) = some (triOriginTile M w) := by
    let p0 : (triangleStruct m).Dom := ⟨⟨1, 1⟩, hm⟩
    have hrel := F.map_rel .O (fin1Sing p0) rfl
    change fin1Sing (toIdx p0) ∈
      ((List.finRange (triAllTiles M w).length).filter fun j =>
        decide ((triAllTiles M w)[j.val] = some (triOriginTile M w))).map fin1Sing at hrel
    exact (triStructOfOneTM_O_iff M w (toIdx p0)).mp hrel
  have hW : ∀ x t (h : x + t + 2 = m.val), tile x t (by omega) = none := by
    intro x t h
    let p : (triangleStruct m).Dom :=
      ⟨⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩, by dsimp; omega⟩
    have hrel := F.map_rel .W (fin1Sing p) (by change (x + 1) + (t + 1) = m.val; omega)
    change fin1Sing (toIdx p) ∈
      ((List.finRange (triAllTiles M w).length).filter fun j =>
        decide ((triAllTiles M w)[j.val] = none)).map fin1Sing at hrel
    exact (triStructOfOneTM_W_iff M w (toIdx p)).mp hrel
  have hE1 : ∀ x t (h1 : x + t + 2 ≤ m.val) (h2 : (x + 1) + t + 2 ≤ m.val),
      triE1 M w (tile x t h1) (tile (x + 1) t h2) = true := by
    intro x t h1 h2
    let p : (triangleStruct m).Dom :=
      ⟨⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩, by dsimp; omega⟩
    let q : (triangleStruct m).Dom :=
      ⟨⟨⟨x + 2, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩, by dsimp; omega⟩
    have hrel := F.map_rel .E1 (fin2Pair p q) (by rfl)
    have hfun : (fun i : Fin 2 => toIdx (fin2Pair p q i)) = fin2Pair (toIdx p) (toIdx q) := by
      funext i; fin_cases i <;> rfl
    change (fun i : Fin 2 => toIdx (fin2Pair p q i)) ∈
      (List.finRange (triAllTiles M w).length).flatMap (fun a =>
        ((List.finRange (triAllTiles M w).length).filter fun b =>
          triE1 M w (triAllTiles M w)[a.val] (triAllTiles M w)[b.val]).map fun b =>
            fin2Pair a b) at hrel
    rw [hfun] at hrel
    exact (triStructOfOneTM_E1_iff M w (toIdx p) (toIdx q)).mp hrel
  have hE2 : ∀ x t (h1 : x + t + 2 ≤ m.val) (h2 : x + (t + 1) + 2 ≤ m.val),
      triE2 M w (tile x t h1) (tile x (t + 1) h2) = true := by
    intro x t h1 h2
    let p : (triangleStruct m).Dom :=
      ⟨⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 1, Nat.succ_pos _⟩⟩, by dsimp; omega⟩
    let q : (triangleStruct m).Dom :=
      ⟨⟨⟨x + 1, Nat.succ_pos _⟩, ⟨t + 2, Nat.succ_pos _⟩⟩, by dsimp; omega⟩
    have hrel := F.map_rel .E2 (fin2Pair p q) (by rfl)
    have hfun : (fun i : Fin 2 => toIdx (fin2Pair p q i)) = fin2Pair (toIdx p) (toIdx q) := by
      funext i; fin_cases i <;> rfl
    change (fun i : Fin 2 => toIdx (fin2Pair p q i)) ∈
      (List.finRange (triAllTiles M w).length).flatMap (fun a =>
        ((List.finRange (triAllTiles M w).length).filter fun b =>
          triE2 M w (triAllTiles M w)[a.val] (triAllTiles M w)[b.val]).map fun b =>
            fin2Pair a b) at hrel
    rw [hfun] at hrel
    exact (triStructOfOneTM_E2_iff M w (toIdx p) (toIdx q)).mp hrel
  have hvalid : ∀ x t (h : x + t + 2 ≤ m.val) (u : TriTile S Q w.length),
      tile x t h = some u → triTileValid M w u = true := by
    intro x t h u hu
    have hmem : some u ∈ triAllTiles M w := hu ▸ List.getElem_mem _
    rcases List.mem_cons.mp hmem with hno | hrest
    · cases hno
    · simp only [List.mem_flatMap, List.mem_filterMap] at hrest
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hif⟩ := hrest
      split_ifs at hif with hv
      · cases hif; exact hv
  have hrow : ∀ t : ℕ,
      (∃ hhd : (M.run initTape t).head + t + 2 ≤ m.val,
        tile (M.run initTape t).head t hhd ≠ none) ∧
      (∀ x (h : x + t + 2 ≤ m.val) (u : TriTile S Q w.length),
        tile x t h = some u →
        u.cL = (M.run initTape t).cellAtLeft x ∧
        u.cC = (M.run initTape t).cellAt x ∧
        u.cR = (M.run initTape t).cellAt (x + 1) ∧
        u.bt = decide (w.length + t + 2 ≤ x)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨⟨by simp; omega, by simp [hO]⟩, ?_⟩
      have hrow0 : ∀ x (h : x + 0 + 2 ≤ m.val) (u : TriTile S Q w.length),
          tile x 0 h = some u → u.row0 = some ⟨min x (w.length + 2), by omega⟩ := by
        intro x
        induction x with
        | zero => intro h u hu; rw [hO] at hu; cases hu; rfl
        | succ x ih =>
          intro h u hu
          have he := hE1 x 0 (by omega) h
          rw [hu] at he
          cases hx : tile x 0 (by omega) with
          | none => rw [hx] at he; simp [triE1] at he
          | some u0 =>
            rw [hx] at he
            have hr0 := ih (by omega) u0 hx
            simp only [triE1, hr0, Bool.and_eq_true, decide_eq_true_eq] at he
            cases hr1 : u.row0 with
            | none => rw [hr1] at he; simp at he
            | some p' =>
              rw [hr1] at he
              simp only [decide_eq_true_eq] at he
              congr 1; apply Fin.ext
              have hp' : p'.val = min (min x (w.length + 2) + 1) (w.length + 2) := he.2
              dsimp only; omega
      intro x h u hu
      have hr := hrow0 x h u hu
      have hv := hvalid x 0 h u hu
      simp only [triTileValid, hr, decide_eq_true_eq] at hv
      have hcv := triCompTile_valid M w x 0
      simp only [triCompTile, triTileValid, ↓reduceIte, decide_eq_true_eq] at hcv
      refine ⟨hv.1.trans hcv.1.symm, hv.2.1.trans hcv.2.1.symm, hv.2.2.1.trans hcv.2.2.1.symm, ?_⟩
      rw [hv.2.2.2]; apply Bool.eq_iff_iff.mpr; simp
    | succ t ih =>
      obtain ⟨⟨hhd_lt, hhd_ne⟩, hrow_t⟩ := ih
      have hmatch_cC : ∀ x (h : x + (t + 1) + 2 ≤ m.val) (u : TriTile S Q w.length),
          tile x (t + 1) h = some u →
          u.cC = (M.run initTape (t + 1)).cellAt x ∧
          (u.cL = .boundary ↔ x = 0) ∧
          u.bt = decide (w.length + (t + 1) + 2 ≤ x) := by
        intro x h u hu
        have he2 := hE2 x t (by omega) h
        rw [hu] at he2
        cases hprev : tile x t (by omega) with
        | none => rw [hprev] at he2; simp [triE2] at he2
        | some u0 =>
          rw [hprev] at he2
          obtain ⟨hcL0, hcC0, hcR0, hbt0⟩ := hrow_t x (by omega) u0 hprev
          simp only [triE2, decide_eq_true_eq] at he2
          refine ⟨?_, ?_, ?_⟩
          · rw [he2.2.1, hcL0, hcC0, hcR0, localNext_eq_cellAt_nextCfg]; rfl
          · rw [he2.2.2.1, hcL0]
            cases x with
            | zero => simp
            | succ k => simp
          · rw [he2.2.2.2.2]
            cases x with
            | zero =>
              have h0b : u0.cL = .boundary := hcL0
              have hl0 : u0.leftBT = false := by
                cases t with
                | zero => rw [hO] at hprev; cases hprev; rfl
                | succ t' =>
                  have he2' := hE2 0 t' (by omega) (by omega)
                  rw [hprev] at he2'
                  cases hpp : tile 0 t' (by omega) with
                  | none => rw [hpp] at he2'; simp [triE2] at he2'
                  | some upp =>
                    rw [hpp] at he2'; simp only [triE2, decide_eq_true_eq] at he2'
                    exact he2'.2.2.2.1 h0b
              rw [hl0]; simp
            | succ k =>
              have he1 := hE1 k t (by omega) (by omega)
              rw [hprev] at he1
              cases hleft : tile k t (by omega) with
              | none => rw [hleft] at he1; simp [triE1] at he1
              | some uL =>
                rw [hleft] at he1
                simp only [triE1, Bool.and_eq_true, decide_eq_true_eq] at he1
                obtain ⟨_, _, _, hbtL⟩ := hrow_t k (by omega) uL hleft
                rw [he1.1.2.2, hbtL]
                apply Bool.eq_iff_iff.mpr; simp; omega
      have hmatch_all : ∀ x (h : x + (t + 1) + 2 ≤ m.val) (u : TriTile S Q w.length),
          tile x (t + 1) h = some u →
          u.cL = (M.run initTape (t + 1)).cellAtLeft x ∧
          u.cC = (M.run initTape (t + 1)).cellAt x ∧
          u.cR = (M.run initTape (t + 1)).cellAt (x + 1) ∧
          u.bt = decide (w.length + (t + 1) + 2 ≤ x) := by
        intro x h u hu
        obtain ⟨hcC, hbnd, hbt⟩ := hmatch_cC x h u hu
        refine ⟨?_, hcC, ?_, hbt⟩
        · cases x with
          | zero => exact hbnd.mpr rfl
          | succ k =>
            have he1 := hE1 k (t + 1) (by omega) h
            rw [hu] at he1
            cases hl : tile k (t + 1) (by omega) with
            | none => rw [hl] at he1; simp [triE1] at he1
            | some uL =>
              rw [hl] at he1
              simp only [triE1, Bool.and_eq_true, decide_eq_true_eq] at he1
              exact he1.1.1.symm.trans (hmatch_cC k (by omega) uL hl).1
        · have hltW : x + (t + 1) + 2 < m.val := by
            by_contra hge
            have hwn := hW x (t + 1) (by omega)
            rw [hu] at hwn; cases hwn
          have he1 := hE1 x (t + 1) h (by omega)
          rw [hu] at he1
          cases hr : tile (x + 1) (t + 1) (by omega) with
          | some uR =>
            rw [hr] at he1
            simp only [triE1, Bool.and_eq_true, decide_eq_true_eq] at he1
            exact he1.1.2.1.trans (hmatch_cC (x + 1) (by omega) uR hr).1
          | none =>
            rw [hr] at he1
            simp only [triE1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he1
            rcases he1 with hht | ⟨hbt1, hpl⟩
            · exfalso
              dsimp only [triTileIsHalt] at hht
              rw [hcC] at hht
              rcases OneCfg.cellAt_cases (M.run initTape (t + 1)) x with ⟨_, heq⟩ | ⟨_, heq⟩
              · rw [heq] at hht; exact hNoHalt (t + 1) (of_decide_eq_true hht)
              · rw [heq] at hht; cases hht
            · rw [hbt] at hbt1
              have hge : w.length + (t + 1) + 2 ≤ x := of_decide_eq_true hbt1
              have hhd1 := M.run_head_le initTape (t + 1)
              have hne1 : x + 1 ≠ (M.run initTape (t + 1)).head := by omega
              have htp1 := M.run_tape_eq_of_gt initTape (t + 1) (x + 1) (by omega)
              have hbl1 : initTape (x + 1) = M.blank := by
                dsimp only [initTape]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              rw [hpl, OneCfg.cellAt_of_ne _ hne1, htp1, hbl1]
      refine ⟨?_, hmatch_all⟩
      obtain ⟨u0, hu0⟩ : ∃ u0, tile (M.run initTape t).head t hhd_lt = some u0 :=
        Option.ne_none_iff_exists'.mp hhd_ne
      obtain ⟨_, hcC0, _, _⟩ := hrow_t _ hhd_lt u0 hu0
      have hnotW0 : (M.run initTape t).head + t + 2 < m.val := by
        by_contra hge
        have hwn := hW (M.run initTape t).head t (by omega)
        rw [hu0] at hwn; cases hwn
      have hne_same : tile (M.run initTape t).head (t + 1) (by omega) ≠ none := by
        intro hno
        have he2 := hE2 (M.run initTape t).head t hhd_lt (by omega)
        rw [hu0, hno] at he2
        simp only [triE2, triTileNoNonHaltHead, hcC0, OneCfg.cellAt_head,
          decide_eq_true_eq] at he2
        exact hNoHalt t he2
      have hstep_hd : (M.run initTape (t + 1)).head =
          (M.step (M.run initTape t).state
            ((M.run initTape t).tape (M.run initTape t).head)).2.2.apply
            (M.run initTape t).head := by
        have hnh : (M.run initTape t).state ≠ M.halt := hNoHalt t
        rw [OneSideTM.run_succ, M.nextCfg_of_ne_halt hnh]
      cases hmv : (M.step (M.run initTape t).state
          ((M.run initTape t).tape (M.run initTape t).head)).2.2 with
      | stay =>
        refine ⟨by rw [hstep_hd, hmv, OneMove.apply_stay]; omega, ?_⟩
        simpa only [hstep_hd, hmv, OneMove.apply_stay] using hne_same
      | left =>
        have hle_left : (M.run initTape (t + 1)).head + (t + 1) + 2 ≤ m.val := by
          rw [hstep_hd, hmv, OneMove.apply_left]; omega
        refine ⟨hle_left, ?_⟩
        intro hno
        cases hhd0 : (M.run initTape t).head with
        | zero =>
          have hhd1 : (M.run initTape (t + 1)).head = 0 := by
            rw [hstep_hd, hmv, hhd0]; rfl
          have hno' : tile 0 (t + 1) (by omega) = none := by
            simpa only [hhd1] using hno
          have hne' : tile 0 (t + 1) (by omega) ≠ none := by
            simpa only [hhd0] using hne_same
          exact hne' hno'
        | succ k =>
          have hhd1 : (M.run initTape (t + 1)).head = k := by
            rw [hstep_hd, hmv, hhd0]; rfl
          have hno' : tile k (t + 1) (by omega) = none := by
            simpa only [hhd1] using hno
          have hne' : tile (k + 1) (t + 1) (by omega) ≠ none := by
            simpa only [hhd0] using hne_same
          have he1 := hE1 k (t + 1) (by omega) (by omega)
          rw [hno'] at he1
          cases hs : tile (k + 1) (t + 1) (by omega) with
          | none => exact hne' hs
          | some us => rw [hs] at he1; simp [triE1] at he1
      | right =>
        obtain ⟨u1, hu1⟩ := Option.ne_none_iff_exists'.mp hne_same
        have hnotW1 : (M.run initTape t).head + (t + 1) + 2 < m.val := by
          by_contra hge
          have hwn := hW (M.run initTape t).head (t + 1) (by omega)
          rw [hu1] at hwn; cases hwn
        have hhd1 : (M.run initTape (t + 1)).head = (M.run initTape t).head + 1 := by
          rw [hstep_hd, hmv, OneMove.apply_right]
        refine ⟨by omega, ?_⟩
        intro hno
        have hno' : tile ((M.run initTape t).head + 1) (t + 1) (by omega) = none := by
          simpa only [hhd1] using hno
        have he1 := hE1 (M.run initTape t).head (t + 1) (by omega) (by omega)
        rw [hu1, hno'] at he1
        obtain ⟨_, hcC1, _, hbt1⟩ := hmatch_all _ (by omega) u1 hu1
        simp only [triE1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he1
        rcases he1 with hht | ⟨hb, _⟩
        · dsimp only [triTileIsHalt] at hht
          rw [hcC1] at hht
          rcases OneCfg.cellAt_cases (M.run initTape (t + 1)) (M.run initTape t).head with
            ⟨_, heq⟩ | ⟨_, heq⟩
          · rw [heq] at hht; exact hNoHalt (t + 1) (of_decide_eq_true hht)
          · rw [heq] at hht; cases hht
        · rw [hbt1] at hb
          have hge := of_decide_eq_true hb
          have hle := M.run_head_le initTape t
          omega
  obtain ⟨⟨hcontra, _⟩, _⟩ := hrow m.val
  omega

/-- Flat raw tile representation for primitive-recursive construction of `triStructOfOneTM`. -/
private abbrev RawTriData (S Q : Type) :=
  (WCell S Q × WCell S Q × WCell S Q) × (Option ℕ × Bool × Bool)

private abbrev RawTriTile (S Q : Type) := Option (RawTriData S Q)

private def rawTriValid {S Q : Type} [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q)
    (w : List S) (r : RawTriData S Q) : Bool :=
  match r.2.1 with
  | none => decide (r.1.2.1 ≠ .boundary ∧ r.1.2.2 ≠ .boundary)
  | some p =>
    let pL := if p = 0 then WCell.boundary else triInitAt M w (p - 1)
    let pC := triInitAt M w p
    let pR := triInitAt M w (p + 1)
    decide (r.1.1 = pL ∧ r.1.2.1 = pC ∧ r.1.2.2 = pR ∧
      r.2.2.2 = decide (p = w.length + 2))

private noncomputable def rawTriTiles {S Q : Type} [Fintype S] [Fintype Q]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S) : List (RawTriTile S Q) :=
  let allCells : List (WCell S Q) := (Finset.univ : Finset (WCell S Q)).toList
  none :: (allCells.flatMap fun cL => allCells.flatMap fun cC => allCells.flatMap fun cR =>
    (none :: (List.range (w.length + 3)).map some).flatMap fun r0 =>
      [false, true].flatMap fun lbt => [false, true].filterMap fun bt =>
        let r : RawTriData S Q := ((cL, cC, cR), (r0, lbt, bt))
        if rawTriValid M w r then some (some r) else none)

private def rawTriOrigin {S Q : Type} (M : OneSideTM S Q) (w : List S) : RawTriTile S Q :=
  some ((.boundary, triInitAt M w 0, triInitAt M w 1), (some 0, false, false))

private def rawTriE1 {S Q : Type} [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) (w : List S) :
    RawTriTile S Q → RawTriTile S Q → Bool
  | none, none => true
  | none, some _ => false
  | some r, none =>
    (match r.1.2.1 with | .head q _ => decide (q = M.halt) | _ => false) ||
      (r.2.2.2 && decide (r.1.2.2 = .plain M.blank))
  | some r, some r' =>
    decide (r.1.2.1 = r'.1.1 ∧ r.1.2.2 = r'.1.2.1 ∧ r'.2.2.1 = r.2.2.2) &&
      match r.2.1, r'.2.1 with
      | none, none => true
      | some p, some p' => decide (p' = min (p + 1) (w.length + 2))
      | _, _ => false

private def rawTriE2 {S Q : Type} [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) :
    RawTriTile S Q → RawTriTile S Q → Bool
  | none, none => true
  | none, some _ => false
  | some r, none =>
    match r.1.2.1 with | .head q _ => decide (q = M.halt) | _ => true
  | some r, some r' =>
    decide (r'.2.1 = none ∧ r'.1.2.1 = localNext M r.1.1 r.1.2.1 r.1.2.2 ∧
      (r'.1.1 = .boundary ↔ r.1.1 = .boundary) ∧
      (r'.1.1 = .boundary → r'.2.2.1 = false) ∧
      r'.2.2.2 = r.2.2.1)

private theorem primrec_triInitAt {S Q : Type} [Finite S] [Primcodable S]
    [Primcodable (WCell S Q)] (M : OneSideTM S Q) :
    Primrec₂ (triInitAt M) := by
  have hs : Primrec₂ (fun (w : List S) (p : ℕ) => w.getD p M.blank) :=
    ((Primrec.list_getD M.blank).comp Primrec.fst Primrec.snd).to₂
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    ((Primrec.dom_finite fun s : S => WCell.head M.start s).comp hs)
    ((Primrec.dom_finite fun s : S => WCell.plain (Q := Q) s).comp hs)).to₂

private theorem primrec_rawTriValid {S Q : Type} [Finite S] [Primcodable S]
    [Primcodable (WCell S Q)] [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) :
    Primrec₂ (rawTriValid M) := by
  have htriInit := primrec_triInitAt M
  let α := List S × RawTriData S Q
  have hw : Primrec (fun a : α => a.1) := Primrec.fst
  have hcL : Primrec (fun a : α => a.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hcC : Primrec (fun a : α => a.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hcR : Primrec (fun a : α => a.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hr0 : Primrec (fun a : α => a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbt : Primrec (fun a : α => a.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hnone : Primrec (fun a : α => decide (a.2.1.2.1 ≠ .boundary ∧ a.2.1.2.2 ≠ .boundary)) :=
    ((PrimrecPred.not (Primrec.eq.comp hcC (Primrec.const WCell.boundary))).and
      (PrimrecPred.not (Primrec.eq.comp hcR (Primrec.const WCell.boundary)))).decide
  have hsome : Primrec₂ (fun (a : α) (p : ℕ) =>
      let pL := if p = 0 then WCell.boundary else triInitAt M a.1 (p - 1)
      let pC := triInitAt M a.1 p
      let pR := triInitAt M a.1 (p + 1)
      decide (a.2.1.1 = pL ∧ a.2.1.2.1 = pC ∧ a.2.1.2.2 = pR ∧
        a.2.2.2.2 = decide (p = a.1.length + 2))) := by
    have hpL : Primrec (fun q : α × ℕ =>
        if q.2 = 0 then WCell.boundary else triInitAt M q.1.1 (q.2 - 1)) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
        (Primrec.const WCell.boundary)
        (htriInit.comp (hw.comp Primrec.fst) (Primrec.pred.comp Primrec.snd))
    have hpC : Primrec (fun q : α × ℕ => triInitAt M q.1.1 q.2) :=
      htriInit.comp (hw.comp Primrec.fst) Primrec.snd
    have hpR : Primrec (fun q : α × ℕ => triInitAt M q.1.1 (q.2 + 1)) :=
      htriInit.comp (hw.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
    have heq1 : PrimrecPred (fun q : α × ℕ => q.1.2.1.1 =
        if q.2 = 0 then WCell.boundary else triInitAt M q.1.1 (q.2 - 1)) :=
      Primrec.eq.comp (hcL.comp Primrec.fst) hpL
    have heq2 : PrimrecPred (fun q : α × ℕ => q.1.2.1.2.1 = triInitAt M q.1.1 q.2) :=
      Primrec.eq.comp (hcC.comp Primrec.fst) hpC
    have heq3 : PrimrecPred (fun q : α × ℕ => q.1.2.1.2.2 = triInitAt M q.1.1 (q.2 + 1)) :=
      Primrec.eq.comp (hcR.comp Primrec.fst) hpR
    have heq4 : PrimrecPred (fun q : α × ℕ => q.1.2.2.2.2 = decide (q.2 = q.1.1.length + 2)) :=
      Primrec.eq.comp (hbt.comp Primrec.fst)
        ((Primrec.eq.comp Primrec.snd
          (Primrec.nat_add.comp (Primrec.list_length.comp (hw.comp Primrec.fst))
            (Primrec.const 2))).decide)
    exact (heq1.and (heq2.and (heq3.and heq4))).decide.to₂
  exact (Primrec.option_casesOn hr0 hnone hsome).of_eq fun a => by
    dsimp only [rawTriValid]; cases a.2.2.1 <;> rfl

private theorem primrec_rawTriTiles {S Q : Type} [Fintype S] [Fintype Q] [Primcodable S]
    [Primcodable (WCell S Q)] [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) :
    Primrec (rawTriTiles M) := by
  let allCells : List (WCell S Q) := (Finset.univ : Finset (WCell S Q)).toList
  have hallComb : Primrec (fun w : List S =>
      allCells.flatMap fun cL => allCells.flatMap fun cC => allCells.flatMap fun cR =>
        (none :: (List.range (w.length + 3)).map some).flatMap fun r0 =>
          [false, true].flatMap fun lbt => [false, true].map fun bt =>
            (((cL, cC, cR), (r0, lbt, bt)) : RawTriData S Q)) := by
    have hfixed : ∀ (cL cC cR : WCell S Q),
        Primrec (fun w : List S =>
          (none :: (List.range (w.length + 3)).map some).flatMap fun r0 =>
            [false, true].flatMap fun lbt => [false, true].map fun bt =>
              (((cL, cC, cR), (r0, lbt, bt)) : RawTriData S Q)) := by
      intro cL cC cR
      have hr0s : Primrec (fun w : List S => none :: (List.range (w.length + 3)).map some) :=
        Primrec.list_cons.comp (Primrec.const none)
          (Primrec.list_map (Primrec.list_range.comp
            (Primrec.nat_add.comp Primrec.list_length (Primrec.const 3)))
            (Primrec.option_some.comp Primrec.snd))
      have hstep : Primrec₂ (fun (_ : List S) (r0 : Option ℕ) =>
          [false, true].flatMap fun lbt => [false, true].map fun bt =>
            (((cL, cC, cR), (r0, lbt, bt)) : RawTriData S Q)) := by
        have h1 (lbt bt : Bool) : Primrec (fun q : List S × Option ℕ =>
            (((cL, cC, cR), (q.2, lbt, bt)) : RawTriData S Q)) :=
          Primrec.pair (Primrec.const (cL, cC, cR))
            (Primrec.pair Primrec.snd (Primrec.const (lbt, bt)))
        exact (Primrec.list_cons.comp (h1 false false)
          (Primrec.list_cons.comp (h1 false true)
            (Primrec.list_cons.comp (h1 true false)
              (Primrec.list_cons.comp (h1 true true) (Primrec.const []))))).to₂
      exact Primrec.list_flatMap hr0s hstep
    have hrec3 : ∀ (l3 : List (WCell S Q)) (cL cC : WCell S Q),
        Primrec (fun w : List S => l3.flatMap fun cR =>
          (none :: (List.range (w.length + 3)).map some).flatMap fun r0 =>
            [false, true].flatMap fun lbt => [false, true].map fun bt =>
              (((cL, cC, cR), (r0, lbt, bt)) : RawTriData S Q)) := by
      intro l3 cL cC; induction l3 with
      | nil => exact Primrec.const []
      | cons cR tl ih => exact Primrec.list_append.comp (hfixed cL cC cR) ih
    have hrec2 : ∀ (l2 : List (WCell S Q)) (cL : WCell S Q),
        Primrec (fun w : List S => l2.flatMap fun cC => allCells.flatMap fun cR =>
          (none :: (List.range (w.length + 3)).map some).flatMap fun r0 =>
            [false, true].flatMap fun lbt => [false, true].map fun bt =>
              (((cL, cC, cR), (r0, lbt, bt)) : RawTriData S Q)) := by
      intro l2 cL; induction l2 with
      | nil => exact Primrec.const []
      | cons cC tl ih => exact Primrec.list_append.comp (hrec3 allCells cL cC) ih
    have hrec1 : ∀ (l1 : List (WCell S Q)),
        Primrec (fun w : List S => l1.flatMap fun cL => allCells.flatMap fun cC =>
          allCells.flatMap fun cR =>
            (none :: (List.range (w.length + 3)).map some).flatMap fun r0 =>
              [false, true].flatMap fun lbt => [false, true].map fun bt =>
                (((cL, cC, cR), (r0, lbt, bt)) : RawTriData S Q)) := by
      intro l1; induction l1 with
      | nil => exact Primrec.const []
      | cons cL tl ih => exact Primrec.list_append.comp (hrec2 allCells cL) ih
    exact hrec1 allCells
  have hfilt := Primrec.list_cons.comp (Primrec.const (none : RawTriTile S Q))
    (Primrec.list_map (primrec_list_filter_u hallComb (primrec_rawTriValid M))
      (Primrec.option_some.comp Primrec.snd).to₂)
  refine hfilt.of_eq fun w => ?_
  dsimp only [rawTriTiles]
  congr 1
  simp only [List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun cL _ => List.flatMap_congr fun cC _ =>
    List.flatMap_congr fun cR _ => List.flatMap_congr fun r0 _ =>
      List.flatMap_congr fun lbt _ => ?_
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil]
  cases rawTriValid M w ((cL, cC, cR), (r0, lbt, false)) <;>
    cases rawTriValid M w ((cL, cC, cR), (r0, lbt, true)) <;> rfl

private theorem primrec_row0Match :
    Primrec (fun q : ℕ × Option ℕ × Option ℕ =>
      match q.2.1, q.2.2 with
      | none, none => true
      | some p, some p' => decide (p' = min (p + 1) (q.1 + 2))
      | _, _ => false) := by
  have hr1 : Primrec (fun q : ℕ × Option ℕ × Option ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hr2 : Primrec (fun q : ℕ × Option ℕ × Option ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  refine (Primrec.option_casesOn hr1
    (Primrec.option_casesOn hr2 (Primrec.const true) (Primrec.const false).to₂)
    (Primrec.option_casesOn (hr2.comp Primrec.fst) (Primrec.const false)
      ((Primrec.eq.comp Primrec.snd
        (Primrec.nat_min.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const 2)))).decide).to₂).to₂).of_eq fun q => ?_
  rcases q with ⟨n, o1, o2⟩
  cases o1 <;> cases o2 <;> rfl

private theorem primrec_rawTriE1 {S Q : Type} [Finite (WCell S Q)] [Primcodable S]
    [Primcodable (WCell S Q)] [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) :
    Primrec (fun q : List S × RawTriTile S Q × RawTriTile S Q => rawTriE1 M q.1 q.2.1 q.2.2) := by
  let α := List S × RawTriTile S Q × RawTriTile S Q
  have hr1 : Primrec (fun q : α => q.2.1) := Primrec.fst.comp Primrec.snd
  have hr2 : Primrec (fun q : α => q.2.2) := Primrec.snd.comp Primrec.snd
  have hnone1 : Primrec (fun q : α => Option.casesOn (motive := fun _ => Bool) q.2.2 true
      fun _ => false) :=
    Primrec.option_casesOn hr2 (Primrec.const true) (Primrec.const false).to₂
  have hsome1 : Primrec₂ (fun (q : α) (r : RawTriData S Q) =>
      Option.casesOn (motive := fun _ => Bool) q.2.2
        ((match r.1.2.1 with | .head qh _ => decide (qh = M.halt) | _ => false) ||
          (r.2.2.2 && decide (r.1.2.2 = WCell.plain M.blank)))
        fun r' =>
          decide (r.1.2.1 = r'.1.1 ∧ r.1.2.2 = r'.1.2.1 ∧ r'.2.2.1 = r.2.2.2) &&
            match r.2.1, r'.2.1 with
            | none, none => true
            | some p, some p' => decide (p' = min (p + 1) (q.1.length + 2))
            | _, _ => false) := by
    let β := α × RawTriData S Q
    have hnone2 : Primrec (fun x : β =>
        (match x.2.1.2.1 with | .head qh _ => decide (qh = M.halt) | _ => false) ||
          (x.2.2.2.2 && decide (x.2.1.2.2 = WCell.plain M.blank))) := by
      have h1 : Primrec (fun x : β =>
          match x.2.1.2.1 with | .head qh _ => decide (qh = M.halt) | _ => false) :=
        (Primrec.dom_finite fun c : WCell S Q =>
          match c with | .head qh _ => decide (qh = M.halt) | _ => false).comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      have h2 : Primrec (fun x : β => x.2.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      have h3 : Primrec (fun x : β => decide (x.2.1.2.2 = WCell.plain M.blank)) :=
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.const (WCell.plain M.blank))).decide
      exact Primrec.or.comp h1 (Primrec.and.comp h2 h3)
    have hsome2 : Primrec₂ (fun (x : β) (r' : RawTriData S Q) =>
        decide (x.2.1.2.1 = r'.1.1 ∧ x.2.1.2.2 = r'.1.2.1 ∧ r'.2.2.1 = x.2.2.2.2) &&
          match x.2.2.1, r'.2.1 with
          | none, none => true
          | some p, some p' => decide (p' = min (p + 1) (x.1.1.length + 2))
          | _, _ => false) := by
      let γ := β × RawTriData S Q
      have hc1 : PrimrecPred (fun y : γ => y.1.2.1.2.1 = y.2.1.1) :=
        Primrec.eq.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      have hc2 : PrimrecPred (fun y : γ => y.1.2.1.2.2 = y.2.1.2.1) :=
        Primrec.eq.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      have hc3 : PrimrecPred (fun y : γ => y.2.2.2.1 = y.1.2.2.2.2) :=
        Primrec.eq.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      have hpart1 : Primrec (fun y : γ =>
          decide (y.1.2.1.2.1 = y.2.1.1 ∧ y.1.2.1.2.2 = y.2.1.2.1 ∧
            y.2.2.2.1 = y.1.2.2.2.2)) :=
        (hc1.and (hc2.and hc3)).decide
      have hpart2 : Primrec (fun y : γ =>
          match y.1.2.2.1, y.2.2.1 with
          | none, none => true
          | some p, some p' => decide (p' = min (p + 1) (y.1.1.1.length + 2))
          | _, _ => false) :=
        primrec_row0Match.comp
          (Primrec.pair (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.pair
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      exact (Primrec.and.comp hpart1 hpart2).to₂
    exact (Primrec.option_casesOn (hr2.comp Primrec.fst) hnone2 hsome2).to₂
  exact (Primrec.option_casesOn hr1 hnone1 hsome1).of_eq fun q => by
    dsimp only [rawTriE1]; cases q.2.1 <;> cases q.2.2 <;> rfl

private theorem primrec_rawTriE2 {S Q : Type} [Finite (WCell S Q)]
    [Primcodable (WCell S Q)] [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) :
    Primrec₂ (rawTriE2 M) := by
  let α := RawTriTile S Q × RawTriTile S Q
  have hnone1 : Primrec (fun q : α => Option.casesOn (motive := fun _ => Bool) q.2 true
      fun _ => false) :=
    Primrec.option_casesOn Primrec.snd (Primrec.const true) (Primrec.const false).to₂
  have hsome1 : Primrec₂ (fun (q : α) (r : RawTriData S Q) =>
      Option.casesOn (motive := fun _ => Bool) q.2
        (match r.1.2.1 with | .head qh _ => decide (qh = M.halt) | _ => true)
        fun r' =>
          decide (r'.2.1 = none ∧ r'.1.2.1 = localNext M r.1.1 r.1.2.1 r.1.2.2 ∧
            (r'.1.1 = .boundary ↔ r.1.1 = .boundary) ∧
            (r'.1.1 = .boundary → r'.2.2.1 = false) ∧ r'.2.2.2 = r.2.2.1)) := by
    let β := α × RawTriData S Q
    have hnone2 : Primrec (fun x : β =>
        match x.2.1.2.1 with | .head qh _ => decide (qh = M.halt) | _ => true) :=
      (Primrec.dom_finite fun c : WCell S Q =>
        match c with | .head qh _ => decide (qh = M.halt) | _ => true).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have hsome2 : Primrec₂ (fun (x : β) (r' : RawTriData S Q) =>
        decide (r'.2.1 = none ∧ r'.1.2.1 = localNext M x.2.1.1 x.2.1.2.1 x.2.1.2.2 ∧
          (r'.1.1 = .boundary ↔ x.2.1.1 = .boundary) ∧
          (r'.1.1 = .boundary → r'.2.2.1 = false) ∧ r'.2.2.2 = x.2.2.2.1)) := by
      let γ := β × RawTriData S Q
      have hloc : Primrec (fun y : γ => localNext M y.1.2.1.1 y.1.2.1.2.1 y.1.2.1.2.2) :=
        (Primrec.dom_finite fun t : WCell S Q × WCell S Q × WCell S Q =>
          localNext M t.1 t.2.1 t.2.2).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      have hb1 : PrimrecPred (fun y : γ => y.2.1.1 = .boundary) :=
        Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const WCell.boundary)
      have hb2 : PrimrecPred (fun y : γ => y.1.2.1.1 = .boundary) :=
        Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.const WCell.boundary)
      have hc1 : PrimrecPred (fun y : γ => y.2.2.1 = none) :=
        Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none)
      have hc2 : PrimrecPred (fun y : γ => y.2.1.2.1 = localNext M y.1.2.1.1 y.1.2.1.2.1
          y.1.2.1.2.2) :=
        Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))) hloc
      have hc3 : PrimrecPred (fun y : γ => y.2.1.1 = .boundary ↔ y.1.2.1.1 = .boundary) :=
        ((hb1.and hb2).or (hb1.not.and hb2.not)).of_eq fun y => by
          by_cases h1 : y.2.1.1 = .boundary <;> by_cases h2 : y.1.2.1.1 = .boundary <;>
            simp [h1, h2]
      have hc4 : PrimrecPred (fun y : γ => y.2.1.1 = .boundary → y.2.2.2.1 = false) :=
        (hb1.not.or (Primrec.eq.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.const false))).of_eq fun y => by
          by_cases h : y.2.1.1 = .boundary <;> simp [h]
      have hc5 : PrimrecPred (fun y : γ => y.2.2.2.2 = y.1.2.2.2.1) :=
        Primrec.eq.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      exact (hc1.and (hc2.and (hc3.and (hc4.and hc5)))).decide.to₂
    exact (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) hnone2 hsome2).to₂
  exact (Primrec.option_casesOn Primrec.fst hnone1 hsome1).of_eq fun q => by
    dsimp only [rawTriE2]; cases q.1 <;> cases q.2 <;> rfl

private theorem primrec_triStructOfOneTM {S Q : Type} [Fintype S] [Fintype Q] [Primcodable S]
    [DecidableEq S] [DecidableEq Q] (M : OneSideTM S Q) :
    Primrec (triStructOfOneTM M) := by
  let _ : Primcodable (WCell S Q) := Primcodable.ofEquiv _ (Fintype.equivFin (WCell S Q))
  have htriInit := primrec_triInitAt M
  have hrawTiles := primrec_rawTriTiles M
  have hrawOrigin : Primrec (rawTriOrigin M) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.pair (Primrec.const WCell.boundary)
        (Primrec.pair (htriInit.comp Primrec.id (Primrec.const 0))
          (htriInit.comp Primrec.id (Primrec.const 1))))
      (Primrec.const (some 0, false, false)))
  have hrawE1 := primrec_rawTriE1 M
  have hrawE2 := primrec_rawTriE2 M
  apply primrec_finRelStruct_of_raw
  have hlen : Primrec (fun w : List S => (rawTriTiles M w).length) :=
    Primrec.list_length.comp hrawTiles
  have hrange : Primrec (fun w : List S => List.range (rawTriTiles M w).length) :=
    Primrec.list_range.comp hlen
  have hgetRaw : Primrec₂ (fun (w : List S) (k : ℕ) => (rawTriTiles M w).getD k none) :=
    ((Primrec.list_getD none).comp (hrawTiles.comp Primrec.fst) Primrec.snd).to₂
  have hO : Primrec (fun w : List S =>
      ((List.range (rawTriTiles M w).length).filter fun i =>
        decide ((rawTriTiles M w).getD i none = rawTriOrigin M w)).map fun i => [i]) := by
    have hEqRaw : Primrec₂ (fun a b : RawTriTile S Q => decide (a = b)) :=
      @PrimrecPred.decide (RawTriTile S Q × RawTriTile S Q) _ (fun p => p.1 = p.2)
        (fun _ => inferInstance) (Primrec.eq (α := RawTriTile S Q))
    have hpred : Primrec₂ (fun (w : List S) (i : ℕ) =>
        decide ((rawTriTiles M w).getD i none = rawTriOrigin M w)) :=
      (hEqRaw.comp hgetRaw (hrawOrigin.comp Primrec.fst)).to₂
    exact Primrec.list_map (primrec_list_filter_u hrange hpred)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  have hW : Primrec (fun w : List S =>
      ((List.range (rawTriTiles M w).length).filter fun i =>
        decide ((rawTriTiles M w).getD i none = none)).map fun i => [i]) :=
    Primrec.list_map
      (primrec_list_filter_u hrange
        ((Primrec.eq.comp hgetRaw (Primrec.const none)).decide).to₂)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  have hE1 : Primrec (fun w : List S =>
      (List.range (rawTriTiles M w).length).flatMap fun i =>
        ((List.range (rawTriTiles M w).length).filter fun j =>
          rawTriE1 M w ((rawTriTiles M w).getD i none) ((rawTriTiles M w).getD j none)).map
          fun j => [i, j]) :=
    Primrec.list_flatMap hrange
      (Primrec.list_map
        (primrec_list_filter_u (hrange.comp Primrec.fst)
          (hrawE1.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair
              (hgetRaw.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
              (hgetRaw.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))).to₂)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
  have hE2 : Primrec (fun w : List S =>
      (List.range (rawTriTiles M w).length).flatMap fun i =>
        ((List.range (rawTriTiles M w).length).filter fun j =>
          rawTriE2 M ((rawTriTiles M w).getD i none) ((rawTriTiles M w).getD j none)).map
          fun j => [i, j]) :=
    Primrec.list_flatMap hrange
      (Primrec.list_map
        (primrec_list_filter_u (hrange.comp Primrec.fst)
          (hrawE2.comp
            (hgetRaw.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
            (hgetRaw.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
  have hlist : ∀ l : List (Fin (FinEnum.card triangleSig.Sym)),
      Primrec (fun w : List S =>
        l.map fun idx =>
          match (FinEnum.equiv (α := triangleSig.Sym)).symm idx with
          | .O => ((List.range (rawTriTiles M w).length).filter fun i =>
              decide ((rawTriTiles M w).getD i none = rawTriOrigin M w)).map fun i => [i]
          | .W => ((List.range (rawTriTiles M w).length).filter fun i =>
              decide ((rawTriTiles M w).getD i none = none)).map fun i => [i]
          | .E1 => (List.range (rawTriTiles M w).length).flatMap fun i =>
              ((List.range (rawTriTiles M w).length).filter fun j =>
                rawTriE1 M w ((rawTriTiles M w).getD i none) ((rawTriTiles M w).getD j none)).map
                fun j => [i, j]
          | .E2 => (List.range (rawTriTiles M w).length).flatMap fun i =>
              ((List.range (rawTriTiles M w).length).filter fun j =>
                rawTriE2 M ((rawTriTiles M w).getD i none) ((rawTriTiles M w).getD j none)).map
                fun j => [i, j]) := by
    intro l; induction l with
    | nil => exact Primrec.const []
    | cons idx tl ih =>
      cases hsym : (FinEnum.equiv (α := triangleSig.Sym)).symm idx <;>
        simp only [List.map_cons, hsym]
      · exact Primrec.list_cons.comp hO ih
      · exact Primrec.list_cons.comp hW ih
      · exact Primrec.list_cons.comp hE1 ih
      · exact Primrec.list_cons.comp hE2 ih
  refine (Primrec.pair hlen (hlist (List.finRange _))).of_eq fun w => ?_
  let toRaw : Option (TriTile S Q w.length) → RawTriTile S Q
    | none => none
    | some t => some ((t.cL, t.cC, t.cR), (t.row0.map Fin.val, t.leftBT, t.bt))
  have htoRaw_inj : Function.Injective toRaw := by
    rintro (_ | t1) (_ | t2) h <;> simp only [toRaw] at h
    · rfl
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases t1 with ⟨a1, b1, c1, r1, l1, t1⟩
      rcases t2 with ⟨a2, b2, c2, r2, l2, t2⟩
      simp only at h
      obtain ⟨⟨rfl, rfl, rfl⟩, hr, rfl, rfl⟩ := h
      congr 1
      cases r1 <;> cases r2 <;> simp_all [Fin.ext_iff]
  have hraw_eq_map : rawTriTiles M w = (triAllTiles M w).map toRaw := by
    dsimp only [rawTriTiles, triAllTiles]
    rw [List.map_cons]; congr 1
    simp only [List.map_flatMap]
    refine List.flatMap_congr fun cL _ => List.flatMap_congr fun cC _ =>
      List.flatMap_congr fun cR _ => ?_
    have hfr : (List.finRange (w.length + 3)).map Fin.val = List.range (w.length + 3) :=
      List.ext_getElem (by simp) fun k _ _ => by simp
    have hr0map : (none :: (List.finRange (w.length + 3)).map some).map (Option.map Fin.val) =
        none :: (List.range (w.length + 3)).map some := by
      rw [← hfr, List.map_cons, List.map_map, List.map_map]; rfl
    rw [← hr0map, List.flatMap_map]
    refine List.flatMap_congr fun r0 _ => List.flatMap_congr fun lbt _ => ?_
    simp only [List.filterMap_cons, List.filterMap_nil]
    have hveq : ∀ bt : Bool,
        rawTriValid M w ((cL, cC, cR), (r0.map Fin.val, lbt, bt)) =
          triTileValid M w ⟨cL, cC, cR, r0, lbt, bt⟩ := fun bt => by cases r0 <;> rfl
    rw [hveq false, hveq true]
    cases triTileValid M w ⟨cL, cC, cR, r0, lbt, false⟩ <;>
      cases triTileValid M w ⟨cL, cC, cR, r0, lbt, true⟩ <;> rfl
  have hlen_eq : (rawTriTiles M w).length = (triAllTiles M w).length := by
    rw [hraw_eq_map, List.length_map]
  refine Prod.ext (by rw [finRelStructToRaw_fst]; exact hlen_eq) ?_
  rw [finRelStructToRaw_snd]
  refine List.map_congr_left fun idx _ => ?_
  have hfr : (List.finRange (triAllTiles M w).length).map Fin.val =
      List.range (rawTriTiles M w).length := by
    rw [hlen_eq]; exact List.ext_getElem (by simp) fun k _ _ => by simp
  have hgetD_toRaw : ∀ i : Fin (triAllTiles M w).length, (rawTriTiles M w).getD i.val none =
      toRaw (triAllTiles M w)[i.val] := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_eq]; exact i.isLt)]
    simp [hraw_eq_map]
  have hE1_toRaw : ∀ a b, rawTriE1 M w (toRaw a) (toRaw b) = triE1 M w a b := by
    rintro (_ | t1) (_ | t2)
    · rfl
    · rfl
    · rfl
    · simp only [toRaw, rawTriE1, triE1]; cases t1.row0 <;> cases t2.row0 <;> rfl
  have hE2_toRaw : ∀ a b, rawTriE2 M (toRaw a) (toRaw b) = triE2 M w a b := by
    rintro (_ | t1) (_ | t2)
    · rfl
    · rfl
    · rfl
    · simp only [toRaw, rawTriE2, triE2]; cases t2.row0 <;> simp
  have hmap1 : ∀ (R : TriangleSym) (hR : triangleSig.ar R = 1)
      (l : List (Fin (triAllTiles M w).length)),
      l.map (fun x => [x.val]) =
      (l.map fun i => (hR ▸ fin1Sing i : Fin (triangleSig.ar R) → Fin (triAllTiles M w).length)).map
        (fun t => (List.finRange (triangleSig.ar R)).map fun k => (t k).val) := by
    intro R hR l
    cases R <;> cases hR <;>
      (induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, ih]; rfl)
  have hmap2 : ∀ (R : TriangleSym) (hR : triangleSig.ar R = 2)
      (i : Fin (triAllTiles M w).length) (l : List (Fin (triAllTiles M w).length)),
      l.map (fun x => [i.val, x.val]) =
      (l.map fun j => (hR ▸ fin2Pair i j : Fin (triangleSig.ar R) →
        Fin (triAllTiles M w).length)).map
        (fun t => (List.finRange (triangleSig.ar R)).map fun k => (t k).val) := by
    intro R hR i l
    cases R <;> cases hR <;>
      (induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, ih]; rfl)
  cases (FinEnum.equiv (α := triangleSig.Sym)).symm idx
  · dsimp only [triStructOfOneTM]
    rw [← hfr, List.filter_map, List.map_map]
    have hfilt : (List.finRange (triAllTiles M w).length).filter
        ((fun i => decide ((rawTriTiles M w).getD i none = rawTriOrigin M w)) ∘ Fin.val) =
        (List.finRange (triAllTiles M w).length).filter
          (fun i => decide ((triAllTiles M w)[i.val] = some (triOriginTile M w))) :=
      List.filter_congr fun i _ => by
        simp only [Function.comp_apply, hgetD_toRaw]
        exact decide_eq_decide.mpr (htoRaw_inj.eq_iff (b := some (triOriginTile M w)))
    rw [hfilt]; exact hmap1 .O rfl _
  · dsimp only [triStructOfOneTM]
    rw [← hfr, List.filter_map, List.map_map]
    have hfilt : (List.finRange (triAllTiles M w).length).filter
        ((fun i => decide ((rawTriTiles M w).getD i none = none)) ∘ Fin.val) =
        (List.finRange (triAllTiles M w).length).filter
          (fun i => decide ((triAllTiles M w)[i.val] = none)) :=
      List.filter_congr fun i _ => by
        simp only [Function.comp_apply, hgetD_toRaw]
        exact decide_eq_decide.mpr (htoRaw_inj.eq_iff (b := none))
    rw [hfilt]; exact hmap1 .W rfl _
  · dsimp only [triStructOfOneTM]
    rw [← hfr, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.filter_map, List.map_map]
    have hfilt : (List.finRange (triAllTiles M w).length).filter
        ((fun j => rawTriE1 M w ((rawTriTiles M w).getD i.val none)
          ((rawTriTiles M w).getD j none)) ∘ Fin.val) =
        (List.finRange (triAllTiles M w).length).filter
          (fun j => triE1 M w (triAllTiles M w)[i.val] (triAllTiles M w)[j.val]) :=
      List.filter_congr fun j _ => by simp only [Function.comp_apply, hgetD_toRaw, hE1_toRaw]
    rw [hfilt]; exact hmap2 .E1 rfl i _
  · dsimp only [triStructOfOneTM]
    rw [← hfr, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.filter_map, List.map_map]
    have hfilt : (List.finRange (triAllTiles M w).length).filter
        ((fun j => rawTriE2 M ((rawTriTiles M w).getD i.val none)
          ((rawTriTiles M w).getD j none)) ∘ Fin.val) =
        (List.finRange (triAllTiles M w).length).filter
          (fun j => triE2 M w (triAllTiles M w)[i.val] (triAllTiles M w)[j.val]) :=
      List.filter_congr fun j _ => by simp only [Function.comp_apply, hgetD_toRaw, hE2_toRaw]
    rw [hfilt]; exact hmap2 .E2 rfl i _

/-- The universal halting-to-triangles reduction `c ↦ S_{fold(M₀'), input(encode c)}`. -/
private noncomputable def triUniversalReduction (c : Nat.Partrec.Code) : FinRelStruct triangleSig :=
  let _ := Classical.decEq (TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ')
  let _ := Classical.decEq (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))
  triStructOfOneTM (foldTM0 TM0.Universal.M₀')
    (foldInitList (TM0.Universal.input (Encodable.encode c)))

private theorem primrec_triUniversalReduction : Primrec triUniversalReduction := by
  let Γ := TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ'
  let _ := Classical.decEq Γ
  let _ := Classical.decEq (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))
  let _ : Primcodable (FoldSym Γ) :=
    Primcodable.ofEquiv _ (Fintype.equivFin (FoldSym Γ))
  have hfoldList : Primrec (foldInitList (Γ := Γ)) := by
    have hcons1 : Primrec₂ (fun (a : Γ) (rest : List Γ) =>
        (true, (default : Γ), a) :: rest.map fun b => (false, (default : Γ), b)) :=
      Primrec.list_cons.comp
        ((Primrec.dom_finite fun a : Γ => (true, (default : Γ), a)).comp Primrec.fst)
        (Primrec.list_map Primrec.snd
          ((Primrec.dom_finite fun b : Γ => (false, (default : Γ), b)).comp Primrec.snd))
    exact (Primrec.list_casesOn Primrec.id
      (Primrec.const [(true, (default : Γ), (default : Γ))])
      (hcons1.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun l => by cases l <;> rfl
  exact (primrec_triStructOfOneTM (foldTM0 TM0.Universal.M₀')).comp
    (hfoldList.comp (TM0.Universal.primrec_input.comp Primrec.encode))

private theorem triUniversalReduction_spec (c : Nat.Partrec.Code) :
    ((c.eval 0).Dom → ∃ M0 : ℕ, ∀ m : ℕ+, M0 ≤ m.val →
      HasHom (triangleStruct m) (triUniversalReduction c).toRelStruct) ∧
    (∀ m : ℕ+, 2 ≤ m.val →
      HasHom (triangleStruct m) (triUniversalReduction c).toRelStruct → (c.eval 0).Dom) := by
  let _ := Classical.decEq (TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ')
  let _ := Classical.decEq (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))
  let w := foldInitList (TM0.Universal.input (Encodable.encode c))
  have hw_tape : (fun i => w.getD i (foldTM0 TM0.Universal.M₀').blank) =
      foldInitTape (TM0.Universal.input (Encodable.encode c)) :=
    funext fun i => foldInitList_getD _ i
  have hiff : (∃ T, ((foldTM0 TM0.Universal.M₀').run
      (fun i => w.getD i (foldTM0 TM0.Universal.M₀').blank) T).state = none) ↔ (c.eval 0).Dom := by
    rw [hw_tape, foldTM0_halts_iff, TM0.Universal.eval_dom_iff, Denumerable.ofNat_encode]
  constructor
  · intro hdom
    obtain ⟨T, hT⟩ := hiff.mpr hdom
    exact ⟨2 * T + w.length + 6, fun m hm =>
      triStructOfOneTM_forward (foldTM0 TM0.Universal.M₀') w T hT m hm⟩
  · intro m hm hHom
    exact hiff.mp (triStructOfOneTM_backward (foldTM0 TM0.Universal.M₀') (by simp)
      w m hm hHom)

private theorem strictMono_pnat_gt {a : ℕ → ℕ+} (hmono : StrictMono a) (k : ℕ) :
    k < (a k : ℕ) := by
  induction k with
  | zero => exact (a 0).pos
  | succ k ih =>
    have hlt : a k < a (k + 1) := hmono (Nat.lt_succ_self k)
    change (a k : ℕ) < (a (k + 1) : ℕ) at hlt
    omega

private theorem not_computablePred_of_triUniversal
    (P : FinRelStruct triangleSig → Prop)
    (hspec : ∀ c : Nat.Partrec.Code,
      (c.eval 0).Dom ↔ P (triUniversalReduction c)) :
    ¬ ComputablePred P := by
  intro hDec
  apply ComputablePred.halting_problem 0
  exact ComputablePred.computable_of_manyOneReducible
    ⟨triUniversalReduction, primrec_triUniversalReduction.to_comp, hspec⟩ hDec

/-- **Proposition `prop:triangles_undecidability` (1)** (`main.tex:1357-1360`):
For every strictly increasing sequence `(a_n)` of positive integers with `a_n ≥ 2` (so each
triangle `∇_{a_n}` is nonempty and contains the origin), `Hom({∇_{a_n} | n}, ·)` is undecidable. -/
theorem not_computablePred_triangles_hom (a : ℕ → ℕ+) (hmono : StrictMono a)
    (hge : ∀ n, 2 ≤ (a n : ℕ)) :
    ¬ ComputablePred (fun T : FinRelStruct triangleSig =>
      T ∈ HomFamily (fun n => triangleStruct (a n))) :=
  not_computablePred_of_triUniversal _ fun c => by
    obtain ⟨hfwd, hbwd⟩ := triUniversalReduction_spec c
    exact ⟨fun hdom => let ⟨M0, hM0⟩ := hfwd hdom
        ⟨M0, hM0 (a M0) (le_of_lt (strictMono_pnat_gt hmono M0))⟩,
      fun ⟨n, hHom⟩ => hbwd (a n) (hge n) hHom⟩

/-- **Proposition `prop:triangles_undecidability` (2)** (`main.tex:1357-1360`):
For every strictly increasing sequence `(a_n)` of positive integers, `Hom_eg({∇_{a_n} | n}, ·)` is
undecidable. -/
theorem not_computablePred_triangles_homEg (a : ℕ → ℕ+) (hmono : StrictMono a) :
    ¬ ComputablePred (fun T : FinRelStruct triangleSig =>
      T ∈ HomEg (fun n => triangleStruct (a n))) :=
  not_computablePred_of_triUniversal _ fun c => by
    obtain ⟨hfwd, hbwd⟩ := triUniversalReduction_spec c
    exact ⟨fun hdom => let ⟨M0, hM0⟩ := hfwd hdom
        ⟨M0, fun n hn => hM0 (a n) (by have := strictMono_pnat_gt hmono n; omega)⟩,
      fun ⟨N, hN⟩ => hbwd (a (N + 1)) (by have := strictMono_pnat_gt hmono (N + 1); omega)
        (hN (N + 1) (Nat.le_succ N))⟩

/-- **Proposition `prop:triangles_undecidability` (3)** (`main.tex:1357-1360`):
For every strictly increasing sequence `(a_n)` of positive integers, `Hom_io({∇_{a_n} | n}, ·)` is
undecidable. -/
theorem not_computablePred_triangles_homIo (a : ℕ → ℕ+) (hmono : StrictMono a) :
    ¬ ComputablePred (fun T : FinRelStruct triangleSig =>
      T ∈ HomIo (fun n => triangleStruct (a n))) :=
  not_computablePred_of_triUniversal _ fun c => by
    obtain ⟨hfwd, hbwd⟩ := triUniversalReduction_spec c
    exact ⟨fun hdom N => let ⟨M0, hM0⟩ := hfwd hdom
        ⟨max N M0, le_max_left _ _,
          hM0 (a (max N M0)) (by have := strictMono_pnat_gt hmono (max N M0); omega)⟩,
      fun hIo => let ⟨n, _, hHom⟩ := hIo 1
        hbwd (a n) (by have := strictMono_pnat_gt hmono n; omega) hHom⟩

end TrianglesUndecidability

end Papers.arxiv_2504_04639
