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

public import Papers.arxiv_2504_04639.SourcesHardnessTM
public import Papers.arxiv_2504_04639.PatternBuilder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# TFNP₁-Hardness of the 2D Grid (`prop:grid` (1))

This module proves **Proposition `prop:grid` (1)** (`tfnp1Hard_sPCSP_grid`, `main.tex:522`) of
Larrauri (`arXiv:2504.04639`), reducing the unary Turing-machine search family `{R_M^1}` of
`SourcesHardnessTM` to `{sPCSP(Γ, T)}` via finite 2D grid tiling structures.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

section HardnessGrid

/-! ### Shared Polynomial-Time Lookup and Tuple Helpers -/

private def lookupTileTrans (M : BinNTM) (tbl : List (List Bool × M.Trans))
    (u : List Bool) : M.Trans :=
  match tbl with
  | [] => (M.q0, none, M.q0, none, .R)
  | (k, v) :: rest => if u = k then v else lookupTileTrans M rest u

private theorem lookupTileTrans_mem (M : BinNTM) {tbl : List (List Bool × M.Trans)}
    (hnodup : ∀ p₁ ∈ tbl, ∀ p₂ ∈ tbl, p₁.1 = p₂.1 → p₁.2 = p₂.2)
    {k : List Bool} {v : M.Trans} (hkv : (k, v) ∈ tbl) :
    lookupTileTrans M tbl k = v := by
  induction tbl with
  | nil => cases hkv
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    simp only [lookupTileTrans]
    by_cases heq : k = k₀
    · subst heq
      simp only [↓reduceIte]
      exact hnodup (k, v₀) List.mem_cons_self (k, v) hkv rfl
    · simp only [heq, ↓reduceIte]
      rcases List.mem_cons.mp hkv with h | h
      · exact (heq (congrArg Prod.fst h)).elim
      · exact ih (fun p₁ h₁ p₂ h₂ =>
          hnodup p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)) h

private theorem computableInPolyTime_lookupTileTrans (M : BinNTM)
    (tbl : List (List Bool × M.Trans)) :
    ComputableInPolyTime (lookupTileTrans M tbl) encBits M.encTrans := by
  induction tbl with
  | nil => exact ComputableInPolyTime.const _
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    have heq : ComputableInPolyTime (fun u : List Bool => decide (u = k₀)) encBits encBool := by
      fun_prop
    exact (ComputableInPolyTime.ite' heq (ComputableInPolyTime.const v₀) ih).of_enc_eq fun u =>
      congrArg M.encTrans <| by by_cases h : u = k₀ <;> simp [lookupTileTrans, h]

private theorem poly_pairNatList {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => [f x, g x]) enc (encList encNat) :=
  ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hg)
      (ComputableInPolyTime.const []))

/-! ### 2D Grid Tiling for `prop:grid` (1) -/

private structure GridTile (M : BinNTM) where
  row0 : Bool
  col0 : Bool
  sym : Option Bool
  headCur : Option M.Q
  headLeft : Option M.Q
  headRight : Option M.Q
  trans : M.Trans
  deriving DecidableEq

private def gridTileEquiv (M : BinNTM) :
    GridTile M ≃
      Bool × Bool × Option Bool × Option M.Q × Option M.Q × Option M.Q × M.Trans where
  toFun t := (t.row0, t.col0, t.sym, t.headCur, t.headLeft, t.headRight, t.trans)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _⟩; rfl

private noncomputable local instance instFintypeGridTile (M : BinNTM) : Fintype (GridTile M) :=
  Fintype.ofEquiv _ (gridTileEquiv M).symm

private def gridTileNextHead (M : BinNTM) (t : GridTile M) : Option M.Q :=
  let (_, _, q', _, d) := t.trans
  match d with
  | .R => if t.headLeft.isSome then some q' else none
  | .L =>
    if t.col0 then
      if t.headCur.isSome || t.headRight.isSome then some q' else none
    else
      if t.headRight.isSome then some q' else none

private def gridTileNextSym (M : BinNTM) (t : GridTile M) : Option Bool :=
  let (_, _, _, a', _) := t.trans
  match t.headCur with
  | some _ => a'
  | none => t.sym

private def gridTileOk (M : BinNTM) (t : GridTile M) : Prop :=
  t.trans.2.2 ∈ M.trans t.trans.1 t.trans.2.1 ∧
  (∀ q, t.headCur = some q → q = t.trans.1 ∧ t.sym = t.trans.2.1) ∧
  (t.col0 = true → t.headLeft = none)

private def gridTileO (M : BinNTM) (t : GridTile M) : Prop :=
  gridTileOk M t ∧ t.row0 = true ∧ t.col0 = true ∧ t.sym = none ∧
  t.headCur = some M.q0 ∧ t.headLeft = none

private def gridTileE1 (M : BinNTM) (t t' : GridTile M) : Prop :=
  gridTileOk M t ∧ gridTileOk M t' ∧
  t'.row0 = t.row0 ∧ t'.col0 = false ∧ t'.trans = t.trans ∧
  t'.headLeft = t.headCur ∧ t.headRight = t'.headCur ∧
  (t.row0 = true → t'.sym = none ∧ t'.headCur = none)

private def gridTileE2 (M : BinNTM) (t t' : GridTile M) : Prop :=
  gridTileOk M t ∧ gridTileOk M t' ∧
  t'.row0 = false ∧ t'.col0 = t.col0 ∧
  t'.sym = gridTileNextSym M t ∧ t'.headCur = gridTileNextHead M t

private noncomputable def gridTileStruct (M : BinNTM) : FinRelStruct gridSig := by
  classical
  let e : GridTile M ≃ Fin (Fintype.card (GridTile M)) := Fintype.equivFin (GridTile M)
  exact
    { size := Fintype.card (GridTile M)
      rels
        | .O => (Finset.univ.filter fun i => gridTileO M (e.symm i)).toList.map fun i _ => i
        | .E1 => (Finset.univ.filter fun p : Fin _ × Fin _ =>
            gridTileE1 M (e.symm p.1) (e.symm p.2)).toList.map fun p k =>
              if k.val = 0 then p.1 else p.2
        | .E2 => (Finset.univ.filter fun p : Fin _ × Fin _ =>
            gridTileE2 M (e.symm p.1) (e.symm p.2)).toList.map fun p k =>
              if k.val = 0 then p.1 else p.2 }

private theorem gridTileStruct_rel_O (M : BinNTM)
    (t : Fin (gridSig.ar GridSym.O) → Fin (gridTileStruct M).size) :
    t ∈ (gridTileStruct M).rels GridSym.O ↔
      gridTileO M ((Fintype.equivFin (GridTile M)).symm (t 0)) := by
  classical
  constructor
  · intro ht
    obtain ⟨i, hi, hEq⟩ := List.mem_map.mp ht
    have h0 : t 0 = i := by rw [← hEq]
    rw [h0]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  · intro ht
    exact List.mem_map.mpr
      ⟨t 0, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩),
        funext fun k => by fin_cases k; rfl⟩

private theorem gridTileStruct_rel_E1 (M : BinNTM)
    (t : Fin (gridSig.ar GridSym.E1) → Fin (gridTileStruct M).size) :
    t ∈ (gridTileStruct M).rels GridSym.E1 ↔
      gridTileE1 M ((Fintype.equivFin (GridTile M)).symm (t 0))
        ((Fintype.equivFin (GridTile M)).symm (t 1)) := by
  classical
  constructor
  · intro ht
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp ht
    have h0 : t 0 = a := by rw [← hEq]; rfl
    have h1 : t 1 = b := by rw [← hEq]; rfl
    rw [h0, h1]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hab)).2
  · intro ht
    exact List.mem_map.mpr
      ⟨(t 0, t 1), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩),
        funext fun k => by fin_cases k <;> rfl⟩

private theorem gridTileStruct_rel_E2 (M : BinNTM)
    (t : Fin (gridSig.ar GridSym.E2) → Fin (gridTileStruct M).size) :
    t ∈ (gridTileStruct M).rels GridSym.E2 ↔
      gridTileE2 M ((Fintype.equivFin (GridTile M)).symm (t 0))
        ((Fintype.equivFin (GridTile M)).symm (t 1)) := by
  classical
  constructor
  · intro ht
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp ht
    have h0 : t 0 = a := by rw [← hEq]; rfl
    have h1 : t 1 = b := by rw [← hEq]; rfl
    rw [h0, h1]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hab)).2
  · intro ht
    exact List.mem_map.mpr
      ⟨(t 0, t 1), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩),
        funext fun k => by fin_cases k <;> rfl⟩

private theorem hasHom_grid_gridTileStruct {M : BinNTM} (hInf : M.HasInfiniteRunEmpty) :
    HasHom gridStruct (gridTileStruct M).toRelStruct := by
  let e := Fintype.equivFin (GridTile M)
  obtain ⟨δ, hδ⟩ := hInf
  let cfg (t : ℕ) : NTMCfg M := M.execCfg (M.initCfg []) ((List.range t).map δ)
  have hstepSpec : ∀ t,
      (δ t).1 = (cfg t).state ∧ (δ t).2.1 = (cfg t).tape (cfg t).head ∧
      (δ t).2.2 ∈ M.trans (δ t).1 (δ t).2.1 ∧
      cfg (t + 1) = M.stepCfg (cfg t) (δ t).2.2.1 (δ t).2.2.2.1 (δ t).2.2.2.2 := by
    intro t
    have h1 := hδ (t + 1)
    rw [List.range_succ, List.map_append, List.map_singleton, BinNTM.validRun_append] at h1
    rcases htr : δ t with ⟨q, a, q', a', d⟩
    have hstep := h1.2
    rw [htr] at hstep
    obtain ⟨hq, ha, hmem, _⟩ := hstep
    refine ⟨hq, ha, hmem, ?_⟩
    dsimp only [cfg]
    rw [List.range_succ, List.map_append, List.map_singleton, BinNTM.execCfg_append, htr]
    rfl
  let tileOf (i t : ℕ) : GridTile M :=
    { row0 := decide (t = 0)
      col0 := decide (i = 0)
      sym := (cfg t).tape i
      headCur := if i = (cfg t).head then some (cfg t).state else none
      headLeft := if 0 < i ∧ i - 1 = (cfg t).head then some (cfg t).state else none
      headRight := if i + 1 = (cfg t).head then some (cfg t).state else none
      trans := δ t }
  have hok : ∀ i t, gridTileOk M (tileOf i t) := by
    intro i t
    obtain ⟨hq, ha, hmem, _⟩ := hstepSpec t
    refine ⟨hmem, fun q hcur => ?_, fun hc0 => ?_⟩
    · dsimp only [tileOf] at hcur ⊢
      split_ifs at hcur with hi
      · injection hcur with hq'; subst hq' hi; exact ⟨hq.symm, ha.symm⟩
    · dsimp only [tileOf] at hc0 ⊢
      have hi0 : i = 0 := of_decide_eq_true hc0
      subst hi0; simp
  refine ⟨⟨fun p => e (tileOf (p.fst.val - 1) (p.snd.val - 1)), fun R t ht => ?_⟩⟩
  cases R with
  | O =>
    refine (gridTileStruct_rel_O M _).mpr ?_
    have hp : t 0 = ⟨1, 1⟩ := ht
    change gridTileO M (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1))))
    rw [e.symm_apply_apply, hp]
    refine ⟨hok 0 0, rfl, rfl, rfl, ?_, rfl⟩
    change (if 0 = 0 then some M.q0 else none) = some M.q0; simp
  | E1 =>
    refine (gridTileStruct_rel_E1 M _).mpr ?_
    have hE : t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩ := ht
    change gridTileE1 M
      (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1))))
      (e.symm (e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1))))
    rw [e.symm_apply_apply, e.symm_apply_apply, hE]
    set i := (t 0).fst.val - 1
    set s := (t 0).snd.val - 1
    have h1 : ((t 0).fst + 1).val - 1 = i + 1 := by
      have := (t 0).fst.pos; change (t 0).fst.val + 1 - 1 = _; omega
    rw [h1]
    clear_value i s
    refine ⟨hok i s, hok (i + 1) s, rfl, by simp [tileOf], rfl, ?_, rfl, fun hr0 => ?_⟩
    · dsimp only [tileOf]; simp
    · have hs0 : s = 0 := of_decide_eq_true hr0
      subst hs0
      change ntmInitTape [] (i + 1) = none ∧ (if i + 1 = 0 then some M.q0 else none) = none
      simp
  | E2 =>
    refine (gridTileStruct_rel_E2 M _).mpr ?_
    have hE : t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩ := ht
    change gridTileE2 M
      (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1))))
      (e.symm (e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1))))
    rw [e.symm_apply_apply, e.symm_apply_apply, hE]
    set i := (t 0).fst.val - 1
    set s := (t 0).snd.val - 1
    have h2 : ((t 0).snd + 1).val - 1 = s + 1 := by
      have := (t 0).snd.pos; change (t 0).snd.val + 1 - 1 = _; omega
    rw [h2]
    clear_value i s
    obtain ⟨_, _, _, hcfg⟩ := hstepSpec s
    rcases htr : δ s with ⟨q, a, q', a', d⟩
    rw [htr] at hcfg
    refine ⟨hok i s, hok i (s + 1), by simp [tileOf], rfl, ?_, ?_⟩
    · dsimp only [tileOf, gridTileNextSym]
      rw [hcfg, htr]
      simp only [BinNTM.stepCfg_tape]
      split_ifs <;> rfl
    · dsimp only [tileOf, gridTileNextHead]
      rw [hcfg, htr]
      simp only [BinNTM.stepCfg_head, BinNTM.stepCfg_state]
      cases d with
      | R =>
        rw [NTMDir.apply_R]
        by_cases h : i = (cfg s).head + 1
        · subst h; simp
        · by_cases h0 : 0 < i ∧ i - 1 = (cfg s).head
          · omega
          · simp [h, h0]
      | L =>
        rw [NTMDir.apply_L]
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hc : (cfg s).head = 0 ∨ (cfg s).head = 1
          · rcases hc with hc | hc <;> simp [hc]
          · have hne0 : (0 : ℕ) ≠ (cfg s).head := by omega
            have hne1 : (1 : ℕ) ≠ (cfg s).head := by omega
            have hneP : (0 : ℕ) ≠ (cfg s).head - 1 := by omega
            simp [hne0, hne1, hneP]
        · have hiff : i = (cfg s).head - 1 ↔ i + 1 = (cfg s).head := by omega
          by_cases h : i + 1 = (cfg s).head
          · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte, h, Option.isSome_some]
            change (if i = (cfg s).head.pred then some q' else none) = some q'
            simp [Nat.pred_eq_sub_one, hiff.mpr h]
          · have hn : ¬ i = (cfg s).head - 1 := fun hc => h (hiff.mp hc)
            simp [hi0, h, hn]

private def gridInstW (n : ℕ) : ℕ := 2 * n + 2

private def gridInst (n : ℕ) : FinRelStruct gridSig where
  size := (n + 1) * gridInstW n
  rels
    | .O => [fun _ => ⟨0, by dsimp only [gridInstW]; nlinarith⟩]
    | .E1 =>
      (List.range (n + 1)).attach.flatMap fun ⟨t, ht⟩ =>
        (List.range (gridInstW n - 1)).attach.map fun ⟨i, hi⟩ =>
          fun k : Fin (gridSig.ar GridSym.E1) =>
            if k.val = 0 then
              ⟨t * gridInstW n + i, by
                have ht' : t + 1 ≤ n + 1 := List.mem_range.mp ht
                have hi' : i + 1 < gridInstW n := by
                  have := List.mem_range.mp hi; dsimp only [gridInstW] at this ⊢; omega
                have hm : (t + 1) * gridInstW n ≤ (n + 1) * gridInstW n :=
                  Nat.mul_le_mul_right _ ht'
                rw [Nat.succ_mul] at hm; omega⟩
            else
              ⟨t * gridInstW n + (i + 1), by
                have ht' : t + 1 ≤ n + 1 := List.mem_range.mp ht
                have hi' : i + 1 < gridInstW n := by
                  have := List.mem_range.mp hi; dsimp only [gridInstW] at this ⊢; omega
                have hm : (t + 1) * gridInstW n ≤ (n + 1) * gridInstW n :=
                  Nat.mul_le_mul_right _ ht'
                rw [Nat.succ_mul] at hm; omega⟩
    | .E2 =>
      (List.range n).attach.flatMap fun ⟨t, ht⟩ =>
        (List.range (gridInstW n)).attach.map fun ⟨i, hi⟩ =>
          fun k : Fin (gridSig.ar GridSym.E2) =>
            if k.val = 0 then
              ⟨t * gridInstW n + i, by
                have ht' : t + 1 ≤ n + 1 := by have := List.mem_range.mp ht; omega
                have hi' : i < gridInstW n := List.mem_range.mp hi
                have hm : (t + 1) * gridInstW n ≤ (n + 1) * gridInstW n :=
                  Nat.mul_le_mul_right _ ht'
                rw [Nat.succ_mul] at hm; omega⟩
            else
              ⟨(t + 1) * gridInstW n + i, by
                have ht' : t + 2 ≤ n + 1 := by have := List.mem_range.mp ht; omega
                have hi' : i < gridInstW n := List.mem_range.mp hi
                have hm : (t + 2) * gridInstW n ≤ (n + 1) * gridInstW n :=
                  Nat.mul_le_mul_right _ ht'
                rw [Nat.succ_mul] at hm; omega⟩

private theorem gridInst_hasHom (n : ℕ) : HasHom (gridInst n).toRelStruct gridStruct := by
  let W := gridInstW n
  have hWpos : 0 < W := by dsimp only [W, gridInstW]; omega
  refine ⟨⟨fun v => ⟨⟨v.val % W + 1, Nat.succ_pos _⟩, ⟨v.val / W + 1, Nat.succ_pos _⟩⟩,
    fun R tup htup => ?_⟩⟩
  cases R with
  | O =>
    have hEq : tup = fun _ => ⟨0, by change 0 < (n + 1) * (2 * n + 2); nlinarith⟩ :=
      List.mem_singleton.mp htup
    subst hEq
    change GridPt.mk ⟨0 % W + 1, _⟩ ⟨0 / W + 1, _⟩ = ⟨1, 1⟩
    ext <;> exact PNat.eq (by simp)
  | E1 =>
    obtain ⟨⟨t, ht⟩, _, hmem⟩ := List.mem_flatMap.mp htup
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hmem
    have hi' : i < W - 1 := List.mem_range.mp hi
    have h0m : (t * W + i) % W = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h0d : (t * W + i) / W = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt (by omega), add_zero]
    have h1m : (t * W + (i + 1)) % W = i + 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h1d : (t * W + (i + 1)) / W = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt (by omega), add_zero]
    change GridPt.mk ⟨(t * W + (i + 1)) % W + 1, _⟩ ⟨(t * W + (i + 1)) / W + 1, _⟩ =
      ⟨⟨(t * W + i) % W + 1, _⟩ + 1, ⟨(t * W + i) / W + 1, _⟩⟩
    ext
    · exact PNat.eq (by change (t * W + (i + 1)) % W + 1 = (t * W + i) % W + 1 + 1; omega)
    · exact PNat.eq (by change (t * W + (i + 1)) / W + 1 = (t * W + i) / W + 1; omega)
  | E2 =>
    obtain ⟨⟨t, ht⟩, _, hmem⟩ := List.mem_flatMap.mp htup
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hmem
    have hi' : i < W := List.mem_range.mp hi
    have h0m : (t * W + i) % W = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    have h0d : (t * W + i) / W = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hi', add_zero]
    have h1m : ((t + 1) * W + i) % W = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    have h1d : ((t + 1) * W + i) / W = t + 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hi', add_zero]
    change GridPt.mk ⟨((t + 1) * W + i) % W + 1, _⟩ ⟨((t + 1) * W + i) / W + 1, _⟩ =
      ⟨⟨(t * W + i) % W + 1, _⟩, ⟨(t * W + i) / W + 1, _⟩ + 1⟩
    ext
    · exact PNat.eq (by change ((t + 1) * W + i) % W + 1 = (t * W + i) % W + 1; omega)
    · exact PNat.eq (by change ((t + 1) * W + i) / W + 1 = (t * W + i) / W + 1 + 1; omega)

private theorem computableInPolyTime_gridInst :
    ComputableInPolyTime gridInst encUnary (encFinRelStruct gridSig) := by
  let relRaw (n : ℕ) : GridSym → List (List ℕ)
    | .O => [[0]]
    | .E1 => (List.range (n + 1)).flatMap fun t =>
        (List.range (gridInstW n - 1)).map fun i =>
          [t * gridInstW n + i, t * gridInstW n + (i + 1)]
    | .E2 => (List.range n).flatMap fun t =>
        (List.range (gridInstW n)).map fun i =>
          [t * gridInstW n + i, (t + 1) * gridInstW n + i]
  let rawFn (n : ℕ) : ℕ × List (List (List ℕ)) :=
    ((n + 1) * gridInstW n,
      (List.finRange (FinEnum.card gridSig.Sym)).map fun idx =>
        relRaw n ((FinEnum.equiv (α := gridSig.Sym)).symm idx))
  have hfm : ∀ {α β : Type} (l : List α) (f : {x // x ∈ l} → List β) (g : α → List β),
      (∀ x hx, f ⟨x, hx⟩ = g x) → l.attach.flatMap f = l.flatMap g := by
    intro α β l f g hfg
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      rw [hfg a List.mem_cons_self]
      congr 1
      exact ih (fun ⟨x, hx⟩ => f ⟨x, List.mem_cons_of_mem a hx⟩)
        (fun x hx => hfg x (List.mem_cons_of_mem a hx))
  have hrawEq : ∀ n, finRelStructToRaw (gridInst n) = rawFn n := by
    intro n
    apply Prod.ext (finRelStructToRaw_fst _)
    rw [finRelStructToRaw_snd]
    dsimp only [rawFn]
    refine List.map_congr_left fun idx _ => ?_
    have h2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
    cases (FinEnum.equiv (α := gridSig.Sym)).symm idx with
    | O => simp [gridInst, relRaw, List.finRange]
    | E1 =>
      simp only [gridInst, gridSig_ar_E1, relRaw, List.map_flatMap, List.map_map]
      refine hfm _ _ _ fun t _ => ?_
      rw [← List.attach_map_val (l := List.range (gridInstW n - 1)) (f := fun i =>
        [t * gridInstW n + i, t * gridInstW n + (i + 1)])]
      exact List.map_congr_left fun ⟨i, _⟩ _ => by simp [h2]
    | E2 =>
      simp only [gridInst, gridSig_ar_E2, relRaw, List.map_flatMap, List.map_map]
      refine hfm _ _ _ fun t _ => ?_
      rw [← List.attach_map_val (l := List.range (gridInstW n)) (f := fun i =>
        [t * gridInstW n + i, (t + 1) * gridInstW n + i])]
      exact List.map_congr_left fun ⟨i, _⟩ _ => by simp [h2]
  have hrawPoly : ComputableInPolyTime rawFn encUnary
      (encPair encUnary (encList (encList (encList encNat)))) := by
    have hsize : ComputableInPolyTime (fun n => (n + 1) * gridInstW n) encUnary encUnary := by
      unfold gridInstW; fun_prop
    have hE1 : ComputableInPolyTime (fun n => relRaw n .E1)
        encUnary (encList (encList encNat)) := by
      have hr1 : ComputableInPolyTime (fun n => List.range (n + 1))
          encUnary (encList encUnary) := by
        fun_prop
      refine ComputableInPolyTime.flatMapWithInput hr1 ?_
      have hr2 : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (gridInstW p.1 - 1))
          (encPair encUnary encUnary) (encList encUnary) := by
        unfold gridInstW; fun_prop
      refine ComputableInPolyTime.mapWithInput hr2 ?_
      refine poly_pairNatList ?_ ?_ <;> (unfold gridInstW; fun_prop)
    have hE2 : ComputableInPolyTime (fun n => relRaw n .E2)
        encUnary (encList (encList encNat)) := by
      have hr1 : ComputableInPolyTime (fun n => List.range n) encUnary (encList encUnary) := by
        fun_prop
      refine ComputableInPolyTime.flatMapWithInput hr1 ?_
      have hr2 : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (gridInstW p.1))
          (encPair encUnary encUnary) (encList encUnary) := by
        unfold gridInstW; fun_prop
      refine ComputableInPolyTime.mapWithInput hr2 ?_
      refine poly_pairNatList ?_ ?_ <;> (unfold gridInstW; fun_prop)
    have hlist : ∀ l : List (Fin (FinEnum.card gridSig.Sym)),
        ComputableInPolyTime (fun n => l.map fun idx =>
          relRaw n ((FinEnum.equiv (α := gridSig.Sym)).symm idx))
          encUnary (encList (encList (encList encNat))) := by
      intro l
      induction l with
      | nil => exact ComputableInPolyTime.const []
      | cons idx tl ih =>
        cases hsym : (FinEnum.equiv (α := gridSig.Sym)).symm idx <;>
          simp only [List.map_cons, hsym]
        · exact ComputableInPolyTime.cons' (ComputableInPolyTime.const [[0]]) ih
        · exact ComputableInPolyTime.cons' hE1 ih
        · exact ComputableInPolyTime.cons' hE2 ih
    exact hsize.prod (hlist _)
  exact hrawPoly.of_enc_eq fun n => by
    rw [encFinRelStruct_apply, hrawEq n]

private theorem gridInst_extract_validRun (M : BinNTM) (n : ℕ)
    (H : RelHom (gridInst n).toRelStruct (gridTileStruct M).toRelStruct) :
    let e := Fintype.equivFin (GridTile M)
    let deltas : List M.Trans := (List.range n).map fun t =>
      if h : t * gridInstW n < (gridInst n).size then
        (e.symm (H.toFun ⟨t * gridInstW n, h⟩)).trans
      else (M.q0, none, M.q0, none, .R)
    deltas.length = n ∧ M.ValidRun [] deltas := by
  let e := Fintype.equivFin (GridTile M)
  let W := gridInstW n
  let tile (t i : ℕ) (ht : t ≤ n) (hi : i < W) : GridTile M :=
    e.symm (H.toFun ⟨t * W + i, by change _ < (n + 1) * W; nlinarith⟩)
  let deltas : List M.Trans := (List.range n).map fun t =>
    if h : t * W < (gridInst n).size then
      (e.symm (H.toFun ⟨t * W, h⟩)).trans
    else (M.q0, none, M.q0, none, .R)
  have hO : gridTileO M (tile 0 0 (Nat.zero_le n) (by dsimp only [W, gridInstW]; omega)) := by
    have hmem : (fun _ : Fin (gridSig.ar GridSym.O) =>
        ⟨0, by dsimp only [gridInst, gridInstW]; nlinarith⟩)
        ∈ (gridInst n).toRelStruct.Rel GridSym.O := List.mem_singleton_self _
    have hH := (gridTileStruct_rel_O M _).mp (H.map_rel GridSym.O _ hmem)
    simpa only [tile, e, Nat.zero_mul, Nat.add_zero] using
      (show gridTileO M (e.symm (H.toFun ⟨0, by
        change 0 < (n + 1) * W; dsimp only [W, gridInstW]; nlinarith⟩)) from hH)
  have hE1 : ∀ t (ht : t ≤ n) i (hi : i + 1 < W),
      gridTileE1 M (tile t i ht (by omega)) (tile t (i + 1) ht hi) := by
    intro t ht i hi
    have hmem : (fun k : Fin (gridSig.ar GridSym.E1) =>
        if k.val = 0 then
          (⟨t * W + i, by change _ < (n + 1) * W; nlinarith⟩ : Fin (gridInst n).size)
        else ⟨t * W + (i + 1), by change _ < (n + 1) * W; nlinarith⟩) ∈
        (gridInst n).toRelStruct.Rel GridSym.E1 :=
      List.mem_flatMap.mpr ⟨⟨t, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨⟨i, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, rfl⟩⟩
    exact (gridTileStruct_rel_E1 M _).mp (H.map_rel GridSym.E1 _ hmem)
  have hE2 : ∀ t (ht : t < n) i (hi : i < W),
      gridTileE2 M (tile t i (by omega) hi) (tile (t + 1) i (by omega) hi) := by
    intro t ht i hi
    have hmem : (fun k : Fin (gridSig.ar GridSym.E2) =>
        if k.val = 0 then
          (⟨t * W + i, by change _ < (n + 1) * W; nlinarith⟩ : Fin (gridInst n).size)
        else ⟨(t + 1) * W + i, by change _ < (n + 1) * W; nlinarith⟩) ∈
        (gridInst n).toRelStruct.Rel GridSym.E2 :=
      List.mem_flatMap.mpr ⟨⟨t, List.mem_range.mpr ht⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨⟨i, List.mem_range.mpr hi⟩, List.mem_attach _ _, rfl⟩⟩
    exact (gridTileStruct_rel_E2 M _).mp (H.map_rel GridSym.E2 _ hmem)
  have htransRow : ∀ t (ht : t ≤ n) i (hi : i < W),
      (tile t i ht hi).trans = (tile t 0 ht (by dsimp only [W, gridInstW]; omega)).trans := by
    intro t ht i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have he := hE1 t ht i hi
      exact he.2.2.2.2.1.trans (ih (by omega))
  have hinv : ∀ t (ht : t ≤ n),
      M.ValidRun [] (deltas.take t) ∧
      (M.execCfg (M.initCfg []) (deltas.take t)).head ≤ t ∧
      ∀ i (hi : i < W - t),
        let τ := tile t i ht (by omega)
        let c := M.execCfg (M.initCfg []) (deltas.take t)
        τ.row0 = decide (t = 0) ∧ τ.col0 = decide (i = 0) ∧
        τ.sym = c.tape i ∧
        τ.headCur = if i = c.head then some c.state else none := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨trivial, le_rfl, fun i hi => ?_⟩
      induction i with
      | zero =>
        refine ⟨hO.2.1, hO.2.2.1, hO.2.2.2.1, ?_⟩
        simpa using hO.2.2.2.2.1
      | succ i ih =>
        have ih' := ih (by omega)
        have he := hE1 0 (Nat.zero_le n) i (by omega)
        have hr0 : (tile 0 i (Nat.zero_le n) (by omega)).row0 = true := ih'.1
        have hzero := he.2.2.2.2.2.2.2 hr0
        refine ⟨he.2.2.1.trans hr0, he.2.2.2.1, hzero.1, ?_⟩
        simpa using hzero.2
    | succ t ih =>
      intro ht
      obtain ⟨hvalT, hheadT, hrowT⟩ := ih (by omega)
      set c := M.execCfg (M.initCfg []) (deltas.take t)
      have hheadLt : c.head < W - t := by dsimp only [W, gridInstW]; omega
      have hheadLt1 : c.head + 1 < W := by dsimp only [W, gridInstW]; omega
      have hrowH := hrowT c.head hheadLt
      have hokH : gridTileOk M (tile t c.head (by omega) (by omega)) :=
        (hE1 t (by omega) c.head hheadLt1).1
      have hcurH : (tile t c.head (by omega) (by omega)).headCur = some c.state := by
        simpa using hrowH.2.2.2
      have htrEq : (tile t c.head (by omega) (by omega)).trans =
          deltas[t]'(by simp [deltas]; omega) := by
        rw [htransRow t (by omega) c.head (by omega)]
        simp only [deltas, List.getElem_map, List.getElem_range]
        have hlt : t * W < (gridInst n).size := by
          change _ < (n + 1) * W; dsimp only [W, gridInstW]; nlinarith
        simp only [hlt, ↓reduceDIte]
        rfl
      obtain ⟨hqEq, haEq⟩ := hokH.2.1 c.state hcurH
      have hmemTr := hokH.1
      rw [htrEq] at hqEq haEq hmemTr
      have htakeSucc : deltas.take (t + 1) =
          deltas.take t ++ [deltas[t]'(by simp [deltas]; omega)] :=
        List.take_succ_eq_append_getElem (by simp [deltas]; omega)
      rcases htr : deltas[t]'(by simp [deltas]; omega) with ⟨q, a, q', a', d⟩
      rw [htr] at hqEq haEq hmemTr htakeSucc htrEq
      have hvalS : M.ValidRun [] (deltas.take (t + 1)) := by
        rw [htakeSucc, BinNTM.validRun_append]
        exact ⟨hvalT, hqEq.symm, haEq.symm.trans hrowH.2.2.1, hmemTr, trivial⟩
      have hexecS : M.execCfg (M.initCfg []) (deltas.take (t + 1)) = M.stepCfg c q' a' d := by
        rw [htakeSucc, BinNTM.execCfg_append]; rfl
      have hheadS : (M.execCfg (M.initCfg []) (deltas.take (t + 1))).head ≤ t + 1 := by
        rw [hexecS]; cases d <;> simp <;> omega
      refine ⟨hvalS, hheadS, fun i hi => ?_⟩
      have he2 := hE2 t (by omega) i (by omega)
      have hrowI := hrowT i (by omega)
      have hrowI1 := hrowT (i + 1) (by omega)
      have he1R := hE1 t (by omega) i (by omega)
      have htransI : (tile t i (by omega) (by omega)).trans = (q, a, q', a', d) := by
        rw [htransRow t (by omega) i (by omega), ← htransRow t (by omega) c.head (by omega), htrEq]
      have hheadR : (tile t i (by omega) (by omega)).headRight =
          if i + 1 = c.head then some c.state else none :=
        he1R.2.2.2.2.2.2.1.trans hrowI1.2.2.2
      have hheadL : (tile t i (by omega) (by omega)).headLeft =
          if 0 < i ∧ i - 1 = c.head then some c.state else none := by
        cases i with
        | zero =>
          simp only [lt_self_iff_false, false_and, ↓reduceIte]
          exact he2.1.2.2 hrowI.2.1
        | succ k =>
          have he1L := hE1 t (by omega) k (by omega)
          have hrowK := hrowT k (by omega)
          simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and]
          exact he1L.2.2.2.2.2.1.trans hrowK.2.2.2
      refine ⟨he2.2.2.1, he2.2.2.2.1.trans hrowI.2.1, ?_, ?_⟩
      · rw [hexecS, he2.2.2.2.2.1]
        simp only [gridTileNextSym, htransI, hrowI.2.2.2, hrowI.2.2.1, BinNTM.stepCfg_tape]
        split_ifs <;> rfl
      · rw [hexecS, he2.2.2.2.2.2]
        simp only [gridTileNextHead, htransI, hrowI.2.1, hrowI.2.2.2, hheadL, hheadR,
          BinNTM.stepCfg_head, BinNTM.stepCfg_state]
        cases d with
        | R =>
          rw [NTMDir.apply_R]
          by_cases h : i = c.head + 1
          · subst h; simp
          · have h0 : ¬ (0 < i ∧ i - 1 = c.head) := by omega
            simp [h, h0]
        | L =>
          rw [NTMDir.apply_L]
          by_cases hi0 : i = 0
          · subst hi0
            by_cases hc : c.head = 0 ∨ c.head = 1
            · rcases hc with hc | hc <;> simp [hc]
            · have hne0 : (0 : ℕ) ≠ c.head := by omega
              have hne1 : (1 : ℕ) ≠ c.head := by omega
              have hneP : (0 : ℕ) ≠ c.head - 1 := by omega
              simp [hne0, hne1, hneP]
          · have hiff : i = c.head - 1 ↔ i + 1 = c.head := by omega
            by_cases h : i + 1 = c.head
            · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte, h, Option.isSome_some]
              change some q' = if i = c.head.pred then some q' else none
              simp [Nat.pred_eq_sub_one, hiff.mpr h]
            · have hn : ¬ i = c.head - 1 := fun hc => h (hiff.mp hc)
              simp [hi0, h, hn]
  have hlen : deltas.length = n := by simp [deltas]
  refine ⟨hlen, ?_⟩
  have hres := (hinv n le_rfl).1
  rwa [← hlen, List.take_length] at hres

/-- **Proposition `prop:grid` (1)** (`main.tex:522`): the family of search problems `sPCSP(Γ, T)`
over finite `Σ_Γ`-structures `T` with `Γ → T` is `TFNP₁`-hard. -/
theorem tfnp1Hard_sPCSP_grid :
    TFNP1HardFamily
      (ι := { T : FinRelStruct gridSig // HasHom gridStruct T.toRelStruct })
      (fun _ => FinRelStruct gridSig)
      (fun _ => encFinRelStruct gridSig)
      (fun T => sPCSP gridStruct T.val) := by
  intro R hR
  obtain ⟨⟨M, hMInf⟩, hredTM⟩ := tfnp1Hard_tmRunSearch1 R hR
  let T : FinRelStruct gridSig := gridTileStruct M
  have hHomT : HasHom gridStruct T.toRelStruct := hasHom_grid_gridTileStruct hMInf
  let e := Fintype.equivFin (GridTile M)
  let tbl : List (List Bool × M.Trans) :=
    (List.finRange (Fintype.card (GridTile M))).map fun i => (encNat i.val, (e.symm i).trans)
  let g (p : ℕ × List Bool) : List Bool :=
    encList M.encTrans ((List.range p.1).map fun t =>
      lookupTileTrans M tbl ((frames p.2).getD (t * gridInstW p.1) []))
  have hg : ComputableInPolyTime g (encPair encUnary encBits) encBits := by
    have hmap : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.range p.1).map fun t =>
          lookupTileTrans M tbl ((frames p.2).getD (t * gridInstW p.1) []))
        (encPair encUnary encBits) (encList M.encTrans) := by
      have hr : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1)
          (encPair encUnary encBits) (encList encUnary) := by fun_prop
      refine ComputableInPolyTime.mapWithInput hr ?_
      have hfr : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => frames q.1.2)
          (encPair (encPair encUnary encBits) encUnary) (encList encBits) :=
        computableInPolyTime_frames.comp
          ((ComputableInPolyTime.snd encUnary encBits).comp
            (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary))
      have hidx : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2 * gridInstW q.1.1)
          (encPair (encPair encUnary encBits) encUnary) encUnary := by
        unfold gridInstW; fun_prop
      have hword : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × ℕ => (frames q.1.2).getD (q.2 * gridInstW q.1.1) [])
          (encPair (encPair encUnary encBits) encUnary) encBits :=
        ComputableInPolyTime.listGetDWithInput hfr hidx []
      exact (computableInPolyTime_lookupTileTrans M tbl).comp hword
    exact ComputableInPolyTime.encoding_comp hmap
  have hredGrid : PolyPromiseSearchRed encUnary (encFinRelStruct gridSig)
      (tmRunSearch1 M) (sPCSP gridStruct T) := by
    refine ⟨gridInst, g, computableInPolyTime_gridInst, hg, fun n _ => gridInst_hasHom n, ?_⟩
    rintro n w _ ⟨H, rfl⟩
    obtain ⟨hlen, hval⟩ := gridInst_extract_validRun M n H
    let deltas : List M.Trans := (List.range n).map fun t =>
      if h : t * gridInstW n < (gridInst n).size then
        (e.symm (H.toFun ⟨t * gridInstW n, h⟩)).trans
      else (M.q0, none, M.q0, none, .R)
    refine ⟨deltas, hlen, hval, ?_⟩
    dsimp only [g]
    congr 1
    refine List.ext_getElem (by simp [deltas]) fun t ht1 _ => ?_
    have htn : t < n := by simpa using ht1
    have hlt : t * gridInstW n < (gridInst n).size := by
      change _ < (n + 1) * gridInstW n; dsimp only [gridInstW]; nlinarith
    simp only [deltas, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte]
    have hget : (frames (encRelHom T H)).getD (t * gridInstW n) [] =
        encNat (H.toFun ⟨t * gridInstW n, hlt⟩).val := by
      rw [frames_encRelHom, List.getD_eq_getElem _ _ (by simp [hlt])]
      simp
    rw [hget]
    refine lookupTileTrans_mem M (tbl := tbl) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [tbl, List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
      obtain ⟨i₁, rfl⟩ := hp₁
      obtain ⟨i₂, rfl⟩ := hp₂
      have hi : i₁ = i₂ := Fin.ext (encNat.injective heq)
      rw [hi]
    · simp only [tbl, List.mem_map, List.mem_finRange, true_and]
      exact ⟨H.toFun ⟨t * gridInstW n, hlt⟩, rfl⟩
  exact ⟨⟨T, hHomT⟩, hredTM.trans hredGrid⟩

end HardnessGrid

end Papers.arxiv_2504_04639
