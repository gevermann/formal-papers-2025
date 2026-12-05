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

public import Papers.arxiv_2504_04639.Relational
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Computability.WangTile.Basic
import CslibFrontier.Computability.WangTile.SeededUndecidable
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Restrict
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FinEnum

/-!
# Base Structures, Grid/Super-Grid Undecidability, and One-Sided TM Kernel

This module defines the relational structures `Γ` (`gridStruct`), `Γ^+` (`superGridStruct`), and
`∇_m` (`triangleStruct`) of Larrauri (`arXiv:2504.04639`, `main.tex:514-525, 1311-1360`), proves
**Proposition `prop:grid` (2)** (`not_computablePred_homSet_grid`) and
**Proposition `prop:3-grid` (2)** (`not_computablePred_homSet_superGrid`) via Wang's seeded
quadrant domino problem, and provides the reusable one-sided Turing machine and folded-`TM0` kernel
used by `SourcesTriangles` and `SourcesHanf`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing StateTransition

/-! ### Grid, Super-Grid, and Triangular-Slice Structures (`main.tex:514-516, 1322-1356`) -/

/-- Relation symbols of the 2D grid signature `Σ_Γ = {O, E_1, E_2}`. -/
inductive GridSym where
  /-- Origin unary predicate `O`. -/
  | O
  /-- Horizontal unit-increment relation `E_1`. -/
  | E1
  /-- Vertical unit-increment relation `E_2`. -/
  | E2
  deriving DecidableEq

instance : FinEnum GridSym :=
  FinEnum.ofList [.O, .E1, .E2] fun s => by cases s <;> simp

/-- The 2D grid signature `Σ_Γ = {O, E_1, E_2}` (`main.tex:514`). -/
@[expose] def gridSig : RelSig where
  Sym := GridSym
  ar
    | .O => 1
    | .E1 => 2
    | .E2 => 2

@[simp] theorem gridSig_ar_O : gridSig.ar .O = 1 := rfl
@[simp] theorem gridSig_ar_E1 : gridSig.ar .E1 = 2 := rfl
@[simp] theorem gridSig_ar_E2 : gridSig.ar .E2 = 2 := rfl

/-- A point `(m, n) ∈ ℕ_+^2` of the upper-right grid `Γ` (`main.tex:335, 514`). -/
@[ext] structure GridPt where
  /-- First (horizontal) coordinate in `ℕ_+`. -/
  fst : ℕ+
  /-- Second (vertical) coordinate in `ℕ_+`. -/
  snd : ℕ+
  deriving DecidableEq

/-- Plain bijection `GridPt ≃ ℕ × ℕ` sending `(m, n) ↦ (m - 1, n - 1)`. -/
@[expose] def GridPt.equivProd : GridPt ≃ ℕ × ℕ where
  toFun p := (p.fst.val - 1, p.snd.val - 1)
  invFun q := ⟨⟨q.1 + 1, Nat.succ_pos _⟩, ⟨q.2 + 1, Nat.succ_pos _⟩⟩
  left_inv p := by
    ext
    · apply PNat.eq; change (p.fst.val - 1) + 1 = p.fst.val; have := p.fst.pos; omega
    · apply PNat.eq; change (p.snd.val - 1) + 1 = p.snd.val; have := p.snd.pos; omega
  right_inv q := by rcases q with ⟨a, b⟩; rfl

@[simp] theorem GridPt.equivProd_apply (p : GridPt) :
    GridPt.equivProd p = (p.fst.val - 1, p.snd.val - 1) := rfl
@[simp] theorem GridPt.equivProd_symm_apply (q : ℕ × ℕ) :
    GridPt.equivProd.symm q = ⟨⟨q.1 + 1, Nat.succ_pos _⟩, ⟨q.2 + 1, Nat.succ_pos _⟩⟩ := rfl

instance : Primcodable GridPt := Primcodable.ofEquiv _ GridPt.equivProd

/-- The 2D positive-quadrant grid structure `Γ` (`main.tex:514-515`). -/
@[expose] def gridStruct : RelStruct gridSig where
  Dom := GridPt
  Rel
    | .O => {t | t 0 = ⟨1, 1⟩}
    | .E1 => {t | t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩}
    | .E2 => {t | t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩}

/-- Relation symbols of the 3D super-grid signature `Σ_{Γ^+} = {O, E_1..3, Ebb_1..3}`. -/
inductive SuperGridSym where
  /-- Origin unary predicate `O`. -/
  | O
  /-- First-coordinate unit increment `E_1`. -/
  | E1
  /-- Second-coordinate unit increment `E_2`. -/
  | E2
  /-- Third-coordinate unit increment `E_3`. -/
  | E3
  /-- First-coordinate doubling `Ebb_1`. -/
  | Ebb1
  /-- Second-coordinate doubling `Ebb_2`. -/
  | Ebb2
  /-- Third-coordinate doubling `Ebb_3`. -/
  | Ebb3
  deriving DecidableEq

instance : FinEnum SuperGridSym :=
  FinEnum.ofList [.O, .E1, .E2, .E3, .Ebb1, .Ebb2, .Ebb3] fun s => by cases s <;> simp

/-- The 3D super-grid signature `Σ_{Γ^+}` (`main.tex:1323-1325`). -/
@[expose] def superGridSig : RelSig where
  Sym := SuperGridSym
  ar
    | .O => 1
    | _ => 2

@[simp] theorem superGridSig_ar_O : superGridSig.ar .O = 1 := rfl
@[simp] theorem superGridSig_ar_E1 : superGridSig.ar .E1 = 2 := rfl
@[simp] theorem superGridSig_ar_E2 : superGridSig.ar .E2 = 2 := rfl
@[simp] theorem superGridSig_ar_E3 : superGridSig.ar .E3 = 2 := rfl
@[simp] theorem superGridSig_ar_Ebb1 : superGridSig.ar .Ebb1 = 2 := rfl
@[simp] theorem superGridSig_ar_Ebb2 : superGridSig.ar .Ebb2 = 2 := rfl
@[simp] theorem superGridSig_ar_Ebb3 : superGridSig.ar .Ebb3 = 2 := rfl

/-- A point `(m, n, o) ∈ ℕ_+^3` of the super-grid `Γ^+` (`main.tex:1325`). -/
@[ext] structure SuperGridPt where
  /-- First coordinate in `ℕ_+`. -/
  fst : ℕ+
  /-- Second coordinate in `ℕ_+`. -/
  snd : ℕ+
  /-- Third coordinate in `ℕ_+`. -/
  thd : ℕ+
  deriving DecidableEq

/-- Plain bijection `SuperGridPt ≃ ℕ × ℕ × ℕ`. -/
@[expose] def SuperGridPt.equivProd : SuperGridPt ≃ ℕ × ℕ × ℕ where
  toFun p := (p.fst.val - 1, p.snd.val - 1, p.thd.val - 1)
  invFun q := ⟨⟨q.1 + 1, Nat.succ_pos _⟩, ⟨q.2.1 + 1, Nat.succ_pos _⟩, ⟨q.2.2 + 1, Nat.succ_pos _⟩⟩
  left_inv p := by
    ext
    · apply PNat.eq; change (p.fst.val - 1) + 1 = p.fst.val; have := p.fst.pos; omega
    · apply PNat.eq; change (p.snd.val - 1) + 1 = p.snd.val; have := p.snd.pos; omega
    · apply PNat.eq; change (p.thd.val - 1) + 1 = p.thd.val; have := p.thd.pos; omega
  right_inv q := by rcases q with ⟨a, b, c⟩; rfl

instance : Primcodable SuperGridPt := Primcodable.ofEquiv _ SuperGridPt.equivProd

/-- The 3D super-grid structure `Γ^+` (`main.tex:1325-1332`). -/
@[expose] def superGridStruct : RelStruct superGridSig where
  Dom := SuperGridPt
  Rel
    | .O => {t | t 0 = ⟨1, 1, 1⟩}
    | .E1 => {t | t 1 = ⟨(t 0).fst + 1, (t 0).snd, (t 0).thd⟩}
    | .E2 => {t | t 1 = ⟨(t 0).fst, (t 0).snd + 1, (t 0).thd⟩}
    | .E3 => {t | t 1 = ⟨(t 0).fst, (t 0).snd, (t 0).thd + 1⟩}
    | .Ebb1 => {t | t 1 = ⟨2 * (t 0).fst, (t 0).snd, (t 0).thd⟩}
    | .Ebb2 => {t | t 1 = ⟨(t 0).fst, 2 * (t 0).snd, (t 0).thd⟩}
    | .Ebb3 => {t | t 1 = ⟨(t 0).fst, (t 0).snd, 2 * (t 0).thd⟩}

/-- Relation symbols of the triangular-slice signature `Σ_∇ = {O, W, E_1, E_2}`. -/
inductive TriangleSym where
  /-- Origin unary predicate `O`. -/
  | O
  /-- Upper-right boundary unary predicate `W`. -/
  | W
  /-- Horizontal unit-increment relation `E_1`. -/
  | E1
  /-- Vertical unit-increment relation `E_2`. -/
  | E2
  deriving DecidableEq

instance : FinEnum TriangleSym :=
  FinEnum.ofList [.O, .W, .E1, .E2] fun s => by cases s <;> simp

/-- The triangular-slice signature `Σ_∇ = {O, W, E_1, E_2}` (`main.tex:1348-1349`). -/
@[expose] def triangleSig : RelSig where
  Sym := TriangleSym
  ar
    | .O => 1
    | .W => 1
    | .E1 => 2
    | .E2 => 2

@[simp] theorem triangleSig_ar_O : triangleSig.ar .O = 1 := rfl
@[simp] theorem triangleSig_ar_W : triangleSig.ar .W = 1 := rfl
@[simp] theorem triangleSig_ar_E1 : triangleSig.ar .E1 = 2 := rfl
@[simp] theorem triangleSig_ar_E2 : triangleSig.ar .E2 = 2 := rfl

/-- The triangular slice `∇_m` of `Γ` on `{(n, o) ∈ ℕ_+^2 | n + o ≤ m}` (`main.tex:1347-1356`). -/
@[expose] def triangleStruct (m : ℕ+) : RelStruct triangleSig where
  Dom := {p : GridPt // p.fst.val + p.snd.val ≤ m.val}
  Rel
    | .O => {t | (t 0).val = ⟨1, 1⟩}
    | .W => {t | (t 0).val.fst.val + (t 0).val.snd.val = m.val}
    | .E1 => {t | (t 1).val = ⟨(t 0).val.fst + 1, (t 0).val.snd⟩}
    | .E2 => {t | (t 1).val = ⟨(t 0).val.fst, (t 0).val.snd + 1⟩}

/-! ### Propositions `prop:grid` (2) and `prop:3-grid` (2) (`main.tex:520-524, 1334-1344`) -/

/-- Construct a 2-tuple `Fin 2 → α` from two elements. -/
@[expose] def fin2Pair {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Construct a 1-tuple `Fin 1 → α` from one element. -/
@[expose] def fin1Sing {α : Type*} (a : α) : Fin 1 → α := fun _ => a

/-- Every 2-tuple equals `fin2Pair (t 0) (t 1)`. -/
theorem fin2_eq_fin2Pair {α : Type*} (t : Fin 2 → α) : t = fin2Pair (t 0) (t 1) := by
  funext i
  fin_cases i <;> rfl

/-- Every 1-tuple equals `fin1Sing (t 0)`. -/
theorem fin1_eq_fin1Sing {α : Type*} (t : Fin 1 → α) : t = fin1Sing (t 0) := by
  funext i
  fin_cases i; rfl

/-- Filtering a primitive-recursive list by a primitive-recursive predicate is primitive
recursive. -/
theorem primrec_list_filter_u {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h := Primrec.list_foldr hf (Primrec.const ([] : List β))
    (Primrec.ite
      (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, List.filter_cons, ih]

/-- Convert a seeded Wang tile instance into a finite `Σ_Γ`-structure (`main.tex:3199`). -/
private def seededInstanceToGrid (I : Cslib.WangTile.SeededInstance) : FinRelStruct gridSig where
  size := I.tiles.length
  rels
    | .O =>
      ((List.finRange I.tiles.length).filter fun i => decide (I.tiles[i.val] = I.seed)).map fin1Sing
    | .E1 =>
      (List.finRange I.tiles.length).flatMap fun i =>
        ((List.finRange I.tiles.length).filter fun j =>
          decide (I.tiles[i.val].right = I.tiles[j.val].left)).map fun j => fin2Pair i j
    | .E2 =>
      (List.finRange I.tiles.length).flatMap fun i =>
        ((List.finRange I.tiles.length).filter fun j =>
          decide (I.tiles[i.val].top = I.tiles[j.val].bottom)).map fun j => fin2Pair i j

private theorem primrec_seededInstanceToGrid : Primrec seededInstanceToGrid := by
  apply primrec_finRelStruct_of_raw
  have htiles : Primrec (fun I : Cslib.WangTile.SeededInstance => I.tiles) :=
    Primrec.fst.comp (Primrec.of_equiv (e := Cslib.WangTile.SeededInstance.equivProd))
  have hseed : Primrec (fun I : Cslib.WangTile.SeededInstance => I.seed) :=
    Primrec.snd.comp (Primrec.of_equiv (e := Cslib.WangTile.SeededInstance.equivProd))
  have hlen : Primrec (fun I : Cslib.WangTile.SeededInstance => I.tiles.length) :=
    Primrec.list_length.comp htiles
  have hrange : Primrec (fun I : Cslib.WangTile.SeededInstance => List.range I.tiles.length) :=
    Primrec.list_range.comp hlen
  let dTile : Cslib.WangTile := ⟨0, 0, 0, 0⟩
  have hgetTile : Primrec₂ (fun (I : Cslib.WangTile.SeededInstance) (k : ℕ) =>
      I.tiles.getD k dTile) :=
    ((Primrec.list_getD dTile).comp (htiles.comp Primrec.fst) Primrec.snd).to₂
  have htop : Primrec (fun t : Cslib.WangTile => t.top) :=
    Primrec.fst.comp (Primrec.of_equiv (e := Cslib.WangTile.equivProd))
  have hbot : Primrec (fun t : Cslib.WangTile => t.bottom) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := Cslib.WangTile.equivProd)))
  have hleft : Primrec (fun t : Cslib.WangTile => t.left) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := Cslib.WangTile.equivProd))))
  have hright : Primrec (fun t : Cslib.WangTile => t.right) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := Cslib.WangTile.equivProd))))
  have hO : Primrec (fun I : Cslib.WangTile.SeededInstance =>
      ((List.range I.tiles.length).filter fun i => decide (I.tiles.getD i dTile = I.seed)).map
        fun i => [i]) :=
    Primrec.list_map
      (primrec_list_filter_u hrange
        ((Primrec.eq.comp hgetTile (hseed.comp Primrec.fst)).decide).to₂)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  have hE1 : Primrec (fun I : Cslib.WangTile.SeededInstance =>
      (List.range I.tiles.length).flatMap fun i =>
        ((List.range I.tiles.length).filter fun j =>
          decide ((I.tiles.getD i dTile).right = (I.tiles.getD j dTile).left)).map
          fun j => [i, j]) := by
    have hinner : Primrec₂ (fun (I : Cslib.WangTile.SeededInstance) (i : ℕ) =>
        ((List.range I.tiles.length).filter fun j =>
          decide ((I.tiles.getD i dTile).right = (I.tiles.getD j dTile).left)).map
          fun j => [i, j]) :=
      Primrec.list_map
        (primrec_list_filter_u (hrange.comp Primrec.fst)
          ((Primrec.eq.comp
            (hright.comp (hgetTile.comp (Primrec.fst.comp Primrec.fst)
              (Primrec.snd.comp Primrec.fst)))
            (hleft.comp (hgetTile.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).decide).to₂)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
    exact Primrec.list_flatMap hrange hinner
  have hE2 : Primrec (fun I : Cslib.WangTile.SeededInstance =>
      (List.range I.tiles.length).flatMap fun i =>
        ((List.range I.tiles.length).filter fun j =>
          decide ((I.tiles.getD i dTile).top = (I.tiles.getD j dTile).bottom)).map
          fun j => [i, j]) := by
    have hinner : Primrec₂ (fun (I : Cslib.WangTile.SeededInstance) (i : ℕ) =>
        ((List.range I.tiles.length).filter fun j =>
          decide ((I.tiles.getD i dTile).top = (I.tiles.getD j dTile).bottom)).map
          fun j => [i, j]) :=
      Primrec.list_map
        (primrec_list_filter_u (hrange.comp Primrec.fst)
          ((Primrec.eq.comp
            (htop.comp (hgetTile.comp (Primrec.fst.comp Primrec.fst)
              (Primrec.snd.comp Primrec.fst)))
            (hbot.comp (hgetTile.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).decide).to₂)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
    exact Primrec.list_flatMap hrange hinner
  have hraw : Primrec (fun I : Cslib.WangTile.SeededInstance =>
      (I.tiles.length,
        ((List.finRange (FinEnum.card gridSig.Sym)).map fun idx =>
          match (FinEnum.equiv (α := gridSig.Sym)).symm idx with
          | .O => ((List.range I.tiles.length).filter fun i =>
              decide (I.tiles.getD i dTile = I.seed)).map fun i => [i]
          | .E1 => (List.range I.tiles.length).flatMap fun i =>
              ((List.range I.tiles.length).filter fun j =>
                decide ((I.tiles.getD i dTile).right = (I.tiles.getD j dTile).left)).map
                fun j => [i, j]
          | .E2 => (List.range I.tiles.length).flatMap fun i =>
              ((List.range I.tiles.length).filter fun j =>
                decide ((I.tiles.getD i dTile).top = (I.tiles.getD j dTile).bottom)).map
                fun j => [i, j]))) := by
    have hlist : ∀ l : List (Fin (FinEnum.card gridSig.Sym)),
        Primrec (fun I : Cslib.WangTile.SeededInstance =>
          l.map fun idx =>
            match (FinEnum.equiv (α := gridSig.Sym)).symm idx with
            | .O => ((List.range I.tiles.length).filter fun i =>
                decide (I.tiles.getD i dTile = I.seed)).map fun i => [i]
            | .E1 => (List.range I.tiles.length).flatMap fun i =>
                ((List.range I.tiles.length).filter fun j =>
                  decide ((I.tiles.getD i dTile).right = (I.tiles.getD j dTile).left)).map
                  fun j => [i, j]
            | .E2 => (List.range I.tiles.length).flatMap fun i =>
                ((List.range I.tiles.length).filter fun j =>
                  decide ((I.tiles.getD i dTile).top = (I.tiles.getD j dTile).bottom)).map
                  fun j => [i, j]) := by
      intro l
      induction l with
      | nil => exact Primrec.const []
      | cons idx tl ih =>
        cases hsym : (FinEnum.equiv (α := gridSig.Sym)).symm idx <;>
          simp only [List.map_cons, hsym]
        · exact Primrec.list_cons.comp hO ih
        · exact Primrec.list_cons.comp hE1 ih
        · exact Primrec.list_cons.comp hE2 ih
    exact Primrec.pair hlen (hlist _)
  refine hraw.of_eq fun I => ?_
  refine Prod.ext (finRelStructToRaw_fst (seededInstanceToGrid I)).symm ?_
  rw [finRelStructToRaw_snd]
  refine List.map_congr_left fun idx _ => ?_
  have hfr : (List.finRange I.tiles.length).map Fin.val = List.range I.tiles.length :=
    List.ext_getElem (by simp) fun k _ _ => by simp
  have hgetD_fin : ∀ i : Fin I.tiles.length, I.tiles.getD i.val dTile = I.tiles[i.val] := by
    intro i; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; rfl
  cases (FinEnum.equiv (α := gridSig.Sym)).symm idx
  · dsimp only [seededInstanceToGrid, gridSig]
    rw [← hfr, List.filter_map]
    simp only [List.map_map, Function.comp_def]
    have hfilt : (List.finRange I.tiles.length).filter
        (fun x => decide (I.tiles.getD x.val dTile = I.seed)) =
        (List.finRange I.tiles.length).filter (fun i => decide (I.tiles[i.val] = I.seed)) :=
      List.filter_congr fun i _ => by rw [hgetD_fin]
    rw [hfilt]
    have hmap : ∀ l : List (Fin I.tiles.length), l.map (fun x => [x.val]) =
        (l.map fin1Sing).map (fun t : Fin (gridSig.ar .O) → Fin I.tiles.length =>
          (List.finRange (gridSig.ar .O)).map fun i => (t i).val) := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, ih]; rfl
    exact hmap _
  · dsimp only [seededInstanceToGrid, gridSig]
    rw [← hfr, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.filter_map]
    simp only [List.map_map, Function.comp_def]
    have hfilt : (List.finRange I.tiles.length).filter
        (fun x => decide ((I.tiles.getD i.val dTile).right = (I.tiles.getD x.val dTile).left)) =
        (List.finRange I.tiles.length).filter
          (fun j => decide (I.tiles[i.val].right = I.tiles[j.val].left)) :=
      List.filter_congr fun j _ => by rw [hgetD_fin, hgetD_fin]
    rw [hfilt]
    have hmap : ∀ l : List (Fin I.tiles.length), l.map (fun x => [i.val, x.val]) =
        (l.map fun j => fin2Pair i j).map (fun t : Fin (gridSig.ar .E1) → Fin I.tiles.length =>
          (List.finRange (gridSig.ar .E1)).map fun k => (t k).val) := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, ih]; rfl
    exact hmap _
  · dsimp only [seededInstanceToGrid, gridSig]
    rw [← hfr, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.filter_map]
    simp only [List.map_map, Function.comp_def]
    have hfilt : (List.finRange I.tiles.length).filter
        (fun x => decide ((I.tiles.getD i.val dTile).top = (I.tiles.getD x.val dTile).bottom)) =
        (List.finRange I.tiles.length).filter
          (fun j => decide (I.tiles[i.val].top = I.tiles[j.val].bottom)) :=
      List.filter_congr fun j _ => by rw [hgetD_fin, hgetD_fin]
    rw [hfilt]
    have hmap : ∀ l : List (Fin I.tiles.length), l.map (fun x => [i.val, x.val]) =
        (l.map fun j => fin2Pair i j).map (fun t : Fin (gridSig.ar .E2) → Fin I.tiles.length =>
          (List.finRange (gridSig.ar .E2)).map fun k => (t k).val) := fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, ih]; rfl
    exact hmap _

private theorem hasHom_grid_seededInstance_iff (I : Cslib.WangTile.SeededInstance) :
    HasHom gridStruct (seededInstanceToGrid I).toRelStruct ↔ Cslib.WangTile.TilesQuadrant I := by
  constructor
  · rintro ⟨F⟩
    let toIdx (p : GridPt) : Fin I.tiles.length := F p
    let f : ℕ → ℕ → Cslib.WangTile := fun x y =>
      I.tiles[(toIdx ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨y + 1, Nat.succ_pos _⟩⟩).val]
    have hO : toIdx ⟨1, 1⟩ ∈
        (List.finRange I.tiles.length).filter fun i => decide (I.tiles[i.val] = I.seed) := by
      have hm := F.map_rel .O (fin1Sing ⟨1, 1⟩) rfl
      change (fun k => toIdx (fin1Sing ⟨1, 1⟩ k)) ∈
        ((List.finRange I.tiles.length).filter fun i => decide (I.tiles[i.val] = I.seed)).map
          fin1Sing at hm
      rw [List.mem_map] at hm
      obtain ⟨i, hi, heq⟩ := hm
      have : i = toIdx ⟨1, 1⟩ := congrFun heq 0
      rwa [← this]
    refine ⟨f, ?_, fun x y => ⟨List.getElem_mem _, ?_, ?_⟩⟩
    · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hO
      exact hO
    · let p : GridPt := ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨y + 1, Nat.succ_pos _⟩⟩
      let q : GridPt := ⟨⟨x + 2, Nat.succ_pos _⟩, ⟨y + 1, Nat.succ_pos _⟩⟩
      have hm := F.map_rel .E1 (fin2Pair p q) (by rfl)
      change (fun k => toIdx (fin2Pair p q k)) ∈
        (List.finRange I.tiles.length).flatMap (fun i =>
          ((List.finRange I.tiles.length).filter fun j =>
            decide (I.tiles[i.val].right = I.tiles[j.val].left)).map fun j => fin2Pair i j) at hm
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hm
      obtain ⟨i, j, hmatch, heq⟩ := hm
      have hi : i = toIdx p := congrFun heq 0
      have hj : j = toIdx q := congrFun heq 1
      subst hi; subst hj; exact hmatch
    · let p : GridPt := ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨y + 1, Nat.succ_pos _⟩⟩
      let q : GridPt := ⟨⟨x + 1, Nat.succ_pos _⟩, ⟨y + 2, Nat.succ_pos _⟩⟩
      have hm := F.map_rel .E2 (fin2Pair p q) (by rfl)
      change (fun k => toIdx (fin2Pair p q k)) ∈
        (List.finRange I.tiles.length).flatMap (fun i =>
          ((List.finRange I.tiles.length).filter fun j =>
            decide (I.tiles[i.val].top = I.tiles[j.val].bottom)).map fun j => fin2Pair i j) at hm
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hm
      obtain ⟨i, j, hmatch, heq⟩ := hm
      have hi : i = toIdx p := congrFun heq 0
      have hj : j = toIdx q := congrFun heq 1
      subst hi; subst hj; exact hmatch
  · rintro ⟨f, hseed, hvalid⟩
    have hidx : ∀ x y, ∃ i : Fin I.tiles.length, I.tiles[i.val] = f x y := by
      intro x y
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hvalid x y).1
      exact ⟨⟨i, hi⟩, heq⟩
    choose idx hidx using hidx
    refine ⟨⟨fun p => idx (p.fst.val - 1) (p.snd.val - 1), ?_⟩⟩
    intro R t ht
    cases R
    · have ht0 : t 0 = ⟨1, 1⟩ := ht
      have hfun : (fun i : Fin 1 => idx ((t i).fst.val - 1) ((t i).snd.val - 1)) =
          fin1Sing (idx 0 0) := by
        funext i; fin_cases i
        change idx ((t 0).fst.val - 1) ((t 0).snd.val - 1) = idx 0 0
        rw [ht0]; rfl
      change (fun i : Fin 1 => idx ((t i).fst.val - 1) ((t i).snd.val - 1)) ∈
        ((List.finRange I.tiles.length).filter fun i => decide (I.tiles[i.val] = I.seed)).map
          fin1Sing
      rw [hfun]
      refine List.mem_map.mpr ⟨idx 0 0, ?_, rfl⟩
      simp [hidx 0 0, hseed]
    · have ht1 : t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩ := ht
      have hfun : (fun i : Fin 2 => idx ((t i).fst.val - 1) ((t i).snd.val - 1)) =
          fin2Pair (idx ((t 0).fst.val - 1) ((t 0).snd.val - 1))
            (idx ((t 1).fst.val - 1) ((t 1).snd.val - 1)) := by
        funext i; fin_cases i <;> rfl
      change (fun i : Fin 2 => idx ((t i).fst.val - 1) ((t i).snd.val - 1)) ∈
        (List.finRange I.tiles.length).flatMap (fun i =>
          ((List.finRange I.tiles.length).filter fun j =>
            decide (I.tiles[i.val].right = I.tiles[j.val].left)).map fun j => fin2Pair i j)
      rw [hfun, List.mem_flatMap]
      refine ⟨idx ((t 0).fst.val - 1) ((t 0).snd.val - 1), List.mem_finRange _,
        List.mem_map.mpr ⟨idx ((t 1).fst.val - 1) ((t 1).snd.val - 1), ?_, rfl⟩⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      rw [hidx, hidx, ht1]
      have hpos := (t 0).fst.pos
      have h1 : ((t 0).fst + 1 : ℕ+).val - 1 = ((t 0).fst.val - 1) + 1 := by
        change ((t 0).fst.val + 1) - 1 = _; omega
      rw [h1]
      exact (hvalid ((t 0).fst.val - 1) ((t 0).snd.val - 1)).2.1
    · have ht1 : t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩ := ht
      have hfun : (fun i : Fin 2 => idx ((t i).fst.val - 1) ((t i).snd.val - 1)) =
          fin2Pair (idx ((t 0).fst.val - 1) ((t 0).snd.val - 1))
            (idx ((t 1).fst.val - 1) ((t 1).snd.val - 1)) := by
        funext i; fin_cases i <;> rfl
      change (fun i : Fin 2 => idx ((t i).fst.val - 1) ((t i).snd.val - 1)) ∈
        (List.finRange I.tiles.length).flatMap (fun i =>
          ((List.finRange I.tiles.length).filter fun j =>
            decide (I.tiles[i.val].top = I.tiles[j.val].bottom)).map fun j => fin2Pair i j)
      rw [hfun, List.mem_flatMap]
      refine ⟨idx ((t 0).fst.val - 1) ((t 0).snd.val - 1), List.mem_finRange _,
        List.mem_map.mpr ⟨idx ((t 1).fst.val - 1) ((t 1).snd.val - 1), ?_, rfl⟩⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      rw [hidx, hidx, ht1]
      have hpos := (t 0).snd.pos
      have h1 : ((t 0).snd + 1 : ℕ+).val - 1 = ((t 0).snd.val - 1) + 1 := by
        change ((t 0).snd.val + 1) - 1 = _; omega
      rw [h1]
      exact (hvalid ((t 0).fst.val - 1) ((t 0).snd.val - 1)).2.2

/-- **Proposition `prop:grid` (2)** (`main.tex:520-524, 3197-3209`):
`Hom(Γ, ·)` is undecidable. -/
theorem not_computablePred_homSet_grid :
    ¬ ComputablePred (fun T : FinRelStruct gridSig => T ∈ HomSet gridStruct) := by
  intro hDec
  apply Cslib.WangTile.not_computablePred_tilesQuadrant
  exact ComputablePred.computable_of_manyOneReducible
    ⟨seededInstanceToGrid, primrec_seededInstanceToGrid.to_comp,
      fun I => (hasHom_grid_seededInstance_iff I).symm⟩ hDec

/-- Extend a finite `Σ_Γ`-structure to a `Σ_{Γ^+}`-structure by interpreting all extra binary
symbols as the total relation (`main.tex:1340-1344`). -/
def liftGridToSuperGrid (T : FinRelStruct gridSig) : FinRelStruct superGridSig where
  size := T.size
  rels
    | .O => T.rels .O
    | .E1 => T.rels .E1
    | .E2 => T.rels .E2
    | .E3 =>
      (List.finRange T.size).flatMap fun i => (List.finRange T.size).map fun j => fin2Pair i j
    | .Ebb1 =>
      (List.finRange T.size).flatMap fun i => (List.finRange T.size).map fun j => fin2Pair i j
    | .Ebb2 =>
      (List.finRange T.size).flatMap fun i => (List.finRange T.size).map fun j => fin2Pair i j
    | .Ebb3 =>
      (List.finRange T.size).flatMap fun i => (List.finRange T.size).map fun j => fin2Pair i j

theorem hasHom_superGrid_lift_iff (T : FinRelStruct gridSig) :
    HasHom superGridStruct (liftGridToSuperGrid T).toRelStruct ↔
      HasHom gridStruct T.toRelStruct := by
  constructor
  · rintro ⟨F⟩
    refine ⟨⟨fun p => F ⟨p.fst, p.snd, 1⟩, fun R t ht => ?_⟩⟩
    cases R
    · exact F.map_rel .O (fun i => ⟨(t i).fst, (t i).snd, 1⟩) (by
        change (⟨(t 0).fst, (t 0).snd, 1⟩ : SuperGridPt) = ⟨1, 1, 1⟩
        have h : t 0 = ⟨1, 1⟩ := ht; rw [h])
    · exact F.map_rel .E1 (fun i => ⟨(t i).fst, (t i).snd, 1⟩) (by
        change (⟨(t 1).fst, (t 1).snd, 1⟩ : SuperGridPt) = ⟨(t 0).fst + 1, (t 0).snd, 1⟩
        have h : t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩ := ht; rw [h])
    · exact F.map_rel .E2 (fun i => ⟨(t i).fst, (t i).snd, 1⟩) (by
        change (⟨(t 1).fst, (t 1).snd, 1⟩ : SuperGridPt) = ⟨(t 0).fst, (t 0).snd + 1, 1⟩
        have h : t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩ := ht; rw [h])
  · rintro ⟨F⟩
    refine ⟨⟨fun p => F ⟨p.fst, p.snd⟩, fun R t ht => ?_⟩⟩
    cases R
    · exact F.map_rel .O (fun i => ⟨(t i).fst, (t i).snd⟩) (by
        change (⟨(t 0).fst, (t 0).snd⟩ : GridPt) = ⟨1, 1⟩
        have h : t 0 = ⟨1, 1, 1⟩ := ht; rw [h])
    · exact F.map_rel .E1 (fun i => ⟨(t i).fst, (t i).snd⟩) (by
        change (⟨(t 1).fst, (t 1).snd⟩ : GridPt) = ⟨(t 0).fst + 1, (t 0).snd⟩
        have h : t 1 = ⟨(t 0).fst + 1, (t 0).snd, (t 0).thd⟩ := ht; rw [h])
    · exact F.map_rel .E2 (fun i => ⟨(t i).fst, (t i).snd⟩) (by
        change (⟨(t 1).fst, (t 1).snd⟩ : GridPt) = ⟨(t 0).fst, (t 0).snd + 1⟩
        have h : t 1 = ⟨(t 0).fst, (t 0).snd + 1, (t 0).thd⟩ := ht; rw [h])
    · change (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩) ∈ (liftGridToSuperGrid T).rels .E3
      rw [fin2_eq_fin2Pair (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩)]
      exact List.mem_flatMap.mpr
        ⟨_, List.mem_finRange _, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩
    · change (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩) ∈ (liftGridToSuperGrid T).rels .Ebb1
      rw [fin2_eq_fin2Pair (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩)]
      exact List.mem_flatMap.mpr
        ⟨_, List.mem_finRange _, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩
    · change (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩) ∈ (liftGridToSuperGrid T).rels .Ebb2
      rw [fin2_eq_fin2Pair (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩)]
      exact List.mem_flatMap.mpr
        ⟨_, List.mem_finRange _, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩
    · change (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩) ∈ (liftGridToSuperGrid T).rels .Ebb3
      rw [fin2_eq_fin2Pair (fun i : Fin 2 => F ⟨(t i).fst, (t i).snd⟩)]
      exact List.mem_flatMap.mpr
        ⟨_, List.mem_finRange _, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩⟩

/-- Lifting preserves non-existence of computable homomorphisms from the grid to the super-grid. -/
theorem liftGridToSuperGrid_no_comp_hom (T : FinRelStruct gridSig)
    (hNoComp : ¬ ∃ G : RelHom gridStruct T.toRelStruct,
      @Computable GridPt (Fin T.size) _ _ G.toFun) :
    ¬ ∃ F : RelHom superGridStruct (liftGridToSuperGrid T).toRelStruct,
      @Computable SuperGridPt (Fin (liftGridToSuperGrid T).size) _ _ F.toFun := by
  rintro ⟨F, hFcomp⟩
  let G : RelHom gridStruct T.toRelStruct :=
    { toFun := fun p => F ⟨p.fst, p.snd, 1⟩
      map_rel := fun R t ht => by
        cases R
        · exact F.map_rel .O (fun i => ⟨(t i).fst, (t i).snd, 1⟩) (by
            change (⟨(t 0).fst, (t 0).snd, 1⟩ : SuperGridPt) = ⟨1, 1, 1⟩
            have h : t 0 = ⟨1, 1⟩ := ht; rw [h])
        · exact F.map_rel .E1 (fun i => ⟨(t i).fst, (t i).snd, 1⟩) (by
            change (⟨(t 1).fst, (t 1).snd, 1⟩ : SuperGridPt) = ⟨(t 0).fst + 1, (t 0).snd, 1⟩
            have h : t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩ := ht; rw [h])
        · exact F.map_rel .E2 (fun i => ⟨(t i).fst, (t i).snd, 1⟩) (by
            change (⟨(t 1).fst, (t 1).snd, 1⟩ : SuperGridPt) = ⟨(t 0).fst, (t 0).snd + 1, 1⟩
            have h : t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩ := ht; rw [h]) }
  have hinj : Primrec (fun p : GridPt => (⟨p.fst, p.snd, 1⟩ : SuperGridPt)) := by
    have h1 : Primrec (fun q : ℕ × ℕ => (q.1, q.2, 0)) :=
      Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const 0))
    exact ((Primrec.of_equiv_symm (e := SuperGridPt.equivProd)).comp
      (h1.comp (Primrec.of_equiv (e := GridPt.equivProd)))).of_eq fun p => by
      ext
      · apply PNat.eq; change (p.fst.val - 1) + 1 = p.fst.val; have := p.fst.pos; omega
      · apply PNat.eq; change (p.snd.val - 1) + 1 = p.snd.val; have := p.snd.pos; omega
      · rfl
  exact hNoComp ⟨G, hFcomp.comp hinj.to_comp⟩

private theorem primrec_liftGridToSuperGrid : Primrec liftGridToSuperGrid := by
  apply primrec_finRelStruct_of_raw
  have hraw : Primrec (finRelStructToRaw (sig := gridSig)) := primrec_finRelStructToRaw gridSig
  have hsize : Primrec (fun T : FinRelStruct gridSig => T.size) :=
    (Primrec.fst.comp hraw).of_eq fun T => finRelStructToRaw_fst T
  have htbls : Primrec (fun T : FinRelStruct gridSig => (finRelStructToRaw T).2) :=
    Primrec.snd.comp hraw
  have htot : Primrec (fun T : FinRelStruct gridSig =>
      (List.range T.size).flatMap fun i => (List.range T.size).map fun j => [i, j]) :=
    Primrec.list_flatMap (Primrec.list_range.comp hsize)
      (Primrec.list_map (Primrec.list_range.comp (hsize.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
  let getGrid (s : GridSym) (T : FinRelStruct gridSig) : List (List ℕ) :=
    (finRelStructToRaw T).2.getD (FinEnum.equiv (α := gridSig.Sym) s).val []
  have hgetGrid : ∀ s : GridSym, Primrec (getGrid s) := fun s =>
    (Primrec.list_getD []).comp htbls (Primrec.const _)
  have hlist : ∀ l : List (Fin (FinEnum.card superGridSig.Sym)),
      Primrec (fun T : FinRelStruct gridSig =>
        l.map fun idx =>
          match (FinEnum.equiv (α := superGridSig.Sym)).symm idx with
          | .O => getGrid .O T
          | .E1 => getGrid .E1 T
          | .E2 => getGrid .E2 T
          | _ => (List.range T.size).flatMap fun i => (List.range T.size).map fun j => [i, j]) := by
    intro l
    induction l with
    | nil => exact Primrec.const []
    | cons idx tl ih =>
      cases hsym : (FinEnum.equiv (α := superGridSig.Sym)).symm idx <;>
        simp only [List.map_cons, hsym]
      · exact Primrec.list_cons.comp (hgetGrid .O) ih
      · exact Primrec.list_cons.comp (hgetGrid .E1) ih
      · exact Primrec.list_cons.comp (hgetGrid .E2) ih
      · exact Primrec.list_cons.comp htot ih
      · exact Primrec.list_cons.comp htot ih
      · exact Primrec.list_cons.comp htot ih
      · exact Primrec.list_cons.comp htot ih
  refine (Primrec.pair hsize (hlist (List.finRange _))).of_eq fun T => ?_
  refine Prod.ext (finRelStructToRaw_fst (liftGridToSuperGrid T)).symm ?_
  rw [finRelStructToRaw_snd]
  refine List.map_congr_left fun idx _ => ?_
  have hgetSpec : ∀ s : GridSym,
      getGrid s T = (T.rels s).map fun t =>
        (List.finRange (gridSig.ar s)).map fun i => (t i).val := by
    intro s
    dsimp only [getGrid]
    rw [finRelStructToRaw_snd, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [(FinEnum.equiv (α := gridSig.Sym) s).isLt])]
    simp only [Option.getD_some, List.getElem_map]
    have hfin : (List.finRange (FinEnum.card gridSig.Sym))[(FinEnum.equiv (α :=
      gridSig.Sym) s).val]'(by
        rw [List.length_finRange]; exact (FinEnum.equiv (α := gridSig.Sym) s).isLt) =
        FinEnum.equiv s :=
      Fin.ext (by rw [List.getElem_finRange]; rfl)
    rw [hfin]
    cases s <;> rfl
  have htotEq :
      ((List.range T.size).flatMap fun i => (List.range T.size).map fun j => [i, j]) =
      ((List.finRange T.size).flatMap fun i => (List.finRange T.size).map fun j =>
        fin2Pair i j).map fun t => (List.finRange 2).map fun k => (t k).val := by
    have hfr : (List.finRange T.size).map Fin.val = List.range T.size :=
      List.ext_getElem (by simp) fun k _ _ => by simp
    rw [← hfr, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp [fin2Pair, List.finRange_succ]
  cases (FinEnum.equiv (α := superGridSig.Sym)).symm idx
  · exact hgetSpec .O
  · exact hgetSpec .E1
  · exact hgetSpec .E2
  · exact htotEq
  · exact htotEq
  · exact htotEq
  · exact htotEq

/-- **Proposition `prop:3-grid` (2)** (`main.tex:1334-1344`):
`Hom(Γ^+, ·)` is undecidable. -/
theorem not_computablePred_homSet_superGrid :
    ¬ ComputablePred (fun T : FinRelStruct superGridSig => T ∈ HomSet superGridStruct) := by
  intro hDec
  apply not_computablePred_homSet_grid
  refine ComputablePred.computable_of_manyOneReducible
    (q := fun T : FinRelStruct superGridSig => T ∈ HomSet superGridStruct)
    ⟨liftGridToSuperGrid, primrec_liftGridToSuperGrid.to_comp, fun T => ?_⟩ hDec
  exact (hasHom_superGrid_lift_iff T).symm

/-! ### Reusable One-Sided Deterministic Turing Machine & Folded `TM0` Kernel -/

section OneSideKernel

/-- Head movement direction for a one-sided Turing machine. -/
inductive OneMove where
  /-- Move left (saturating at 0). -/
  | left
  /-- Stay in place. -/
  | stay
  /-- Move right. -/
  | right
  deriving DecidableEq

instance : Fintype OneMove :=
  ⟨{.left, .stay, .right}, fun d => by cases d <;> simp⟩

/-- Apply a one-sided head movement to a tape cell index. -/
@[expose] def OneMove.apply : OneMove → ℕ → ℕ
  | .left, i => i.pred
  | .stay, i => i
  | .right, i => i + 1

@[simp] theorem OneMove.apply_left (i : ℕ) : OneMove.left.apply i = i - 1 := Nat.pred_eq_sub_one
@[simp] theorem OneMove.apply_stay (i : ℕ) : OneMove.stay.apply i = i := rfl
@[simp] theorem OneMove.apply_right (i : ℕ) : OneMove.right.apply i = i + 1 := rfl

/-- Deterministic one-sided Turing machine on tape alphabet `S` and state set `Q`. -/
structure OneSideTM (S Q : Type) where
  /-- Blank tape symbol. -/
  blank : S
  /-- Initial control state. -/
  start : Q
  /-- Halting control state. -/
  halt : Q
  /-- Transition function `(q, s) ↦ (s', q', dir)`. -/
  step : Q → S → S × Q × OneMove

/-- Configuration of a one-sided Turing machine. -/
structure OneCfg (S Q : Type) where
  /-- Tape contents indexed by `ℕ`. -/
  tape : ℕ → S
  /-- Current head position. -/
  head : ℕ
  /-- Current control state. -/
  state : Q

/-- One-step transition on one-sided Turing machine configurations. -/
@[expose] def OneSideTM.nextCfg {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q) (c : OneCfg S Q) :
    OneCfg S Q :=
  if c.state = M.halt then c
  else
    let res := M.step c.state (c.tape c.head)
    { tape := fun i => if i = c.head then res.1 else c.tape i
      head := res.2.2.apply c.head
      state := res.2.1 }

/-- A halted configuration is fixed by `OneSideTM.nextCfg`. -/
theorem OneSideTM.nextCfg_of_halt {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    {c : OneCfg S Q} (h : c.state = M.halt) : M.nextCfg c = c := by
  simp [OneSideTM.nextCfg, h]

/-- Transition formula for `OneSideTM.nextCfg` in a non-halting state. -/
theorem OneSideTM.nextCfg_of_ne_halt {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    {c : OneCfg S Q} (h : c.state ≠ M.halt) :
    M.nextCfg c =
      let res := M.step c.state (c.tape c.head)
      { tape := fun i => if i = c.head then res.1 else c.tape i
        head := res.2.2.apply c.head
        state := res.2.1 } := by
  simp [OneSideTM.nextCfg, h]

/-- Configuration after `t` steps from `initTape`. -/
@[expose] def OneSideTM.run {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q) (initTape : ℕ → S) :
    ℕ → OneCfg S Q
  | 0 => ⟨initTape, 0, M.start⟩
  | t + 1 => M.nextCfg (M.run initTape t)

@[simp] theorem OneSideTM.run_zero {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    (initTape : ℕ → S) : M.run initTape 0 = ⟨initTape, 0, M.start⟩ := rfl
@[simp] theorem OneSideTM.run_succ {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    (initTape : ℕ → S) (t : ℕ) : M.run initTape (t + 1) = M.nextCfg (M.run initTape t) := rfl

/-- Head position is bounded by the step count. -/
theorem OneSideTM.run_head_le {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    (initTape : ℕ → S) (t : ℕ) : (M.run initTape t).head ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    dsimp only [OneSideTM.run, OneSideTM.nextCfg]
    split_ifs
    · omega
    · cases (M.step (M.run initTape t).state
        ((M.run initTape t).tape (M.run initTape t).head)).2.2 <;>
        simp only [OneMove.apply, Nat.pred_eq_sub_one] <;> omega

/-- Tape cells at index `i ≥ t` remain equal to the initial tape. -/
theorem OneSideTM.run_tape_eq_of_gt {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    (initTape : ℕ → S) (t i : ℕ) (hi : t ≤ i) :
    (M.run initTape t).tape i = initTape i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [OneSideTM.run, OneSideTM.nextCfg]
    split_ifs
    · exact ih (by omega)
    · have hhd := M.run_head_le initTape t
      have hne : i ≠ (M.run initTape t).head := by omega
      simp only [hne, ↓reduceIte]
      exact ih (by omega)

/-- Tape cell annotation with boundary, plain symbol, or head+symbol. -/
inductive WCell (S Q : Type) where
  /-- Left tape boundary sentinel. -/
  | boundary
  /-- Plain tape cell without head. -/
  | plain (s : S)
  /-- Tape cell carrying the head in state `q`. -/
  | head (q : Q) (s : S)
  deriving DecidableEq

instance {S Q : Type} [Fintype S] [Fintype Q] : Fintype (WCell S Q) := by
  let e : WCell S Q ≃ Unit ⊕ S ⊕ (Q × S) :=
    { toFun
        | .boundary => .inl ()
        | .plain s => .inr (.inl s)
        | .head q s => .inr (.inr (q, s))
      invFun
        | .inl () => .boundary
        | .inr (.inl s) => .plain s
        | .inr (.inr (q, s)) => .head q s
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | s | ⟨q, s⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Annotated cell at tape index `i`. -/
@[expose] def OneCfg.cellAt {S Q : Type} (c : OneCfg S Q) (i : ℕ) : WCell S Q :=
  if i = c.head then .head c.state (c.tape i) else .plain (c.tape i)

@[simp] theorem OneCfg.cellAt_head {S Q : Type} (c : OneCfg S Q) :
    c.cellAt c.head = .head c.state (c.tape c.head) := by
  simp [OneCfg.cellAt]

theorem OneCfg.cellAt_of_eq {S Q : Type} (c : OneCfg S Q) {i : ℕ} (h : i = c.head) :
    c.cellAt i = .head c.state (c.tape i) := by
  simp [OneCfg.cellAt, h]

theorem OneCfg.cellAt_of_ne {S Q : Type} (c : OneCfg S Q) {i : ℕ} (h : i ≠ c.head) :
    c.cellAt i = .plain (c.tape i) := by
  simp [OneCfg.cellAt, h]

@[simp] theorem OneCfg.cellAt_ne_boundary {S Q : Type} (c : OneCfg S Q) (i : ℕ) :
    c.cellAt i ≠ .boundary := by
  unfold OneCfg.cellAt; split_ifs <;> simp

theorem OneCfg.cellAt_cases {S Q : Type} (c : OneCfg S Q) (i : ℕ) :
    (i = c.head ∧ c.cellAt i = .head c.state (c.tape i)) ∨
    (i ≠ c.head ∧ c.cellAt i = .plain (c.tape i)) := by
  by_cases h : i = c.head
  · exact Or.inl ⟨h, c.cellAt_of_eq h⟩
  · exact Or.inr ⟨h, c.cellAt_of_ne h⟩

/-- Annotated cell immediately to the left of index `i` (`boundary` at `0`). -/
@[expose] def OneCfg.cellAtLeft {S Q : Type} (c : OneCfg S Q) : ℕ → WCell S Q
  | 0 => .boundary
  | i + 1 => c.cellAt i

@[simp] theorem OneCfg.cellAtLeft_zero {S Q : Type} (c : OneCfg S Q) :
    c.cellAtLeft 0 = .boundary := rfl
@[simp] theorem OneCfg.cellAtLeft_succ {S Q : Type} (c : OneCfg S Q) (i : ℕ) :
    c.cellAtLeft (i + 1) = c.cellAt i := rfl

/-- Local 3-cell transition rule for a one-sided Turing machine. -/
@[expose] def localNext {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    (cL cC cR : WCell S Q) : WCell S Q :=
  match cC with
  | .boundary => .boundary
  | .head q s =>
    if q = M.halt then .head q s
    else
      let res := M.step q s
      match res.2.2 with
      | .stay => .head res.2.1 res.1
      | .left => match cL with | .boundary => .head res.2.1 res.1 | _ => .plain res.1
      | .right => .plain res.1
  | .plain s =>
    match cL with
    | .head q sL =>
      if q ≠ M.halt ∧ (M.step q sL).2.2 = .right then .head (M.step q sL).2.1 s
      else .plain s
    | _ =>
      match cR with
      | .head q sR =>
        if q ≠ M.halt ∧ (M.step q sR).2.2 = .left then .head (M.step q sR).2.1 s
        else .plain s
      | _ => .plain s

/-- The local 3-cell rule computes the next configuration cell-by-cell. -/
theorem localNext_eq_cellAt_nextCfg {S Q : Type} [DecidableEq Q] (M : OneSideTM S Q)
    (c : OneCfg S Q) (i : ℕ) :
    localNext M (c.cellAtLeft i) (c.cellAt i) (c.cellAt (i + 1)) = (M.nextCfg c).cellAt i := by
  by_cases hh : c.state = M.halt
  · simp only [OneSideTM.nextCfg, hh, ↓reduceIte, OneCfg.cellAt]
    by_cases hi : i = c.head
    · simp [hi, localNext]
    · cases i with
      | zero =>
        simp only [OneCfg.cellAtLeft, hi, ↓reduceIte, localNext]
        split_ifs <;> simp_all
      | succ k =>
        simp only [OneCfg.cellAtLeft, OneCfg.cellAt, hi, ↓reduceIte, localNext]
        split_ifs <;> simp_all
  · simp only [OneSideTM.nextCfg, hh, ↓reduceIte, OneCfg.cellAt]
    by_cases hi : i = c.head
    · subst hi
      simp only [↓reduceIte, localNext, hh]
      cases hmv : (M.step c.state (c.tape c.head)).2.2 with
      | stay => simp [OneMove.apply]
      | right => simp [OneMove.apply]
      | left =>
        cases hhd : c.head with
        | zero => simp [OneCfg.cellAtLeft, OneMove.apply]
        | succ k =>
          have hne : k + 1 ≠ (k + 1).pred := by simp
          simp only [OneCfg.cellAtLeft, OneCfg.cellAt, OneMove.apply, hne, ↓reduceIte]
          split_ifs <;> rfl
    · simp only [hi, ↓reduceIte, localNext]
      cases i with
      | zero =>
        simp only [OneCfg.cellAtLeft]
        by_cases h1 : 1 = c.head
        · simp only [h1]
          cases hmv : (M.step c.state (c.tape c.head)).2.2 with
          | left => rw [← h1] at hmv; simp [OneMove.apply, ← h1, hh, hmv]
          | stay => simp [OneMove.apply, hi, hh, hmv]
          | right => simp [OneMove.apply, hh, hmv]
        · simp only [h1, ↓reduceIte]
          have hne : (0 : ℕ) ≠ (M.step c.state (c.tape c.head)).2.2.apply c.head := by
            cases (M.step c.state (c.tape c.head)).2.2 <;>
              simp [OneMove.apply, Nat.pred_eq_sub_one] <;> omega
          simp [hne]
      | succ k =>
        simp only [OneCfg.cellAtLeft, OneCfg.cellAt]
        by_cases hk : k = c.head
        · simp only [hk, ↓reduceIte]
          cases hmv : (M.step c.state (c.tape c.head)).2.2 with
          | right => simp [OneMove.apply, ← hk, hh]
          | stay => simp [OneMove.apply]
          | left =>
            have hne : k + 1 ≠ k - 1 := by omega
            simp [OneMove.apply, Nat.pred_eq_sub_one, hne, ← hk]
        · simp only [hk, ↓reduceIte]
          by_cases hk2 : k + 2 = c.head
          · simp only [hk2, ↓reduceIte]
            cases hmv : (M.step c.state (c.tape c.head)).2.2 with
            | left => simp [OneMove.apply, ← hk2, hh]
            | stay => simp [OneMove.apply, hi]
            | right => simp [OneMove.apply, ← hk2]
          · simp only [hk2, ↓reduceIte]
            have hne : k + 1 ≠ (M.step c.state (c.tape c.head)).2.2.apply c.head := by
              cases (M.step c.state (c.tape c.head)).2.2 <;>
                simp [OneMove.apply, Nat.pred_eq_sub_one] <;> omega
            simp [hne]

/-- Folded one-sided state for a two-sided `TM0` machine: `run q isRight` runs state `q` on side
`isRight` (`true` = nonnegative half `0, 1, ...`, `false` = negative half `-1, -2, ...`), and
`done isRight` records the halting side. -/
inductive FoldState (Λ : Type) where
  /-- Running state `q` on half `isRight`. -/
  | run (q : Λ) (isRight : Bool)
  /-- Halted state on half `isRight`. -/
  | done (isRight : Bool)
  deriving DecidableEq

instance {Λ : Type} [Fintype Λ] : Fintype (FoldState Λ) := by
  let e : FoldState Λ ≃ (Λ × Bool) ⊕ Bool :=
    { toFun | .run q b => .inl (q, b) | .done b => .inr b
      invFun | .inl (q, b) => .run q b | .inr b => .done b
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by rcases s with ⟨q, b⟩ | b <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Folded one-sided tape cell `(atOrigin, leftHalf, rightHalf)` storing cell `-(i+1)` and cell `i`
of a two-sided `TM0` tape. -/
abbrev FoldSym (Γ : Type) := Bool × Γ × Γ

/-- Build the initial folded tape for a `TM0` input list `l : List Γ`. -/
@[expose] def foldInitTape {Γ : Type} [Inhabited Γ] (l : List Γ) (i : ℕ) : FoldSym Γ :=
  (decide (i = 0), default, l.getD i default)

@[simp] theorem foldInitTape_fst {Γ : Type} [Inhabited Γ] (l : List Γ) (i : ℕ) :
    (foldInitTape l i).1 = decide (i = 0) := rfl
@[simp] theorem foldInitTape_snd_fst {Γ : Type} [Inhabited Γ] (l : List Γ) (i : ℕ) :
    (foldInitTape l i).2.1 = default := rfl
@[simp] theorem foldInitTape_snd_snd {Γ : Type} [Inhabited Γ] (l : List Γ) (i : ℕ) :
    (foldInitTape l i).2.2 = l.getD i default := rfl

theorem foldInitTape_zero {Γ : Type} [Inhabited Γ] (l : List Γ) :
    foldInitTape l 0 = (true, default, l.getD 0 default) := rfl

theorem foldInitTape_of_ne_zero {Γ : Type} [Inhabited Γ] (l : List Γ) {i : ℕ} (hi : i ≠ 0) :
    foldInitTape l i = (false, default, l.getD i default) := by
  unfold foldInitTape; simp [hi]

/-- Initial folded finite list of cells for a `TM0` input `l` (length `max 1 l.length`). -/
@[expose] def foldInitList {Γ : Type} [Inhabited Γ] (l : List Γ) : List (FoldSym Γ) :=
  match l with
  | [] => [(true, default, default)]
  | a :: rest => (true, default, a) :: rest.map fun b => (false, default, b)

/-- Reading `foldInitList l` recovers `foldInitTape l`. -/
theorem foldInitList_getD {Γ : Type} [Inhabited Γ] (l : List Γ) (i : ℕ) :
    (foldInitList l).getD i (false, default, default) = foldInitTape l i := by
  cases l with
  | nil =>
    cases i with
    | zero => rfl
    | succ k => simp [foldInitList, foldInitTape]
  | cons a rest =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [foldInitList, foldInitTape, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_map, Nat.succ_ne_zero, decide_false]
      cases rest[k]? <;> rfl

/-- One-step folded transition of a `TM0` machine on `(atOrigin, leftHalf, rightHalf)`. -/
@[expose] def foldStep {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    FoldState Λ → FoldSym Γ → FoldSym Γ × FoldState Λ × OneMove
  | .done b, s => (s, .done b, .stay)
  | .run q isRight, (at0, sL, sR) =>
    let a := if isRight then sR else sL
    match M q a with
    | none => ((at0, sL, sR), .done isRight, .stay)
    | some (q', .write b) =>
      let sym' := if isRight then (at0, sL, b) else (at0, b, sR)
      (sym', .run q' isRight, .stay)
    | some (q', .move .right) =>
      if isRight then ((at0, sL, sR), .run q' true, .right)
      else if at0 then ((at0, sL, sR), .run q' true, .stay)
      else ((at0, sL, sR), .run q' false, .left)
    | some (q', .move .left) =>
      if !isRight then ((at0, sL, sR), .run q' false, .right)
      else if at0 then ((at0, sL, sR), .run q' false, .stay)
      else ((at0, sL, sR), .run q' true, .left)

/-- Signed tape coordinate of a folded head position. -/
@[expose] def foldAbs (isRight : Bool) (head : ℕ) : ℤ :=
  if isRight then (head : ℤ) else -((head : ℤ) + 1)

@[simp] theorem foldAbs_true (head : ℕ) : foldAbs true head = (head : ℤ) := rfl
@[simp] theorem foldAbs_false (head : ℕ) : foldAbs false head = -((head : ℤ) + 1) := rfl

/-- Simulation invariant relating a two-sided `TM0` configuration to a folded one-sided tape. -/
@[expose] def FoldMatch {Γ Λ : Type} [Inhabited Γ] (c : TM0.Cfg Γ Λ)
    (tape : ℕ → FoldSym Γ) (head : ℕ) (isRight : Bool) : Prop :=
  ∀ i : ℕ, tape i =
    (decide (i = 0),
     c.Tape.nth (-((i : ℤ) + 1) - foldAbs isRight head),
     c.Tape.nth ((i : ℤ) - foldAbs isRight head))

private theorem tape_nth_write {Γ : Type} [Inhabited Γ] (T : Tape Γ) (b : Γ) (z : ℤ) :
    (T.write b).nth z = if z = 0 then b else T.nth z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

private theorem tape_nth_move {Γ : Type} [Inhabited Γ] (T : Tape Γ) (d : Dir) (z : ℤ) :
    (T.move d).nth z = T.nth (z + match d with | .left => -1 | .right => 1) := by
  cases d
  · rcases T with ⟨h, L, R⟩
    cases z with
    | ofNat n =>
      cases n with
      | zero =>
        change L.head = L.nth 0
        exact (ListBlank.nth_zero L).symm
      | succ k =>
        cases k with
        | zero => simp [Tape.move, Tape.nth]
        | succ m =>
          dsimp only [Tape.move, Tape.nth]
          have h1 : (Int.ofNat (m + 1 + 1) + -1 : ℤ) = Int.ofNat (m + 1) := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [h1]
          simp
    | negSucc n =>
      dsimp only [Tape.move, Tape.nth]
      have h1 : Int.negSucc n + -1 = Int.negSucc (n + 1) := by omega
      rw [h1]
      simp
  · rcases T with ⟨h, L, R⟩
    cases z with
    | ofNat n =>
      dsimp only [Tape.move, Tape.nth]
      have h1 : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h1]
      cases n with
      | zero =>
        change R.head = R.nth 0
        exact (ListBlank.nth_zero R).symm
      | succ k => simp
    | negSucc n =>
      cases n with
      | zero => simp [Tape.move, Tape.nth]
      | succ k =>
        dsimp only [Tape.move, Tape.nth]
        have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        rw [h1]
        simp

/-- Initial `TM0` configuration matches `foldInitTape`. -/
theorem foldMatch_init {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (l : List Γ) :
    FoldMatch (TM0.init l : TM0.Cfg Γ Λ) (foldInitTape l) 0 true := by
  intro i
  simp only [foldInitTape, foldAbs, ↓reduceIte, Nat.cast_zero, sub_zero, Prod.mk.injEq, true_and]
  constructor
  · have h1 : -((i : ℤ) + 1) = Int.negSucc i := by omega
    rw [h1]
    simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.nth]
  · cases l with
    | nil =>
      cases i with
      | zero => simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.nth]
      | succ k => simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.nth]
    | cons a rest =>
      cases i with
      | zero => simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.nth]
      | succ k =>
        simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.nth, List.getD_eq_getElem?_getD,
          ListBlank.tail_mk, ListBlank.nth_mk, List.getI_eq_getElem?_getD]

/-- One step of `foldStep` simulates one step of `TM0.step`. -/
theorem foldStep_sim {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)
    {c : TM0.Cfg Γ Λ} {tape : ℕ → FoldSym Γ} {head : ℕ} {isRight : Bool}
    (hm : FoldMatch c tape head isRight) :
    let res := foldStep M (.run c.q isRight) (tape head)
    let tape' := fun i => if i = head then res.1 else tape i
    let head' := res.2.2.apply head
    match TM0.step M c with
    | none => res.2.1 = .done isRight ∧ tape' = tape ∧ head' = head
    | some c' => ∃ isRight', res.2.1 = .run c'.q isRight' ∧ FoldMatch c' tape' head' isRight' := by
  have hhd := hm head
  have hread : (if isRight then (tape head).2.2 else (tape head).2.1) = c.Tape.head := by
    rw [hhd]
    cases isRight <;> simp [foldAbs, Tape.nth]
  simp only [foldStep, hread, TM0.step]
  rcases hM : M c.q c.Tape.head with _ | ⟨q', stmt⟩
  · simp only [Option.map_none]
    refine ⟨trivial, ?_, rfl⟩
    funext i
    split_ifs with hi
    · subst hi; rfl
    · rfl
  · cases stmt with
    | write b =>
      simp only [Option.map_some]
      refine ⟨isRight, rfl, fun i => ?_⟩
      dsimp only
      by_cases hi : i = head
      · subst hi
        simp only [↓reduceIte, hhd, tape_nth_write, OneMove.apply]
        cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte, foldAbs, Prod.mk.injEq,
          true_and]
        · exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
        · exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
      · simp only [hi, ↓reduceIte, hm i, tape_nth_write, OneMove.apply, Prod.mk.injEq, true_and]
        cases isRight <;> simp only [foldAbs, Bool.false_eq_true, ↓reduceIte]
        · exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
        · exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
    | move d =>
      simp only [Option.map_some]
      have hpair : ∀ x : FoldSym Γ, (x.1, x.2.1, x.2.2) = x := fun _ => rfl
      cases d with
      | right =>
        cases isRight with
        | true =>
          refine ⟨true, rfl, fun i => ?_⟩
          simp only [↓reduceIte]
          have h1 : (if i = head then ((tape head).1, (tape head).2.1, (tape head).2.2)
              else tape i) = tape i := by
            rw [hpair]; split_ifs with hi <;> [subst hi; skip] <;> rfl
          rw [h1, hm i]
          simp only [tape_nth_move, foldAbs, ↓reduceIte, OneMove.apply, Nat.cast_add, Nat.cast_one,
            Prod.mk.injEq, true_and]
          constructor <;> congr 1 <;> omega
        | false =>
          by_cases h0 : head = 0
          · subst h0
            have hat0 : (tape 0).1 = true := by rw [hm 0]; rfl
            simp only [Bool.false_eq_true, ↓reduceIte, hat0]
            refine ⟨true, rfl, fun i => ?_⟩
            dsimp only
            have h1 : (if i = 0 then (true, (tape 0).2.1, (tape 0).2.2) else tape i) = tape i := by
              rw [← hat0, hpair]; split_ifs with hi <;> [subst hi; skip] <;> rfl
            rw [h1, hm i]
            simp only [tape_nth_move, foldAbs, Bool.false_eq_true, ↓reduceIte, OneMove.apply,
              Nat.cast_zero, Prod.mk.injEq, true_and]
            constructor <;> congr 1
          · have hat0 : (tape head).1 = false := by rw [hm head]; simp [h0]
            simp only [Bool.false_eq_true, ↓reduceIte, hat0]
            refine ⟨false, rfl, fun i => ?_⟩
            dsimp only
            have h1 : (if i = head then (false, (tape head).2.1, (tape head).2.2) else tape i) =
                tape i := by
              rw [← hat0, hpair]; split_ifs with hi <;> [subst hi; skip] <;> rfl
            rw [h1, hm i]
            simp only [tape_nth_move, foldAbs, Bool.false_eq_true, ↓reduceIte, OneMove.apply,
              Prod.mk.injEq, true_and]
            have hpred : ((head.pred : ℕ) : ℤ) = (head : ℤ) - 1 := by
              rw [Nat.pred_eq_sub_one]; omega
            rw [hpred]
            constructor <;> congr 1 <;> omega
      | left =>
        cases isRight with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          refine ⟨false, rfl, fun i => ?_⟩
          dsimp only
          have h1 : (if i = head then ((tape head).1, (tape head).2.1, (tape head).2.2)
              else tape i) = tape i := by
            rw [hpair]; split_ifs with hi <;> [subst hi; skip] <;> rfl
          rw [h1, hm i]
          simp only [tape_nth_move, foldAbs, Bool.false_eq_true, ↓reduceIte, OneMove.apply,
            Nat.cast_add, Nat.cast_one, Prod.mk.injEq, true_and]
          constructor <;> congr 1 <;> omega
        | true =>
          by_cases h0 : head = 0
          · subst h0
            have hat0 : (tape 0).1 = true := by rw [hm 0]; rfl
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hat0]
            refine ⟨false, rfl, fun i => ?_⟩
            dsimp only
            have h1 : (if i = 0 then (true, (tape 0).2.1, (tape 0).2.2) else tape i) = tape i := by
              rw [← hat0, hpair]; split_ifs with hi <;> [subst hi; skip] <;> rfl
            rw [h1, hm i]
            simp only [tape_nth_move, foldAbs, Bool.false_eq_true, ↓reduceIte, OneMove.apply,
              Nat.cast_zero, Prod.mk.injEq, true_and]
            constructor <;> congr 1 <;> omega
          · have hat0 : (tape head).1 = false := by rw [hm head]; simp [h0]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hat0]
            refine ⟨true, rfl, fun i => ?_⟩
            dsimp only
            have h1 : (if i = head then (false, (tape head).2.1, (tape head).2.2) else tape i) =
                tape i := by
              rw [← hat0, hpair]; split_ifs with hi <;> [subst hi; skip] <;> rfl
            rw [h1, hm i]
            simp only [tape_nth_move, foldAbs, ↓reduceIte, OneMove.apply, Prod.mk.injEq, true_and]
            have hpred : ((head.pred : ℕ) : ℤ) = (head : ℤ) - 1 := by
              rw [Nat.pred_eq_sub_one]; omega
            rw [hpred]
            constructor <;> congr 1 <;> omega

/-- Collapse the two `done` states of `foldStep` into a single halting state
`none : Option (Λ × Bool)` when only termination (not the post-halting tape) is needed. -/
@[expose] def foldTM0 {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    OneSideTM (FoldSym Γ) (Option (Λ × Bool)) where
  blank := (false, default, default)
  start := some (default, true)
  halt := none
  step
    | none, s => (s, none, .stay)
    | some (q, b), s =>
      let res := foldStep M (.run q b) s
      match res.2.1 with
      | .run q' b' => (res.1, some (q', b'), res.2.2)
      | .done _ => (res.1, none, res.2.2)

@[simp] theorem foldTM0_blank {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    (foldTM0 M).blank = (false, default, default) := rfl
@[simp] theorem foldTM0_start {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    (foldTM0 M).start = some (default, true) := rfl
@[simp] theorem foldTM0_halt {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    (foldTM0 M).halt = none := rfl

private def tm0StepIter {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) : ℕ → Option (TM0.Cfg Γ Λ)
  | 0 => some (TM0.init l)
  | t + 1 => (tm0StepIter M l t).bind (TM0.step M)

/-- `foldTM0 M` halts iff `TM0.eval M l` terminates. -/
theorem foldTM0_halts_iff {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) :
    (∃ t, ((foldTM0 M).run (foldInitTape l) t).state = none) ↔ (TM0.eval M l).Dom := by
  have hinv : ∀ t : ℕ,
      match tm0StepIter M l t with
      | some c => ∃ b, ((foldTM0 M).run (foldInitTape l) t).state = some (c.q, b) ∧
          FoldMatch c ((foldTM0 M).run (foldInitTape l) t).tape
            ((foldTM0 M).run (foldInitTape l) t).head b
      | none => ((foldTM0 M).run (foldInitTape l) t).state = none := by
    intro t
    induction t with
    | zero => exact ⟨true, rfl, foldMatch_init l⟩
    | succ t ih =>
      dsimp only [tm0StepIter, OneSideTM.run, OneSideTM.nextCfg]
      cases hst : tm0StepIter M l t with
      | none =>
        rw [hst] at ih
        have hhalt : ((foldTM0 M).run (foldInitTape l) t).state = (foldTM0 M).halt := ih
        simp only [Option.bind_none, hhalt, ↓reduceIte]
        rfl
      | some c =>
        rw [hst] at ih
        obtain ⟨b, hq, hm⟩ := ih
        have hne : ((foldTM0 M).run (foldInitTape l) t).state ≠ (foldTM0 M).halt := by
          rw [hq]; simp [foldTM0]
        simp only [Option.bind_some, hne, ↓reduceIte]
        have hstep_eq : (foldTM0 M).step ((foldTM0 M).run (foldInitTape l) t).state
            (((foldTM0 M).run (foldInitTape l) t).tape ((foldTM0 M).run (foldInitTape l) t).head) =
            let res := foldStep M (.run c.q b)
              (((foldTM0 M).run (foldInitTape l) t).tape ((foldTM0 M).run (foldInitTape l) t).head)
            match res.2.1 with
            | .run q' b' => (res.1, some (q', b'), res.2.2)
            | .done _ => (res.1, none, res.2.2) := by
          rw [hq]; rfl
        have hsim := foldStep_sim M hm
        cases hnext : TM0.step M c with
        | none =>
          rw [hnext] at hsim
          rw [hstep_eq]
          simp [hsim.1]
        | some c' =>
          rw [hnext] at hsim
          obtain ⟨b', hq', hm'⟩ := hsim
          refine ⟨b', ?_, ?_⟩
          · rw [hstep_eq]; simp [hq']
          · rw [hstep_eq]; simp only [hq']; exact hm'
  rw [TM0.eval_dom_iff]
  constructor
  · rintro ⟨t, ht⟩
    have hnone : tm0StepIter M l t = none := by
      have hi := hinv t
      cases hst : tm0StepIter M l t with
      | none => rfl
      | some c =>
        rw [hst] at hi
        obtain ⟨b, hq, _⟩ := hi
        rw [ht] at hq; cases hq
    have hreach : ∀ k c, tm0StepIter M l k = some c → Reaches (TM0.step M) (TM0.init l) c := by
      intro k
      induction k with
      | zero => intro c hc; cases hc; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro c hc
        dsimp only [tm0StepIter] at hc
        cases hk : tm0StepIter M l k with
        | none => rw [hk] at hc; cases hc
        | some c0 =>
          rw [hk, Option.bind_some] at hc
          exact (ih c0 hk).tail hc
    suffices ∀ k, tm0StepIter M l k = none → TM0.Halts M l from this t hnone
    intro k
    induction k with
    | zero => intro h; cases h
    | succ k ih =>
      intro hk1
      cases hk : tm0StepIter M l k with
      | none => exact ih hk
      | some c =>
        refine ⟨c, hreach k c hk, ?_⟩
        dsimp only [tm0StepIter] at hk1
        rwa [hk, Option.bind_some] at hk1
  · rintro ⟨c, hreach, hhalt⟩
    have hex : ∀ c0, Reaches (TM0.step M) (TM0.init l) c0 → ∃ k, tm0StepIter M l k = some c0 := by
      intro c0 hr
      induction hr with
      | refl => exact ⟨0, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, by dsimp only [tm0StepIter]; rw [hk, Option.bind_some]; exact hstep⟩
    obtain ⟨k, hk⟩ := hex c hreach
    have hk1 : tm0StepIter M l (k + 1) = none := by
      dsimp only [tm0StepIter]; rw [hk, Option.bind_some]; exact hhalt
    refine ⟨k + 1, ?_⟩
    have hi := hinv (k + 1)
    rwa [hk1] at hi

end OneSideKernel

end Papers.arxiv_2504_04639
