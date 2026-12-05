module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zzyv Zzyzek, "Punch Out Model Synthesis: A
   Stochastic Algorithm for Constraint Based Tiling Generation", arXiv:2501.14786,
   https://arxiv.org/abs/2501.14786. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.WangTile.Basic
public import CslibFrontier.Logics.Propositional.CSP
public import Papers.arxiv_2501_14786.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.WangTile.Compactness
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Data.List.GetD

/-!
# Wang Tilings, Binary CSP Equivalence, and NP-Completeness of Finite-Grid CBTG

This module formalizes the foundational complexity and equivalence statements in Sections 1.2 and
2.1 (`main.tex:131-140, 166-170`), directly bridging to the
upstream `CslibFrontier` Wang-tile, CSP, and polynomial-time complexity libraries:

1. **Wang tiling equivalence (`main.tex:166-170`)**: finite Wang rectangles
   (`Cslib.WangTile.Rectangle`) correspond 1:1 to 2D free-boundary CBTG realizations, and by
   upstream compactness (`Cslib.WangTile.tilesPlane_iff_squares`), a finite Wang palette tiles the
   plane iff every positive square CBTG grid is solvable.
2. **Binary CSP equivalence (`main.tex:131-137`)**: every finite CBTG problem over arbitrary
   boundary conditions (`free`, `hard`, `wrap`) translates equivalently into a binary (`k = 2`)
   `Cslib.Logic.PL.CSP` instance (`Cslib.Logic.PL.CSP.KCSP 2`).
3. **NP-completeness of finite-grid 2D CBTG (`main.tex:137-138`)**: finite 2D hard-boundary CBTG
   solvability (`CBTGLang`, defined directly via `CBTGSolvable`) is in `NP` (with row-major
   realization witnesses) and `NP`-hard via a polynomial-time many-one reduction from `SAT`
   (`Cslib.Complexity.CookLevin.SAT_npHard`), yielding `Cslib.Complexity.NPComplete`.

## Main definitions

* `Papers.arxiv_2501_14786.wangTileConstraint`: CBTG `TileConstraint` induced by a finite Wang
  tile palette.
* `Papers.arxiv_2501_14786.CBTGRel`, `cbtgCSPSem`, `cbtgToCSP`: binary CSP translation into
  `Cslib.Logic.PL.CSP`.
* `Papers.arxiv_2501_14786.CBTGInstance`, `encCBTGInstance`, `CBTGLang`, `satToCBTG`:
  decision problem for 2D hard-boundary CBTG and polynomial-time reduction from `SAT`.

## Main results

* `wangRectangle_iff_cbtgSolvable`, `wangTilesPlane_iff_cbtgSolvable`: exact bridge to
  `Cslib.WangTile.Rectangle` and `Cslib.WangTile.TilesPlane`.
* `cbtgSolvable_iff_csp_satisfiable`, `cbtgSolvable_iff_mem_KCSP`: exact equivalence with
  `Cslib.Logic.PL.CSP.Satisfiable` and `Cslib.Logic.PL.CSP.KCSP 2`.
* `cbtgLang_mem_NP`, `polyTimeReducible_SAT_CBTG`, `cbtg_npHard`, `cbtg_npComplete`:
  `Cslib.Complexity.NPComplete encCBTGInstance CBTGLang`.
-/

public section

namespace Papers.arxiv_2501_14786

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Equivalence with Wang tilings (`Cslib.WangTile`, `main.tex:166-170`) -/

/-- The CBTG pairwise adjacency constraint induced by a finite Wang tile palette `τ`:
east/west (`+X`/`-X`) match `right = left`, north/south (`+Y`/`-Y`) match `top = bottom`,
and Z-adjacencies are unconstrained. -/
def wangTileConstraint (τ : List Cslib.WangTile) :
    TileConstraint { t : Cslib.WangTile // t ∈ τ } where
  allowed d t₁ t₂ :=
    match d with
    | .posX => t₁.1.right == t₂.1.left
    | .negX => t₁.1.left == t₂.1.right
    | .posY => t₁.1.top == t₂.1.bottom
    | .negY => t₁.1.bottom == t₂.1.top
    | .posZ | .negZ => true
  symm d t₁ t₂ := by
    cases d <;> first | rfl | (rw [Bool.eq_iff_iff]; simp only [Dir.opp_posX, Dir.opp_negX,
      Dir.opp_posY, Dir.opp_negY, beq_iff_eq]; exact eq_comm)

/-- **Wang Rectangle–CBTG Equivalence (`main.tex:166-170`)**: a finite Wang tile palette `τ` admits
a matching `w × h` rectangle (`Cslib.WangTile.Rectangle`) if and only if the induced 2D CBTG
problem on `⟨w, h, 1⟩` with free boundaries is solvable. -/
theorem wangRectangle_iff_cbtgSolvable (τ : List Cslib.WangTile) (w h : ℕ) :
    Nonempty (Cslib.WangTile.Rectangle τ w h) ↔
      CBTGSolvable (wangTileConstraint τ) BoundaryCond.free ⟨w, h, 1⟩ := by
  rw [cbtgSolvable_iff]
  constructor
  · rintro ⟨R⟩
    refine ⟨fun c ↦ ⟨R.tile c.1 c.2.1, R.mem c.1 c.2.1⟩, ?_⟩
    rw [isValidRealization_free_iff]
    intro ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩ d ⟨⟨x', hxl'⟩, ⟨y', hyl'⟩, ⟨z', hzl'⟩⟩ hnb
    dsimp only at hxl hyl hzl hxl' hyl' hzl'
    cases d <;> simp only [GridDims.neighbor_posX, GridDims.neighbor_negX,
      GridDims.neighbor_posY, GridDims.neighbor_negY, GridDims.neighbor_posZ,
      GridDims.neighbor_negZ] at hnb <;> split_ifs at hnb <;>
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hnb
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      simp only [wangTileConstraint, beq_iff_eq]
      exact R.horizontal ⟨x, hxl⟩ ⟨y, hyl⟩ hxl'
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      simp only [wangTileConstraint, beq_iff_eq]
      have hx' : x - 1 + 1 < w := by omega
      have hEq := R.horizontal ⟨x - 1, hxl'⟩ ⟨y, hyl⟩ hx'
      have hFin : (⟨x - 1 + 1, hx'⟩ : Fin w) = ⟨x, hxl⟩ := Fin.ext (show x - 1 + 1 = x by omega)
      rw [hFin] at hEq
      exact hEq.symm
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      simp only [wangTileConstraint, beq_iff_eq]
      exact R.vertical ⟨x, hxl⟩ ⟨y, hyl⟩ hyl'
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      simp only [wangTileConstraint, beq_iff_eq]
      have hy' : y - 1 + 1 < h := by omega
      have hEq := R.vertical ⟨x, hxl⟩ ⟨y - 1, hyl'⟩ hy'
      have hFin : (⟨y - 1 + 1, hy'⟩ : Fin h) = ⟨y, hyl⟩ := Fin.ext (show y - 1 + 1 = y by omega)
      rw [hFin] at hEq
      exact hEq.symm
    · omega
    · omega
  · rintro ⟨σ, hVal⟩
    have hVal' := isValidRealization_free_iff.mp hVal
    let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
    refine ⟨{
      tile := fun i j ↦ (σ (i, j, z0)).1
      mem := fun i j ↦ (σ (i, j, z0)).2
      horizontal := fun i j hi ↦ by
        have hnb : (⟨w, h, 1⟩ : GridDims).neighbor (i, j, z0) .posX =
            some (⟨i.val + 1, hi⟩, j, z0) := by
          rw [GridDims.neighbor_posX, dite_eq_left hi]
        have hall := hVal' (i, j, z0) .posX (⟨i.val + 1, hi⟩, j, z0) hnb
        simpa [wangTileConstraint] using hall
      vertical := fun i j hj ↦ by
        have hnb : (⟨w, h, 1⟩ : GridDims).neighbor (i, j, z0) .posY =
            some (i, ⟨j.val + 1, hj⟩, z0) := by
          rw [GridDims.neighbor_posY, dite_eq_left hj]
        have hall := hVal' (i, j, z0) .posY (i, ⟨j.val + 1, hj⟩, z0) hnb
        simpa [wangTileConstraint] using hall
    }⟩

/-- **Plane Wang Tiling Compactness via CBTG (`main.tex:166-170`)**: a finite Wang tile palette `τ`
tiles the integer plane (`Cslib.WangTile.TilesPlane`) if and only if every positive finite square
2D CBTG grid `⟨n + 1, n + 1, 1⟩` is solvable. -/
theorem wangTilesPlane_iff_cbtgSolvable (τ : List Cslib.WangTile) :
    Cslib.WangTile.TilesPlane τ ↔
      ∀ n : ℕ, CBTGSolvable (wangTileConstraint τ) BoundaryCond.free ⟨n + 1, n + 1, 1⟩ := by
  rw [Cslib.WangTile.tilesPlane_iff_squares]
  exact forall_congr' fun n ↦ wangRectangle_iff_cbtgSolvable τ (n + 1) (n + 1)

/-! ### Part 2: Exact equivalence with binary CSP (`Cslib.Logic.PL.CSP`, `main.tex:131-137`) -/

/-- Relation symbols for translating a CBTG instance into a binary `Cslib.Logic.PL.CSP`:
`adj d` checks pairwise compatibility across a directed step `d`, and `bdy d` checks a unary
hard-boundary face condition along `d`. -/
inductive CBTGRel : Type
  /-- Binary neighbor-adjacency relation along direction `d`. -/
  | adj (d : Dir)
  /-- Unary hard-boundary compatibility relation along direction `d`. -/
  | bdy (d : Dir)
  deriving DecidableEq, Repr

/-- Semantics of `CBTGRel` over tile alphabet `Tile`, matching `TileConstraint` and
`BoundaryCond`. -/
@[expose] def cbtgCSPSem {Tile : Type*} (C : TileConstraint Tile) (bc : BoundaryCond Tile) :
    CBTGRel → List Tile → Bool
  | .adj d, [t₁, t₂] => C.allowed d t₁ t₂
  | .bdy d, [t] =>
      match bc with
      | .hard z => C.allowed d t z
      | _ => true
  | _, _ => false

private def allDirsList : List Dir :=
  [.posX, .negX, .posY, .negY, .posZ, .negZ]

private lemma mem_allDirsList (d : Dir) : d ∈ allDirsList := by
  cases d <;> simp [allDirsList]

private def allCellsList (N : GridDims) : List (Cell N) :=
  (List.finRange N.nx).flatMap fun x ↦
    (List.finRange N.ny).flatMap fun y ↦
      (List.finRange N.nz).map fun z ↦ (x, y, z)

private lemma mem_allCellsList {N : GridDims} (c : Cell N) : c ∈ allCellsList N := by
  rcases c with ⟨x, y, z⟩
  simp only [allCellsList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨x, y, z, rfl⟩

/-- Binary (`arity ≤ 2`) `Cslib.Logic.PL.CSP` encoding of a CBTG problem on grid `N` under boundary
condition `bc`. -/
def cbtgToCSP {Tile : Type*} (bc : BoundaryCond Tile) (N : GridDims) :
    CSP CBTGRel (Cell N) :=
  (allCellsList N).flatMap fun c ↦
    allDirsList.flatMap fun d ↦
      match bc with
      | .free =>
          match N.neighbor c d with
          | some c' => [⟨.adj d, [c, c']⟩]
          | none => []
      | .hard _ =>
          match N.neighbor c d with
          | some c' => [⟨.adj d, [c, c']⟩]
          | none => [⟨.bdy d, [c]⟩]
      | .wrap => [⟨.adj d, [c, N.wrapNeighbor c d]⟩]

/-- Every constraint emitted by `cbtgToCSP` has scope length at most `2` (binary CSP). -/
theorem cbtgToCSP_scope_le_two {Tile : Type*} (bc : BoundaryCond Tile) (N : GridDims) :
    ∀ con ∈ cbtgToCSP bc N, con.scope.length ≤ 2 := by
  intro con hcon
  simp only [cbtgToCSP, List.mem_flatMap] at hcon
  rcases hcon with ⟨c, _, d, _, hmem⟩
  cases bc with
  | free =>
      cases hnb : N.neighbor c d <;> simp only [hnb, List.not_mem_nil, List.mem_singleton] at hmem
      subst hmem; simp
  | hard z =>
      cases hnb : N.neighbor c d <;>
        simp only [hnb, List.mem_singleton] at hmem <;> (subst hmem; simp)
  | wrap =>
      simp only [List.mem_singleton] at hmem; subst hmem; simp

/-- A realization `σ` satisfies `cbtgToCSP bc N` iff it is a valid CBTG realization. -/
theorem cbtgToCSP_eval_iff {Tile : Type*} (C : TileConstraint Tile) (bc : BoundaryCond Tile)
    {N : GridDims} (σ : Cell N → Tile) :
    (cbtgToCSP bc N).eval (cbtgCSPSem C bc) σ = true ↔ IsValidRealization C bc σ := by
  simp only [CSP.eval, List.all_eq_true, cbtgToCSP, List.mem_flatMap, Constraint.eval]
  cases bc with
  | free =>
      rw [isValidRealization_free_iff]
      constructor
      · intro h c d c' hnb
        have hcon := h ⟨.adj d, [c, c']⟩
          ⟨c, mem_allCellsList c, d, mem_allDirsList d, by simp [hnb]⟩
        simpa [cbtgCSPSem] using hcon
      · intro h con ⟨c, _, d, _, hmem⟩
        cases hnb : N.neighbor c d with
        | none => simp only [hnb, List.not_mem_nil] at hmem
        | some c' =>
            simp only [hnb, List.mem_singleton] at hmem; subst hmem
            simpa [cbtgCSPSem] using h c d c' hnb
  | hard z =>
      rw [isValidRealization_hard_iff]
      constructor
      · intro h c d
        cases hnb : N.neighbor c d with
        | none =>
            have hcon := h ⟨.bdy d, [c]⟩
              ⟨c, mem_allCellsList c, d, mem_allDirsList d, by simp [hnb]⟩
            simpa [cbtgCSPSem] using hcon
        | some c' =>
            have hcon := h ⟨.adj d, [c, c']⟩
              ⟨c, mem_allCellsList c, d, mem_allDirsList d, by simp [hnb]⟩
            simpa [cbtgCSPSem] using hcon
      · intro h con ⟨c, _, d, _, hmem⟩
        have hcd := h c d
        cases hnb : N.neighbor c d with
        | none =>
            simp only [hnb, List.mem_singleton] at hmem hcd; subst hmem
            simpa [cbtgCSPSem] using hcd
        | some c' =>
            simp only [hnb, List.mem_singleton] at hmem hcd; subst hmem
            simpa [cbtgCSPSem] using hcd
  | wrap =>
      rw [isValidRealization_wrap_iff]
      constructor
      · intro h c d
        have hcon := h ⟨.adj d, [c, N.wrapNeighbor c d]⟩
          ⟨c, mem_allCellsList c, d, mem_allDirsList d, by simp⟩
        simpa [cbtgCSPSem] using hcon
      · intro h con ⟨c, _, d, _, hmem⟩
        simp only [List.mem_singleton] at hmem; subst hmem
        simpa [cbtgCSPSem] using h c d

/-- **CBTG–CSP Equivalence (`main.tex:131-137`)**: a CBTG problem is solvable iff its binary CSP
translation is satisfiable (`Cslib.Logic.PL.CSP.Satisfiable`). -/
theorem cbtgSolvable_iff_csp_satisfiable {Tile : Type*} (C : TileConstraint Tile)
    (bc : BoundaryCond Tile) (N : GridDims) :
    CBTGSolvable C bc N ↔ (cbtgToCSP bc N).Satisfiable (cbtgCSPSem C bc) := by
  rw [cbtgSolvable_iff, CSP.Satisfiable]
  exact exists_congr fun σ ↦ (cbtgToCSP_eval_iff C bc σ).symm

/-- **CBTG as 2-CSP (`main.tex:131-137`)**: a CBTG problem is solvable iff `cbtgToCSP bc N` belongs
to the binary CSP language `Cslib.Logic.PL.CSP.KCSP 2`. -/
theorem cbtgSolvable_iff_mem_KCSP {Tile : Type*} (C : TileConstraint Tile)
    (bc : BoundaryCond Tile) (N : GridDims) :
    CBTGSolvable C bc N ↔ cbtgToCSP bc N ∈ CSP.KCSP 2 (cbtgCSPSem C bc) := by
  rw [cbtgSolvable_iff_csp_satisfiable, CSP.KCSP, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨cbtgToCSP_scope_le_two bc N, h⟩, And.right⟩

/-! ### Part 3: NP-completeness of finite 2D hard-boundary CBTG (`main.tex:137-138`) -/

/-- A finite 2D CBTG decision instance with hard boundary condition (`main.tex:116-140`):
grid dimensions `nx × ny` (`nz = 1`), `numTiles` tile indices `{0, …, numTiles - 1}`,
hard-boundary tile `zeroTile`, and explicit lists of allowed horizontal (`+X`) and vertical (`+Y`)
adjacent tile pairs. -/
@[ext]
structure CBTGInstance : Type where
  /-- Horizontal grid size `N_x`. -/
  nx : ℕ
  /-- Vertical grid size `N_y`. -/
  ny : ℕ
  /-- Number of distinct tiles `|D|`. -/
  numTiles : ℕ
  /-- Designated hard-boundary `"zero"` tile index. -/
  zeroTile : ℕ
  /-- Allowed `+X` adjacent tile pairs `(t₁, t₂)`. -/
  allowedX : List (ℕ × ℕ)
  /-- Allowed `+Y` adjacent tile pairs `(t₁, t₂)`. -/
  allowedY : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- The `TileConstraint (Fin inst.numTiles)` induced by `inst : CBTGInstance`. -/
def CBTGInstance.toTileConstraint (inst : CBTGInstance) : TileConstraint (Fin inst.numTiles) where
  allowed d t₁ t₂ :=
    match d with
    | .posX => decide ((t₁.val, t₂.val) ∈ inst.allowedX)
    | .negX => decide ((t₂.val, t₁.val) ∈ inst.allowedX)
    | .posY => decide ((t₁.val, t₂.val) ∈ inst.allowedY)
    | .negY => decide ((t₂.val, t₁.val) ∈ inst.allowedY)
    | .posZ | .negZ => true
  symm d t₁ t₂ := by
    cases d <;> rfl

/-- The 2D hard-boundary CBTG solvability decision language (`main.tex:137-138`), defined directly
in terms of `CBTGSolvable` on `⟨inst.nx, inst.ny, 1⟩` with `BoundaryCond.hard`. -/
def CBTGLang : Set CBTGInstance :=
  {inst | ∃ (_hx : 0 < inst.nx) (_hy : 0 < inst.ny) (hz : inst.zeroTile < inst.numTiles),
    CBTGSolvable inst.toTileConstraint (BoundaryCond.hard ⟨inst.zeroTile, hz⟩)
      ⟨inst.nx, inst.ny, 1⟩}

/-- Flatten `CBTGInstance` to its tuple of fields for polynomial-time encoding. -/
@[expose] def CBTGInstance.toTuple (inst : CBTGInstance) :
    ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (inst.nx, inst.ny, inst.numTiles, inst.zeroTile, inst.allowedX, inst.allowedY)

/-- Reconstruct `CBTGInstance` from its tuple of fields. -/
@[expose] def CBTGInstance.ofTuple :
    ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) → CBTGInstance :=
  fun (nx, ny, numTiles, zeroTile, allowedX, allowedY) ↦
    ⟨nx, ny, numTiles, zeroTile, allowedX, allowedY⟩

/-- Underlying framed tuple encoding for `CBTGInstance` (all dimensions, tile counts, and pair
entries in unary, matching the explicit grid-and-table representation of CBTG instances). -/
abbrev encCBTGTuple :
    ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList (encPair encUnary encUnary)) (encList (encPair encUnary encUnary))))))

/-- Standard framed encoding of `CBTGInstance` as a bit string. -/
def encCBTGInstance : CBTGInstance ↪ List Bool :=
  ⟨fun inst ↦ encCBTGTuple inst.toTuple, fun a b h ↦ by
    have ht := encCBTGTuple.injective h
    rcases a with ⟨nx₁, ny₁, nt₁, z₁, ax₁, ay₁⟩
    rcases b with ⟨nx₂, ny₂, nt₂, z₂, ax₂, ay₂⟩
    simp only [CBTGInstance.toTuple, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl⟩

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime CBTGInstance.toTuple encCBTGInstance encCBTGTuple :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_ofTuple :
    ComputableInPolyTime CBTGInstance.ofTuple encCBTGTuple encCBTGInstance :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

@[fun_prop]
private theorem polyTime_cbtg_nx {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CBTGInstance}
    (hf : ComputableInPolyTime f encIn encCBTGInstance) :
    ComputableInPolyTime (fun x ↦ (f x).nx) encIn encUnary :=
  (computableInPolyTime_toTuple.comp hf).fst'

@[fun_prop]
private theorem polyTime_cbtg_ny {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CBTGInstance}
    (hf : ComputableInPolyTime f encIn encCBTGInstance) :
    ComputableInPolyTime (fun x ↦ (f x).ny) encIn encUnary :=
  (computableInPolyTime_toTuple.comp hf).snd'.fst'

@[fun_prop]
private theorem polyTime_cbtg_numTiles {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CBTGInstance}
    (hf : ComputableInPolyTime f encIn encCBTGInstance) :
    ComputableInPolyTime (fun x ↦ (f x).numTiles) encIn encUnary :=
  (computableInPolyTime_toTuple.comp hf).snd'.snd'.fst'

@[fun_prop]
private theorem polyTime_cbtg_zeroTile {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CBTGInstance}
    (hf : ComputableInPolyTime f encIn encCBTGInstance) :
    ComputableInPolyTime (fun x ↦ (f x).zeroTile) encIn encUnary :=
  (computableInPolyTime_toTuple.comp hf).snd'.snd'.snd'.fst'

@[fun_prop]
private theorem polyTime_cbtg_allowedX {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CBTGInstance}
    (hf : ComputableInPolyTime f encIn encCBTGInstance) :
    ComputableInPolyTime (fun x ↦ (f x).allowedX) encIn (encList (encPair encUnary encUnary)) :=
  (computableInPolyTime_toTuple.comp hf).snd'.snd'.snd'.snd'.fst'

@[fun_prop]
private theorem polyTime_cbtg_allowedY {γ : Type} {encIn : γ ↪ List Bool} {f : γ → CBTGInstance}
    (hf : ComputableInPolyTime f encIn encCBTGInstance) :
    ComputableInPolyTime (fun x ↦ (f x).allowedY) encIn (encList (encPair encUnary encUnary)) :=
  (computableInPolyTime_toTuple.comp hf).snd'.snd'.snd'.snd'.snd'

@[fun_prop]
private theorem polyTime_cbtg_mk {γ : Type} {encIn : γ ↪ List Bool}
    {nx ny nt z : γ → ℕ} {ax ay : γ → List (ℕ × ℕ)}
    (hnx : ComputableInPolyTime nx encIn encUnary)
    (hny : ComputableInPolyTime ny encIn encUnary)
    (hnt : ComputableInPolyTime nt encIn encUnary)
    (hz : ComputableInPolyTime z encIn encUnary)
    (hax : ComputableInPolyTime ax encIn (encList (encPair encUnary encUnary)))
    (hay : ComputableInPolyTime ay encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x ↦ CBTGInstance.mk (nx x) (ny x) (nt x) (z x) (ax x) (ay x))
      encIn encCBTGInstance :=
  computableInPolyTime_ofTuple.comp
    (hnx.prod (hny.prod (hnt.prod (hz.prod (hax.prod hay)))))

/-! #### NP membership (`CBTGLang ∈ NP encCBTGInstance`) -/

/-- Polynomial-time row-major witness checker for `CBTGLang`: a witness `w : List ℕ` lists the
`inst.nx * inst.ny` tile indices at `(x, y, 0)` in index `y * inst.nx + x`. -/
def cbtgCheck (p : CBTGInstance × List ℕ) : Bool :=
  let inst := p.1
  let w := p.2
  decide (0 < inst.nx) &&
  decide (0 < inst.ny) &&
  decide (inst.zeroTile < inst.numTiles) &&
  decide (w.length = inst.nx * inst.ny) &&
  (w.all fun t ↦ decide (t < inst.numTiles)) &&
  ((List.range inst.ny).all fun y ↦
    decide ((inst.zeroTile, w.getD (y * inst.nx) 0) ∈ inst.allowedX) &&
    decide ((w.getD (y * inst.nx + (inst.nx - 1)) 0, inst.zeroTile) ∈ inst.allowedX) &&
    ((List.range (inst.nx - 1)).all fun x ↦
      decide ((w.getD (y * inst.nx + x) 0, w.getD (y * inst.nx + (x + 1)) 0) ∈ inst.allowedX))) &&
  ((List.range inst.nx).all fun x ↦
    decide ((inst.zeroTile, w.getD x 0) ∈ inst.allowedY) &&
    decide ((w.getD ((inst.ny - 1) * inst.nx + x) 0, inst.zeroTile) ∈ inst.allowedY) &&
    ((List.range (inst.ny - 1)).all fun y ↦
      decide ((w.getD (y * inst.nx + x) 0, w.getD ((y + 1) * inst.nx + x) 0) ∈ inst.allowedY)))

private lemma computableInPolyTime_cbtgCheck :
    ComputableInPolyTime cbtgCheck (encPair encCBTGInstance (encList encUnary)) encBool := by
  unfold cbtgCheck
  fun_prop

private lemma cbtgCheck_sound (inst : CBTGInstance) (w : List ℕ)
    (h : cbtgCheck (inst, w) = true) : inst ∈ CBTGLang := by
  simp only [cbtgCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hlen⟩, hrange⟩, hX⟩, hY⟩
  refine ⟨hx, hy, hz, cbtgSolvable_iff.mpr ?_⟩
  have hidxLt : ∀ (x : Fin inst.nx) (y : Fin inst.ny), y.val * inst.nx + x.val < w.length := by
    intro x y
    rw [hlen]
    have h1 : y.val + 1 ≤ inst.ny := y.isLt
    have h2 : (y.val + 1) * inst.nx ≤ inst.ny * inst.nx := Nat.mul_le_mul_right inst.nx h1
    have h3 : y.val * inst.nx + x.val < y.val * inst.nx + inst.nx := Nat.add_lt_add_left x.isLt _
    have h4 : y.val * inst.nx + inst.nx = (y.val + 1) * inst.nx := by rw [Nat.succ_mul]
    have h5 : inst.ny * inst.nx = inst.nx * inst.ny := Nat.mul_comm _ _
    omega
  have hgetLt : ∀ (x : Fin inst.nx) (y : Fin inst.ny),
      w.getD (y.val * inst.nx + x.val) 0 < inst.numTiles := fun x y ↦ by
    have hlt := hidxLt x y
    rw [List.getD_eq_getElem _ _ hlt]
    exact hrange _ (List.getElem_mem hlt)
  let σ : Cell ⟨inst.nx, inst.ny, 1⟩ → Fin inst.numTiles :=
    fun c ↦ ⟨w.getD (c.2.1.val * inst.nx + c.1.val) 0, hgetLt c.1 c.2.1⟩
  refine ⟨σ, isValidRealization_hard_iff.mpr fun ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩ d ↦ ?_⟩
  dsimp only at hxl hyl hzl
  cases d
  · rw [GridDims.neighbor_posX]; dsimp only
    split_ifs with hlt
    · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ]
      exact (hX y hyl).2 x (by omega)
    · have hxlast : x = inst.nx - 1 := by omega
      simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hxlast]
      exact (hX y hyl).1.2
  · rw [GridDims.neighbor_negX]; dsimp only
    split_ifs with hpos
    · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ]
      have hStep := (hX y hyl).2 (x - 1) (by omega)
      have hxEq : x - 1 + 1 = x := by omega
      simpa only [hxEq] using hStep
    · have hx0 : x = 0 := by omega
      simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hx0, Nat.add_zero]
      exact (hX y hyl).1.1
  · rw [GridDims.neighbor_posY]; dsimp only
    split_ifs with hlt
    · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ]
      exact (hY x hxl).2 y (by omega)
    · have hylast : y = inst.ny - 1 := by omega
      simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hylast]
      exact (hY x hxl).1.2
  · rw [GridDims.neighbor_negY]; dsimp only
    split_ifs with hpos
    · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ]
      have hStep := (hY x hxl).2 (y - 1) (by omega)
      have hyEq : y - 1 + 1 = y := by omega
      simpa only [hyEq] using hStep
    · have hy0 : y = 0 := by omega
      simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hy0, Nat.zero_mul,
        Nat.zero_add]
      exact (hY x hxl).1.1
  · rw [GridDims.neighbor_posZ]; split_ifs <;> rfl
  · rw [GridDims.neighbor_negZ]; split_ifs <;> rfl

private lemma encCBTGInstance_dims_le (inst : CBTGInstance) :
    inst.nx ≤ (encCBTGInstance inst).length ∧
    inst.ny ≤ (encCBTGInstance inst).length ∧
    inst.numTiles ≤ (encCBTGInstance inst).length := by
  simp only [encCBTGInstance, Function.Embedding.coeFn_mk, CBTGInstance.toTuple,
    length_encPair, encUnary_apply, List.length_replicate]
  omega

private lemma cbtgCheck_complete (inst : CBTGInstance) (h : inst ∈ CBTGLang) :
    ∃ w : List ℕ, cbtgCheck (inst, w) = true ∧
      (encList encUnary w).length ≤
        (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2).eval
          (encCBTGInstance inst).length := by
  rcases h with ⟨hx, hy, hz, hSolv⟩
  obtain ⟨σ, hVal⟩ := cbtgSolvable_iff.mp hSolv
  have hVal' := isValidRealization_hard_iff.mp hVal
  let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
  let row (y : ℕ) : List ℕ :=
    (List.range inst.nx).map fun x ↦
      if hxlt : x < inst.nx then
        if hylt : y < inst.ny then (σ (⟨x, hxlt⟩, ⟨y, hylt⟩, z0)).val else 0
      else 0
  let w : List ℕ := (List.range inst.ny).flatMap row
  have hrowLen : ∀ y, (row y).length = inst.nx := fun y ↦ by simp [row]
  have hwLen : w.length = inst.nx * inst.ny := by
    have hflat : ∀ (k : ℕ), ((List.range k).flatMap row).length = inst.nx * k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih,
            List.flatMap_singleton, hrowLen, Nat.mul_succ]
    exact hflat inst.ny
  have hgetW : ∀ {x y : ℕ} (hxl : x < inst.nx) (hyl : y < inst.ny),
      w.getD (y * inst.nx + x) 0 = (σ (⟨x, hxl⟩, ⟨y, hyl⟩, z0)).val := by
    have haux : ∀ (k : ℕ) {x y : ℕ} (hxl : x < inst.nx) (hyl : y < k) (hyN : y < inst.ny),
        ((List.range k).flatMap row).getD (y * inst.nx + x) 0 =
          (σ (⟨x, hxl⟩, ⟨y, hyN⟩, z0)).val := by
      intro k
      induction k with
      | zero => intro _ _ _ hyl; omega
      | succ k ih =>
          intro x y hxl hyl hyN
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hpreLen : ((List.range k).flatMap row).length = k * inst.nx := by
            have : ∀ n, ((List.range n).flatMap row).length = n * inst.nx := by
              intro n; induction n with
              | zero => simp
              | succ n ihn =>
                  rw [List.range_succ, List.flatMap_append, List.length_append, ihn,
                    List.flatMap_singleton, hrowLen, Nat.succ_mul]
            exact this k
          by_cases hyk : y < k
          · have hlt : y * inst.nx + x < ((List.range k).flatMap row).length := by
              rw [hpreLen]
              have h1 : (y + 1) * inst.nx ≤ k * inst.nx := Nat.mul_le_mul_right inst.nx hyk
              rw [Nat.succ_mul] at h1
              omega
            rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hlt (by simp)),
              List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
            exact ih hxl hyk hyN
          · have hyEq : y = k := by omega
            subst hyEq
            have hge : ((List.range y).flatMap row).length ≤ y * inst.nx + x := by
              rw [hpreLen]; omega
            have hlt : y * inst.nx + x < ((List.range y).flatMap row ++ row y).length := by
              rw [List.length_append, hpreLen, hrowLen]; omega
            rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hge]
            have hsub : y * inst.nx + x - ((List.range y).flatMap row).length = x := by
              rw [hpreLen]; omega
            simp only [row, List.getElem_map, List.getElem_range, hsub, hxl, hyN, dite_true]
    intro x y hxl hyl
    exact haux inst.ny hxl hyl hyl
  have hmemLt : ∀ t ∈ w, t < inst.numTiles := by
    intro t ht
    simp only [w, row, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    rcases ht with ⟨y, hyl, x, hxl, rfl⟩
    simp only [hxl, hyl, dite_true]
    exact (σ (⟨x, hxl⟩, ⟨y, hyl⟩, z0)).isLt
  refine ⟨w, ?_, ?_⟩
  · simp only [cbtgCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hwLen⟩, fun t ht ↦ hmemLt t ht⟩, ?_⟩, ?_⟩
    · intro y hyl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h0 := hVal' (⟨0, hx⟩, ⟨y, hyl⟩, z0) .negX
        rw [GridDims.neighbor_negX, dite_eq_right (by omega : ¬ 0 < 0)] at h0
        simpa [CBTGInstance.toTileConstraint, ← hgetW hx hyl] using h0
      · have hlast := hVal' (⟨inst.nx - 1, Nat.sub_lt hx Nat.one_pos⟩, ⟨y, hyl⟩, z0) .posX
        rw [GridDims.neighbor_posX, dite_eq_right (by omega : ¬ inst.nx - 1 + 1 < inst.nx)] at hlast
        simpa [CBTGInstance.toTileConstraint,
          ← hgetW (Nat.sub_lt hx Nat.one_pos) hyl] using hlast
      · intro x hxlt
        have hxl : x < inst.nx := by omega
        have hxl1 : x + 1 < inst.nx := by omega
        have hstep := hVal' (⟨x, hxl⟩, ⟨y, hyl⟩, z0) .posX
        rw [GridDims.neighbor_posX, dite_eq_left hxl1] at hstep
        simpa [CBTGInstance.toTileConstraint, ← hgetW hxl hyl, ← hgetW hxl1 hyl] using hstep
    · intro x hxl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h0 := hVal' (⟨x, hxl⟩, ⟨0, hy⟩, z0) .negY
        rw [GridDims.neighbor_negY, dite_eq_right (by omega : ¬ 0 < 0)] at h0
        have hget0 := hgetW hxl hy
        simp only [Nat.zero_mul, Nat.zero_add] at hget0
        simpa [CBTGInstance.toTileConstraint, ← hget0] using h0
      · have hlast := hVal' (⟨x, hxl⟩, ⟨inst.ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0) .posY
        rw [GridDims.neighbor_posY, dite_eq_right (by omega : ¬ inst.ny - 1 + 1 < inst.ny)] at hlast
        simpa [CBTGInstance.toTileConstraint,
          ← hgetW hxl (Nat.sub_lt hy Nat.one_pos)] using hlast
      · intro y hylt
        have hyl : y < inst.ny := by omega
        have hyl1 : y + 1 < inst.ny := by omega
        have hstep := hVal' (⟨x, hxl⟩, ⟨y, hyl⟩, z0) .posY
        rw [GridDims.neighbor_posY, dite_eq_left hyl1] at hstep
        simpa [CBTGInstance.toTileConstraint, ← hgetW hxl hyl, ← hgetW hxl hyl1] using hstep
  · rw [length_encList]
    have hsumLe : ∀ l : List ℕ, (∀ t ∈ l, t < inst.numTiles) →
        (l.map fun a ↦ 2 * (encUnary a).length + 1).sum ≤ l.length * (2 * inst.numTiles + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, encUnary_apply,
            List.length_replicate]
          have hmul : (l.length + 1) * (2 * inst.numTiles + 1) =
              l.length * (2 * inst.numTiles + 1) + (2 * inst.numTiles + 1) :=
            Nat.succ_mul l.length (2 * inst.numTiles + 1)
          have ha : a < inst.numTiles := hl a List.mem_cons_self
          have htl := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
          simp only [encUnary_apply, List.length_replicate] at htl
          omega
    have h1 := (hsumLe w hmemLt).trans (by rw [hwLen])
    obtain ⟨hL1, hL2, hL3⟩ := encCBTGInstance_dims_le inst
    let L := (encCBTGInstance inst).length
    have hmul1 : inst.nx * inst.ny ≤ L * L := Nat.mul_le_mul hL1 hL2
    have hmul2 : (inst.nx * inst.ny) * (2 * inst.numTiles + 1) ≤ (L * L) * (2 * L + 1) :=
      Nat.mul_le_mul hmul1 (by omega)
    have hpoly : (L * L) * (2 * L + 1) =
        (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2).eval L := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    exact h1.trans (hmul2.trans hpoly.le)

/-- **2D hard-boundary CBTG belongs to `NP` (`main.tex:137-138`)**. -/
theorem cbtgLang_mem_NP : CBTGLang ∈ NP encCBTGInstance :=
  mem_NP_of_check (p := Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2)
    (Decoder.list .unary) computableInPolyTime_cbtgCheck cbtgCheck_sound cbtgCheck_complete

/-! #### Polynomial-time many-one reduction `SAT ≤_p CBTGLang` -/

/-- Fixed trivially solvable `1 × 1` hard-boundary CBTG instance (used for empty CNF `[]`). -/
def yesCBTGInstance : CBTGInstance :=
  ⟨1, 1, 1, 0, [(0, 0)], [(0, 0)]⟩

/-- Fixed unsolvable `1 × 1` hard-boundary CBTG instance (used for CNFs containing `[]`). -/
def noCBTGInstance : CBTGInstance :=
  ⟨1, 1, 1, 0, [], []⟩

private lemma yesCBTGInstance_mem : yesCBTGInstance ∈ CBTGLang := by
  refine ⟨Nat.one_pos, Nat.one_pos, Nat.one_pos,
    cbtgSolvable_iff.mpr ⟨fun _ ↦ ⟨0, Nat.one_pos⟩, ?_⟩⟩
  rw [isValidRealization_hard_iff]
  intro ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩ d
  dsimp only [yesCBTGInstance] at hxl hyl hzl
  cases d <;> simp only [GridDims.neighbor_posX, GridDims.neighbor_negX,
    GridDims.neighbor_posY, GridDims.neighbor_negY, GridDims.neighbor_posZ,
    GridDims.neighbor_negZ] <;> split_ifs <;>
    simp [CBTGInstance.toTileConstraint, yesCBTGInstance]

private lemma noCBTGInstance_notMem : noCBTGInstance ∉ CBTGLang := by
  rintro ⟨_, _, _, hSolv⟩
  obtain ⟨σ, hVal⟩ := cbtgSolvable_iff.mp hSolv
  have h0 := (isValidRealization_hard_iff.mp hVal)
    (⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩) .posX
  rw [GridDims.neighbor_posX] at h0
  simp [noCBTGInstance, CBTGInstance.toTileConstraint] at h0

/-- Tile code `1 + 4 * (r * v + c) + 2 * val + sat` for variable column `c < v`, clause row
`r < m`, truth assignment `val`, and prefix clause-satisfaction flag `sat`. Always `≥ 1` so it is
strictly disjoint from the hard-boundary tile `0`. -/
@[expose] def satTileCode (v c r : ℕ) (val sat : Bool) : ℕ :=
  1 + 4 * (r * v + c) + 2 * val.toNat + sat.toNat

private lemma satTileCode_ne_zero (v c r : ℕ) (val sat : Bool) :
    satTileCode v c r val sat ≠ 0 := by
  unfold satTileCode; omega

private lemma satTileCode_lt {v m c r : ℕ} (hc : c < v) (hr : r < m) (val sat : Bool) :
    satTileCode v c r val sat < 1 + 4 * (m * v) := by
  unfold satTileCode
  have h1 : (r + 1) * v ≤ m * v := Nat.mul_le_mul_right v hr
  rw [Nat.succ_mul] at h1
  cases val <;> cases sat <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private lemma satTileCode_inj {v c₁ c₂ r₁ r₂ : ℕ} {val₁ val₂ sat₁ sat₂ : Bool}
    (hc₁ : c₁ < v) (hc₂ : c₂ < v)
    (h : satTileCode v c₁ r₁ val₁ sat₁ = satTileCode v c₂ r₂ val₂ sat₂) :
    c₁ = c₂ ∧ r₁ = r₂ ∧ val₁ = val₂ ∧ sat₁ = sat₂ := by
  unfold satTileCode at h
  have hbits : r₁ * v + c₁ = r₂ * v + c₂ ∧ val₁ = val₂ ∧ sat₁ = sat₂ := by
    cases val₁ <;> cases sat₁ <;> cases val₂ <;> cases sat₂ <;>
      simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
      first | exact ⟨by omega, rfl, rfl⟩ | omega
  have hr : r₁ = r₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (r₁ + 1) * v ≤ r₂ * v := Nat.mul_le_mul_right v hlt
      rw [Nat.succ_mul] at h1; omega
    · have h1 : (r₂ + 1) * v ≤ r₁ * v := Nat.mul_le_mul_right v hgt
      rw [Nat.succ_mul] at h1; omega
  subst hr
  exact ⟨by omega, rfl, hbits.2.1, hbits.2.2⟩

/-- Check whether truth value `val` for variable `φ.distinctVars[c]` satisfies a literal in clause
`φ[r]`. -/
@[expose] def satLitHit (φ : CNF ℕ) (c r : ℕ) (val : Bool) : Bool :=
  decide ((φ.distinctVars.getD c 0, val) ∈ φ.getD r [])

private lemma satLitHit_eq_true_iff (φ : CNF ℕ) (c r : ℕ) (val : Bool) :
    satLitHit φ c r val = true ↔ (φ.distinctVars.getD c 0, val) ∈ φ.getD r [] := by
  simp [satLitHit]

private def satAllowedX (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let v := φ.numVars
  let m := φ.length
  ((List.range m).flatMap fun r ↦
    [false, true].map fun val ↦
      (0, satTileCode v 0 r val (satLitHit φ 0 r val))) ++
  ((List.range m).flatMap fun r ↦
    (List.range (v - 1)).flatMap fun c ↦
      [false, true].flatMap fun val₁ ↦
        [false, true].flatMap fun sat₁ ↦
          [false, true].map fun val₂ ↦
            (satTileCode v c r val₁ sat₁,
             satTileCode v (c + 1) r val₂ (sat₁ || satLitHit φ (c + 1) r val₂))) ++
  ((List.range m).flatMap fun r ↦
    [false, true].map fun val ↦
      (satTileCode v (v - 1) r val true, 0))

private def satAllowedY (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let v := φ.numVars
  let m := φ.length
  ((List.range v).flatMap fun c ↦
    [false, true].flatMap fun val ↦
      [false, true].map fun sat ↦
        (0, satTileCode v c 0 val sat)) ++
  ((List.range (m - 1)).flatMap fun r ↦
    (List.range v).flatMap fun c ↦
      [false, true].flatMap fun val ↦
        [false, true].flatMap fun sat₁ ↦
          [false, true].map fun sat₂ ↦
            (satTileCode v c r val sat₁, satTileCode v c (r + 1) val sat₂)) ++
  ((List.range v).flatMap fun c ↦
    [false, true].flatMap fun val ↦
      [false, true].map fun sat ↦
        (satTileCode v c (m - 1) val sat, 0))

/-- Polynomial-time many-one reduction mapping any CNF formula `φ : CNF ℕ` to a 2D hard-boundary
CBTG instance (`main.tex:137-138`): columns index distinct variables `0..v-1`, rows index clauses
`0..m-1`, vertical edges enforce consistent truth values down each variable column, and horizontal
edges propagate cumulative clause satisfaction across each row until the right hard boundary
requires `sat = true`. -/
def satToCBTG (φ : CNF ℕ) : CBTGInstance :=
  if φ.isEmpty then yesCBTGInstance
  else if φ.any List.isEmpty then noCBTGInstance
  else ⟨φ.numVars, φ.length, 1 + 4 * (φ.length * φ.numVars), 0, satAllowedX φ, satAllowedY φ⟩

@[fun_prop]
private theorem polyTime_satTileCode {γ : Type} {encIn : γ ↪ List Bool}
    {v c r : γ → ℕ} {val sat : γ → Bool}
    (hv : ComputableInPolyTime v encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hval : ComputableInPolyTime val encIn encBool)
    (hsat : ComputableInPolyTime sat encIn encBool) :
    ComputableInPolyTime (fun x ↦ satTileCode (v x) (c x) (r x) (val x) (sat x))
      encIn encUnary := by
  unfold satTileCode
  fun_prop

@[fun_prop]
private theorem polyTime_satLitHit {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {c r : γ → ℕ} {val : γ → Bool}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hval : ComputableInPolyTime val encIn encBool) :
    ComputableInPolyTime (fun x ↦ satLitHit (φ x) (c x) (r x) (val x)) encIn encBool := by
  unfold satLitHit
  have hdv : ComputableInPolyTime (fun x ↦ (φ x).distinctVars) encIn (encList encNat) :=
    SAT.computableInPolyTime_distinctVars.comp hφ
  have hvar : ComputableInPolyTime (fun x ↦ (φ x).distinctVars.getD (c x) 0) encIn encNat :=
    ComputableInPolyTime.listGetDWithInput hdv hc 0
  have hcl : ComputableInPolyTime (fun x ↦ (φ x).getD (r x) []) encIn
      (encList (encPair encNat encBool)) :=
    ComputableInPolyTime.listGetDWithInput hφ hr []
  exact ComputableInPolyTime.decide_mem hcl (hvar.prod hval)

private theorem computableInPolyTime_satAllowedX :
    ComputableInPolyTime satAllowedX encCNF (encList (encPair encUnary encUnary)) := by
  unfold satAllowedX
  have hLeft : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun r ↦
        [false, true].map fun val ↦
          (0, satTileCode φ.numVars 0 r val (satLitHit φ 0 r val)))
      encCNF (encList (encPair encUnary encUnary)) := by
    fun_prop
  have hMid : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun r ↦
        (List.range (φ.numVars - 1)).flatMap fun c ↦
          [false, true].flatMap fun val₁ ↦
            [false, true].flatMap fun sat₁ ↦
              [false, true].map fun val₂ ↦
                (satTileCode φ.numVars c r val₁ sat₁,
                 satTileCode φ.numVars (c + 1) r val₂ (sat₁ || satLitHit φ (c + 1) r val₂)))
      encCNF (encList (encPair encUnary encUnary)) := by
    fun_prop
  have hRight : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun r ↦
        [false, true].map fun val ↦ (satTileCode φ.numVars (φ.numVars - 1) r val true, 0))
      encCNF (encList (encPair encUnary encUnary)) := by
    fun_prop
  exact (hLeft.listAppend' hMid).listAppend' hRight

private theorem computableInPolyTime_satAllowedY :
    ComputableInPolyTime satAllowedY encCNF (encList (encPair encUnary encUnary)) := by
  unfold satAllowedY
  have hBot : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.numVars).flatMap fun c ↦
        [false, true].flatMap fun val ↦
          [false, true].map fun sat ↦ (0, satTileCode φ.numVars c 0 val sat))
      encCNF (encList (encPair encUnary encUnary)) := by
    fun_prop
  have hMid : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range (φ.length - 1)).flatMap fun r ↦
        (List.range φ.numVars).flatMap fun c ↦
          [false, true].flatMap fun val ↦
            [false, true].flatMap fun sat₁ ↦
              [false, true].map fun sat₂ ↦
                (satTileCode φ.numVars c r val sat₁, satTileCode φ.numVars c (r + 1) val sat₂))
      encCNF (encList (encPair encUnary encUnary)) := by
    fun_prop
  have hTop : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.numVars).flatMap fun c ↦
        [false, true].flatMap fun val ↦
          [false, true].map fun sat ↦ (satTileCode φ.numVars c (φ.length - 1) val sat, 0))
      encCNF (encList (encPair encUnary encUnary)) := by
    fun_prop
  exact (hBot.listAppend' hMid).listAppend' hTop

/-- The SAT-to-CBTG reduction is computable in polynomial time. -/
theorem computableInPolyTime_satToCBTG :
    ComputableInPolyTime satToCBTG encCNF encCBTGInstance := by
  unfold satToCBTG
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))
  have h2 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.any List.isEmpty) encCNF encBool :=
    ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
      ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encCNF (encList (encPair encNat encBool))))
  have hMain : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        CBTGInstance.mk φ.numVars φ.length (1 + 4 * (φ.length * φ.numVars)) 0
          (satAllowedX φ) (satAllowedY φ)) encCNF encCBTGInstance := by
    refine polyTime_cbtg_mk SAT.computableInPolyTime_numVars
      (SAT.computableInPolyTime_length ComputableInPolyTime.id')
      ?_ (ComputableInPolyTime.const 0)
      computableInPolyTime_satAllowedX computableInPolyTime_satAllowedY
    have hmul : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length * φ.numVars) encCNF encUnary := by
      have hL := SAT.computableInPolyTime_length (input := encCNF) ComputableInPolyTime.id'
      exact ComputableInPolyTime.unary_mul.comp (hL.prod SAT.computableInPolyTime_numVars)
    fun_prop
  exact h1.ite' (ComputableInPolyTime.const yesCBTGInstance)
    (h2.ite' (ComputableInPolyTime.const noCBTGInstance) hMain)

private lemma mem_satAllowedX_zero_left {φ : CNF ℕ} {t : ℕ}
    (h : (0, t) ∈ satAllowedX φ) :
    ∃ r < φ.length, ∃ val : Bool, t = satTileCode φ.numVars 0 r val (satLitHit φ 0 r val) := by
  simp only [satAllowedX, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨r, hr, val, _, _, ht⟩ | ⟨r, _, c, _, val₁, _, sat₁, _, val₂, _, h0, _⟩) |
    ⟨r, _, val, _, h0, _⟩
  · exact ⟨r, hr, val, ht.symm⟩
  · exact absurd h0 (satTileCode_ne_zero _ _ _ _ _)
  · exact absurd h0 (satTileCode_ne_zero _ _ _ _ _)

private lemma mem_satAllowedX_zero_right {φ : CNF ℕ} {t : ℕ}
    (h : (t, 0) ∈ satAllowedX φ) :
    ∃ r < φ.length, ∃ val : Bool, t = satTileCode φ.numVars (φ.numVars - 1) r val true := by
  simp only [satAllowedX, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨r, _, val, _, _, h0⟩ | ⟨r, _, c, _, val₁, _, sat₁, _, val₂, _, _, h0⟩) |
    ⟨r, hr, val, _, ht, _⟩
  · exact absurd h0 (satTileCode_ne_zero _ _ _ _ _)
  · exact absurd h0 (satTileCode_ne_zero _ _ _ _ _)
  · exact ⟨r, hr, val, ht.symm⟩

private lemma mem_satAllowedX_mid {φ : CNF ℕ} {t₁ t₂ : ℕ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (h : (t₁, t₂) ∈ satAllowedX φ) :
    ∃ r < φ.length, ∃ c < φ.numVars - 1, ∃ val₁ sat₁ val₂ : Bool,
      t₁ = satTileCode φ.numVars c r val₁ sat₁ ∧
      t₂ = satTileCode φ.numVars (c + 1) r val₂ (sat₁ || satLitHit φ (c + 1) r val₂) := by
  simp only [satAllowedX, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨_, _, _, _, h0, _⟩ |
    ⟨r, hr, c, hc, val₁, _, sat₁, _, val₂, _, h1, h2⟩) | ⟨_, _, _, _, _, h0⟩
  · exact absurd h0.symm ht₁
  · exact ⟨r, hr, c, hc, val₁, sat₁, val₂, h1.symm, h2.symm⟩
  · exact absurd h0.symm ht₂

private lemma mem_satAllowedY_zero_left {φ : CNF ℕ} {t : ℕ}
    (h : (0, t) ∈ satAllowedY φ) :
    ∃ c < φ.numVars, ∃ val sat : Bool, t = satTileCode φ.numVars c 0 val sat := by
  simp only [satAllowedY, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨c, hc, val, _, sat, _, _, ht⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h0, _⟩) | ⟨_, _, _, _, _, _, h0, _⟩
  · exact ⟨c, hc, val, sat, ht.symm⟩
  · exact absurd h0 (satTileCode_ne_zero _ _ _ _ _)
  · exact absurd h0 (satTileCode_ne_zero _ _ _ _ _)

private lemma mem_satAllowedY_mid {φ : CNF ℕ} {t₁ t₂ : ℕ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (h : (t₁, t₂) ∈ satAllowedY φ) :
    ∃ r < φ.length - 1, ∃ c < φ.numVars, ∃ val sat₁ sat₂ : Bool,
      t₁ = satTileCode φ.numVars c r val sat₁ ∧
      t₂ = satTileCode φ.numVars c (r + 1) val sat₂ := by
  simp only [satAllowedY, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨_, _, _, _, _, _, h0, _⟩ |
    ⟨r, hr, c, hc, val, _, sat₁, _, sat₂, _, h1, h2⟩) | ⟨_, _, _, _, _, _, _, h0⟩
  · exact absurd h0.symm ht₁
  · exact ⟨r, hr, c, hc, val, sat₁, sat₂, h1.symm, h2.symm⟩
  · exact absurd h0.symm ht₂

/-- **Correctness of the SAT-to-CBTG reduction**: `satToCBTG φ` is a solvable 2D hard-boundary
CBTG instance if and only if `φ` is satisfiable. -/
theorem satToCBTG_mem_iff (φ : CNF ℕ) : satToCBTG φ ∈ CBTGLang ↔ φ ∈ SAT := by
  rw [mem_SAT]
  unfold satToCBTG
  by_cases hEmp : φ.isEmpty
  · rw [ite_eq_left hEmp]
    have hNil : φ = [] := List.isEmpty_iff.mp hEmp
    subst hNil
    exact ⟨fun _ ↦ ⟨fun _ ↦ false, rfl⟩, fun _ ↦ yesCBTGInstance_mem⟩
  · rw [ite_eq_right hEmp]
    by_cases hEmptyCl : φ.any List.isEmpty
    · rw [ite_eq_left hEmptyCl]
      refine ⟨fun h ↦ absurd h noCBTGInstance_notMem, fun ⟨τ, hτ⟩ ↦ ?_⟩
      rw [List.any_eq_true] at hEmptyCl
      rcases hEmptyCl with ⟨cl, hcl, hclEmp⟩
      have hclNil : cl = [] := List.isEmpty_iff.mp hclEmp
      subst hclNil
      have hbad := (CNF.eval_eq_true_iff τ φ).mp hτ [] hcl
      simp at hbad
    · rw [ite_eq_right hEmptyCl]
      have hmPos : 0 < φ.length := by
        cases φ with
        | nil => simp at hEmp
        | cons _ _ => simp
      have hvPos : 0 < φ.numVars := by
        cases hφ : φ with
        | nil => simp [hφ] at hEmp
        | cons cl rest =>
            have hclNe : ¬ cl.isEmpty := by
              intro hE; apply hEmptyCl
              rw [hφ, List.any_eq_true]
              exact ⟨cl, List.mem_cons_self, hE⟩
            cases hcl : cl with
            | nil => simp [hcl] at hclNe
            | cons lit _ =>
                have hvMem : lit.1 ∈ φ.distinctVars := by
                  rw [CNF.mem_distinctVars, CNF.mem_vars]
                  exact ⟨cl, hφ ▸ List.mem_cons_self, lit.2, hcl ▸ List.mem_cons_self⟩
                rw [hφ, hcl] at hvMem
                rw [← CNF.length_distinctVars]
                exact List.length_pos_of_mem hvMem
      let v := φ.numVars
      let m := φ.length
      change (⟨v, m, 1 + 4 * (m * v), 0, satAllowedX φ, satAllowedY φ⟩ : CBTGInstance) ∈
        CBTGLang ↔ φ.Satisfiable
      constructor
      · -- Soundness: a valid realization of `inst` yields a satisfying assignment of `φ`.
        rintro ⟨_, _, _, hSolv⟩
        obtain ⟨σ, hVal⟩ := cbtgSolvable_iff.mp hSolv
        have hVal' := isValidRealization_hard_iff.mp hVal
        dsimp only at hVal'
        let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
        -- Step 1: every cell `(x, y)` has a `satTileCode` with exact coordinates `(x, y)` and
        -- column-invariant truth bit `val`.
        have hCol0 : ∀ y : Fin m, ∃ val sat : Bool,
            (σ (⟨0, hvPos⟩, y, z0)).val = satTileCode v 0 y.val val sat ∧
            sat = satLitHit φ 0 y.val val := by
          -- First decode `(0, 0)` using both `negX` and `negY` hard boundaries.
          have h00X : (0, (σ (⟨0, hvPos⟩, ⟨0, hmPos⟩, z0)).val) ∈ satAllowedX φ := by
            have h := hVal' (⟨0, hvPos⟩, ⟨0, hmPos⟩, z0) .negX
            rw [GridDims.neighbor_negX, dite_eq_right (by omega : ¬ 0 < 0)] at h
            dsimp only [CBTGInstance.toTileConstraint] at h
            exact of_decide_eq_true h
          have h00Y : (0, (σ (⟨0, hvPos⟩, ⟨0, hmPos⟩, z0)).val) ∈ satAllowedY φ := by
            have h := hVal' (⟨0, hvPos⟩, ⟨0, hmPos⟩, z0) .negY
            rw [GridDims.neighbor_negY, dite_eq_right (by omega : ¬ 0 < 0)] at h
            dsimp only [CBTGInstance.toTileConstraint] at h
            exact of_decide_eq_true h
          obtain ⟨r0, _, val0, hcode0X⟩ := mem_satAllowedX_zero_left h00X
          obtain ⟨c0, hc0, val0', sat0', hcode0Y⟩ := mem_satAllowedY_zero_left h00Y
          have ⟨_, hr0, _, _⟩ := satTileCode_inj hvPos hc0 (hcode0X.symm.trans hcode0Y)
          subst hr0
          -- Induct upward on `y` along column `0`.
          intro ⟨yv, hyl⟩
          induction yv with
          | zero => exact ⟨val0, satLitHit φ 0 0 val0, hcode0X, rfl⟩
          | succ y ih =>
              have hyl' : y < m := by omega
              obtain ⟨valPrev, satPrev, hPrev, _⟩ := ih hyl'
              have hStepY : ((σ (⟨0, hvPos⟩, ⟨y, hyl'⟩, z0)).val,
                  (σ (⟨0, hvPos⟩, ⟨y + 1, hyl⟩, z0)).val) ∈ satAllowedY φ := by
                have h := hVal' (⟨0, hvPos⟩, ⟨y, hyl'⟩, z0) .posY
                rw [GridDims.neighbor_posY, dite_eq_left hyl] at h
                simpa [CBTGInstance.toTileConstraint, decide_eq_true_eq] using h
              have hLeftY : (0, (σ (⟨0, hvPos⟩, ⟨y + 1, hyl⟩, z0)).val) ∈ satAllowedX φ := by
                have h := hVal' (⟨0, hvPos⟩, ⟨y + 1, hyl⟩, z0) .negX
                rw [GridDims.neighbor_negX, dite_eq_right (by omega : ¬ 0 < 0)] at h
                dsimp only [CBTGInstance.toTileConstraint] at h
                exact of_decide_eq_true h
              obtain ⟨rL, _, valL, hcodeL⟩ := mem_satAllowedX_zero_left hLeftY
              have hne1 : (σ (⟨0, hvPos⟩, ⟨y, hyl'⟩, z0)).val ≠ 0 :=
                hPrev ▸ satTileCode_ne_zero _ _ _ _ _
              have hne2 : (σ (⟨0, hvPos⟩, ⟨y + 1, hyl⟩, z0)).val ≠ 0 :=
                hcodeL ▸ satTileCode_ne_zero _ _ _ _ _
              obtain ⟨rM, _, cM, hcM, valM, sat1M, sat2M, hM1, hM2⟩ :=
                mem_satAllowedY_mid hne1 hne2 hStepY
              have ⟨hcEq, hrEq, _, _⟩ := satTileCode_inj hvPos hcM (hPrev.symm.trans hM1)
              dsimp only at hcEq hrEq
              subst hcEq; subst hrEq
              have ⟨_, hrLEq, _, _⟩ := satTileCode_inj hvPos hvPos (hcodeL.symm.trans hM2)
              subst hrLEq
              exact ⟨valL, satLitHit φ 0 (y + 1) valL, hcodeL, rfl⟩
        -- Step 2: every cell `(x, y)` decodes to `(x, y, val, sat)`.
        have hRow : ∀ (x : ℕ) (hxl : x < v) (y : Fin m),
            ∃ val sat : Bool,
              (σ (⟨x, hxl⟩, y, z0)).val = satTileCode v x y.val val sat := by
          intro x
          induction x with
          | zero =>
              intro _ y
              obtain ⟨val, sat, hcode, _⟩ := hCol0 y
              exact ⟨val, sat, hcode⟩
          | succ x ih =>
              intro hxl y
              have hxl' : x < v := by omega
              obtain ⟨valPrev, satPrev, hPrev⟩ := ih hxl' y
              have hStepX : ((σ (⟨x, hxl'⟩, y, z0)).val,
                  (σ (⟨x + 1, hxl⟩, y, z0)).val) ∈ satAllowedX φ := by
                have h := hVal' (⟨x, hxl'⟩, y, z0) .posX
                rw [GridDims.neighbor_posX, dite_eq_left hxl] at h
                simpa [CBTGInstance.toTileConstraint, decide_eq_true_eq] using h
              have hne1 : (σ (⟨x, hxl'⟩, y, z0)).val ≠ 0 :=
                hPrev ▸ satTileCode_ne_zero _ _ _ _ _
              have hne2 : (σ (⟨x + 1, hxl⟩, y, z0)).val ≠ 0 := by
                intro h0
                rw [h0] at hStepX
                obtain ⟨rR, _, valR, hR⟩ := mem_satAllowedX_zero_right hStepX
                have ⟨hxEq, _, _, _⟩ :=
                  satTileCode_inj hxl' (Nat.sub_lt hvPos Nat.one_pos) (hPrev.symm.trans hR)
                omega
              obtain ⟨rM, _, cM, hcM, val1M, sat1M, val2M, hM1, hM2⟩ :=
                mem_satAllowedX_mid hne1 hne2 hStepX
              have ⟨hcEq, hrEq, _, _⟩ :=
                satTileCode_inj hxl' (by omega) (hPrev.symm.trans hM1)
              subst hcEq; subst hrEq
              exact ⟨val2M, sat1M || satLitHit φ (x + 1) y.val val2M, hM2⟩
        -- Extract functions `valAt x y` and `satAt x y` from `hRow`.
        choose valAt satAt hCode using fun (x : Fin v) (y : Fin m) ↦ hRow x.val x.isLt y
        -- Column-invariance of `valAt`: `valAt x y = valAt x 0` for all `x, y`.
        have hValConst : ∀ (x : Fin v) (y : Fin m), valAt x y = valAt x ⟨0, hmPos⟩ := by
          intro x ⟨yv, hyl⟩
          induction yv with
          | zero => rfl
          | succ y ih =>
              have hyl' : y < m := by omega
              have hStepY : ((σ (x, ⟨y, hyl'⟩, z0)).val,
                  (σ (x, ⟨y + 1, hyl⟩, z0)).val) ∈ satAllowedY φ := by
                have h := hVal' (x, ⟨y, hyl'⟩, z0) .posY
                rw [GridDims.neighbor_posY, dite_eq_left hyl] at h
                simpa [CBTGInstance.toTileConstraint, decide_eq_true_eq] using h
              have hne1 : (σ (x, ⟨y, hyl'⟩, z0)).val ≠ 0 :=
                (hCode x ⟨y, hyl'⟩) ▸ satTileCode_ne_zero _ _ _ _ _
              have hne2 : (σ (x, ⟨y + 1, hyl⟩, z0)).val ≠ 0 :=
                (hCode x ⟨y + 1, hyl⟩) ▸ satTileCode_ne_zero _ _ _ _ _
              obtain ⟨rM, _, cM, hcM, valM, sat1M, sat2M, hM1, hM2⟩ :=
                mem_satAllowedY_mid hne1 hne2 hStepY
              have ⟨_, _, hval1, _⟩ :=
                satTileCode_inj x.isLt hcM ((hCode x ⟨y, hyl'⟩).symm.trans hM1)
              have ⟨_, _, hval2, _⟩ :=
                satTileCode_inj x.isLt hcM ((hCode x ⟨y + 1, hyl⟩).symm.trans hM2)
              rw [hval2, ← hval1]
              exact ih hyl'
        -- Cumulative satisfaction invariant along every row `y`:
        -- `satAt x y = true → ∃ j ≤ x, satLitHit φ j y (valAt j 0) = true`.
        have hSatSound : ∀ (y : Fin m) (x : ℕ) (hxl : x < v),
            satAt ⟨x, hxl⟩ y = true →
            ∃ (j : Fin v), satLitHit φ j.val y.val (valAt j ⟨0, hmPos⟩) = true := by
          intro y x
          induction x with
          | zero =>
              intro hxl hsat0
              obtain ⟨val0, sat0, hcode0, hhit0⟩ := hCol0 y
              have ⟨_, _, hvalEq, hsatEq⟩ :=
                satTileCode_inj hxl hvPos ((hCode ⟨0, hxl⟩ y).symm.trans hcode0)
              refine ⟨⟨0, hxl⟩, ?_⟩
              rw [← hValConst ⟨0, hxl⟩ y, hvalEq, ← hhit0, ← hsatEq]
              exact hsat0
          | succ x ih =>
              intro hxl hsatS
              have hxl' : x < v := by omega
              have hStepX : ((σ (⟨x, hxl'⟩, y, z0)).val,
                  (σ (⟨x + 1, hxl⟩, y, z0)).val) ∈ satAllowedX φ := by
                have h := hVal' (⟨x, hxl'⟩, y, z0) .posX
                rw [GridDims.neighbor_posX, dite_eq_left hxl] at h
                simpa [CBTGInstance.toTileConstraint, decide_eq_true_eq] using h
              have hne1 : (σ (⟨x, hxl'⟩, y, z0)).val ≠ 0 :=
                (hCode ⟨x, hxl'⟩ y) ▸ satTileCode_ne_zero _ _ _ _ _
              have hne2 : (σ (⟨x + 1, hxl⟩, y, z0)).val ≠ 0 :=
                (hCode ⟨x + 1, hxl⟩ y) ▸ satTileCode_ne_zero _ _ _ _ _
              obtain ⟨rM, _, cM, hcM, val1M, sat1M, val2M, hM1, hM2⟩ :=
                mem_satAllowedX_mid hne1 hne2 hStepX
              have ⟨hcEq, hrEq, _, hsat1Eq⟩ :=
                satTileCode_inj hxl' (by omega) ((hCode ⟨x, hxl'⟩ y).symm.trans hM1)
              rw [← hcEq, ← hrEq] at hM2
              have ⟨_, _, hval2Eq, hsat2Eq⟩ :=
                satTileCode_inj hxl hxl ((hCode ⟨x + 1, hxl⟩ y).symm.trans hM2)
              rw [hsat2Eq, Bool.or_eq_true] at hsatS
              rcases hsatS with hprev | hcur
              · exact ih hxl' (hsat1Eq.trans hprev)
              · refine ⟨⟨x + 1, hxl⟩, ?_⟩
                rw [← hValConst ⟨x + 1, hxl⟩ y, hval2Eq]
                exact hcur
        -- Right hard boundary forces `satAt (v - 1) y = true` for every clause `y`.
        have hRightSat : ∀ y : Fin m, satAt ⟨v - 1, Nat.sub_lt hvPos Nat.one_pos⟩ y = true := by
          intro y
          have hR : ((σ (⟨v - 1, Nat.sub_lt hvPos Nat.one_pos⟩, y, z0)).val, 0) ∈
              satAllowedX φ := by
            have h := hVal' (⟨v - 1, Nat.sub_lt hvPos Nat.one_pos⟩, y, z0) .posX
            rw [GridDims.neighbor_posX, dite_eq_right (by omega : ¬ v - 1 + 1 < v)] at h
            dsimp only [CBTGInstance.toTileConstraint] at h
            exact of_decide_eq_true h
          obtain ⟨rR, _, valR, hcodeR⟩ := mem_satAllowedX_zero_right hR
          have ⟨_, _, _, hsatEq⟩ := satTileCode_inj (Nat.sub_lt hvPos Nat.one_pos)
            (Nat.sub_lt hvPos Nat.one_pos)
            ((hCode ⟨v - 1, Nat.sub_lt hvPos Nat.one_pos⟩ y).symm.trans hcodeR)
          exact hsatEq
        -- Define truth assignment `τ` from column `valAt · 0`.
        let τ : ℕ → Bool := fun var ↦
          if hlt : φ.distinctVars.idxOf var < v then
            valAt ⟨φ.distinctVars.idxOf var, hlt⟩ ⟨0, hmPos⟩
          else false
        refine ⟨τ, (CNF.eval_eq_true_iff τ φ).mpr fun cl hcl ↦ ?_⟩
        obtain ⟨r, hr, hclEq⟩ := List.getElem_of_mem hcl
        obtain ⟨j, hjHit⟩ := hSatSound ⟨r, hr⟩ (v - 1) (Nat.sub_lt hvPos Nat.one_pos)
          (hRightSat ⟨r, hr⟩)
        rw [satLitHit_eq_true_iff, List.getD_eq_getElem _ _ hr, hclEq] at hjHit
        have hjLen : j.val < φ.distinctVars.length := by rw [CNF.length_distinctVars]; exact j.isLt
        rw [List.getD_eq_getElem _ _ hjLen] at hjHit
        rw [Clause.eval_eq_true_iff]
        refine ⟨(φ.distinctVars[j.val], valAt j ⟨0, hmPos⟩), hjHit, ?_⟩
        dsimp only [τ]
        have hidx : φ.distinctVars.idxOf φ.distinctVars[j.val] = j.val :=
          List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) j.val hjLen
        have hlt : φ.distinctVars.idxOf φ.distinctVars[j.val] < v := by rw [hidx]; exact j.isLt
        rw [dite_eq_left hlt]
        exact congrArg (fun idx ↦ valAt idx ⟨0, hmPos⟩) (Fin.ext hidx)
      · -- Completeness: a satisfying assignment `τ` of `φ` yields a valid realization of `inst`.
        rintro ⟨τ, hτ⟩
        have hτ' := (CNF.eval_eq_true_iff τ φ).mp hτ
        refine ⟨hvPos, hmPos, by dsimp only; omega, cbtgSolvable_iff.mpr ?_⟩
        let valOf (c : ℕ) : Bool := τ (φ.distinctVars.getD c 0)
        let satPrefix (r : ℕ) : ℕ → Bool :=
          fun c ↦ (List.range (c + 1)).any fun j ↦ satLitHit φ j r (valOf j)
        have hsatPrefix_zero : ∀ r, satPrefix r 0 = satLitHit φ 0 r (valOf 0) := fun r ↦ by
          simp [satPrefix]
        have hsatPrefix_succ : ∀ r c,
            satPrefix r (c + 1) = (satPrefix r c || satLitHit φ (c + 1) r (valOf (c + 1))) :=
          fun r c ↦ by simp [satPrefix, List.range_succ, List.any_append]
        have hsatPrefix_last : ∀ r (hr : r < m), satPrefix r (v - 1) = true := by
          intro r hr
          have hcl := hτ' φ[r] (List.getElem_mem hr)
          rw [Clause.eval_eq_true_iff] at hcl
          rcases hcl with ⟨⟨var, b⟩, hmem, hvalEq⟩
          have hvMem : var ∈ φ.distinctVars := by
            rw [CNF.mem_distinctVars, CNF.mem_vars]
            exact ⟨φ[r], List.getElem_mem hr, b, hmem⟩
          let j := φ.distinctVars.idxOf var
          have hjLen : j < φ.distinctVars.length := List.idxOf_lt_length_iff.mpr hvMem
          have hjv : j < v := by rwa [CNF.length_distinctVars] at hjLen
          have hjGet : φ.distinctVars.getD j 0 = var := by
            rw [List.getD_eq_getElem _ _ hjLen]
            exact List.getElem_idxOf hjLen
          simp only [satPrefix, List.any_eq_true, List.mem_range]
          refine ⟨j, by omega, ?_⟩
          rw [satLitHit_eq_true_iff, hjGet, List.getD_eq_getElem _ _ hr]
          have hvo : valOf j = b := by unfold valOf; rw [hjGet]; exact hvalEq
          rwa [hvo]
        let σ : Cell ⟨v, m, 1⟩ → Fin (1 + 4 * (m * v)) := fun ⟨x, y, _⟩ ↦
          ⟨satTileCode v x.val y.val (valOf x.val) (satPrefix y.val x.val),
            satTileCode_lt x.isLt y.isLt _ _⟩
        refine ⟨σ, isValidRealization_hard_iff.mpr fun ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩ d ↦ ?_⟩
        dsimp only at hxl hyl hzl
        cases d
        · rw [GridDims.neighbor_posX]; dsimp only
          split_ifs with hlt
          · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, satAllowedX,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false]
            left; right
            refine ⟨y, hyl, x, by omega, valOf x, by simp, satPrefix y x, by simp,
              valOf (x + 1), by simp, ?_⟩
            rw [hsatPrefix_succ]
          · have hxLast : x = v - 1 := by omega
            simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hxLast,
              hsatPrefix_last y hyl, satAllowedX, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
            right
            exact ⟨y, hyl, valOf (v - 1), by simp, rfl⟩
        · rw [GridDims.neighbor_negX]; dsimp only
          split_ifs with hpos
          · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, satAllowedX,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false]
            left; right
            have hxEq : x - 1 + 1 = x := by omega
            refine ⟨y, hyl, x - 1, by omega, valOf (x - 1), by simp, satPrefix y (x - 1), by simp,
              valOf x, by simp, ?_⟩
            have hpre : satPrefix y x = (satPrefix y (x - 1) || satLitHit φ x y (valOf x)) := by
              conv_lhs => rw [← hxEq]
              rw [hsatPrefix_succ, hxEq]
            rw [hxEq, hpre]
          · have hx0 : x = 0 := by omega
            simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hx0,
              hsatPrefix_zero, satAllowedX, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
            left; left
            exact ⟨y, hyl, valOf 0, by simp, rfl⟩
        · rw [GridDims.neighbor_posY]; dsimp only
          split_ifs with hlt
          · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, satAllowedY,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false]
            left; right
            exact ⟨y, by omega, x, hxl, valOf x, by simp, satPrefix y x, by simp,
              satPrefix (y + 1) x, by simp, rfl⟩
          · have hyLast : y = m - 1 := by omega
            simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hyLast,
              satAllowedY, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
              List.mem_cons, List.not_mem_nil, or_false]
            right
            exact ⟨x, hxl, valOf x, by simp, satPrefix (m - 1) x, by simp, rfl⟩
        · rw [GridDims.neighbor_negY]; dsimp only
          split_ifs with hpos
          · simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, satAllowedY,
              List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false]
            left; right
            have hyEq : y - 1 + 1 = y := by omega
            refine ⟨y - 1, by omega, x, hxl, valOf x, by simp, satPrefix (y - 1) x, by simp,
              satPrefix y x, by simp, ?_⟩
            rw [hyEq]
          · have hy0 : y = 0 := by omega
            simp only [CBTGInstance.toTileConstraint, decide_eq_true_eq, σ, hy0,
              satAllowedY, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
              List.mem_cons, List.not_mem_nil, or_false]
            left; left
            exact ⟨x, hxl, valOf x, by simp, satPrefix 0 x, by simp, rfl⟩
        · rw [GridDims.neighbor_posZ]; split_ifs <;> rfl
        · rw [GridDims.neighbor_negZ]; split_ifs <;> rfl

/-- `SAT` reduces in polynomial time to finite 2D hard-boundary CBTG (`CBTGLang`). -/
theorem polyTimeReducible_SAT_CBTG :
    PolyTimeReducible encCNF encCBTGInstance SAT CBTGLang :=
  ⟨satToCBTG, computableInPolyTime_satToCBTG, fun φ ↦ (satToCBTG_mem_iff φ).symm⟩

/-- **Finite 2D hard-boundary CBTG is `NP`-hard** (`main.tex:137-138`), transferred directly from
Cook–Levin (`Cslib.Complexity.CookLevin.SAT_npHard`). -/
theorem cbtg_npHard : NPHard encCBTGInstance CBTGLang :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_CBTG

/-- **Finite 2D hard-boundary CBTG is `NP`-complete** (`main.tex:137-138`). -/
theorem cbtg_npComplete : NPComplete encCBTGInstance CBTGLang :=
  ⟨cbtgLang_mem_NP, cbtg_npHard⟩

/-- Non-degenerate witness for `CBTGLang` (and `satToCBTG_mem_iff`): the 2-variable 2-clause
satisfiable CNF `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)` maps to a `2 × 2` solvable hard-boundary CBTG instance,
while the contradictory CNF `x₀ ∧ ¬x₀` maps to an unsolvable `1 × 2` instance. -/
theorem cbtgLang_nondegenerate_witness :
    let φSat : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, true)]]
    let φUnsat : CNF ℕ := [[(0, true)], [(0, false)]]
    satToCBTG φSat ∈ CBTGLang ∧ (satToCBTG φSat).nx = 2 ∧ (satToCBTG φSat).ny = 2 ∧
    satToCBTG φUnsat ∉ CBTGLang := by
  dsimp only
  refine ⟨(satToCBTG_mem_iff _).mpr ⟨fun _ ↦ true, by decide⟩, by decide, by decide, ?_⟩
  rw [satToCBTG_mem_iff, mem_SAT]
  rintro ⟨τ, hτ⟩
  have h1 := (CNF.eval_eq_true_iff τ [[(0, true)], [(0, false)]]).mp hτ [(0, true)] (by simp)
  have h2 := (CNF.eval_eq_true_iff τ [[(0, true)], [(0, false)]]).mp hτ [(0, false)] (by simp)
  simp only [Clause.eval_eq_true_iff, List.mem_singleton] at h1 h2
  rcases h1 with ⟨_, rfl, ht⟩
  rcases h2 with ⟨_, rfl, hf⟩
  simp [ht] at hf

end Papers.arxiv_2501_14786
