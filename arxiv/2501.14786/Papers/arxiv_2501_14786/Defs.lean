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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Constraint Based Tiling Generation (CBTG) and POMS

This module formalizes the foundational definitions of Zzyv Zzyzek, *Punch Out Model Synthesis: A
Stochastic Algorithm for Constraint Based Tiling Generation* (`arXiv:2501.14786`), covering
Section 1.2 (`main.tex:168-240`), Section 3.1 boundary pinning and
setup restrictions (`main.tex:513-548`), and Section 4.1 boundary modes (`main.tex:733-742`).

## Main definitions

* `Papers.arxiv_2501_14786.Dir`: the six nearest-neighbor grid directions `±X, ±Y, ±Z`.
* `Papers.arxiv_2501_14786.GridDims`, `Papers.arxiv_2501_14786.Cell`: rectangular cuboid
  grids of size `N_x · N_y · N_z` with open and toroidal wrap-around neighbor maps.
* `Papers.arxiv_2501_14786.TileConstraint`, `Papers.arxiv_2501_14786.BoundaryCond`:
  symmetric pairwise nearest-neighbor tile constraints and boundary conditions (`free`, `hard`,
  `wrap`).
* `Papers.arxiv_2501_14786.DomainState`, `HasSupportFrom`, `IsSupported`, `IsResolvedCell`,
  `IsResolved`, `IsContradictory`, `IsArcConsistent`, `IsPinnedArcConsistent`,
  `IsValidRealization`, `CBTGSolvable`.
* `Papers.arxiv_2501_14786.Block`: rectangular cuboid sub-blocks (`1 ≤ M_a ≤ N_a`) with
  interior-boundary pinning classification and cell-covering geometry.
* `Papers.arxiv_2501_14786.SetupRestriction`, `Papers.arxiv_2501_14786.GridState`:
  grid-level solver state (`Option Tile` per cell), local consistency, and resolved boundaries.

## Main results

* `isResolved_iff_exists_validRealization`: a grid domain state is resolved iff it is the
  singleton encoding of a valid CBTG realization.
* `Block.neighbor_of_not_isInteriorBoundary`: every grid neighbor of a non-interior-boundary
  block cell lies inside the block.
* `exists_block_freeCell_covering`: when each axis satisfies `3 ≤ M_a ∨ M_a = N_a`, every grid
  cell lies in the unpinned interior of some block of size `M`.
* `GridState.resolvedBoundary_nonempty`: every partially resolved (nonempty, not fully resolved)
  grid has a nonempty resolved boundary, by cuboid grid connectedness.
-/

public section

namespace Papers.arxiv_2501_14786

/-! ### Grid directions -/

/-- The six nearest-neighbor directions along the major grid axes (`±X, ±Y, ±Z`),
following Section 1.2 (`main.tex:93, 182`). -/
inductive Dir : Type
  | posX
  | negX
  | posY
  | negY
  | posZ
  | negZ
  deriving DecidableEq, Repr

namespace Dir

/-- Opposite grid direction (`+X ↔ -X`, `+Y ↔ -Y`, `+Z ↔ -Z`). -/
@[expose] def opp : Dir → Dir
  | .posX => .negX
  | .negX => .posX
  | .posY => .negY
  | .negY => .posY
  | .posZ => .negZ
  | .negZ => .posZ

@[simp] theorem opp_posX : opp .posX = .negX := rfl
@[simp] theorem opp_negX : opp .negX = .posX := rfl
@[simp] theorem opp_posY : opp .posY = .negY := rfl
@[simp] theorem opp_negY : opp .negY = .posY := rfl
@[simp] theorem opp_posZ : opp .posZ = .negZ := rfl
@[simp] theorem opp_negZ : opp .negZ = .posZ := rfl

/-- `Dir.opp` is an involution. -/
@[simp]
theorem opp_opp (d : Dir) : d.opp.opp = d := by
  cases d <;> rfl

/-- No direction equals its own opposite. -/
theorem opp_ne_self (d : Dir) : d.opp ≠ d := by
  cases d <;> decide

/-- `Dir.opp` is injective. -/
theorem opp_injective : Function.Injective opp := by
  intro d₁ d₂ h
  have := congrArg opp h
  simpa only [opp_opp] using this

/-- Canonical equivalence between `Dir` and `Fin 6`. -/
@[expose] def equivFin6 : Dir ≃ Fin 6 where
  toFun
    | .posX => 0
    | .negX => 1
    | .posY => 2
    | .negY => 3
    | .posZ => 4
    | .negZ => 5
  invFun
    | ⟨0, _⟩ => .posX
    | ⟨1, _⟩ => .negX
    | ⟨2, _⟩ => .posY
    | ⟨3, _⟩ => .negY
    | ⟨4, _⟩ => .posZ
    | ⟨5, _⟩ => .negZ
  left_inv d := by cases d <;> rfl
  right_inv i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl

instance : Fintype Dir := Fintype.ofEquiv (Fin 6) equivFin6.symm

/-- There are exactly six nearest-neighbor directions. -/
@[simp]
theorem card_dir : Fintype.card Dir = 6 := by
  simpa using Fintype.card_congr equivFin6

end Dir

/-! ### Rectangular cuboid grids and cells -/

/-- Dimensions `(N_x, N_y, N_z)` of a rectangular cuboid grid (`main.tex:173-174`). -/
@[ext]
structure GridDims : Type where
  /-- Extent along the X axis (`N_x`). -/
  nx : ℕ
  /-- Extent along the Y axis (`N_y`). -/
  ny : ℕ
  /-- Extent along the Z axis (`N_z`). -/
  nz : ℕ
  deriving DecidableEq, Repr

namespace GridDims

/-- A grid has positive dimensions along all three axes (`1 ≤ N_x, N_y, N_z`). -/
@[expose] def IsPositive (N : GridDims) : Prop :=
  0 < N.nx ∧ 0 < N.ny ∧ 0 < N.nz

/-- Total number of cells `N_x * N_y * N_z` in a grid of dimensions `N`. -/
@[expose] def volume (N : GridDims) : ℕ :=
  N.nx * N.ny * N.nz

end GridDims

/-- A cell in a rectangular cuboid grid of dimensions `N`, indexed by `(x, y, z)`. -/
abbrev Cell (N : GridDims) : Type :=
  Fin N.nx × Fin N.ny × Fin N.nz

/-- The cardinality of `Cell N` equals `N.nx * N.ny * N.nz`. -/
theorem card_cell (N : GridDims) : Fintype.card (Cell N) = N.volume := by
  simp only [Cell, GridDims.volume, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

/-- A grid with positive dimensions has a nonempty set of cells. -/
theorem GridDims.nonempty_cell {N : GridDims} (hN : N.IsPositive) : Nonempty (Cell N) :=
  ⟨(⟨0, hN.1⟩, ⟨0, hN.2.1⟩, ⟨0, hN.2.2⟩)⟩

namespace GridDims

/-- Nearest neighbor of cell `c` in direction `d` within grid `N`, or `none` if stepping in
direction `d` exits the grid boundary. -/
@[expose] def neighbor (N : GridDims) (c : Cell N) (d : Dir) : Option (Cell N) :=
  match d with
  | .posX =>
      if h : c.1.val + 1 < N.nx then some (⟨c.1.val + 1, h⟩, c.2.1, c.2.2) else none
  | .negX =>
      if h : 0 < c.1.val then some (⟨c.1.val - 1, by omega⟩, c.2.1, c.2.2) else none
  | .posY =>
      if h : c.2.1.val + 1 < N.ny then some (c.1, ⟨c.2.1.val + 1, h⟩, c.2.2) else none
  | .negY =>
      if h : 0 < c.2.1.val then some (c.1, ⟨c.2.1.val - 1, by omega⟩, c.2.2) else none
  | .posZ =>
      if h : c.2.2.val + 1 < N.nz then some (c.1, c.2.1, ⟨c.2.2.val + 1, h⟩) else none
  | .negZ =>
      if h : 0 < c.2.2.val then some (c.1, c.2.1, ⟨c.2.2.val - 1, by omega⟩) else none

/-- Grid adjacency reciprocity: `c'` is the `d`-neighbor of `c` iff `c` is the `d.opp`-neighbor
of `c'`. -/
theorem neighbor_eq_some_iff (N : GridDims) (c c' : Cell N) (d : Dir) :
    N.neighbor c d = some c' ↔ N.neighbor c' d.opp = some c := by
  rcases c with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  rcases c' with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩
  cases d <;> simp only [neighbor, Dir.opp] <;> split_ifs <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, false_iff, iff_false] <;>
    omega

/-- A cell is never its own nearest neighbor inside a bounded grid. -/
theorem neighbor_ne_self (N : GridDims) {c c' : Cell N} {d : Dir}
    (h : N.neighbor c d = some c') : c' ≠ c := by
  rcases c with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  rcases c' with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩
  cases d <;> simp only [neighbor] at h <;> split_ifs at h <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h <;>
    intro heq <;> cases heq <;> omega

/-- Nearest-neighbor stepping in a fixed direction is injective. -/
theorem neighbor_inj (N : GridDims) {c₁ c₂ c' : Cell N} {d : Dir}
    (h₁ : N.neighbor c₁ d = some c') (h₂ : N.neighbor c₂ d = some c') : c₁ = c₂ := by
  rw [neighbor_eq_some_iff] at h₁ h₂
  have h : some c₁ = some c₂ := h₁.symm.trans h₂
  exact Option.some.inj h

/-- Distinct directions from the same cell cannot reach the same nearest neighbor. -/
theorem neighbor_dir_inj (N : GridDims) {c c' : Cell N} {d₁ d₂ : Dir}
    (h₁ : N.neighbor c d₁ = some c') (h₂ : N.neighbor c d₂ = some c') : d₁ = d₂ := by
  rcases c with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  rcases c' with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩
  cases d₁ <;> cases d₂ <;> simp only [neighbor] at h₁ h₂ <;>
    split_ifs at h₁ h₂ <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h₁ h₂ <;>
    first | rfl | omega

/-- Directional characterization of `GridDims.neighbor` along `+X`. -/
theorem neighbor_posX (N : GridDims) (c : Cell N) :
    N.neighbor c .posX =
      if h : c.1.val + 1 < N.nx then some (⟨c.1.val + 1, h⟩, c.2.1, c.2.2) else none := rfl

/-- Directional characterization of `GridDims.neighbor` along `-X`. -/
theorem neighbor_negX (N : GridDims) (c : Cell N) :
    N.neighbor c .negX =
      if h : 0 < c.1.val then some (⟨c.1.val - 1, by omega⟩, c.2.1, c.2.2) else none := rfl

/-- Directional characterization of `GridDims.neighbor` along `+Y`. -/
theorem neighbor_posY (N : GridDims) (c : Cell N) :
    N.neighbor c .posY =
      if h : c.2.1.val + 1 < N.ny then some (c.1, ⟨c.2.1.val + 1, h⟩, c.2.2) else none := rfl

/-- Directional characterization of `GridDims.neighbor` along `-Y`. -/
theorem neighbor_negY (N : GridDims) (c : Cell N) :
    N.neighbor c .negY =
      if h : 0 < c.2.1.val then some (c.1, ⟨c.2.1.val - 1, by omega⟩, c.2.2) else none := rfl

/-- Directional characterization of `GridDims.neighbor` along `+Z`. -/
theorem neighbor_posZ (N : GridDims) (c : Cell N) :
    N.neighbor c .posZ =
      if h : c.2.2.val + 1 < N.nz then some (c.1, c.2.1, ⟨c.2.2.val + 1, h⟩) else none := rfl

/-- Directional characterization of `GridDims.neighbor` along `-Z`. -/
theorem neighbor_negZ (N : GridDims) (c : Cell N) :
    N.neighbor c .negZ =
      if h : 0 < c.2.2.val then some (c.1, c.2.1, ⟨c.2.2.val - 1, by omega⟩) else none := rfl

private theorem mod_pred_succ {n : ℕ} (i : Fin n) :
    ((i.val + 1) % n + n - 1) % n = i.val := by
  have hi : i.val < n := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.zero_add]
    have h1 : n - 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

private theorem mod_succ_pred {n : ℕ} (i : Fin n) :
    ((i.val + n - 1) % n + 1) % n = i.val := by
  have hi : i.val < n := i.isLt
  by_cases h : i.val = 0
  · rw [h]
    have h1 : 0 + n - 1 = n - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

/-- Toroidal wrap-around nearest neighbor of cell `c` in direction `d` (`main.tex:738-740`). -/
@[expose] def wrapNeighbor (N : GridDims) (c : Cell N) (d : Dir) : Cell N :=
  match d with
  | .posX => (⟨(c.1.val + 1) % N.nx, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1.isLt)⟩,
      c.2.1, c.2.2)
  | .negX => (⟨(c.1.val + N.nx - 1) % N.nx,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1.isLt)⟩, c.2.1, c.2.2)
  | .posY => (c.1, ⟨(c.2.1.val + 1) % N.ny,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.1.isLt)⟩, c.2.2)
  | .negY => (c.1, ⟨(c.2.1.val + N.ny - 1) % N.ny,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.1.isLt)⟩, c.2.2)
  | .posZ => (c.1, c.2.1, ⟨(c.2.2.val + 1) % N.nz,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.2.isLt)⟩)
  | .negZ => (c.1, c.2.1, ⟨(c.2.2.val + N.nz - 1) % N.nz,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.2.isLt)⟩)

/-- Stepping in direction `d` and then `d.opp` under wrap-around returns to the original cell. -/
@[simp]
theorem wrapNeighbor_opp (N : GridDims) (c : Cell N) (d : Dir) :
    N.wrapNeighbor (N.wrapNeighbor c d) d.opp = c := by
  rcases c with ⟨x, y, z⟩
  cases d <;> simp only [wrapNeighbor, Dir.opp] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    first | rfl | (apply Fin.ext; first | exact mod_pred_succ _ | exact mod_succ_pred _)

/-- Wrap-around adjacency reciprocity. -/
theorem wrapNeighbor_eq_iff (N : GridDims) (c c' : Cell N) (d : Dir) :
    N.wrapNeighbor c d = c' ↔ N.wrapNeighbor c' d.opp = c := by
  constructor
  · rintro rfl; exact N.wrapNeighbor_opp c d
  · rintro rfl; simpa only [Dir.opp_opp] using N.wrapNeighbor_opp c' d.opp

/-- Directional characterization of `GridDims.wrapNeighbor` along `+X`. -/
theorem wrapNeighbor_posX (N : GridDims) (c : Cell N) :
    N.wrapNeighbor c .posX =
      (⟨(c.1.val + 1) % N.nx, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1.isLt)⟩,
       c.2.1, c.2.2) := rfl

/-- Directional characterization of `GridDims.wrapNeighbor` along `-X`. -/
theorem wrapNeighbor_negX (N : GridDims) (c : Cell N) :
    N.wrapNeighbor c .negX =
      (⟨(c.1.val + N.nx - 1) % N.nx,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1.isLt)⟩, c.2.1, c.2.2) := rfl

/-- Directional characterization of `GridDims.wrapNeighbor` along `+Y`. -/
theorem wrapNeighbor_posY (N : GridDims) (c : Cell N) :
    N.wrapNeighbor c .posY =
      (c.1, ⟨(c.2.1.val + 1) % N.ny,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.1.isLt)⟩, c.2.2) := rfl

/-- Directional characterization of `GridDims.wrapNeighbor` along `-Y`. -/
theorem wrapNeighbor_negY (N : GridDims) (c : Cell N) :
    N.wrapNeighbor c .negY =
      (c.1, ⟨(c.2.1.val + N.ny - 1) % N.ny,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.1.isLt)⟩, c.2.2) := rfl

/-- Directional characterization of `GridDims.wrapNeighbor` along `+Z`. -/
theorem wrapNeighbor_posZ (N : GridDims) (c : Cell N) :
    N.wrapNeighbor c .posZ =
      (c.1, c.2.1, ⟨(c.2.2.val + 1) % N.nz,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.2.isLt)⟩) := rfl

/-- Directional characterization of `GridDims.wrapNeighbor` along `-Z`. -/
theorem wrapNeighbor_negZ (N : GridDims) (c : Cell N) :
    N.wrapNeighbor c .negZ =
      (c.1, c.2.1, ⟨(c.2.2.val + N.nz - 1) % N.nz,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.2.isLt)⟩) := rfl

end GridDims

/-! ### Pairwise tile constraints and boundary conditions -/

/-- Pairwise nearest-neighbor tile constraints along directions `±X, ±Y, ±Z` (`main.tex:177-182`).
The Boolean predicate `allowed d t₁ t₂` holds iff tile `t₂` is admissible in direction `d` from
tile `t₁`, subject to directional reciprocity `symm`. -/
@[ext]
structure TileConstraint (Tile : Type*) where
  /-- Pairwise admissibility in direction `d` from `t₁` to `t₂`. -/
  allowed : Dir → Tile → Tile → Bool
  /-- Directional reciprocity of pairwise constraints. -/
  symm : ∀ (d : Dir) (t₁ t₂ : Tile), allowed d t₁ t₂ = allowed d.opp t₂ t₁

/-- Boundary condition for neighbors that fall outside the grid bounds (`main.tex:534-537,
733-742`). -/
inductive BoundaryCond (Tile : Type*)
  | /-- No constraint is imposed across an out-of-bounds face. -/
    free
  | /-- Hard boundary condition: out-of-bounds neighbors act as a fixed `zeroTile`. -/
    hard (zeroTile : Tile)
  | /-- Wrap-around (periodic toroidal) boundary condition. -/
    wrap
  deriving DecidableEq

/-! ### Domain states, support, resolution, and arc consistency -/

/-- A cell-by-cell tile domain assignment (`main.tex:193-194`): `S c` is the finite set of
available tiles at cell `c`. -/
abbrev DomainState (N : GridDims) (Tile : Type*) :=
  Cell N → Finset Tile

/-- The fully indeterminate domain state where every cell holds the full tile domain
(`main.tex:192-194, 486`). -/
@[expose] def indeterminateState (N : GridDims) (Tile : Type*) [Fintype Tile] :
    DomainState N Tile :=
  fun _ ↦ Finset.univ

/-- Every cell of `indeterminateState` holds `Finset.univ`. -/
theorem indeterminateState_eq_univ (N : GridDims) (Tile : Type*) [Fintype Tile] (c : Cell N) :
    indeterminateState N Tile c = Finset.univ := rfl

/-- Every tile belongs to every cell of `indeterminateState`. -/
theorem mem_indeterminateState (N : GridDims) (Tile : Type*) [Fintype Tile]
    (c : Cell N) (t : Tile) : t ∈ indeterminateState N Tile c :=
  Finset.mem_univ t

/-- The singleton domain state assigning `{σ c}` to each cell `c`. -/
@[expose] def singletonState {N : GridDims} {Tile : Type*} (σ : Cell N → Tile) :
    DomainState N Tile :=
  fun c ↦ {σ c}

/-- Each cell of `singletonState σ` holds `{σ c}`. -/
theorem singletonState_eq_singleton {N : GridDims} {Tile : Type*}
    (σ : Cell N → Tile) (c : Cell N) : singletonState σ c = {σ c} := rfl

/-- Membership characterization for `singletonState`. -/
theorem mem_singletonState_iff {N : GridDims} {Tile : Type*}
    (σ : Cell N → Tile) (c : Cell N) (t : Tile) :
    t ∈ singletonState σ c ↔ t = σ c :=
  Finset.mem_singleton

/-- Tile `t` at cell `c` has *support from direction `d`* in domain state `S` (`main.tex:184-185`):
the neighboring cell in direction `d` (or fixed hard boundary tile) admits a compatible tile. -/
@[expose] def HasSupportFrom {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile)
    (c : Cell N) (d : Dir) (t : Tile) : Prop :=
  match bc with
  | .free =>
      match N.neighbor c d with
      | some c' => ∃ t' ∈ S c', C.allowed d t t' = true
      | none => True
  | .hard z =>
      match N.neighbor c d with
      | some c' => ∃ t' ∈ S c', C.allowed d t t' = true
      | none => C.allowed d t z = true
  | .wrap =>
      ∃ t' ∈ S (N.wrapNeighbor c d), C.allowed d t t' = true

/-- Characterization of `HasSupportFrom` under `BoundaryCond.free`. -/
theorem hasSupportFrom_free_iff {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (S : DomainState N Tile) (c : Cell N) (d : Dir) (t : Tile) :
    HasSupportFrom C BoundaryCond.free S c d t ↔
      match N.neighbor c d with
      | some c' => ∃ t' ∈ S c', C.allowed d t t' = true
      | none => True :=
  Iff.rfl

/-- Characterization of `HasSupportFrom` under `BoundaryCond.hard`. -/
theorem hasSupportFrom_hard_iff {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (z : Tile) (S : DomainState N Tile)
    (c : Cell N) (d : Dir) (t : Tile) :
    HasSupportFrom C (BoundaryCond.hard z) S c d t ↔
      match N.neighbor c d with
      | some c' => ∃ t' ∈ S c', C.allowed d t t' = true
      | none => C.allowed d t z = true :=
  Iff.rfl

/-- Characterization of `HasSupportFrom` under `BoundaryCond.wrap`. -/
theorem hasSupportFrom_wrap_iff {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (S : DomainState N Tile) (c : Cell N) (d : Dir) (t : Tile) :
    HasSupportFrom C BoundaryCond.wrap S c d t ↔
      ∃ t' ∈ S (N.wrapNeighbor c d), C.allowed d t t' = true :=
  Iff.rfl

instance instDecidableHasSupportFrom {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile)
    (c : Cell N) (d : Dir) (t : Tile) :
    Decidable (HasSupportFrom C bc S c d t) := by
  unfold HasSupportFrom
  cases bc with
  | free =>
      cases N.neighbor c d <;> infer_instance
  | hard z =>
      cases N.neighbor c d <;> infer_instance
  | wrap =>
      infer_instance

/-- Support from direction `d` is monotone in the domain state `S`. -/
theorem HasSupportFrom.mono {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S₁ S₂ : DomainState N Tile}
    (hS : S₁ ≤ S₂) {c : Cell N} {d : Dir} {t : Tile}
    (h : HasSupportFrom C bc S₁ c d t) : HasSupportFrom C bc S₂ c d t := by
  unfold HasSupportFrom at h ⊢
  cases bc with
  | free =>
      cases hnb : N.neighbor c d with
      | none => trivial
      | some c' =>
          simp only [hnb] at h
          rcases h with ⟨t', ht', hall⟩
          exact ⟨t', hS c' ht', hall⟩
  | hard z =>
      cases hnb : N.neighbor c d with
      | none => simpa only [hnb] using h
      | some c' =>
          simp only [hnb] at h
          rcases h with ⟨t', ht', hall⟩
          exact ⟨t', hS c' ht', hall⟩
  | wrap =>
      rcases h with ⟨t', ht', hall⟩
      exact ⟨t', hS _ ht', hall⟩

/-- Tile `t` at cell `c` *has support* (is supported) in state `S` iff it has support from every
grid direction (`main.tex:186`). -/
@[expose] def IsSupported {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile)
    (c : Cell N) (t : Tile) : Prop :=
  ∀ d : Dir, HasSupportFrom C bc S c d t

instance instDecidableIsSupported {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile)
    (c : Cell N) (t : Tile) :
    Decidable (IsSupported C bc S c t) := by
  unfold IsSupported
  infer_instance

/-- Full support is monotone in the domain state `S`. -/
theorem IsSupported.mono {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S₁ S₂ : DomainState N Tile}
    (hS : S₁ ≤ S₂) {c : Cell N} {t : Tile}
    (h : IsSupported C bc S₁ c t) : IsSupported C bc S₂ c t :=
  fun d ↦ (h d).mono hS

/-- A cell `c` is *resolved* in state `S` iff it holds a single supported tile
(`main.tex:188`). -/
def IsResolvedCell {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile)
    (c : Cell N) : Prop :=
  ∃ t : Tile, S c = {t} ∧ IsSupported C bc S c t

/-- Characterization of `IsResolvedCell`. -/
theorem isResolvedCell_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S : DomainState N Tile} {c : Cell N} :
    IsResolvedCell C bc S c ↔ ∃ t : Tile, S c = {t} ∧ IsSupported C bc S c t :=
  Iff.rfl

/-- A grid domain state `S` is *resolved* iff every cell is resolved (`main.tex:189`). -/
def IsResolved {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile) : Prop :=
  ∀ c : Cell N, IsResolvedCell C bc S c

/-- Characterization of `IsResolved`. -/
theorem isResolved_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S : DomainState N Tile} :
    IsResolved C bc S ↔ ∀ c : Cell N, IsResolvedCell C bc S c :=
  Iff.rfl

/-- A domain state `S` is *contradictory* iff some cell holds no tiles (`main.tex:190`). -/
def IsContradictory {N : GridDims} {Tile : Type*} (S : DomainState N Tile) : Prop :=
  ∃ c : Cell N, S c = ∅

/-- Characterization of `IsContradictory`. -/
theorem isContradictory_iff {N : GridDims} {Tile : Type*} {S : DomainState N Tile} :
    IsContradictory S ↔ ∃ c : Cell N, S c = ∅ :=
  Iff.rfl

instance instDecidableIsContradictory {N : GridDims} {Tile : Type*} (S : DomainState N Tile) :
    Decidable (IsContradictory S) :=
  decidable_of_iff (∃ c : Cell N, ¬ (S c).Nonempty) <| by
    simp only [isContradictory_iff, Finset.not_nonempty_iff_eq_empty]

/-- Characterization of non-contradictory states: every cell has a nonempty tile domain. -/
theorem not_isContradictory_iff {N : GridDims} {Tile : Type*} {S : DomainState N Tile} :
    ¬ IsContradictory S ↔ ∀ c : Cell N, (S c).Nonempty := by
  simp only [IsContradictory, not_exists, Finset.nonempty_iff_ne_empty]

/-- A domain state `S` is *Arc Consistent* (AC) iff every tile in every cell is supported
(`main.tex:207-209`). -/
def IsArcConsistent {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile) : Prop :=
  ∀ c : Cell N, ∀ t ∈ S c, IsSupported C bc S c t

/-- Characterization of `IsArcConsistent`. -/
theorem isArcConsistent_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S : DomainState N Tile} :
    IsArcConsistent C bc S ↔ ∀ c : Cell N, ∀ t ∈ S c, IsSupported C bc S c t :=
  Iff.rfl

/-- A domain state `S` is *pinned arc consistent* with respect to a pinned cell set `pinned` iff
every tile in every unpinned cell is supported (`main.tex:525-528`). -/
def IsPinnedArcConsistent {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (pinned : Finset (Cell N))
    (S : DomainState N Tile) : Prop :=
  ∀ c : Cell N, c ∉ pinned → ∀ t ∈ S c, IsSupported C bc S c t

/-- Characterization of `IsPinnedArcConsistent`. -/
theorem isPinnedArcConsistent_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {pinned : Finset (Cell N)}
    {S : DomainState N Tile} :
    IsPinnedArcConsistent C bc pinned S ↔
      ∀ c : Cell N, c ∉ pinned → ∀ t ∈ S c, IsSupported C bc S c t :=
  Iff.rfl

/-- With no pinned cells, pinned arc consistency coincides with arc consistency. -/
theorem isPinnedArcConsistent_empty_iff {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile) :
    IsPinnedArcConsistent C bc ∅ S ↔ IsArcConsistent C bc S := by
  simp only [IsPinnedArcConsistent, IsArcConsistent, Finset.notMem_empty, not_false_eq_true,
    forall_const]

/-- Enlarging the pinned cell set preserves pinned arc consistency. -/
theorem IsPinnedArcConsistent.mono_pinned {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {p₁ p₂ : Finset (Cell N)}
    {S : DomainState N Tile} (hp : p₁ ⊆ p₂)
    (h : IsPinnedArcConsistent C bc p₁ S) : IsPinnedArcConsistent C bc p₂ S :=
  fun c hc t ht ↦ h c (fun hc₁ ↦ hc (hp hc₁)) t ht

/-- A single-tile assignment `σ : Cell N → Tile` is a *valid grid realization* iff every cell's
tile respects the pairwise tile constraints with all its neighbors and boundary conditions
(`main.tex:117-118, 197-199`). -/
def IsValidRealization {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (σ : Cell N → Tile) : Prop :=
  ∀ (c : Cell N) (d : Dir),
    match bc with
    | .free =>
        ∀ c', N.neighbor c d = some c' → C.allowed d (σ c) (σ c') = true
    | .hard z =>
        match N.neighbor c d with
        | some c' => C.allowed d (σ c) (σ c') = true
        | none => C.allowed d (σ c) z = true
    | .wrap =>
        C.allowed d (σ c) (σ (N.wrapNeighbor c d)) = true

/-- Characterization of `IsValidRealization` under free boundary conditions. -/
theorem isValidRealization_free_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {σ : Cell N → Tile} :
    IsValidRealization C BoundaryCond.free σ ↔
      ∀ (c : Cell N) (d : Dir) (c' : Cell N),
        N.neighbor c d = some c' → C.allowed d (σ c) (σ c') = true :=
  Iff.rfl

/-- Characterization of `IsValidRealization` under hard boundary conditions. -/
theorem isValidRealization_hard_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {z : Tile} {σ : Cell N → Tile} :
    IsValidRealization C (BoundaryCond.hard z) σ ↔
      ∀ (c : Cell N) (d : Dir),
        match N.neighbor c d with
        | some c' => C.allowed d (σ c) (σ c') = true
        | none => C.allowed d (σ c) z = true :=
  Iff.rfl

/-- Characterization of `IsValidRealization` under wrap-around boundary conditions. -/
theorem isValidRealization_wrap_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {σ : Cell N → Tile} :
    IsValidRealization C BoundaryCond.wrap σ ↔
      ∀ (c : Cell N) (d : Dir), C.allowed d (σ c) (σ (N.wrapNeighbor c d)) = true :=
  Iff.rfl

/-- A realization `σ` is compatible with domain state `S` iff `σ c ∈ S c` at every cell `c`. -/
def RealizationCompatible {N : GridDims} {Tile : Type*}
    (S : DomainState N Tile) (σ : Cell N → Tile) : Prop :=
  ∀ c : Cell N, σ c ∈ S c

/-- Characterization of `RealizationCompatible`. -/
theorem realizationCompatible_iff {N : GridDims} {Tile : Type*}
    {S : DomainState N Tile} {σ : Cell N → Tile} :
    RealizationCompatible S σ ↔ ∀ c : Cell N, σ c ∈ S c :=
  Iff.rfl

/-- The CBTG solvability predicate (`main.tex:197-199`): existence of a valid grid realization. -/
def CBTGSolvable {Tile : Type*} (C : TileConstraint Tile) (bc : BoundaryCond Tile)
    (N : GridDims) : Prop :=
  ∃ σ : Cell N → Tile, IsValidRealization C bc σ

/-- Characterization of `CBTGSolvable`. -/
theorem cbtgSolvable_iff {Tile : Type*} {C : TileConstraint Tile} {bc : BoundaryCond Tile}
    {N : GridDims} :
    CBTGSolvable C bc N ↔ ∃ σ : Cell N → Tile, IsValidRealization C bc σ :=
  Iff.rfl

/-- Support in `singletonState σ` matches the realization constraint at `(c, d)`. -/
theorem hasSupportFrom_singletonState_iff {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (σ : Cell N → Tile)
    (c : Cell N) (d : Dir) :
    HasSupportFrom C bc (singletonState σ) c d (σ c) ↔
      match bc with
      | .free => ∀ c', N.neighbor c d = some c' → C.allowed d (σ c) (σ c') = true
      | .hard z =>
          match N.neighbor c d with
          | some c' => C.allowed d (σ c) (σ c') = true
          | none => C.allowed d (σ c) z = true
      | .wrap => C.allowed d (σ c) (σ (N.wrapNeighbor c d)) = true := by
  unfold HasSupportFrom singletonState
  cases bc with
  | free =>
      cases hnb : N.neighbor c d with
      | none =>
          constructor
          · intro _ c' h; cases h
          · intro _; trivial
      | some c' => simp only [Finset.mem_singleton, exists_eq_left, Option.some.injEq, forall_eq']
  | hard z =>
      cases hnb : N.neighbor c d with
      | none => rfl
      | some c' => simp only [Finset.mem_singleton, exists_eq_left]
  | wrap =>
      simp only [Finset.mem_singleton, exists_eq_left]

/-- A domain state `S` is resolved if and only if it is the singleton state of a valid CBTG
realization (`main.tex:188-189, 197-199`). -/
theorem isResolved_iff_exists_validRealization {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (S : DomainState N Tile) :
    IsResolved C bc S ↔ ∃ σ : Cell N → Tile, IsValidRealization C bc σ ∧ S = singletonState σ := by
  constructor
  · intro hRes
    choose σ hσ using hRes
    refine ⟨σ, ?_, funext fun c ↦ (hσ c).1⟩
    intro c d
    have hEq : S = singletonState σ := funext fun x ↦ (hσ x).1
    have hSup := (hσ c).2 d
    rw [hEq] at hSup
    exact (hasSupportFrom_singletonState_iff C bc σ c d).mp hSup
  · rintro ⟨σ, hVal, rfl⟩ c
    refine ⟨σ c, rfl, fun d ↦ ?_⟩
    exact (hasSupportFrom_singletonState_iff C bc σ c d).mpr (hVal c d)

/-- Every resolved domain state is arc consistent. -/
theorem isArcConsistent_of_isResolved {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S : DomainState N Tile}
    (h : IsResolved C bc S) : IsArcConsistent C bc S := by
  intro c t ht
  obtain ⟨t₀, hEq, hSup⟩ := h c
  rw [hEq, Finset.mem_singleton] at ht
  subst ht
  exact hSup

/-- Every resolved domain state is non-contradictory. -/
theorem not_isContradictory_of_isResolved {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S : DomainState N Tile}
    (h : IsResolved C bc S) : ¬ IsContradictory S := by
  rintro ⟨c, hc⟩
  obtain ⟨t, hEq, _⟩ := h c
  rw [hEq] at hc
  exact Finset.singleton_ne_empty t hc

/-- A valid realization induces a resolved (hence arc-consistent) singleton state. -/
theorem isResolved_singletonState {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {σ : Cell N → Tile}
    (h : IsValidRealization C bc σ) : IsResolved C bc (singletonState σ) :=
  (isResolved_iff_exists_validRealization C bc (singletonState σ)).mpr ⟨σ, h, rfl⟩

/-- Any valid realization compatible with `S` is supported at every cell in `S`. -/
theorem isSupported_of_validRealization {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {S : DomainState N Tile}
    {σ : Cell N → Tile} (hVal : IsValidRealization C bc σ) (hComp : RealizationCompatible S σ)
    (c : Cell N) : IsSupported C bc S c (σ c) := by
  have hle : singletonState σ ≤ S := fun x t ht ↦ by
    rw [singletonState, Finset.mem_singleton] at ht
    subst ht
    exact hComp x
  have hRes := isResolved_singletonState hVal c
  obtain ⟨t, hEq, hSup⟩ := hRes
  have ht : t = σ c := (Finset.singleton_inj.mp hEq).symm
  subst ht
  exact hSup.mono hle

/-! ### Sub-blocks and boundary pinning -/

/-- A rectangular cuboid sub-block inside grid `N`, of size `M_x × M_y × M_z` with
`1 ≤ M_a ≤ N_a` (`main.tex:201-206`). -/
@[ext]
structure Block (N : GridDims) : Type where
  /-- Origin X coordinate in the parent grid. -/
  ox : ℕ
  /-- Origin Y coordinate in the parent grid. -/
  oy : ℕ
  /-- Origin Z coordinate in the parent grid. -/
  oz : ℕ
  /-- Dimensions `(M_x, M_y, M_z)` of the sub-block. -/
  dims : GridDims
  /-- Each block dimension is positive (`1 ≤ M_a`). -/
  pos : dims.IsPositive
  /-- Block fits along the X axis (`ox + M_x ≤ N_x`). -/
  boundX : ox + dims.nx ≤ N.nx
  /-- Block fits along the Y axis (`oy + M_y ≤ N_y`). -/
  boundY : oy + dims.ny ≤ N.ny
  /-- Block fits along the Z axis (`oz + M_z ≤ N_z`). -/
  boundZ : oz + dims.nz ≤ N.nz
  deriving DecidableEq

namespace Block

/-- Embed a block cell into its corresponding coordinate in the parent grid `N`. -/
@[expose] def embed {N : GridDims} (B : Block N) (u : Cell B.dims) : Cell N :=
  (⟨B.ox + u.1.val, by have := u.1.isLt; have := B.boundX; omega⟩,
   ⟨B.oy + u.2.1.val, by have := u.2.1.isLt; have := B.boundY; omega⟩,
   ⟨B.oz + u.2.2.val, by have := u.2.2.isLt; have := B.boundZ; omega⟩)

/-- The block embedding into the parent grid is injective. -/
theorem embed_injective {N : GridDims} (B : Block N) : Function.Injective B.embed := by
  rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩, ⟨z₁, hz₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩, ⟨z₂, hz₂⟩⟩ h
  simp only [embed, Prod.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨hx, hy, hz⟩
  refine Prod.ext (Fin.ext (show x₁ = x₂ by omega))
    (Prod.ext (Fin.ext (show y₁ = y₂ by omega)) (Fin.ext (show z₁ = z₂ by omega)))

/-- The finite set of parent-grid cells covered by block `B`. -/
def cellSet {N : GridDims} (B : Block N) : Finset (Cell N) :=
  Finset.univ.image B.embed

/-- Membership characterization for `Block.cellSet`. -/
theorem mem_cellSet_iff {N : GridDims} (B : Block N) (c : Cell N) :
    c ∈ B.cellSet ↔ ∃ u : Cell B.dims, B.embed u = c := by
  simp only [cellSet, Finset.mem_image, Finset.mem_univ, true_and]

/-- Neighboring cells inside a block embed to neighboring cells in the parent grid. -/
theorem neighbor_embed_of_neighbor {N : GridDims} (B : Block N)
    {u v : Cell B.dims} {d : Dir} (h : B.dims.neighbor u d = some v) :
    N.neighbor (B.embed u) d = some (B.embed v) := by
  rcases u with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  rcases v with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩
  have hbx := B.boundX; have hby := B.boundY; have hbz := B.boundZ
  cases d <;> dsimp only [GridDims.neighbor, embed] at h ⊢ <;>
    split_ifs at h <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h <;>
    (split_ifs <;>
      [ (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]; omega);
        (exfalso; omega) ])

/-- A block cell `u` lies on the *interior boundary* of `B` iff some face of `u` is on the
boundary of `B` while NOT on the boundary of the parent grid `N` (`main.tex:122, 490, 523-524`). -/
@[expose] def isInteriorBoundary {N : GridDims} (B : Block N) (u : Cell B.dims) : Prop :=
  ∃ d : Dir, B.dims.neighbor u d = none ∧ (N.neighbor (B.embed u) d).isSome

/-- Coordinate characterization of `Block.isInteriorBoundary`: cell `u` lies on the interior
boundary of `B` iff one of its six faces touches a block boundary that lies strictly inside the
parent grid `N`. -/
theorem isInteriorBoundary_iff_coords {N : GridDims} (B : Block N) (u : Cell B.dims) :
    B.isInteriorBoundary u ↔
      (u.1.val + 1 = B.dims.nx ∧ B.ox + B.dims.nx < N.nx) ∨
      (u.1.val = 0 ∧ 0 < B.ox) ∨
      (u.2.1.val + 1 = B.dims.ny ∧ B.oy + B.dims.ny < N.ny) ∨
      (u.2.1.val = 0 ∧ 0 < B.oy) ∨
      (u.2.2.val + 1 = B.dims.nz ∧ B.oz + B.dims.nz < N.nz) ∨
      (u.2.2.val = 0 ∧ 0 < B.oz) := by
  rcases u with ⟨⟨ux, hux⟩, ⟨uy, huy⟩, ⟨uz, huz⟩⟩
  have hbx := B.boundX; have hby := B.boundY; have hbz := B.boundZ
  dsimp only
  constructor
  · rintro ⟨d, hnone, hsome⟩
    cases d <;> dsimp only [GridDims.neighbor, embed] at hnone hsome <;>
      split_ifs at hnone hsome <;>
      first | (cases hnone; done) | (simp at hsome; done) | omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨.posX, ?_, ?_⟩ <;> dsimp only [GridDims.neighbor, embed] <;> split_ifs <;>
        first | rfl | omega
    · refine ⟨.negX, ?_, ?_⟩ <;> dsimp only [GridDims.neighbor, embed] <;> split_ifs <;>
        first | rfl | omega
    · refine ⟨.posY, ?_, ?_⟩ <;> dsimp only [GridDims.neighbor, embed] <;> split_ifs <;>
        first | rfl | omega
    · refine ⟨.negY, ?_, ?_⟩ <;> dsimp only [GridDims.neighbor, embed] <;> split_ifs <;>
        first | rfl | omega
    · refine ⟨.posZ, ?_, ?_⟩ <;> dsimp only [GridDims.neighbor, embed] <;> split_ifs <;>
        first | rfl | omega
    · refine ⟨.negZ, ?_, ?_⟩ <;> dsimp only [GridDims.neighbor, embed] <;> split_ifs <;>
        first | rfl | omega

instance instDecidableIsInteriorBoundary {N : GridDims} (B : Block N) (u : Cell B.dims) :
    Decidable (B.isInteriorBoundary u) := by
  unfold isInteriorBoundary
  infer_instance

/-- The set of pinned interior-boundary cells of block `B` (`main.tex:490, 523-528`). -/
def pinnedCells {N : GridDims} (B : Block N) : Finset (Cell B.dims) :=
  Finset.univ.filter fun u ↦ B.isInteriorBoundary u

/-- Membership in `B.pinnedCells` characterizes interior-boundary cells. -/
theorem mem_pinnedCells_iff {N : GridDims} (B : Block N) (u : Cell B.dims) :
    u ∈ B.pinnedCells ↔ B.isInteriorBoundary u := by
  simp only [pinnedCells, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The unpinned (free) cells of block `B` that POMS resolves and copies into `G`. -/
def freeCells {N : GridDims} (B : Block N) : Finset (Cell B.dims) :=
  Finset.univ \ B.pinnedCells

/-- Membership in `B.freeCells` characterizes non-interior-boundary cells. -/
theorem mem_freeCells_iff {N : GridDims} (B : Block N) (u : Cell B.dims) :
    u ∈ B.freeCells ↔ ¬ B.isInteriorBoundary u := by
  simp only [freeCells, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_pinnedCells_iff]

/-- Every parent-grid neighbor of an unpinned block cell lies inside the block. -/
theorem neighbor_of_not_isInteriorBoundary {N : GridDims} (B : Block N)
    {u : Cell B.dims} (hu : ¬ B.isInteriorBoundary u) {d : Dir} {c' : Cell N}
    (hnb : N.neighbor (B.embed u) d = some c') :
    ∃ v : Cell B.dims, B.dims.neighbor u d = some v ∧ B.embed v = c' := by
  cases h : B.dims.neighbor u d with
  | none =>
      exfalso
      exact hu ⟨d, h, by simp only [hnb, Option.isSome_some]⟩
  | some v =>
      refine ⟨v, rfl, ?_⟩
      have h1 := B.neighbor_embed_of_neighbor h
      exact Option.some.inj (h1.symm.trans hnb)

/-- If a block cell is on the block boundary and is NOT an interior-boundary cell, then its
embedding lies on the parent-grid boundary in the same direction. -/
theorem grid_boundary_of_not_isInteriorBoundary {N : GridDims} (B : Block N)
    {u : Cell B.dims} (hu : ¬ B.isInteriorBoundary u) {d : Dir}
    (hnone : B.dims.neighbor u d = none) :
    N.neighbor (B.embed u) d = none := by
  cases h : N.neighbor (B.embed u) d with
  | none => rfl
  | some c' =>
      exfalso
      exact hu ⟨d, hnone, by simp only [h, Option.isSome_some]⟩

/-- The full-grid block covering the entire grid `N`. -/
def full (N : GridDims) (hN : N.IsPositive) : Block N where
  ox := 0
  oy := 0
  oz := 0
  dims := N
  pos := hN
  boundX := by simp
  boundY := by simp
  boundZ := by simp

/-- The full-grid block has no interior-boundary pinned cells. -/
theorem pinnedCells_full (N : GridDims) (hN : N.IsPositive) :
    (Block.full N hN).pinnedCells = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_pinnedCells_iff] at hu
  rcases hu with ⟨d, h1, h2⟩
  have hemb : (Block.full N hN).embed u = u := by
    rcases u with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨z, _⟩⟩
    simp [Block.embed, Block.full]
  rw [hemb] at h2
  change (N.neighbor u d).isSome = true at h2
  change N.neighbor u d = none at h1
  rw [h1] at h2
  exact Bool.false_ne_true h2

end Block

private lemma exists_axis_cover {n m x : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hx : x < n)
    (h3 : 3 ≤ m ∨ m = n) :
    ∃ o u : ℕ, o + m ≤ n ∧ u < m ∧ o + u = x ∧
      (u = 0 → o = 0) ∧ (u + 1 = m → o + m = n) := by
  rcases h3 with h3 | rfl
  · by_cases hx0 : x = 0
    · refine ⟨0, 0, by omega, hm, by omega, fun _ ↦ rfl, fun h ↦ by omega⟩
    · by_cases hxn : x + 1 = n
      · refine ⟨n - m, m - 1, by omega, by omega, by omega, fun h ↦ by omega, fun _ ↦ by omega⟩
      · by_cases hfit : x - 1 + m ≤ n
        · refine ⟨x - 1, 1, hfit, by omega, by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        · refine ⟨n - m, x - (n - m), by omega, by omega, by omega, fun h ↦ by omega,
            fun h ↦ by omega⟩
  · exact ⟨0, x, by omega, hx, by omega, fun _ ↦ rfl, fun _ ↦ by omega⟩

/-- **Unpinned-block covering lemma**: whenever block dimensions `M` satisfy `1 ≤ M_a ≤ N_a` and
`3 ≤ M_a ∨ M_a = N_a` along each axis, every cell `c` of grid `N` belongs to the unpinned
(`freeCells`) interior of some block `B : Block N` of dimensions `M`. -/
theorem exists_block_freeCell_covering {N M : GridDims}
    (hM : M.IsPositive) (hMx : M.nx ≤ N.nx) (hMy : M.ny ≤ N.ny) (hMz : M.nz ≤ N.nz)
    (hCx : 3 ≤ M.nx ∨ M.nx = N.nx) (hCy : 3 ≤ M.ny ∨ M.ny = N.ny) (hCz : 3 ≤ M.nz ∨ M.nz = N.nz)
    (c : Cell N) :
    ∃ (B : Block N) (u : Cell B.dims),
      B.dims = M ∧ B.embed u = c ∧ u ∈ B.freeCells := by
  rcases c with ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩, ⟨cz, hcz⟩⟩
  obtain ⟨ox, ux, hox, hux, heqx, hlx, hrx⟩ := exists_axis_cover hM.1 hMx hcx hCx
  obtain ⟨oy, uy, hoy, huy, heqy, hly, hry⟩ := exists_axis_cover hM.2.1 hMy hcy hCy
  obtain ⟨oz, uz, hoz, huz, heqz, hlz, hrz⟩ := exists_axis_cover hM.2.2 hMz hcz hCz
  let B : Block N := ⟨ox, oy, oz, M, hM, hox, hoy, hoz⟩
  let u : Cell B.dims := (⟨ux, hux⟩, ⟨uy, huy⟩, ⟨uz, huz⟩)
  refine ⟨B, u, rfl, ?_, ?_⟩
  · simp only [Block.embed, B, u, Prod.mk.injEq, Fin.mk.injEq]
    exact ⟨heqx, heqy, heqz⟩
  · rw [Block.mem_freeCells_iff]
    rintro ⟨d, hnone, hsome⟩
    cases d <;> simp only [GridDims.neighbor, Block.embed, B, u] at hnone hsome
    · by_cases h1 : ux + 1 < M.nx
      · simp [h1] at hnone
      · by_cases h2 : ox + ux + 1 < N.nx
        · have := hrx (by omega); omega
        · simp [h2] at hsome
    · by_cases h1 : 0 < ux
      · simp [h1] at hnone
      · by_cases h2 : 0 < ox + ux
        · have := hlx (by omega); omega
        · simp [h2] at hsome
    · by_cases h1 : uy + 1 < M.ny
      · simp [h1] at hnone
      · by_cases h2 : oy + uy + 1 < N.ny
        · have := hry (by omega); omega
        · simp [h2] at hsome
    · by_cases h1 : 0 < uy
      · simp [h1] at hnone
      · by_cases h2 : 0 < oy + uy
        · have := hly (by omega); omega
        · simp [h2] at hsome
    · by_cases h1 : uz + 1 < M.nz
      · simp [h1] at hnone
      · by_cases h2 : oz + uz + 1 < N.nz
        · have := hrz (by omega); omega
        · simp [h2] at hsome
    · by_cases h1 : 0 < uz
      · simp [h1] at hnone
      · by_cases h2 : 0 < oz + uz
        · have := hlz (by omega); omega
        · simp [h2] at hsome

/-! ### Setup restrictions and grid-level solver states -/

/-- Per-cell initial setup restrictions (`main.tex:545-546`), allowing tiles to be restricted or
pinned on individual cells. -/
@[ext]
structure SetupRestriction (N : GridDims) (Tile : Type*) where
  /-- Permitted tile domain at each cell. -/
  allowed : DomainState N Tile
  /-- Cells pinned by the initial setup restriction. -/
  pinned : Finset (Cell N)

namespace SetupRestriction

/-- The trivial setup restriction imposing no tile removals and no pinned cells. -/
def trivial (N : GridDims) (Tile : Type*) [Fintype Tile] : SetupRestriction N Tile where
  allowed := indeterminateState N Tile
  pinned := ∅

/-- The allowed domain of `SetupRestriction.trivial` is `indeterminateState`. -/
@[simp]
theorem trivial_allowed (N : GridDims) (Tile : Type*) [Fintype Tile] :
    (trivial N Tile).allowed = indeterminateState N Tile := by
  rfl

/-- The pinned cell set of `SetupRestriction.trivial` is empty. -/
@[simp]
theorem trivial_pinned (N : GridDims) (Tile : Type*) [Fintype Tile] :
    (trivial N Tile).pinned = ∅ := by
  rfl

end SetupRestriction

/-- Grid-level solver state (`main.tex:513-514`): each cell stores either a single resolved tile
(`some t`) or an indeterminate marker (`none`). -/
abbrev GridState (N : GridDims) (Tile : Type*) :=
  Cell N → Option Tile

namespace GridState

/-- The fully indeterminate grid state (`none` at every cell, `main.tex:486`). -/
@[expose] def indeterminate (N : GridDims) (Tile : Type*) : GridState N Tile :=
  fun _ ↦ none

/-- Every cell of `GridState.indeterminate` is `none`. -/
theorem indeterminate_eq_none (N : GridDims) (Tile : Type*) (c : Cell N) :
    GridState.indeterminate N Tile c = none := rfl

/-- Embed a full single-tile realization into a fully resolved grid state. -/
@[expose] def ofRealization {N : GridDims} {Tile : Type*} (σ : Cell N → Tile) :
    GridState N Tile :=
  fun c ↦ some (σ c)

/-- Each cell of `GridState.ofRealization σ` carries `some (σ c)`. -/
theorem ofRealization_eq_some {N : GridDims} {Tile : Type*} (σ : Cell N → Tile) (c : Cell N) :
    GridState.ofRealization σ c = some (σ c) := rfl

/-- Convert a grid-level state into its induced full domain state (`some t ↦ {t}`,
`none ↦ Finset.univ`). -/
@[expose] def toDomainState {N : GridDims} {Tile : Type*} [Fintype Tile] (G : GridState N Tile) :
    DomainState N Tile :=
  fun c ↦ match G c with
    | some t => {t}
    | none => Finset.univ

/-- `toDomainState` maps a resolved cell `G c = some t` to `{t}`. -/
theorem toDomainState_of_eq_some {N : GridDims} {Tile : Type*} [Fintype Tile]
    {G : GridState N Tile} {c : Cell N} {t : Tile} (h : G c = some t) :
    G.toDomainState c = {t} := by
  simp only [toDomainState, h]

/-- `toDomainState` maps an indeterminate cell `G c = none` to `Finset.univ`. -/
theorem toDomainState_of_eq_none {N : GridDims} {Tile : Type*} [Fintype Tile]
    {G : GridState N Tile} {c : Cell N} (h : G c = none) :
    G.toDomainState c = Finset.univ := by
  simp only [toDomainState, h]

/-- The induced domain state of `GridState.ofRealization σ` is `singletonState σ`. -/
theorem toDomainState_ofRealization {N : GridDims} {Tile : Type*} [Fintype Tile]
    (σ : Cell N → Tile) :
    (GridState.ofRealization σ).toDomainState = singletonState σ :=
  rfl

/-- A grid state is *fully resolved* iff every cell carries a tile (`main.tex:487`). -/
def IsFullyResolved {N : GridDims} {Tile : Type*} (G : GridState N Tile) : Prop :=
  ∀ c : Cell N, (G c).isSome = true

/-- Characterization of `GridState.IsFullyResolved`. -/
theorem isFullyResolved_iff {N : GridDims} {Tile : Type*} {G : GridState N Tile} :
    IsFullyResolved G ↔ ∀ c : Cell N, (G c).isSome = true :=
  Iff.rfl

/-- A grid state `G` is *locally consistent* iff every adjacent pair of resolved cells (and every
resolved boundary cell under hard boundary conditions) satisfies the tile constraints. -/
def IsLocallyConsistent {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) (G : GridState N Tile) : Prop :=
  ∀ (c : Cell N) (t : Tile) (d : Dir), G c = some t →
    match bc with
    | .free =>
        ∀ c' t', N.neighbor c d = some c' → G c' = some t' → C.allowed d t t' = true
    | .hard z =>
        match N.neighbor c d with
        | some c' => ∀ t', G c' = some t' → C.allowed d t t' = true
        | none => C.allowed d t z = true
    | .wrap =>
        ∀ t', G (N.wrapNeighbor c d) = some t' → C.allowed d t t' = true

/-- Characterization of `GridState.IsLocallyConsistent`. -/
theorem isLocallyConsistent_iff {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {G : GridState N Tile} :
    IsLocallyConsistent C bc G ↔
      ∀ (c : Cell N) (t : Tile) (d : Dir), G c = some t →
        match bc with
        | .free =>
            ∀ c' t', N.neighbor c d = some c' → G c' = some t' → C.allowed d t t' = true
        | .hard z =>
            match N.neighbor c d with
            | some c' => ∀ t', G c' = some t' → C.allowed d t t' = true
            | none => C.allowed d t z = true
        | .wrap =>
            ∀ t', G (N.wrapNeighbor c d) = some t' → C.allowed d t t' = true :=
  Iff.rfl

/-- The fully indeterminate grid state is vacuously locally consistent. -/
theorem isLocallyConsistent_indeterminate {N : GridDims} {Tile : Type*}
    (C : TileConstraint Tile) (bc : BoundaryCond Tile) :
    IsLocallyConsistent C bc (indeterminate N Tile) := by
  intro c t d h
  simp [indeterminate] at h

/-- A fully resolved and locally consistent grid state yields a valid CBTG realization. -/
theorem exists_validRealization_of_fullyResolved {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {G : GridState N Tile}
    (hFull : IsFullyResolved G) (hLoc : IsLocallyConsistent C bc G) :
    ∃ σ : Cell N → Tile, IsValidRealization C bc σ ∧ G = ofRealization σ := by
  have hex : ∀ c : Cell N, ∃ t : Tile, G c = some t := fun c ↦
    Option.isSome_iff_exists.mp (hFull c)
  choose σ hσ using hex
  refine ⟨σ, ?_, funext hσ⟩
  intro c d
  have hcd := hLoc c (σ c) d (hσ c)
  cases bc with
  | free =>
      intro c' hnb
      exact hcd c' (σ c') hnb (hσ c')
  | hard z =>
      cases hnb : N.neighbor c d with
      | none => simpa only [hnb] using hcd
      | some c' =>
          simp only [hnb] at hcd
          exact hcd (σ c') (hσ c')
  | wrap =>
      exact hcd (σ (N.wrapNeighbor c d)) (hσ (N.wrapNeighbor c d))

/-- A valid realization's `ofRealization` state is locally consistent and fully resolved. -/
theorem isLocallyConsistent_ofRealization {N : GridDims} {Tile : Type*}
    {C : TileConstraint Tile} {bc : BoundaryCond Tile} {σ : Cell N → Tile}
    (hVal : IsValidRealization C bc σ) :
    IsLocallyConsistent C bc (ofRealization σ) := by
  intro c t d hc
  simp only [ofRealization, Option.some.injEq] at hc
  subst hc
  have h := hVal c d
  cases bc with
  | free =>
      intro c' t' hnb ht'
      simp only [ofRealization, Option.some.injEq] at ht'
      subst ht'
      exact h c' hnb
  | hard z =>
      cases hnb : N.neighbor c d with
      | none => simpa only [hnb] using h
      | some c' =>
          intro t' ht'
          simp only [ofRealization, Option.some.injEq] at ht'
          subst ht'
          simpa only [hnb] using h
  | wrap =>
      intro t' ht'
      simp only [ofRealization, Option.some.injEq] at ht'
      subst ht'
      exact h

/-- `ofRealization σ` is always fully resolved. -/
theorem isFullyResolved_ofRealization {N : GridDims} {Tile : Type*} (σ : Cell N → Tile) :
    IsFullyResolved (ofRealization σ) :=
  fun _ ↦ rfl

/-- The finite set of currently resolved cells in grid state `G`. -/
def resolvedCells {N : GridDims} {Tile : Type*} (G : GridState N Tile) : Finset (Cell N) :=
  Finset.univ.filter fun c ↦ (G c).isSome = true

/-- Membership in `resolvedCells G`. -/
theorem mem_resolvedCells_iff {N : GridDims} {Tile : Type*} (G : GridState N Tile) (c : Cell N) :
    c ∈ resolvedCells G ↔ (G c).isSome = true := by
  simp only [resolvedCells, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The resolved boundary of `G` (`main.tex:126-128, 496, 557-560`): resolved cells adjacent to at
least one indeterminate cell. -/
def resolvedBoundary {N : GridDims} {Tile : Type*} (G : GridState N Tile) : Finset (Cell N) :=
  Finset.univ.filter fun c ↦
    (G c).isSome = true ∧ ∃ d : Dir, ∃ c' : Cell N, N.neighbor c d = some c' ∧ G c' = none

/-- Membership in `resolvedBoundary G`. -/
theorem mem_resolvedBoundary_iff {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) (c : Cell N) :
    c ∈ resolvedBoundary G ↔
      (G c).isSome = true ∧ ∃ d : Dir, ∃ c' : Cell N, N.neighbor c d = some c' ∧ G c' = none := by
  simp only [resolvedBoundary, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every cell on the resolved boundary is a resolved cell. -/
theorem resolvedBoundary_subset_resolvedCells {N : GridDims} {Tile : Type*}
    (G : GridState N Tile) :
    resolvedBoundary G ⊆ resolvedCells G := by
  intro c hc
  rw [mem_resolvedCells_iff]
  exact ((mem_resolvedBoundary_iff G c).mp hc).1

private lemma exists_boundary_along_nat {k : ℕ} (P : Fin k → Prop)
    {a b : Fin k} (ha : P a) (hb : ¬ P b) :
    ∃ i j : Fin k, P i ∧ ¬ P j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  classical
  have hstep : ∀ d : ℕ, ∀ x y : Fin k, P x → ¬ P y →
      (if x.val ≤ y.val then y.val - x.val else x.val - y.val) = d →
      ∃ i j : Fin k, P i ∧ ¬ P j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    intro d
    induction d with
    | zero =>
        intro x y hx hy h0
        have heq : x = y := by
          ext; split_ifs at h0 <;> omega
        exact absurd (heq ▸ hx) hy
    | succ d ih =>
        intro x y hx hy hd
        by_cases hle : x.val ≤ y.val
        · rw [ite_eq_left hle] at hd
          let x' : Fin k := ⟨x.val + 1, by have := y.isLt; omega⟩
          by_cases hx' : P x'
          · refine ih x' y hx' hy ?_
            have hle' : x'.val ≤ y.val := by change x.val + 1 ≤ y.val; omega
            rw [ite_eq_left hle']
            change y.val - (x.val + 1) = d
            omega
          · exact ⟨x, x', hx, hx', Or.inl rfl⟩
        · rw [ite_eq_right hle] at hd
          let x' : Fin k := ⟨x.val - 1, by have := x.isLt; omega⟩
          by_cases hx' : P x'
          · by_cases hxy : x'.val ≤ y.val
            · have hxy' : x.val - 1 ≤ y.val := hxy
              have heq : x' = y := Fin.ext (show x.val - 1 = y.val by omega)
              exact absurd (heq ▸ hx') hy
            · refine ih x' y hx' hy ?_
              rw [ite_eq_right hxy]
              change (x.val - 1) - y.val = d
              omega
          · exact ⟨x, x', hx, hx', Or.inr (by change x.val - 1 + 1 = x.val; omega)⟩
  exact hstep _ a b ha hb rfl

/-- **Cuboid boundary non-emptiness**: if a grid state `G` has at least one resolved cell and at
least one indeterminate cell, then `resolvedBoundary G` is nonempty. -/
theorem resolvedBoundary_nonempty {N : GridDims} {Tile : Type*} {G : GridState N Tile}
    (hRes : (resolvedCells G).Nonempty) (hNotFull : ¬ IsFullyResolved G) :
    (resolvedBoundary G).Nonempty := by
  obtain ⟨c₁, hc₁⟩ := hRes
  rw [mem_resolvedCells_iff] at hc₁
  have hNotAll : ∃ c₂ : Cell N, G c₂ = none := by
    by_contra hall
    push Not at hall
    exact hNotFull fun c ↦ Option.isSome_iff_ne_none.mpr (hall c)
  obtain ⟨c₂, hc₂⟩ := hNotAll
  rcases c₁ with ⟨x₁, y₁, z₁⟩
  rcases c₂ with ⟨x₂, y₂, z₂⟩
  have hz₂ : ¬ (G (x₂, y₂, z₂)).isSome = true := by simp [hc₂]
  by_cases hm₁ : (G (x₂, y₁, z₁)).isSome = true
  · by_cases hm₂ : (G (x₂, y₂, z₁)).isSome = true
    · obtain ⟨i, j, hi, hj, hadj⟩ :=
        exists_boundary_along_nat (fun z : Fin N.nz ↦ (G (x₂, y₂, z)).isSome = true) hm₂ hz₂
      refine ⟨(x₂, y₂, i), (mem_resolvedBoundary_iff G _).mpr ⟨hi, ?_⟩⟩
      have hjn : G (x₂, y₂, j) = none := Option.not_isSome_iff_eq_none.mp hj
      rcases hadj with hinc | hdec
      · refine ⟨.posZ, (x₂, y₂, j), ?_, hjn⟩
        simp only [GridDims.neighbor]
        rw [dite_eq_left (hinc ▸ j.isLt)]
        congr 1; exact Prod.ext rfl (Prod.ext rfl (Fin.ext hinc))
      · refine ⟨.negZ, (x₂, y₂, j), ?_, hjn⟩
        simp only [GridDims.neighbor]
        rw [dite_eq_left (by omega : 0 < i.val)]
        congr 1; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (show i.val - 1 = j.val by omega)))
    · obtain ⟨i, j, hi, hj, hadj⟩ :=
        exists_boundary_along_nat (fun y : Fin N.ny ↦ (G (x₂, y, z₁)).isSome = true) hm₁ hm₂
      refine ⟨(x₂, i, z₁), (mem_resolvedBoundary_iff G _).mpr ⟨hi, ?_⟩⟩
      have hjn : G (x₂, j, z₁) = none := Option.not_isSome_iff_eq_none.mp hj
      rcases hadj with hinc | hdec
      · refine ⟨.posY, (x₂, j, z₁), ?_, hjn⟩
        simp only [GridDims.neighbor]
        rw [dite_eq_left (hinc ▸ j.isLt)]
        congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext hinc) rfl)
      · refine ⟨.negY, (x₂, j, z₁), ?_, hjn⟩
        simp only [GridDims.neighbor]
        rw [dite_eq_left (by omega : 0 < i.val)]
        congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) rfl)
  · obtain ⟨i, j, hi, hj, hadj⟩ :=
      exists_boundary_along_nat (fun x : Fin N.nx ↦ (G (x, y₁, z₁)).isSome = true) hc₁ hm₁
    refine ⟨(i, y₁, z₁), (mem_resolvedBoundary_iff G _).mpr ⟨hi, ?_⟩⟩
    have hjn : G (j, y₁, z₁) = none := Option.not_isSome_iff_eq_none.mp hj
    rcases hadj with hinc | hdec
    · refine ⟨.posX, (j, y₁, z₁), ?_, hjn⟩
      simp only [GridDims.neighbor]
      rw [dite_eq_left (hinc ▸ j.isLt)]
      congr 1; exact Prod.ext (Fin.ext hinc) (Prod.ext rfl rfl)
    · refine ⟨.negX, (j, y₁, z₁), ?_, hjn⟩
      simp only [GridDims.neighbor]
      rw [dite_eq_left (by omega : 0 < i.val)]
      congr 1; exact Prod.ext (Fin.ext (show i.val - 1 = j.val by omega)) (Prod.ext rfl rfl)

end GridState

end Papers.arxiv_2501_14786
