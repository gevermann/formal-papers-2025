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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2501_14786.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases

/-!
# Conservative River-Flow Invariants and Automatic Super-Tile Creation

This module formalizes:

1. The local-to-global river conservation invariant of *Forest Micro* (Sections 2.2 and 4.3,
   `main.tex:282-285, 962-965`): in any valid 2D realization with
   closed left/right banks, the number of rivers crossing the top boundary equals the number of
   rivers crossing the bottom boundary.
2. Section 4.1 Automatic Tile Constraint Creation (`main.tex:713-742`): sliding-window `wx × wy`
   super-tiles with overlap-band compatibility constraints, together with soundness under both
   wrap-around (`BoundaryCond.wrap`) and zero-padded (`Option α`) extraction.

## Main definitions

* `Papers.arxiv_2501_14786.RiverTile`, `riverTileConstraint`: 6-tile directed flow-conserving
  tile model (`north + west = south + east`).
* `Papers.arxiv_2501_14786.SuperTile`, `superTileConstraint`, `extractWrapSuperTile`,
  `extractHardSuperTile`: Section 4.1 sliding-window super-tile constraint creation.

## Main results

* `river_top_eq_bottom_count`: exact top-row equals bottom-row river count conservation theorem
  (`main.tex:962-965`), accompanied by a concrete non-degenerate 2-river witness
  `river_conservation_witness`.
* `exemplar_wrap_isValidRealization`, `exemplar_hard_isValidRealization`: soundness of wrap-around
  and hard-padded super-tile extraction from any exemplar image (`main.tex:717-741`).
-/

public section

namespace Papers.arxiv_2501_14786

/-! ### 6-tile conservative river-flow model (*Forest Micro*, `main.tex:282-285, 962-965`) -/

/-- A 6-tile directed flow-conserving tile (`north + west = south + east` in `ℕ`), modeling the
local river conservation invariant of *Forest Micro* (`main.tex:962-965`). -/
@[ext]
structure RiverTile : Type where
  /-- River present on the north (`+Y`) edge. -/
  north : Bool
  /-- River present on the south (`-Y`) edge. -/
  south : Bool
  /-- River present on the east (`+X`) edge. -/
  east : Bool
  /-- River present on the west (`-X`) edge. -/
  west : Bool
  /-- Local flow conservation: incoming river count equals outgoing river count. -/
  conserved : north.toNat + west.toNat = south.toNat + east.toNat
  deriving DecidableEq, Repr

/-- Pairwise edge-matching constraints for `RiverTile`. -/
def riverTileConstraint : TileConstraint RiverTile where
  allowed d t₁ t₂ :=
    match d with
    | .posX => t₁.east == t₂.west
    | .negX => t₁.west == t₂.east
    | .posY => t₁.north == t₂.south
    | .negY => t₁.south == t₂.north
    | .posZ | .negZ => true
  symm d t₁ t₂ := by
    have hcomm : ∀ a b : Bool, (a == b) = (b == a) := by decide
    cases d <;> simp [hcomm]

private lemma sum_fin_nat_telescope :
    ∀ {n : ℕ} (hn : 0 < n) (a b : Fin n → ℕ),
      (∀ i : Fin n, ∀ h : i.val + 1 < n, a i = b ⟨i.val + 1, h⟩) →
      (∑ i : Fin n, a i) + b ⟨0, hn⟩ =
        (∑ i : Fin n, b i) + a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
      intro _ a b hmatch
      cases m with
      | zero =>
          simp
          omega
      | succ k =>
          conv_lhs => rw [Fin.sum_univ_castSucc]
          conv_rhs => rw [Fin.sum_univ_castSucc]
          have ih' := ih (Nat.zero_lt_succ k)
            (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
            (fun i hi ↦ hmatch i.castSucc (Nat.lt_succ_of_lt hi))
          simp only [Nat.add_sub_cancel] at ih' ⊢
          have hlast : a (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc = b (Fin.last (k + 1)) :=
            hmatch (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc (Nat.lt_succ_self (k + 1))
          have hzero : b ((⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc) =
              b ⟨0, Nat.zero_lt_succ (k + 1)⟩ := rfl
          have hlastFin :
              (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
          rw [hzero, hlast, hlastFin] at ih'
          rw [hlastFin]
          omega

/-- **Forest Micro Equal-River-Count Conservation Theorem** (`main.tex:282-285, 962-965`):
in ANY valid realization `σ` of `riverTileConstraint` on a positive 2D grid `⟨nx, ny, 1⟩` with
closed left/right banks (`west = false` on `x = 0` and `east = false` on `x = nx - 1`), the
number of rivers crossing the top row equals the number of rivers crossing the bottom row. -/
theorem river_top_eq_bottom_count {nx ny : ℕ} (hx : 0 < nx) (hy : 0 < ny)
    {σ : Cell ⟨nx, ny, 1⟩ → RiverTile}
    (hVal : IsValidRealization riverTileConstraint BoundaryCond.free σ)
    (hLeft : ∀ y : Fin ny, (σ (⟨0, hx⟩, y, ⟨0, Nat.one_pos⟩)).west = false)
    (hRight : ∀ y : Fin ny,
      (σ (⟨nx - 1, Nat.sub_lt hx Nat.one_pos⟩, y, ⟨0, Nat.one_pos⟩)).east = false) :
    (∑ x : Fin nx,
        (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, ⟨0, Nat.one_pos⟩)).north.toNat) =
    (∑ x : Fin nx, (σ (x, ⟨0, hy⟩, ⟨0, Nat.one_pos⟩)).south.toNat) := by
  have hVal' := isValidRealization_free_iff.mp hVal
  let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
  have hCellSum :
      (∑ x : Fin nx, ∑ y : Fin ny, (σ (x, y, z0)).north.toNat) +
      (∑ y : Fin ny, ∑ x : Fin nx, (σ (x, y, z0)).west.toNat) =
      (∑ x : Fin nx, ∑ y : Fin ny, (σ (x, y, z0)).south.toNat) +
      (∑ y : Fin ny, ∑ x : Fin nx, (σ (x, y, z0)).east.toNat) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun y x ↦ (σ (x, y, z0)).west.toNat)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun y x ↦ (σ (x, y, z0)).east.toNat)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ (σ (x, y, z0)).conserved
  have hHorizEq : ∀ y : Fin ny,
      (∑ x : Fin nx, (σ (x, y, z0)).east.toNat) = (∑ x : Fin nx, (σ (x, y, z0)).west.toNat) := by
    intro y
    have htel := sum_fin_nat_telescope hx
      (fun x ↦ (σ (x, y, z0)).east.toNat) (fun x ↦ (σ (x, y, z0)).west.toNat) fun x hxlt ↦ by
        have hnb : (⟨nx, ny, 1⟩ : GridDims).neighbor (x, y, z0) .posX =
            some (⟨x.val + 1, hxlt⟩, y, z0) := by
          rw [GridDims.neighbor_posX, dite_eq_left hxlt]
        have hall := hVal' (x, y, z0) .posX (⟨x.val + 1, hxlt⟩, y, z0) hnb
        have heq : (σ (x, y, z0)).east = (σ (⟨x.val + 1, hxlt⟩, y, z0)).west := by
          simpa [riverTileConstraint] using hall
        rw [heq]
    have hL : (σ (⟨0, hx⟩, y, z0)).west.toNat = 0 := by rw [hLeft y]; rfl
    have hR : (σ (⟨nx - 1, Nat.sub_lt hx Nat.one_pos⟩, y, z0)).east.toNat = 0 := by
      rw [hRight y]; rfl
    omega
  have hHorizSum :
      (∑ y : Fin ny, ∑ x : Fin nx, (σ (x, y, z0)).east.toNat) =
      (∑ y : Fin ny, ∑ x : Fin nx, (σ (x, y, z0)).west.toNat) :=
    Finset.sum_congr rfl fun y _ ↦ hHorizEq y
  have hVertEq : ∀ x : Fin nx,
      (∑ y : Fin ny, (σ (x, y, z0)).north.toNat) + (σ (x, ⟨0, hy⟩, z0)).south.toNat =
      (∑ y : Fin ny, (σ (x, y, z0)).south.toNat) +
        (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0)).north.toNat := by
    intro x
    refine sum_fin_nat_telescope hy
      (fun y ↦ (σ (x, y, z0)).north.toNat) (fun y ↦ (σ (x, y, z0)).south.toNat) fun y hylt ↦ ?_
    have hnb : (⟨nx, ny, 1⟩ : GridDims).neighbor (x, y, z0) .posY =
        some (x, ⟨y.val + 1, hylt⟩, z0) := by
      rw [GridDims.neighbor_posY, dite_eq_left hylt]
    have hall := hVal' (x, y, z0) .posY (x, ⟨y.val + 1, hylt⟩, z0) hnb
    have heq : (σ (x, y, z0)).north = (σ (x, ⟨y.val + 1, hylt⟩, z0)).south := by
      simpa [riverTileConstraint] using hall
    rw [heq]
  have hVertSum :
      (∑ x : Fin nx, ∑ y : Fin ny, (σ (x, y, z0)).north.toNat) +
      (∑ x : Fin nx, (σ (x, ⟨0, hy⟩, z0)).south.toNat) =
      (∑ x : Fin nx, ∑ y : Fin ny, (σ (x, y, z0)).south.toNat) +
      (∑ x : Fin nx, (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0)).north.toNat) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hVertEq x
  rw [hHorizSum] at hCellSum
  have hNS : (∑ x : Fin nx, ∑ y : Fin ny, (σ (x, y, z0)).north.toNat) =
      (∑ x : Fin nx, ∑ y : Fin ny, (σ (x, y, z0)).south.toNat) := by omega
  change (∑ x : Fin nx, (σ (x, ⟨ny - 1, Nat.sub_lt hy Nat.one_pos⟩, z0)).north.toNat) =
    (∑ x : Fin nx, (σ (x, ⟨0, hy⟩, z0)).south.toNat)
  omega

/-- Non-degenerate witness for `river_top_eq_bottom_count`: on a `3 × 2` grid, a bent river
entering at `(0, 1)` and exiting at `(2, 0)` together with a straight river at column `1` has
closed left/right banks and 2 rivers crossing both top and bottom boundaries. -/
theorem river_conservation_witness :
    ∃ σ : Cell ⟨3, 2, 1⟩ → RiverTile,
      IsValidRealization riverTileConstraint BoundaryCond.free σ ∧
      (∀ y : Fin 2, (σ (⟨0, by decide⟩, y, ⟨0, Nat.one_pos⟩)).west = false) ∧
      (∀ y : Fin 2, (σ (⟨2, by decide⟩, y, ⟨0, Nat.one_pos⟩)).east = false) ∧
      (∑ x : Fin 3, (σ (x, ⟨1, by decide⟩, ⟨0, Nat.one_pos⟩)).north.toNat) = 2 := by
  let emptyT : RiverTile := ⟨false, false, false, false, rfl⟩
  let vertT : RiverTile := ⟨true, true, false, false, rfl⟩
  let neT : RiverTile := ⟨true, false, true, false, rfl⟩
  let swT : RiverTile := ⟨false, true, false, true, rfl⟩
  let crossT : RiverTile := ⟨true, true, true, true, rfl⟩
  let σ : Cell ⟨3, 2, 1⟩ → RiverTile := fun ⟨x, y, _⟩ ↦
    match x.val, y.val with
    | 0, 1 => neT
    | 1, 1 => crossT
    | 2, 1 => swT
    | 0, 0 => emptyT
    | 1, 0 => vertT
    | _, _ => vertT
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [isValidRealization_free_iff]
    intro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ d ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩ hnb
    dsimp only at hx hy hz hx' hy' hz'
    cases d <;> simp only [GridDims.neighbor_posX, GridDims.neighbor_negX,
      GridDims.neighbor_posY, GridDims.neighbor_negY, GridDims.neighbor_posZ,
      GridDims.neighbor_negZ] at hnb <;> split_ifs at hnb <;>
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hnb
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      interval_cases x <;> interval_cases y <;> first | omega | rfl
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      interval_cases x <;> interval_cases y <;> first | omega | rfl
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      interval_cases x <;> interval_cases y <;> first | omega | rfl
    · rcases hnb with ⟨rfl, rfl, rfl⟩
      interval_cases x <;> interval_cases y <;> first | omega | rfl
    · omega
    · omega
  · intro ⟨y, hy⟩
    interval_cases y <;> rfl
  · intro ⟨y, hy⟩
    interval_cases y <;> rfl
  · decide

/-! ### Section 4.1: Automatic super-tile constraint creation (`main.tex:713-742`) -/

/-- A 2D super-tile window of dimensions `wx × wy` over pixel/tile alphabet `α`
(`main.tex:717-720`). -/
abbrev SuperTile (wx wy : ℕ) (α : Type*) : Type _ :=
  Fin wx → Fin wy → α

/-- Overlap-band tile constraint for `wx × wy` super-tiles (`main.tex:718-720, 729`):
`s₁` is compatible with `s₂` in `+X` iff the rightmost `(wx - 1) × wy` band of `s₁` equals the
leftmost `(wx - 1) × wy` band of `s₂`, and in `+Y` iff the top `wx × (wy - 1)` band of `s₁` equals
the bottom `wx × (wy - 1)` band of `s₂`. -/
def superTileConstraint {α : Type*} [DecidableEq α] (wx wy : ℕ) :
    TileConstraint (SuperTile wx wy α) where
  allowed d s₁ s₂ :=
    match d with
    | .posX =>
        decide (∀ (i : Fin wx) (hi : i.val + 1 < wx) (j : Fin wy),
          s₁ ⟨i.val + 1, hi⟩ j = s₂ ⟨i.val, by omega⟩ j)
    | .negX =>
        decide (∀ (i : Fin wx) (hi : i.val + 1 < wx) (j : Fin wy),
          s₂ ⟨i.val + 1, hi⟩ j = s₁ ⟨i.val, by omega⟩ j)
    | .posY =>
        decide (∀ (i : Fin wx) (j : Fin wy) (hj : j.val + 1 < wy),
          s₁ i ⟨j.val + 1, hj⟩ = s₂ i ⟨j.val, by omega⟩)
    | .negY =>
        decide (∀ (i : Fin wx) (j : Fin wy) (hj : j.val + 1 < wy),
          s₂ i ⟨j.val + 1, hj⟩ = s₁ i ⟨j.val, by omega⟩)
    | .posZ | .negZ => true
  symm d s₁ s₂ := by
    cases d <;> rfl

/-- Sliding-window super-tile extracted from exemplar image `ex : Fin W → Fin H → α` under
wrap-around boundary conditions (`main.tex:738-740`). -/
@[expose] def extractWrapSuperTile {W H wx wy : ℕ} {α : Type*}
    (ex : Fin W → Fin H → α) (c : Cell ⟨W, H, 1⟩) : SuperTile wx wy α :=
  fun i j ↦
    ex ⟨(c.1.val + i.val) % W, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1.isLt)⟩
       ⟨(c.2.1.val + j.val) % H, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.1.isLt)⟩

/-- **Soundness of wrap-around super-tile constraint extraction** (`main.tex:717-720, 738-740`):
the sliding-window lift of any exemplar image is a valid CBTG realization of `superTileConstraint`
under `BoundaryCond.wrap`. -/
theorem exemplar_wrap_isValidRealization {W H wx wy : ℕ} {α : Type*} [DecidableEq α]
    (ex : Fin W → Fin H → α) :
    IsValidRealization (superTileConstraint (α := α) wx wy) BoundaryCond.wrap
      (extractWrapSuperTile (wx := wx) (wy := wy) ex) := by
  rw [isValidRealization_wrap_iff]
  intro ⟨x, y, z⟩ d
  cases d
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i hi j
    rw [GridDims.wrapNeighbor_posX]
    dsimp only [extractWrapSuperTile]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    congr 1; omega
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i hi j
    rw [GridDims.wrapNeighbor_negX]
    dsimp only [extractWrapSuperTile]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hx : x.val < W := x.isLt
    have h1 : x.val + W - 1 + (i.val + 1) = (x.val + i.val) + W := by omega
    rw [h1, Nat.add_mod_right]
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i j hj
    rw [GridDims.wrapNeighbor_posY]
    dsimp only [extractWrapSuperTile]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    congr 1; omega
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i j hj
    rw [GridDims.wrapNeighbor_negY]
    dsimp only [extractWrapSuperTile]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hy : y.val < H := y.isLt
    have h1 : y.val + H - 1 + (j.val + 1) = (y.val + j.val) + H := by omega
    rw [h1, Nat.add_mod_right]
  · rfl
  · rfl

/-- Sliding-window super-tile extracted from exemplar image `ex : Fin W → Fin H → α` padded with
the virtual `"zero"` tile (`none`) outside the exemplar bounds (`main.tex:734-737, 741`). -/
@[expose] def extractHardSuperTile {W H wx wy : ℕ} {α : Type*}
    (ex : Fin W → Fin H → α) (c : Cell ⟨W, H, 1⟩) : SuperTile wx wy (Option α) :=
  fun i j ↦
    if hx : c.1.val + i.val < W then
      if hy : c.2.1.val + j.val < H then
        some (ex ⟨c.1.val + i.val, hx⟩ ⟨c.2.1.val + j.val, hy⟩)
      else none
    else none

/-- **Soundness of hard-padded super-tile constraint extraction** (`main.tex:717-737`):
the zero-padded sliding-window lift of any exemplar image is a valid CBTG realization of
`superTileConstraint` on `⟨W, H, 1⟩`. -/
theorem exemplar_hard_isValidRealization {W H wx wy : ℕ} {α : Type*} [DecidableEq α]
    (ex : Fin W → Fin H → α) :
    IsValidRealization (superTileConstraint (α := Option α) wx wy) BoundaryCond.free
      (extractHardSuperTile (wx := wx) (wy := wy) ex) := by
  rw [isValidRealization_free_iff]
  intro ⟨⟨x, hxl⟩, ⟨y, hyl⟩, ⟨z, hzl⟩⟩ d ⟨⟨x', hxl'⟩, ⟨y', hyl'⟩, ⟨z', hzl'⟩⟩ hnb
  dsimp only at hxl hyl hzl hxl' hyl' hzl'
  cases d <;> simp only [GridDims.neighbor_posX, GridDims.neighbor_negX,
    GridDims.neighbor_posY, GridDims.neighbor_negY, GridDims.neighbor_posZ,
    GridDims.neighbor_negZ] at hnb <;>
    split_ifs at hnb <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hnb
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i hi j
    dsimp only [extractHardSuperTile]
    have hxe : x + (i.val + 1) = x' + i.val := by omega
    have hye : y + j.val = y' + j.val := by omega
    by_cases h1 : x + (i.val + 1) < W
    · by_cases h2 : y + j.val < H
      · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left (hxe ▸ h1), dite_eq_left (hye ▸ h2)]
        congr 1; exact congrArg₂ ex (Fin.ext hxe) (Fin.ext hye)
      · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left (hxe ▸ h1), dite_eq_right (hye ▸ h2)]
    · rw [dite_eq_right h1, dite_eq_right (hxe ▸ h1)]
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i hi j
    dsimp only [extractHardSuperTile]
    have hxe : x' + (i.val + 1) = x + i.val := by omega
    have hye : y' + j.val = y + j.val := by omega
    by_cases h1 : x' + (i.val + 1) < W
    · by_cases h2 : y' + j.val < H
      · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left (hxe ▸ h1), dite_eq_left (hye ▸ h2)]
        congr 1; exact congrArg₂ ex (Fin.ext hxe) (Fin.ext hye)
      · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left (hxe ▸ h1), dite_eq_right (hye ▸ h2)]
    · rw [dite_eq_right h1, dite_eq_right (hxe ▸ h1)]
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i j hj
    dsimp only [extractHardSuperTile]
    have hxe : x + i.val = x' + i.val := by omega
    have hye : y + (j.val + 1) = y' + j.val := by omega
    by_cases h1 : x + i.val < W
    · by_cases h2 : y + (j.val + 1) < H
      · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left (hxe ▸ h1), dite_eq_left (hye ▸ h2)]
        congr 1; exact congrArg₂ ex (Fin.ext hxe) (Fin.ext hye)
      · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left (hxe ▸ h1), dite_eq_right (hye ▸ h2)]
    · rw [dite_eq_right h1, dite_eq_right (hxe ▸ h1)]
  · dsimp only [superTileConstraint]
    rw [decide_eq_true_eq]
    intro i j hj
    dsimp only [extractHardSuperTile]
    have hxe : x' + i.val = x + i.val := by omega
    have hye : y' + (j.val + 1) = y + j.val := by omega
    by_cases h1 : x' + i.val < W
    · by_cases h2 : y' + (j.val + 1) < H
      · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left (hxe ▸ h1), dite_eq_left (hye ▸ h2)]
        congr 1; exact congrArg₂ ex (Fin.ext hxe) (Fin.ext hye)
      · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left (hxe ▸ h1), dite_eq_right (hye ▸ h2)]
    · rw [dite_eq_right h1, dite_eq_right (hxe ▸ h1)]
  · rfl
  · rfl

end Papers.arxiv_2501_14786
