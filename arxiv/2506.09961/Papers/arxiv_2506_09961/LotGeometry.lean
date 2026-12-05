module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen Thomas, Tarun Rambha, "A
   Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way
   Lanes", arXiv:2506.09961v3, https://arxiv.org/abs/2506.09961, DOI:
   https://doi.org/10.1016/j.trb.2026.103587. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Grid Geometry, Field Placement, Neighbor Sets, and Induced Driving Digraph

This module formalizes the geometric setup, anchor domains, admissibility conditions, shorter-edge
neighbor sets, and induced grid digraph from Sections 1–2.3 of Thomas and Rambha (2026), *A
Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way Lanes*
(`arXiv:2506.09961v3`):

- `Papers.arxiv_2506_09961.GridLot`: rectangular $\mu \times \nu$ rasterized parking lot with
  stall width $\omega$, stall length $\ell$, driving-field width $\delta$, blocked cells $B$,
  existing driveways $Q$, entrance $(p, q)$, and exit $(r, s)$.
- `Papers.arxiv_2506_09961.LayoutAssignment`: real decision-variable assignment
  $(x^0, x^{90}, y)$ on the $\mu \times \nu$ grid.
- `Papers.arxiv_2506_09961.GridLot.park0Cells`,
  `Papers.arxiv_2506_09961.GridLot.park90Cells`,
  `Papers.arxiv_2506_09961.GridLot.driveCells`: exact rectangular and square cell footprints
  anchored at grid cells, together with valid anchor sets `GridLot.validPark0` ($P^0$),
  `GridLot.validPark90` ($P^{90}$), and `GridLot.validDrive` ($D$).
- `Papers.arxiv_2506_09961.GridLot.invPark0`, `Papers.arxiv_2506_09961.GridLot.invPark90`,
  `Papers.arxiv_2506_09961.GridLot.invDrive`: inverse anchor sets $\mathcal{P}^0_{ij}$,
  $\mathcal{P}^{90}_{ij}$, and $\mathcal{D}_{ij}$ covering cell $(i, j)$.
- `Papers.arxiv_2506_09961.GridLot.TwoWayAdmissible`,
  `Papers.arxiv_2506_09961.GridLot.OneWayAdmissible`: standing parameter and boundary
  admissibility conditions.
- `Papers.arxiv_2506_09961.GridLot.park0Neighbors`,
  `Papers.arxiv_2506_09961.GridLot.park90Neighbors`: shorter-edge driving-neighbor sets
  $N^0_{ij} = L^0_{ij} \cup R^0_{ij}$ and $N^{90}_{ij} = T^{90}_{ij} \cup B^{90}_{ij}$.
- `Papers.arxiv_2506_09961.GridLot.driveSimpleGraph`,
  `Papers.arxiv_2506_09961.GridLot.driveDigraph`,
  `Papers.arxiv_2506_09961.GridLot.driveAdjSet`,
  `Papers.arxiv_2506_09961.GridLot.gridArcs`: induced grid adjacency structure $G = (D, A)$ built
  directly on `Combinatorics.Grid.rectGridGraph` and `SimpleGraph.toDigraph`.

## Source correspondence

- Section 2.1 (`sec:perp problem setup`), Table 1: `GridLot`, `LayoutAssignment`,
  `GridLot.park0Cells`, `GridLot.park90Cells`, `GridLot.driveCells`, `GridLot.validPark0`,
  `GridLot.validPark90`, `GridLot.validDrive`, `GridLot.invPark0`, `GridLot.invPark90`,
  `GridLot.invDrive`, `GridLot.TwoWayAdmissible`, `GridLot.OneWayAdmissible`,
  `GridLot.driveSimpleGraph`, `GridLot.driveDigraph`, `GridLot.driveAdjSet`, `GridLot.gridArcs`.
- Section 2.3 (`sec:Perpendicular Accessibility constraints`): `GridLot.park0LeftNeighbors`,
  `GridLot.park0RightNeighbors`, `GridLot.park0Neighbors`, `GridLot.park90TopNeighbors`,
  `GridLot.park90BottomNeighbors`, `GridLot.park90Neighbors`,
  `GridLot.disjoint_park0Cells_driveCells_of_mem_neighbors`,
  `GridLot.disjoint_park90Cells_driveCells_of_mem_neighbors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset
open Combinatorics.Grid

/-! ### 1. Grid lot parameters and variable assignments -/

/-- A rasterized parking lot of dimensions `μ × ν` with perpendicular parking field dimensions
`(parkWidth, parkLength)`, square driving field width `driveWidth`, blocked cells `blocked`,
existing driveways `existingDrive`, entrance anchor `entrance`, and exit anchor `exit`. -/
@[ext]
structure GridLot (μ ν : ℕ) where
  /-- Width `ω` of a parking field in grid cells (along the shorter edge). -/
  parkWidth : ℕ
  /-- Length `ℓ` of a parking field in grid cells (along the longer edge). -/
  parkLength : ℕ
  /-- Side length `δ` of a square driving field in grid cells. -/
  driveWidth : ℕ
  /-- Set `B` of obstructed/blocked cells inside the `μ × ν` grid. -/
  blocked : Finset (Fin μ × Fin ν)
  /-- Set `Q` of driving field anchors forced active (existing driveways). -/
  existingDrive : Finset (Fin μ × Fin ν)
  /-- Designated entrance driving-field anchor `(p, q)`. -/
  entrance : Fin μ × Fin ν
  /-- Designated exit driving-field anchor `(r, s)` (coincides with `entrance` in two-way lots). -/
  exit : Fin μ × Fin ν

/-- Assignment of decision variables `(x⁰, x⁹⁰, y)` on a `μ × ν` parking lot grid. -/
@[ext]
structure LayoutAssignment (μ ν : ℕ) where
  /-- `0°` (east-west) parking field decision variable `x⁰_{ij}`. -/
  x0 : Fin μ × Fin ν → ℝ
  /-- `90°` (north-south) parking field decision variable `x⁹⁰_{ij}`. -/
  x90 : Fin μ × Fin ν → ℝ
  /-- Driving field decision variable `y_{ij}`. -/
  y : Fin μ × Fin ν → ℝ

/-! ### 2. Rectangular footprints and valid anchors -/

section Rectangles

variable {μ ν : ℕ}

/-- Grid cells occupied by a rectangle of `h` rows and `w` columns anchored at its upper-left
corner `a`. Defined via natural-number coordinate bounds to avoid `Fin` wrap-around. -/
@[expose] def rectCells (μ ν : ℕ) (a : Fin μ × Fin ν) (h w : ℕ) : Finset (Fin μ × Fin ν) :=
  Finset.univ.filter fun c : Fin μ × Fin ν ↦
    (a.1 : ℕ) ≤ c.1 ∧ (c.1 : ℕ) < (a.1 : ℕ) + h ∧
      (a.2 : ℕ) ≤ c.2 ∧ (c.2 : ℕ) < (a.2 : ℕ) + w

/-- Definitional unfolding of `Papers.arxiv_2506_09961.rectCells`. -/
lemma rectCells_def (a : Fin μ × Fin ν) (h w : ℕ) :
    rectCells μ ν a h w =
      Finset.univ.filter fun c : Fin μ × Fin ν ↦
        (a.1 : ℕ) ≤ c.1 ∧ (c.1 : ℕ) < (a.1 : ℕ) + h ∧
          (a.2 : ℕ) ≤ c.2 ∧ (c.2 : ℕ) < (a.2 : ℕ) + w := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.rectCells`. -/
@[simp] lemma mem_rectCells {a c : Fin μ × Fin ν} {h w : ℕ} :
    c ∈ rectCells μ ν a h w ↔
      (a.1 : ℕ) ≤ c.1 ∧ (c.1 : ℕ) < (a.1 : ℕ) + h ∧
        (a.2 : ℕ) ≤ c.2 ∧ (c.2 : ℕ) < (a.2 : ℕ) + w := by
  simp [rectCells_def]

/-- Predicate expressing that an `h × w` rectangle anchored at `a` fits within the `μ × ν` grid. -/
@[expose] def fitsRect (μ ν : ℕ) (a : Fin μ × Fin ν) (h w : ℕ) : Prop :=
  (a.1 : ℕ) + h ≤ μ ∧ (a.2 : ℕ) + w ≤ ν

/-- Definitional unfolding of `Papers.arxiv_2506_09961.fitsRect`. -/
lemma fitsRect_def (a : Fin μ × Fin ν) (h w : ℕ) :
    fitsRect μ ν a h w = ((a.1 : ℕ) + h ≤ μ ∧ (a.2 : ℕ) + w ≤ ν) := rfl

/-- Decidability of `Papers.arxiv_2506_09961.fitsRect`. -/
instance instDecidableFitsRect (a : Fin μ × Fin ν) (h w : ℕ) :
    Decidable (fitsRect μ ν a h w) :=
  inferInstanceAs (Decidable ((a.1 : ℕ) + h ≤ μ ∧ (a.2 : ℕ) + w ≤ ν))

/-- Every rectangle fitting within bounds contains `h * w` grid cells. -/
theorem card_rectCells {a : Fin μ × Fin ν} {h w : ℕ} (hfit : fitsRect μ ν a h w) :
    (rectCells μ ν a h w).card = h * w := by
  have hcard : (h * w : ℕ) = (Finset.univ : Finset (Fin h × Fin w)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij
    (fun (c : Fin μ × Fin ν) hc ↦
      ((⟨(c.1 : ℕ) - a.1, by simp only [mem_rectCells] at hc; omega⟩ : Fin h),
       (⟨(c.2 : ℕ) - a.2, by simp only [mem_rectCells] at hc; omega⟩ : Fin w))) ?_ ?_ ?_
  · intro c _; simp
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [mem_rectCells] at hc₁ hc₂
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have h1v := congrArg Fin.val h1
    have h2v := congrArg Fin.val h2
    ext <;> dsimp only at h1v h2v ⊢ <;> omega
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ _
    have hlt1 : (a.1 : ℕ) + k < μ := by linarith [hfit.1]
    have hlt2 : (a.2 : ℕ) + l < ν := by linarith [hfit.2]
    refine ⟨(⟨(a.1 : ℕ) + k, hlt1⟩, ⟨(a.2 : ℕ) + l, hlt2⟩), ?_, ?_⟩
    · simp only [mem_rectCells]; omega
    · ext <;> simp

/-- Anchor belongs to a non-empty `rectCells μ ν a h w`. -/
lemma self_mem_rectCells {a : Fin μ × Fin ν} {h w : ℕ} (hh : 0 < h) (hw : 0 < w) :
    a ∈ rectCells μ ν a h w := by
  simp only [mem_rectCells]; omega

end Rectangles

namespace GridLot

section Fields

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Grid cells occupied by a `0°` parking field anchored at `a` (width `ω`, length `ℓ`). -/
@[expose] def park0Cells (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  rectCells μ ν a L.parkWidth L.parkLength

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park0Cells`. -/
lemma park0Cells_def (a : Fin μ × Fin ν) :
    L.park0Cells a = rectCells μ ν a L.parkWidth L.parkLength := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park0Cells`. -/
@[simp] lemma mem_park0Cells {L : GridLot μ ν} {a c : Fin μ × Fin ν} :
    c ∈ L.park0Cells a ↔
      (a.1 : ℕ) ≤ c.1 ∧ (c.1 : ℕ) < (a.1 : ℕ) + L.parkWidth ∧
        (a.2 : ℕ) ≤ c.2 ∧ (c.2 : ℕ) < (a.2 : ℕ) + L.parkLength := by
  simp [park0Cells_def]

/-- Grid cells occupied by a `90°` parking field anchored at `a` (length `ℓ`, width `ω`). -/
@[expose] def park90Cells (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  rectCells μ ν a L.parkLength L.parkWidth

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park90Cells`. -/
lemma park90Cells_def (a : Fin μ × Fin ν) :
    L.park90Cells a = rectCells μ ν a L.parkLength L.parkWidth := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park90Cells`. -/
@[simp] lemma mem_park90Cells {L : GridLot μ ν} {a c : Fin μ × Fin ν} :
    c ∈ L.park90Cells a ↔
      (a.1 : ℕ) ≤ c.1 ∧ (c.1 : ℕ) < (a.1 : ℕ) + L.parkLength ∧
        (a.2 : ℕ) ≤ c.2 ∧ (c.2 : ℕ) < (a.2 : ℕ) + L.parkWidth := by
  simp [park90Cells_def]

/-- Grid cells occupied by a `δ × δ` driving field anchored at `a`. -/
@[expose] def driveCells (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  rectCells μ ν a L.driveWidth L.driveWidth

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.driveCells`. -/
lemma driveCells_def (a : Fin μ × Fin ν) :
    L.driveCells a = rectCells μ ν a L.driveWidth L.driveWidth := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.driveCells`. -/
@[simp] lemma mem_driveCells {L : GridLot μ ν} {a c : Fin μ × Fin ν} :
    c ∈ L.driveCells a ↔
      (a.1 : ℕ) ≤ c.1 ∧ (c.1 : ℕ) < (a.1 : ℕ) + L.driveWidth ∧
        (a.2 : ℕ) ≤ c.2 ∧ (c.2 : ℕ) < (a.2 : ℕ) + L.driveWidth := by
  simp [driveCells_def]

/-- Set `P⁰` of valid `0°` parking field anchors: footprint fits inside `μ × ν` and avoids `B`. -/
@[expose] def validPark0 : Finset (Fin μ × Fin ν) :=
  Finset.univ.filter fun a ↦
    fitsRect μ ν a L.parkWidth L.parkLength ∧ Disjoint (L.park0Cells a) L.blocked

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.validPark0`. -/
lemma validPark0_def :
    L.validPark0 = Finset.univ.filter fun a ↦
      fitsRect μ ν a L.parkWidth L.parkLength ∧ Disjoint (L.park0Cells a) L.blocked := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.validPark0`. -/
@[simp] lemma mem_validPark0 {L : GridLot μ ν} {a : Fin μ × Fin ν} :
    a ∈ L.validPark0 ↔
      fitsRect μ ν a L.parkWidth L.parkLength ∧ Disjoint (L.park0Cells a) L.blocked := by
  simp [validPark0_def]

/-- Set `P⁹⁰` of valid `90°` parking field anchors: footprint fits inside `μ × ν` and avoids `B`. -/
@[expose] def validPark90 : Finset (Fin μ × Fin ν) :=
  Finset.univ.filter fun a ↦
    fitsRect μ ν a L.parkLength L.parkWidth ∧ Disjoint (L.park90Cells a) L.blocked

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.validPark90`. -/
lemma validPark90_def :
    L.validPark90 = Finset.univ.filter fun a ↦
      fitsRect μ ν a L.parkLength L.parkWidth ∧ Disjoint (L.park90Cells a) L.blocked := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.validPark90`. -/
@[simp] lemma mem_validPark90 {L : GridLot μ ν} {a : Fin μ × Fin ν} :
    a ∈ L.validPark90 ↔
      fitsRect μ ν a L.parkLength L.parkWidth ∧ Disjoint (L.park90Cells a) L.blocked := by
  simp [validPark90_def]

/-- Set `D` of valid driving field anchors: `δ × δ` footprint fits inside `μ × ν` and avoids `B`.
-/
@[expose] def validDrive : Finset (Fin μ × Fin ν) :=
  Finset.univ.filter fun a ↦
    fitsRect μ ν a L.driveWidth L.driveWidth ∧ Disjoint (L.driveCells a) L.blocked

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.validDrive`. -/
lemma validDrive_def :
    L.validDrive = Finset.univ.filter fun a ↦
      fitsRect μ ν a L.driveWidth L.driveWidth ∧ Disjoint (L.driveCells a) L.blocked := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.validDrive`. -/
@[simp] lemma mem_validDrive {L : GridLot μ ν} {a : Fin μ × Fin ν} :
    a ∈ L.validDrive ↔
      fitsRect μ ν a L.driveWidth L.driveWidth ∧ Disjoint (L.driveCells a) L.blocked := by
  simp [validDrive_def]

/-- Set `𝒫⁰_{c}` of valid `0°` parking field anchors covering cell `c`. -/
@[expose] def invPark0 (c : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validPark0.filter fun a ↦ c ∈ L.park0Cells a

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.invPark0`. -/
lemma invPark0_def (c : Fin μ × Fin ν) :
    L.invPark0 c = L.validPark0.filter fun a ↦ c ∈ L.park0Cells a := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.invPark0`. -/
@[simp] lemma mem_invPark0 {L : GridLot μ ν} {c a : Fin μ × Fin ν} :
    a ∈ L.invPark0 c ↔ a ∈ L.validPark0 ∧ c ∈ L.park0Cells a := by
  simp [invPark0_def]

/-- Set `𝒫⁹⁰_{c}` of valid `90°` parking field anchors covering cell `c`. -/
@[expose] def invPark90 (c : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validPark90.filter fun a ↦ c ∈ L.park90Cells a

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.invPark90`. -/
lemma invPark90_def (c : Fin μ × Fin ν) :
    L.invPark90 c = L.validPark90.filter fun a ↦ c ∈ L.park90Cells a := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.invPark90`. -/
@[simp] lemma mem_invPark90 {L : GridLot μ ν} {c a : Fin μ × Fin ν} :
    a ∈ L.invPark90 c ↔ a ∈ L.validPark90 ∧ c ∈ L.park90Cells a := by
  simp [invPark90_def]

/-- Set `𝒟_{c}` of valid driving field anchors covering cell `c`. -/
@[expose] def invDrive (c : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun a ↦ c ∈ L.driveCells a

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.invDrive`. -/
lemma invDrive_def (c : Fin μ × Fin ν) :
    L.invDrive c = L.validDrive.filter fun a ↦ c ∈ L.driveCells a := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.invDrive`. -/
@[simp] lemma mem_invDrive {L : GridLot μ ν} {c a : Fin μ × Fin ν} :
    a ∈ L.invDrive c ↔ a ∈ L.validDrive ∧ c ∈ L.driveCells a := by
  simp [invDrive_def]

/-- Any cell in the footprint of a valid `0°` parking field is unblocked. -/
lemma notMem_blocked_of_mem_invPark0 {L : GridLot μ ν} {c a : Fin μ × Fin ν}
    (ha : a ∈ L.invPark0 c) : c ∉ L.blocked := by
  rw [mem_invPark0, mem_validPark0] at ha
  exact Finset.disjoint_left.mp ha.1.2 ha.2

/-- Any cell in the footprint of a valid `90°` parking field is unblocked. -/
lemma notMem_blocked_of_mem_invPark90 {L : GridLot μ ν} {c a : Fin μ × Fin ν}
    (ha : a ∈ L.invPark90 c) : c ∉ L.blocked := by
  rw [mem_invPark90, mem_validPark90] at ha
  exact Finset.disjoint_left.mp ha.1.2 ha.2

/-- Any cell in the footprint of a valid driving field is unblocked. -/
lemma notMem_blocked_of_mem_invDrive {L : GridLot μ ν} {c a : Fin μ × Fin ν}
    (ha : a ∈ L.invDrive c) : c ∉ L.blocked := by
  rw [mem_invDrive, mem_validDrive] at ha
  exact Finset.disjoint_left.mp ha.1.2 ha.2

/-! ### 3. Standing parameter admissibility conditions -/

/-- Two-way well-formedness of a parking lot grid: `0 < ω ≤ ℓ`, `2ω ≤ δ`, the entrance/exit
anchor lies in `D`, and all existing driveways `Q` lie in `D`. -/
def TwoWayAdmissible : Prop :=
  0 < L.parkWidth ∧ L.parkWidth ≤ L.parkLength ∧ 2 * L.parkWidth ≤ L.driveWidth ∧
    L.entrance ∈ L.validDrive ∧ L.existingDrive ⊆ L.validDrive

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayAdmissible`. -/
lemma twoWayAdmissible_def :
    L.TwoWayAdmissible =
      (0 < L.parkWidth ∧ L.parkWidth ≤ L.parkLength ∧ 2 * L.parkWidth ≤ L.driveWidth ∧
        L.entrance ∈ L.validDrive ∧ L.existingDrive ⊆ L.validDrive) := by
  rfl

/-- One-way well-formedness of a parking lot grid: `0 < ω ≤ ℓ`, `ω ≤ δ`, distinct entrance and
exit anchors in `D`, and all existing driveways `Q` in `D`. -/
def OneWayAdmissible : Prop :=
  0 < L.parkWidth ∧ L.parkWidth ≤ L.parkLength ∧ L.parkWidth ≤ L.driveWidth ∧
    L.entrance ≠ L.exit ∧ L.entrance ∈ L.validDrive ∧ L.exit ∈ L.validDrive ∧
      L.existingDrive ⊆ L.validDrive

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayAdmissible`. -/
lemma oneWayAdmissible_def :
    L.OneWayAdmissible =
      (0 < L.parkWidth ∧ L.parkWidth ≤ L.parkLength ∧ L.parkWidth ≤ L.driveWidth ∧
        L.entrance ≠ L.exit ∧ L.entrance ∈ L.validDrive ∧ L.exit ∈ L.validDrive ∧
          L.existingDrive ⊆ L.validDrive) := by
  rfl

/-- Two-way admissible lots with distinct entrance and exit are also one-way admissible. -/
lemma OneWayAdmissible.of_twoWay {L : GridLot μ ν} (h : L.TwoWayAdmissible)
    (hne : L.entrance ≠ L.exit) (hexit : L.exit ∈ L.validDrive) : L.OneWayAdmissible := by
  rw [twoWayAdmissible_def] at h
  rw [oneWayAdmissible_def]
  exact ⟨h.1, h.2.1, le_trans (by omega) h.2.2.1, hne, h.2.2.2.1, hexit, h.2.2.2.2⟩

/-! ### 4. Shorter-edge driving neighbor sets -/

/-- Left shorter-edge driving neighbors `L⁰_{a}` of a `0°` parking field anchored at `a`: valid
driving fields whose right edge meets `a.2` and whose vertical span covers `[a.1, a.1 + ω)`. -/
@[expose] def park0LeftNeighbors (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun b ↦
    (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
      (b.2 : ℕ) + L.driveWidth = a.2

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park0LeftNeighbors`. -/
lemma park0LeftNeighbors_def (a : Fin μ × Fin ν) :
    L.park0LeftNeighbors a = L.validDrive.filter fun b ↦
      (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
        (b.2 : ℕ) + L.driveWidth = a.2 := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park0LeftNeighbors`. -/
@[simp] lemma mem_park0LeftNeighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν} :
    b ∈ L.park0LeftNeighbors a ↔
      b ∈ L.validDrive ∧ (b.1 : ℕ) ≤ a.1 ∧
        (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
        (b.2 : ℕ) + L.driveWidth = a.2 := by
  simp [park0LeftNeighbors_def]

/-- Right shorter-edge driving neighbors `R⁰_{a}` of a `0°` parking field anchored at `a`: valid
driving fields whose left edge meets `a.2 + ℓ` and whose vertical span covers `[a.1, a.1 + ω)`. -/
@[expose] def park0RightNeighbors (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun b ↦
    (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
      (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park0RightNeighbors`. -/
lemma park0RightNeighbors_def (a : Fin μ × Fin ν) :
    L.park0RightNeighbors a = L.validDrive.filter fun b ↦
      (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
        (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park0RightNeighbors`. -/
@[simp] lemma mem_park0RightNeighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν} :
    b ∈ L.park0RightNeighbors a ↔
      b ∈ L.validDrive ∧ (b.1 : ℕ) ≤ a.1 ∧
        (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
        (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength := by
  simp [park0RightNeighbors_def]

/-- Complete shorter-edge driving neighbor set `N⁰_{a} = L⁰_{a} ∪ R⁰_{a}` for a `0°` stall at `a`.
-/
@[expose] def park0Neighbors (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun b ↦
    (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
      ((b.2 : ℕ) + L.driveWidth = a.2 ∨ (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park0Neighbors`. -/
lemma park0Neighbors_def (a : Fin μ × Fin ν) :
    L.park0Neighbors a = L.validDrive.filter fun b ↦
      (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
        ((b.2 : ℕ) + L.driveWidth = a.2 ∨ (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength) := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park0Neighbors`. -/
@[simp] lemma mem_park0Neighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν} :
    b ∈ L.park0Neighbors a ↔
      b ∈ L.validDrive ∧ (b.1 : ℕ) ≤ a.1 ∧
        (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
        ((b.2 : ℕ) + L.driveWidth = a.2 ∨ (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength) := by
  simp [park0Neighbors_def]

/-- `N⁰_{a} = L⁰_{a} ∪ R⁰_{a}`. -/
theorem park0Neighbors_eq_union (a : Fin μ × Fin ν) :
    L.park0Neighbors a = L.park0LeftNeighbors a ∪ L.park0RightNeighbors a := by
  ext b
  simp only [mem_park0Neighbors, Finset.mem_union, mem_park0LeftNeighbors,
    mem_park0RightNeighbors]
  tauto

/-- Top shorter-edge driving neighbors `T⁹⁰_{a}` of a `90°` parking field anchored at `a`: valid
driving fields whose bottom edge meets `a.1` and whose horizontal span covers `[a.2, a.2 + ω)`. -/
@[expose] def park90TopNeighbors (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun b ↦
    (b.2 : ℕ) ≤ a.2 ∧ (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
      (b.1 : ℕ) + L.driveWidth = a.1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park90TopNeighbors`. -/
lemma park90TopNeighbors_def (a : Fin μ × Fin ν) :
    L.park90TopNeighbors a = L.validDrive.filter fun b ↦
      (b.2 : ℕ) ≤ a.2 ∧ (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
        (b.1 : ℕ) + L.driveWidth = a.1 := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park90TopNeighbors`. -/
@[simp] lemma mem_park90TopNeighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν} :
    b ∈ L.park90TopNeighbors a ↔
      b ∈ L.validDrive ∧ (b.2 : ℕ) ≤ a.2 ∧
        (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
        (b.1 : ℕ) + L.driveWidth = a.1 := by
  simp [park90TopNeighbors_def]

/-- Bottom shorter-edge driving neighbors `B⁹⁰_{a}` of a `90°` parking field anchored at `a`:
valid driving fields whose top edge meets `a.1 + ℓ` and whose horizontal span covers
`[a.2, a.2 + ω)`. -/
@[expose] def park90BottomNeighbors (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun b ↦
    (b.2 : ℕ) ≤ a.2 ∧ (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
      (b.1 : ℕ) = (a.1 : ℕ) + L.parkLength

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park90BottomNeighbors`. -/
lemma park90BottomNeighbors_def (a : Fin μ × Fin ν) :
    L.park90BottomNeighbors a = L.validDrive.filter fun b ↦
      (b.2 : ℕ) ≤ a.2 ∧ (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
        (b.1 : ℕ) = (a.1 : ℕ) + L.parkLength := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park90BottomNeighbors`. -/
@[simp] lemma mem_park90BottomNeighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν} :
    b ∈ L.park90BottomNeighbors a ↔
      b ∈ L.validDrive ∧ (b.2 : ℕ) ≤ a.2 ∧
        (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
        (b.1 : ℕ) = (a.1 : ℕ) + L.parkLength := by
  simp [park90BottomNeighbors_def]

/-- Complete shorter-edge driving neighbor set `N⁹⁰_{a} = T⁹⁰_{a} ∪ B⁹⁰_{a}` for a `90°` stall at
`a`. -/
@[expose] def park90Neighbors (a : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  L.validDrive.filter fun b ↦
    (b.2 : ℕ) ≤ a.2 ∧ (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
      ((b.1 : ℕ) + L.driveWidth = a.1 ∨ (b.1 : ℕ) = (a.1 : ℕ) + L.parkLength)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.park90Neighbors`. -/
lemma park90Neighbors_def (a : Fin μ × Fin ν) :
    L.park90Neighbors a = L.validDrive.filter fun b ↦
      (b.2 : ℕ) ≤ a.2 ∧ (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
        ((b.1 : ℕ) + L.driveWidth = a.1 ∨ (b.1 : ℕ) = (a.1 : ℕ) + L.parkLength) := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.park90Neighbors`. -/
@[simp] lemma mem_park90Neighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν} :
    b ∈ L.park90Neighbors a ↔
      b ∈ L.validDrive ∧ (b.2 : ℕ) ≤ a.2 ∧
        (a.2 : ℕ) + L.parkWidth ≤ (b.2 : ℕ) + L.driveWidth ∧
        ((b.1 : ℕ) + L.driveWidth = a.1 ∨ (b.1 : ℕ) = (a.1 : ℕ) + L.parkLength) := by
  simp [park90Neighbors_def]

/-- `N⁹⁰_{a} = T⁹⁰_{a} ∪ B⁹⁰_{a}`. -/
theorem park90Neighbors_eq_union (a : Fin μ × Fin ν) :
    L.park90Neighbors a = L.park90TopNeighbors a ∪ L.park90BottomNeighbors a := by
  ext b
  simp only [mem_park90Neighbors, Finset.mem_union, mem_park90TopNeighbors,
    mem_park90BottomNeighbors]
  tauto

/-- Every neighbor `b ∈ N⁰_{a}` has a driving-cell footprint disjoint from the `0°` parking
footprint at `a`. -/
theorem disjoint_park0Cells_driveCells_of_mem_neighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν}
    (hb : b ∈ L.park0Neighbors a) : Disjoint (L.park0Cells a) (L.driveCells b) := by
  rw [Finset.disjoint_left]
  intro c hcp hcd
  rw [mem_park0Cells] at hcp
  rw [mem_driveCells] at hcd
  rw [mem_park0Neighbors] at hb
  omega

/-- Every neighbor `b ∈ N⁹⁰_{a}` has a driving-cell footprint disjoint from the `90°` parking
footprint at `a`. -/
theorem disjoint_park90Cells_driveCells_of_mem_neighbors {L : GridLot μ ν} {a b : Fin μ × Fin ν}
    (hb : b ∈ L.park90Neighbors a) : Disjoint (L.park90Cells a) (L.driveCells b) := by
  rw [Finset.disjoint_left]
  intro c hcp hcd
  rw [mem_park90Cells] at hcp
  rw [mem_driveCells] at hcd
  rw [mem_park90Neighbors] at hb
  omega

/-! ### 5. Induced driving-anchor grid graph and digraph `G = (D, A)` -/

/-- Undirected grid graph of valid driving field anchors, retaining
`Combinatorics.Grid.rectGridGraph` edges whose both endpoints lie in `D`. -/
@[expose] def driveSimpleGraph : SimpleGraph (Fin μ × Fin ν) where
  Adj u v := u ∈ L.validDrive ∧ v ∈ L.validDrive ∧ (rectGridGraph μ ν).Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩⟩
  loopless := ⟨fun u ⟨_, _, huu⟩ ↦ (rectGridGraph μ ν).loopless.irrefl u huu⟩

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.driveSimpleGraph`. -/
lemma driveSimpleGraph_def :
    L.driveSimpleGraph =
      { Adj := fun u v ↦ u ∈ L.validDrive ∧ v ∈ L.validDrive ∧ (rectGridGraph μ ν).Adj u v
        symm := ⟨fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩⟩
        loopless := ⟨fun u ⟨_, _, huu⟩ ↦ (rectGridGraph μ ν).loopless.irrefl u huu⟩ } := rfl

/-- Adjacency characterization in `Papers.arxiv_2506_09961.GridLot.driveSimpleGraph`. -/
@[simp] lemma driveSimpleGraph_adj {L : GridLot μ ν} {u v : Fin μ × Fin ν} :
    L.driveSimpleGraph.Adj u v ↔
      u ∈ L.validDrive ∧ v ∈ L.validDrive ∧ (rectGridGraph μ ν).Adj u v := Iff.rfl

/-- Decidability of adjacency in `Papers.arxiv_2506_09961.GridLot.driveSimpleGraph`. -/
instance instDecidableRelDriveSimpleGraph : DecidableRel L.driveSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ∈ L.validDrive ∧ v ∈ L.validDrive ∧ (rectGridGraph μ ν).Adj u v))

/-- Bidirected grid digraph `G = (D, A)` associated to `L.driveSimpleGraph` via
`SimpleGraph.toDigraph`. -/
@[expose] def driveDigraph : Digraph (Fin μ × Fin ν) :=
  L.driveSimpleGraph.toDigraph

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.driveDigraph`. -/
lemma driveDigraph_def : L.driveDigraph = L.driveSimpleGraph.toDigraph := rfl

/-- Adjacency in `Papers.arxiv_2506_09961.GridLot.driveDigraph` coincides with
`driveSimpleGraph.Adj`. -/
@[simp] lemma driveDigraph_adj {L : GridLot μ ν} {u v : Fin μ × Fin ν} :
    L.driveDigraph.Adj u v ↔
      u ∈ L.validDrive ∧ v ∈ L.validDrive ∧ (rectGridGraph μ ν).Adj u v := Iff.rfl

/-- Decidability of adjacency in `Papers.arxiv_2506_09961.GridLot.driveDigraph`. -/
instance instDecidableRelDriveDigraph : DecidableRel L.driveDigraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ∈ L.validDrive ∧ v ∈ L.validDrive ∧ (rectGridGraph μ ν).Adj u v))

/-- `L.driveDigraph` is loopless. -/
theorem isLoopless_driveDigraph : L.driveDigraph.IsLoopless :=
  L.driveSimpleGraph.isLoopless_toDigraph

/-- `L.driveDigraph` is symmetric (every bidirectional corridor supports traffic in both ways). -/
theorem isSymmetric_driveDigraph : L.driveDigraph.IsSymmetric :=
  L.driveSimpleGraph.isSymmetric_toDigraph

/-- Neighbor anchor set `D_{u}` (and `D⁻¹_{u}`) of valid driving anchors adjacent to `u` in `G`. -/
@[expose] def driveAdjSet (u : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  Finset.univ.filter fun v ↦ L.driveDigraph.Adj u v

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.driveAdjSet`. -/
lemma driveAdjSet_def (u : Fin μ × Fin ν) :
    L.driveAdjSet u = Finset.univ.filter fun v ↦ L.driveDigraph.Adj u v := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.driveAdjSet`. -/
@[simp] lemma mem_driveAdjSet {L : GridLot μ ν} {u v : Fin μ × Fin ν} :
    v ∈ L.driveAdjSet u ↔ L.driveDigraph.Adj u v := by
  simp [driveAdjSet_def]

/-- Symmetry of grid adjacency: `v ∈ D_{u} ↔ u ∈ D_{v}`. -/
lemma mem_driveAdjSet_comm {L : GridLot μ ν} {u v : Fin μ × Fin ν} :
    v ∈ L.driveAdjSet u ↔ u ∈ L.driveAdjSet v := by
  simp only [mem_driveAdjSet, driveDigraph_adj]
  exact ⟨fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩, fun ⟨hv, hu, h⟩ ↦ ⟨hu, hv, h.symm⟩⟩

/-- Every element of `D_{u}` belongs to `D`. -/
lemma mem_validDrive_of_mem_driveAdjSet {L : GridLot μ ν} {u v : Fin μ × Fin ν}
    (hv : v ∈ L.driveAdjSet u) : v ∈ L.validDrive :=
  ((mem_driveAdjSet).mp hv).2.1

/-- `D_{u}` is empty whenever `u ∉ D`. -/
lemma driveAdjSet_eq_empty_of_notMem {L : GridLot μ ν} {u : Fin μ × Fin ν}
    (hu : u ∉ L.validDrive) : L.driveAdjSet u = ∅ := by
  ext v; simp [hu]

/-- Directed arc set `A` of `G = (D, A)`. -/
@[expose] def gridArcs : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν)) :=
  Finset.univ.filter fun e ↦ L.driveDigraph.Adj e.1 e.2

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.gridArcs`. -/
lemma gridArcs_def :
    L.gridArcs = Finset.univ.filter fun e ↦ L.driveDigraph.Adj e.1 e.2 := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.GridLot.gridArcs`. -/
@[simp] lemma mem_gridArcs {L : GridLot μ ν} {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} :
    e ∈ L.gridArcs ↔ L.driveDigraph.Adj e.1 e.2 := by
  simp [gridArcs_def]

/-- Swapping endpoints preserves membership in `A`. -/
lemma swap_mem_gridArcs_iff {L : GridLot μ ν} {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} :
    e.swap ∈ L.gridArcs ↔ e ∈ L.gridArcs := by
  simp only [mem_gridArcs, driveDigraph_adj, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun ⟨h2, h1, h⟩ ↦ ⟨h1, h2, h.symm⟩, fun ⟨h1, h2, h⟩ ↦ ⟨h2, h1, h.symm⟩⟩

/-- No self-loops appear in `A`. -/
lemma ne_of_mem_gridArcs {L : GridLot μ ν} {u v : Fin μ × Fin ν} (h : (u, v) ∈ L.gridArcs) :
    u ≠ v :=
  L.isLoopless_driveDigraph.ne_of_adj (mem_gridArcs.mp h)

end Fields

end GridLot

end Papers.arxiv_2506_09961
