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

public import Papers.arxiv_2506_09961.OneWayFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Finite Grid-Witness Combinators

Reusable constructors, evaluation identities, coordinate-adjacency checks,
disjointness/accessibility bridges, and directed-chain flow/direction builders on finite
`GridLot` instances for `Papers.arxiv_2506_09961.Witnesses` and companion witness modules:

- `Papers.arxiv_2506_09961.layoutOfFinsets`,
  `Papers.arxiv_2506_09961.dirOfArcs`: `{0, 1}`-valued layout and direction assignments from
  anchor/arc finsets with `@[simp]` evaluation lemmas and `BinaryLayout`, `BinaryDirection`,
  `FixedTwoWayDrive`, `FixedOneWayDrive`, `stallCount`, `OneWayDirectionTail`,
  `OneWayDirectionHead`, and `OneWayAntiParallel` bridges.
- `Papers.arxiv_2506_09961.singlePurpose0_of_disjoint`,
  `Papers.arxiv_2506_09961.singlePurpose0_of_colGap`,
  `Papers.arxiv_2506_09961.accessible0_of_sets`, `Papers.arxiv_2506_09961.accessible0_of`,
  `Papers.arxiv_2506_09961.accessible0_const`, `Papers.arxiv_2506_09961.accessible0_sameRow`,
  `Papers.arxiv_2506_09961.twoWayColGapConst_core`,
  `Papers.arxiv_2506_09961.oneWaySetup`: `0°`-only single-purpose, accessibility, and setup
  combinators.
- `Papers.arxiv_2506_09961.chainArcs`, `Papers.arxiv_2506_09961.chainFlowF`,
  `Papers.arxiv_2506_09961.chainFlowG`, `Papers.arxiv_2506_09961.chain_oneWayConnectivity`,
  `Papers.arxiv_2506_09961.oneWayChain_of_valid`,
  `Papers.arxiv_2506_09961.oneWayChain_core`: directed-chain two-commodity flow and
  directionality builders for finite one-way witnesses.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation TauCeti
open Combinatorics.Grid

/-! ### 1. Finset-backed layout and direction assignments -/

section Assignments

variable {μ ν : ℕ}

/-- `{0, 1}`-valued layout assignment supported on `S0` (`x⁰`), `S90` (`x⁹⁰`), and `Sy` (`y`). -/
@[expose] def layoutOfFinsets (S0 S90 Sy : Finset (Fin μ × Fin ν)) : LayoutAssignment μ ν where
  x0 u := if u ∈ S0 then 1 else 0
  x90 u := if u ∈ S90 then 1 else 0
  y u := if u ∈ Sy then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.layoutOfFinsets`. -/
lemma layoutOfFinsets_def (S0 S90 Sy : Finset (Fin μ × Fin ν)) :
    layoutOfFinsets S0 S90 Sy =
      { x0 := fun u ↦ if u ∈ S0 then 1 else 0
        x90 := fun u ↦ if u ∈ S90 then 1 else 0
        y := fun u ↦ if u ∈ Sy then 1 else 0 } := rfl

/-- Evaluation of `(layoutOfFinsets S0 S90 Sy).x0` in `if`-normal form. -/
@[simp] lemma layoutOfFinsets_x0_apply (S0 S90 Sy : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (layoutOfFinsets S0 S90 Sy).x0 u = if u ∈ S0 then 1 else 0 := rfl

/-- Evaluation of `(layoutOfFinsets S0 S90 Sy).x90` in `if`-normal form. -/
@[simp] lemma layoutOfFinsets_x90_apply (S0 S90 Sy : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (layoutOfFinsets S0 S90 Sy).x90 u = if u ∈ S90 then 1 else 0 := rfl

/-- Evaluation of `(layoutOfFinsets S0 S90 Sy).y` in `if`-normal form. -/
@[simp] lemma layoutOfFinsets_y_apply (S0 S90 Sy : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (layoutOfFinsets S0 S90 Sy).y u = if u ∈ Sy then 1 else 0 := rfl

/-- `{0, 1}`-valued direction assignment supported on an arc finset `A`. -/
@[expose] def dirOfArcs (A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))) :
    DirectionAssignment μ ν where
  dir e := if e ∈ A then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.dirOfArcs`. -/
lemma dirOfArcs_def (A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))) :
    dirOfArcs A = { dir := fun e ↦ if e ∈ A then 1 else 0 } := rfl

/-- Evaluation of `(dirOfArcs A).dir` in `if`-normal form. -/
@[simp] lemma dirOfArcs_apply (A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν)))
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (dirOfArcs A).dir e = if e ∈ A then 1 else 0 := rfl

/-- `(layoutOfFinsets S0 S90 Sy).x0 u = 1` when `u ∈ S0`. -/
lemma layoutOfFinsets_x0_eq_one {S0 S90 Sy : Finset (Fin μ × Fin ν)} {u : Fin μ × Fin ν}
    (h : u ∈ S0) : (layoutOfFinsets S0 S90 Sy).x0 u = 1 := by simp [h]

/-- `(layoutOfFinsets S0 S90 Sy).x90 u = 1` when `u ∈ S90`. -/
lemma layoutOfFinsets_x90_eq_one {S0 S90 Sy : Finset (Fin μ × Fin ν)} {u : Fin μ × Fin ν}
    (h : u ∈ S90) : (layoutOfFinsets S0 S90 Sy).x90 u = 1 := by simp [h]

/-- `(layoutOfFinsets S0 S90 Sy).y u = 1` when `u ∈ Sy`. -/
lemma layoutOfFinsets_y_eq_one {S0 S90 Sy : Finset (Fin μ × Fin ν)} {u : Fin μ × Fin ν}
    (h : u ∈ Sy) : (layoutOfFinsets S0 S90 Sy).y u = 1 := by simp [h]

/-- `(layoutOfFinsets S0 S90 Sy).y u = 0` when `u ∉ Sy`. -/
lemma layoutOfFinsets_y_eq_zero {S0 S90 Sy : Finset (Fin μ × Fin ν)} {u : Fin μ × Fin ν}
    (h : u ∉ Sy) : (layoutOfFinsets S0 S90 Sy).y u = 0 := by simp [h]

/-- Nonnegativity of `(layoutOfFinsets S0 S90 Sy).y`. -/
lemma layoutOfFinsets_y_nonneg (S0 S90 Sy : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    0 ≤ (layoutOfFinsets S0 S90 Sy).y u := by dsimp [layoutOfFinsets]; split_ifs <;> norm_num

/-- Upper bound `≤ 1` on `(layoutOfFinsets S0 S90 Sy).y`. -/
lemma layoutOfFinsets_y_le_one (S0 S90 Sy : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (layoutOfFinsets S0 S90 Sy).y u ≤ 1 := by dsimp [layoutOfFinsets]; split_ifs <;> norm_num

/-- Nonnegativity of `(dirOfArcs A).dir`. -/
lemma dirOfArcs_nonneg (A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν)))
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : 0 ≤ (dirOfArcs A).dir e := by
  dsimp [dirOfArcs]; split_ifs <;> norm_num

/-- Upper bound `≤ 1` on `(dirOfArcs A).dir`. -/
lemma dirOfArcs_le_one (A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν)))
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : (dirOfArcs A).dir e ≤ 1 := by
  dsimp [dirOfArcs]; split_ifs <;> norm_num

/-- `(dirOfArcs A).dir e = 1` when `e ∈ A`. -/
lemma dirOfArcs_eq_one {A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))}
    {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} (h : e ∈ A) : (dirOfArcs A).dir e = 1 := by simp [h]

/-- `(dirOfArcs A).dir e = 0` when `e ∉ A`. -/
lemma dirOfArcs_eq_zero {A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))}
    {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} (h : e ∉ A) : (dirOfArcs A).dir e = 0 := by simp [h]

/-- Any anchor in `activeDriveSet (layoutOfFinsets S0 S90 Sy)` belongs to `Sy`. -/
lemma mem_Sy_of_active {L : GridLot μ ν} {S0 S90 Sy : Finset (Fin μ × Fin ν)}
    {u : Fin μ × Fin ν} (hu : u ∈ L.activeDriveSet (layoutOfFinsets S0 S90 Sy)) : u ∈ Sy := by
  by_contra hnu
  linarith [(GridLot.mem_activeDriveSet.mp hu).2,
    layoutOfFinsets_y_eq_zero (S0 := S0) (S90 := S90) hnu]

/-- Exact equality `L.activeDriveSet (layoutOfFinsets S0 S90 Sy) = Sy` when `Sy ⊆ L.validDrive`.
-/
lemma activeDriveSet_layoutOfFinsets {L : GridLot μ ν}
    (S0 S90 : Finset (Fin μ × Fin ν)) {Sy : Finset (Fin μ × Fin ν)} (hSyD : Sy ⊆ L.validDrive) :
    L.activeDriveSet (layoutOfFinsets S0 S90 Sy) = Sy := by
  ext u
  exact ⟨fun hu ↦ mem_Sy_of_active hu,
    fun hu ↦ GridLot.mem_activeDriveSet.mpr ⟨hSyD hu, layoutOfFinsets_y_eq_one hu⟩⟩

/-- Lift `driveDigraph.Adj` between anchors in `Sy ⊆ L.validDrive` to `activeDriveDigraph`. -/
lemma activeDriveDigraph_adj_of_layoutOfFinsets {L : GridLot μ ν}
    {S0 S90 Sy : Finset (Fin μ × Fin ν)} (hSyD : Sy ⊆ L.validDrive)
    {u v : Fin μ × Fin ν} (hu : u ∈ Sy) (hv : v ∈ Sy) (h : L.driveDigraph.Adj u v) :
    (L.activeDriveDigraph (layoutOfFinsets S0 S90 Sy)).Adj u v :=
  GridLot.activeDriveDigraph_adj.mpr
    ⟨GridLot.mem_activeDriveSet.mpr ⟨hSyD hu, layoutOfFinsets_y_eq_one hu⟩,
     GridLot.mem_activeDriveSet.mpr ⟨hSyD hv, layoutOfFinsets_y_eq_one hv⟩, h⟩

/-- Any active `z`-arc for `dirOfArcs A` lies in `A`. -/
lemma mem_A_of_zActive {L : GridLot μ ν}
    {A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))} {u v : Fin μ × Fin ν}
    (h : (L.zActiveDigraph (dirOfArcs A)).Adj u v) : (u, v) ∈ A := by
  by_contra hna
  linarith [(GridLot.zActiveDigraph_adj.mp h).2, dirOfArcs_eq_zero hna]

/-- Lift `driveDigraph.Adj u v` and `(u, v) ∈ A` to `(L.zActiveDigraph (dirOfArcs A)).Adj u v`. -/
lemma zActiveDigraph_adj_of_dirOfArcs {L : GridLot μ ν}
    {A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))} {u v : Fin μ × Fin ν}
    (hdig : L.driveDigraph.Adj u v) (hmem : (u, v) ∈ A) :
    (L.zActiveDigraph (dirOfArcs A)).Adj u v :=
  GridLot.zActiveDigraph_adj.mpr ⟨GridLot.mem_gridArcs.mpr hdig, dirOfArcs_eq_one hmem⟩

/-- `layoutOfFinsets S0 S90 Sy` satisfies `L.BinaryLayout`. -/
lemma binaryLayout_of_finsets (L : GridLot μ ν) (S0 S90 Sy : Finset (Fin μ × Fin ν)) :
    L.BinaryLayout (layoutOfFinsets S0 S90 Sy) := by
  rw [GridLot.binaryLayout_def]
  exact ⟨fun u _ ↦ by by_cases h : u ∈ S0 <;> simp [h],
    fun u _ ↦ by by_cases h : u ∈ S90 <;> simp [h],
    fun u _ ↦ by by_cases h : u ∈ Sy <;> simp [h]⟩

/-- `dirOfArcs A` satisfies `L.BinaryDirection`. -/
lemma binaryDirection_ofArcs (L : GridLot μ ν)
    (A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν))) : L.BinaryDirection (dirOfArcs A) := by
  rw [GridLot.binaryDirection_def]; exact fun e _ ↦ by by_cases h : e ∈ A <;> simp [h]

/-- `L.FixedTwoWayDrive (layoutOfFinsets S0 S90 Sy)` when `existingDrive = ∅`, `entrance ∈ Sy`. -/
lemma fixedTwoWayDrive_empty (L : GridLot μ ν) (S0 S90 Sy : Finset (Fin μ × Fin ν))
    (hq : L.existingDrive = ∅) (he : L.entrance ∈ Sy) :
    L.FixedTwoWayDrive (layoutOfFinsets S0 S90 Sy) := by
  rw [GridLot.fixedTwoWayDrive_def]
  intro _ ha; rw [hq, Finset.empty_union, Finset.mem_singleton] at ha
  exact ha ▸ layoutOfFinsets_y_eq_one he

/-- `L.FixedOneWayDrive (layoutOfFinsets S0 S90 Sy)` when `existingDrive = ∅`, terminals in `Sy`.
-/
lemma fixedOneWayDrive_empty (L : GridLot μ ν) (S0 S90 Sy : Finset (Fin μ × Fin ν))
    (hq : L.existingDrive = ∅) (he : L.entrance ∈ Sy) (hx : L.exit ∈ Sy) :
    L.FixedOneWayDrive (layoutOfFinsets S0 S90 Sy) := by
  rw [GridLot.fixedOneWayDrive_def]
  intro _ ha; rw [hq, Finset.empty_union, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> exact layoutOfFinsets_y_eq_one (by assumption)

/-- Total stall count for general `(S0, S90, Sy)` contained in `validPark0` and `validPark90`. -/
lemma stallCount_of_finsets (L : GridLot μ ν) (S0 S90 Sy : Finset (Fin μ × Fin ν))
    (h0 : S0 ⊆ L.validPark0) (h90 : S90 ⊆ L.validPark90) :
    L.stallCount (layoutOfFinsets S0 S90 Sy) = (S0.card : ℝ) + (S90.card : ℝ) := by
  rw [GridLot.stallCount_def]
  simp only [layoutOfFinsets, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr h0, Finset.inter_eq_right.mpr h90]

/-- Total stall count specialized to `0°`-only layouts (`S90 = ∅`). -/
lemma stallCount_of_finsets0 (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν))
    (h0 : S0 ⊆ L.validPark0) :
    L.stallCount (layoutOfFinsets S0 ∅ Sy) = (S0.card : ℝ) := by
  simpa using stallCount_of_finsets L S0 ∅ Sy h0 (Finset.empty_subset _)

/-- Sum of `y` over `validDrive` equals `Sy.card` whenever `Sy ⊆ L.validDrive`. -/
lemma sum_validDrive_layoutOfFinsets (L : GridLot μ ν)
    (S0 S90 Sy : Finset (Fin μ × Fin ν)) (hSy : Sy ⊆ L.validDrive) :
    ∑ u ∈ L.validDrive, (layoutOfFinsets S0 S90 Sy).y u = (Sy.card : ℝ) := by
  simp only [layoutOfFinsets, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hSy]

/-- One-way direction tail `(24)`, head `(25)`, and anti-parallel `(26)` from arc-endpoint
membership in `Sy` and anti-symmetry of `A`. -/
lemma dirTailHeadAnti_ofArcs (L : GridLot μ ν)
    (S0 S90 Sy : Finset (Fin μ × Fin ν)) (A : Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν)))
    (h1 : ∀ e ∈ A, e.1 ∈ Sy) (h2 : ∀ e ∈ A, e.2 ∈ Sy) (hanti : ∀ e ∈ A, e.swap ∉ A) :
    L.OneWayDirectionTail (layoutOfFinsets S0 S90 Sy) (dirOfArcs A) ∧
      L.OneWayDirectionHead (layoutOfFinsets S0 S90 Sy) (dirOfArcs A) ∧
      L.OneWayAntiParallel (dirOfArcs A) := by
  rw [GridLot.oneWayDirectionTail_def, GridLot.oneWayDirectionHead_def,
    GridLot.oneWayAntiParallel_def]
  refine ⟨fun e _ ↦ ?_, fun e _ ↦ ?_, fun e _ ↦ ?_⟩
  · by_cases he : e ∈ A
    · simp [he, h1 e he]
    · simp [he]; split_ifs <;> norm_num
  · by_cases he : e ∈ A
    · simp [he, h2 e he]
    · simp [he]; split_ifs <;> norm_num
  · dsimp [dirOfArcs]; split_ifs with ha hb
    · exact absurd hb (hanti e ha)
    · norm_num
    · norm_num
    · norm_num

end Assignments

/-! ### 2. Single-purpose, accessibility, coordinate-grid, and setup helpers -/

section LotCombinators

variable {μ ν : ℕ}

/-- Single-purpose `(1) ∧ (3)` for `0°`-only layouts from cell disjointness. -/
lemma singlePurpose0_of_disjoint (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν))
    (h00 : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → Disjoint (L.park0Cells a) (L.park0Cells b))
    (h0y : ∀ a ∈ S0, ∀ d ∈ Sy, Disjoint (L.park0Cells a) (L.driveCells d)) :
    L.SinglePurpose (layoutOfFinsets S0 ∅ Sy) := by
  have hx90 : ∀ c : Fin μ × Fin ν, ∑ a ∈ L.invPark90 c, (layoutOfFinsets S0 ∅ Sy).x90 a = 0 :=
    fun _ ↦ by simp [layoutOfFinsets]
  have hx0 : ∀ c : Fin μ × Fin ν,
      ∑ a ∈ L.invPark0 c, (layoutOfFinsets S0 ∅ Sy).x0 a =
        ((S0.filter fun a ↦ a ∈ L.validPark0 ∧ c ∈ L.park0Cells a).card : ℝ) := fun c ↦ by
    simp only [layoutOfFinsets, Finset.sum_boole]; congr 2; ext a
    simp [GridLot.mem_invPark0, and_comm, and_left_comm]
  have hle1 : ∀ c : Fin μ × Fin ν,
      (S0.filter fun a ↦ a ∈ L.validPark0 ∧ c ∈ L.park0Cells a).card ≤ 1 := fun c ↦
    Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hab ↦ Finset.disjoint_left.mp
      (h00 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)
      (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2
  rw [GridLot.singlePurpose_def, GridLot.singlePurposeZero_def, GridLot.singlePurposeDisagg_def]
  refine ⟨fun c _ _ ↦ by rw [hx0 c, hx90 c, add_zero]; exact_mod_cast hle1 c,
    fun c _ m hm ↦ ?_⟩
  rw [hx0 c, hx90 c, add_zero]
  by_cases hmS : m ∈ Sy
  · have h0e : (S0.filter fun a ↦ a ∈ L.validPark0 ∧ c ∈ L.park0Cells a).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun a haS ha ↦ Finset.disjoint_left.mp (h0y a haS m hmS) ha.2
        (GridLot.mem_invDrive.mp hm).2
    rw [h0e, layoutOfFinsets_y_eq_one hmS]; norm_num
  · rw [layoutOfFinsets_y_eq_zero hmS, zero_add]; exact_mod_cast hle1 c

/-- Single-purpose `(1) ∧ (3)` for width-`1` `0°` stalls in column `k0` right of all drives. -/
lemma singlePurpose0_of_colGap (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν)) (k0 : ℕ)
    (hw : L.parkWidth = 1) (hS0 : ∀ a ∈ S0, (a.2 : ℕ) = k0)
    (hSy : ∀ d ∈ Sy, (d.2 : ℕ) + L.driveWidth ≤ k0) :
    L.SinglePurpose (layoutOfFinsets S0 ∅ Sy) := by
  refine singlePurpose0_of_disjoint L S0 Sy (fun a ha b hb hab ↦ ?_) (fun a ha d hd ↦ ?_)
  · rw [Finset.disjoint_left]; intro c hca hcb; rw [GridLot.mem_park0Cells] at hca hcb
    exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext ((hS0 a ha).trans (hS0 b hb).symm)))
  · rw [Finset.disjoint_left]; intro c hca hcd
    rw [GridLot.mem_park0Cells] at hca; rw [GridLot.mem_driveCells] at hcd
    have ha2 := hS0 a ha; have hd2 := hSy d hd; omega

/-- Accessibility `(4)–(5)` for `0°`-only layouts from `Sy ∩ N⁰_{a}` witnesses on `S0 ∩ P⁰`. -/
lemma accessible0_of_sets (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν))
    (h0 : ∀ a ∈ S0, a ∈ L.validPark0 → ∃ b ∈ Sy, b ∈ L.park0Neighbors a) :
    L.Accessible (layoutOfFinsets S0 ∅ Sy) := by
  rw [GridLot.accessible_def, GridLot.accessiblePark0_def, GridLot.accessiblePark90_def]
  refine ⟨fun a ha ↦ ?_, fun _ _ ↦ ?_⟩
  · by_cases haS : a ∈ S0
    · obtain ⟨b, hbS, hbN⟩ := h0 a haS ha
      have hle := Finset.single_le_sum (s := L.park0Neighbors a)
        (f := (layoutOfFinsets S0 ∅ Sy).y) (fun x _ ↦ layoutOfFinsets_y_nonneg S0 ∅ Sy x) hbN
      linarith [layoutOfFinsets_x0_eq_one (S90 := ∅) (Sy := Sy) haS,
        layoutOfFinsets_y_eq_one (S0 := S0) (S90 := ∅) hbS]
    · simp only [layoutOfFinsets, haS, ↓reduceIte]
      exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> norm_num
  · simp only [layoutOfFinsets, Finset.notMem_empty, ↓reduceIte]
    exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> norm_num

/-- Accessibility `(4)–(5)` for `0°`-only layouts from unconditional `Sy ∩ N⁰_{a}` witnesses. -/
lemma accessible0_of (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν))
    (h0 : ∀ a ∈ S0, ∃ b ∈ Sy, b ∈ L.park0Neighbors a) :
    L.Accessible (layoutOfFinsets S0 ∅ Sy) :=
  accessible0_of_sets L S0 Sy fun a ha _ ↦ h0 a ha

/-- Accessibility `(4)–(5)` when every `0°` stall in `S0` abuts a fixed valid driving anchor `b`.
-/
lemma accessible0_const (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν)) (b : Fin μ × Fin ν)
    (hbS : b ∈ Sy) (hbD : b ∈ L.validDrive)
    (hfit : ∀ a ∈ S0, (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + L.parkWidth ≤ (b.1 : ℕ) + L.driveWidth ∧
      ((b.2 : ℕ) + L.driveWidth = a.2 ∨ (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength)) :
    L.Accessible (layoutOfFinsets S0 ∅ Sy) :=
  accessible0_of_sets L S0 Sy fun a haS _ ↦
    ⟨b, hbS, GridLot.mem_park0Neighbors.mpr ⟨hbD, hfit a haS⟩⟩

/-- Accessibility `(4)–(5)` when every `0°` stall `(a.1, k0) ∈ S0` is served by `(a.1, c) ∈ Sy`.
-/
lemma accessible0_sameRow (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν)) (k0 : ℕ)
    (c : Fin ν) (hwle : L.parkWidth ≤ L.driveWidth) (hS0 : ∀ a ∈ S0, (a.2 : ℕ) = k0)
    (hcol : (c : ℕ) + L.driveWidth = k0)
    (hrow : ∀ a ∈ S0, (a.1, c) ∈ Sy ∧ (a.1, c) ∈ L.validDrive) :
    L.Accessible (layoutOfFinsets S0 ∅ Sy) :=
  accessible0_of_sets L S0 Sy fun a haS _ ↦
    ⟨(a.1, c), (hrow a haS).1, GridLot.mem_park0Neighbors.mpr
      ⟨(hrow a haS).2, le_rfl, by dsimp; omega, Or.inl (by rw [hS0 a haS]; exact hcol)⟩⟩

/-- Coordinate characterization of adjacency in `L.driveDigraph`. -/
lemma adj_iff_adjCoords (L : GridLot μ ν) (u v : Fin μ × Fin ν) :
    L.driveDigraph.Adj u v ↔
      u ∈ L.validDrive ∧ v ∈ L.validDrive ∧
        ((u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
         (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1))) := by
  rw [GridLot.driveDigraph_adj, rectGridGraph_adj_iff]

/-- Rectangular boundary check for `validDrive` when `blocked = ∅`. -/
lemma mem_validDrive_rect {L : GridLot μ ν} (hb : L.blocked = ∅)
    {a : Fin μ × Fin ν} (h1 : (a.1 : ℕ) + L.driveWidth ≤ μ)
    (h2 : (a.2 : ℕ) + L.driveWidth ≤ ν) : a ∈ L.validDrive := by
  rw [GridLot.mem_validDrive, fitsRect_def, hb]; simp [h1, h2]

/-- Rectangular boundary check for `validPark0` when `blocked = ∅`. -/
lemma mem_validPark0_rect {L : GridLot μ ν} (hb : L.blocked = ∅)
    {a : Fin μ × Fin ν} (h1 : (a.1 : ℕ) + L.parkWidth ≤ μ)
    (h2 : (a.2 : ℕ) + L.parkLength ≤ ν) : a ∈ L.validPark0 := by
  rw [GridLot.mem_validPark0, fitsRect_def, hb]; simp [h1, h2]

/-- Subset check `S ⊆ L.validDrive` from coordinate bounds when `blocked = ∅`. -/
lemma validDrive_of_decide {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)} (hb : L.blocked = ∅)
    (h : ∀ a ∈ S, (a.1 : ℕ) + L.driveWidth ≤ μ ∧ (a.2 : ℕ) + L.driveWidth ≤ ν) :
    S ⊆ L.validDrive := fun _ ha ↦ mem_validDrive_rect hb (h _ ha).1 (h _ ha).2

/-- Subset check `S ⊆ L.validPark0` from coordinate bounds when `blocked = ∅`. -/
lemma validPark0_of_decide {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)} (hb : L.blocked = ∅)
    (h : ∀ a ∈ S, (a.1 : ℕ) + L.parkWidth ≤ μ ∧ (a.2 : ℕ) + L.parkLength ≤ ν) :
    S ⊆ L.validPark0 := fun _ ha ↦ mem_validPark0_rect hb (h _ ha).1 (h _ ha).2

/-- `S.card - 1 ≤ L.defaultBigM` whenever `S ⊆ L.validDrive`. -/
lemma cast_sub_one_le_defaultBigM (L : GridLot μ ν) {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive) : ((S.card : ℝ) - 1) ≤ L.defaultBigM := by
  rw [GridLot.defaultBigM_def]
  have hc : (S.card : ℝ) ≤ L.validDrive.card := by exact_mod_cast Finset.card_le_card hS
  linarith

/-- `(m : ℝ) ≤ L.defaultBigM` whenever `m + 1 ≤ S.card` and `S ⊆ L.validDrive`. -/
lemma le_defaultBigM_of_card {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive) {m : ℕ} (hm : m + 1 ≤ S.card) : (m : ℝ) ≤ L.defaultBigM := by
  have : (m : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hm
  linarith [cast_sub_one_le_defaultBigM L hS]

/-- Universal property on two-element finsets `{a, b}` from proofs at `a` and `b`. -/
lemma forall_mem_pair {α : Type*} [DecidableEq α] {a b : α} {p : α → Prop}
    (ha : p a) (hb : p b) : ∀ x ∈ ({a, b} : Finset α), p x := fun _ hx ↦ by
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact ha
  · rwa [Finset.mem_singleton.mp hx']

/-- Complete two-way setup bundle for `0°`-only column-separated layouts served by `b`. -/
lemma twoWayColGapConst_core (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν)) (k0 : ℕ)
    (b : Fin μ × Fin ν) (hb : L.blocked = ∅) (hq : L.existingDrive = ∅)
    (hw1 : L.parkWidth = 1) (hpl : 1 ≤ L.parkLength) (hdw : 2 ≤ L.driveWidth)
    (hent : L.entrance ∈ Sy) (hbS : b ∈ Sy)
    (hd : ∀ a ∈ Sy, (a.1 : ℕ) + L.driveWidth ≤ μ ∧ (a.2 : ℕ) + L.driveWidth ≤ ν)
    (hp : ∀ a ∈ S0, (a.1 : ℕ) + 1 ≤ μ ∧ (a.2 : ℕ) + L.parkLength ≤ ν)
    (hS0 : ∀ a ∈ S0, (a.2 : ℕ) = k0) (hSy : ∀ d ∈ Sy, (d.2 : ℕ) + L.driveWidth ≤ k0)
    (hfit : ∀ a ∈ S0, (b.1 : ℕ) ≤ a.1 ∧ (a.1 : ℕ) + 1 ≤ (b.1 : ℕ) + L.driveWidth ∧
      ((b.2 : ℕ) + L.driveWidth = a.2 ∨ (b.2 : ℕ) = (a.2 : ℕ) + L.parkLength)) :
    let vars := layoutOfFinsets S0 ∅ Sy
    Sy ⊆ L.validDrive ∧ S0 ⊆ L.validPark0 ∧ L.TwoWayAdmissible ∧ L.BinaryLayout vars ∧
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
      L.stallCount vars = (S0.card : ℝ) := by
  have hSyD := validDrive_of_decide hb hd
  have hS0D := validPark0_of_decide hb fun a ha ↦ ⟨hw1 ▸ (hp a ha).1, (hp a ha).2⟩
  have hL : L.TwoWayAdmissible := (GridLot.twoWayAdmissible_def L).mpr
    ⟨hw1 ▸ zero_lt_one, hw1 ▸ hpl, by omega, hSyD hent, hq ▸ Finset.empty_subset _⟩
  exact ⟨hSyD, hS0D, hL, binaryLayout_of_finsets L S0 ∅ Sy,
    singlePurpose0_of_colGap L S0 Sy k0 hw1 hS0 hSy,
    accessible0_const L S0 Sy b hbS (hSyD hbS) (fun a ha ↦ hw1 ▸ hfit a ha),
    fixedTwoWayDrive_empty L S0 ∅ Sy hq hent, stallCount_of_finsets0 L S0 Sy hS0D⟩

/-- Base setup bundle (`validDrive`, `validPark0`, `OneWayAdmissible`, `BinaryLayout`). -/
lemma oneWaySetup (L : GridLot μ ν) (S0 Sy : Finset (Fin μ × Fin ν))
    (hb : L.blocked = ∅) (hq : L.existingDrive = ∅)
    (hw : 0 < L.parkWidth ∧ L.parkWidth ≤ L.parkLength ∧ L.parkWidth ≤ L.driveWidth ∧
      L.entrance ≠ L.exit ∧ L.entrance ∈ Sy ∧ L.exit ∈ Sy)
    (hd : ∀ a ∈ Sy, (a.1 : ℕ) + L.driveWidth ≤ μ ∧ (a.2 : ℕ) + L.driveWidth ≤ ν)
    (hp : ∀ a ∈ S0, (a.1 : ℕ) + L.parkWidth ≤ μ ∧ (a.2 : ℕ) + L.parkLength ≤ ν) :
    Sy ⊆ L.validDrive ∧ S0 ⊆ L.validPark0 ∧ L.OneWayAdmissible ∧
      L.BinaryLayout (layoutOfFinsets S0 ∅ Sy) :=
  have hSyD := validDrive_of_decide hb hd
  ⟨hSyD, validPark0_of_decide hb hp,
   (GridLot.oneWayAdmissible_def L).mpr ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
     hSyD hw.2.2.2.2.1, hSyD hw.2.2.2.2.2, hq ▸ Finset.empty_subset _⟩,
   binaryLayout_of_finsets L S0 ∅ Sy⟩

end LotCombinators

/-! ### 3. Directed-chain arc, flow, and one-way connectivity builders -/

section ChainFlows

variable {μ ν n : ℕ}

/-- Directed arc set `(v (i + 1), v i)` along `v : Fin (n + 1) → Fin μ × Fin ν`. -/
@[expose] def chainArcs (v : Fin (n + 1) → Fin μ × Fin ν) :
    Finset ((Fin μ × Fin ν) × (Fin μ × Fin ν)) :=
  Finset.univ.image fun i : Fin n ↦ (v i.succ, v i.castSucc)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.chainArcs`. -/
lemma chainArcs_def (v : Fin (n + 1) → Fin μ × Fin ν) :
    chainArcs v = Finset.univ.image fun i : Fin n ↦ (v i.succ, v i.castSucc) := rfl

/-- Membership characterization for `Papers.arxiv_2506_09961.chainArcs`. -/
@[simp] lemma mem_chainArcs {v : Fin (n + 1) → Fin μ × Fin ν}
    {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} :
    e ∈ chainArcs v ↔ ∃ i : Fin n, (v i.succ, v i.castSucc) = e := by simp [chainArcs_def]

/-- Entrance-commodity flow `f` along `chainArcs v` with weight `n - i` on `(v (i + 1), v i)`. -/
@[expose] def chainFlowF (v : Fin (n + 1) → Fin μ × Fin ν) : FlowAssignment μ ν where
  flow e := ∑ i : Fin n, if e = (v i.succ, v i.castSucc) then ((n - i.1 : ℕ) : ℝ) else 0

/-- Evaluation of `(chainFlowF v).flow`. -/
@[simp] lemma chainFlowF_apply (v : Fin (n + 1) → Fin μ × Fin ν)
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (chainFlowF v).flow e =
      ∑ i : Fin n, if e = (v i.succ, v i.castSucc) then ((n - i.1 : ℕ) : ℝ) else 0 := rfl

/-- Exit-commodity flow `g` along `chainArcs v` with weight `i + 1` on `(v (i + 1), v i)`. -/
@[expose] def chainFlowG (v : Fin (n + 1) → Fin μ × Fin ν) : FlowAssignment μ ν where
  flow e := ∑ i : Fin n, if e = (v i.succ, v i.castSucc) then ((i.1 + 1 : ℕ) : ℝ) else 0

/-- Evaluation of `(chainFlowG v).flow`. -/
@[simp] lemma chainFlowG_apply (v : Fin (n + 1) → Fin μ × Fin ν)
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (chainFlowG v).flow e =
      ∑ i : Fin n, if e = (v i.succ, v i.castSucc) then ((i.1 + 1 : ℕ) : ℝ) else 0 := rfl

private lemma sum_chain_eq (L : GridLot μ ν) {v : Fin (n + 1) → Fin μ × Fin ν}
    (hadj : ∀ i : Fin n, L.driveDigraph.Adj (v i.succ) (v i.castSucc)) (w : Fin n → ℝ) :
    (∀ u, ∑ b ∈ L.driveAdjSet u,
        (∑ i : Fin n, if (u, b) = (v i.succ, v i.castSucc) then w i else 0) =
        ∑ i : Fin n, if u = v i.succ then w i else 0) ∧
      (∀ u, ∑ a ∈ L.driveInAdjSet u,
        (∑ i : Fin n, if (a, u) = (v i.succ, v i.castSucc) then w i else 0) =
        ∑ i : Fin n, if u = v i.castSucc then w i else 0) := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hu : u = v i.succ
    · subst hu
      have hc : (∑ b ∈ L.driveAdjSet (v i.succ),
          if (v i.succ, b) = (v i.succ, v i.castSucc) then w i else 0) =
          ∑ b ∈ L.driveAdjSet (v i.succ), if b = v i.castSucc then w i else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by simp [Prod.ext_iff]
      rw [hc, Finset.sum_ite_eq', ite_eq_left (GridLot.mem_driveAdjSet.mpr (hadj i)),
        ite_eq_left rfl]
    · rw [ite_eq_right hu]; exact Finset.sum_eq_zero fun b _ ↦ by simp [Prod.ext_iff, hu]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hu : u = v i.castSucc
    · subst hu
      have hc : (∑ a ∈ L.driveInAdjSet (v i.castSucc),
          if (a, v i.castSucc) = (v i.succ, v i.castSucc) then w i else 0) =
          ∑ a ∈ L.driveInAdjSet (v i.castSucc), if a = v i.succ then w i else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by simp [Prod.ext_iff]
      rw [hc, Finset.sum_ite_eq', ite_eq_left (GridLot.mem_driveInAdjSet.mpr (hadj i)),
        ite_eq_left rfl]
    · rw [ite_eq_right hu]; exact Finset.sum_eq_zero fun a _ ↦ by simp [Prod.ext_iff, hu]

private lemma chain_ite_eq {α : Type*} [DecidableEq α] {m : ℕ} {p : Fin m → α}
    (hp : Function.Injective p) (w : Fin m → ℝ) (j : Fin m) :
    (∑ i : Fin m, if p j = p i then w i else 0) = w j :=
  Finset.sum_eq_single j (fun _ _ hij ↦ ite_eq_right fun heq ↦ hij (hp heq.symm))
    (fun h ↦ absurd (Finset.mem_univ j) h) |>.trans (ite_eq_left rfl)

private lemma chain_ite_zero {α : Type*} [DecidableEq α] {m : ℕ} {p : Fin m → α}
    (w : Fin m → ℝ) {x : α} (hx : ∀ i : Fin m, x ≠ p i) :
    (∑ i : Fin m, if x = p i then w i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hx i)

private lemma chain_f_balance (L : GridLot μ ν) (hn : 1 ≤ n) (v : Fin (n + 1) → Fin μ × Fin ν)
    (hv_inj : Function.Injective v) (hent : L.entrance = v 0)
    (hadj : ∀ i : Fin n, L.driveDigraph.Adj (v i.succ) (v i.castSucc))
    {S0 S90 : Finset (Fin μ × Fin ν)}
    (hsum_y : ∑ u ∈ L.validDrive, (layoutOfFinsets S0 S90 (Finset.univ.image v)).y u =
      (n : ℝ) + 1) :
    L.TwoWayFlowOrigin (layoutOfFinsets S0 S90 (Finset.univ.image v)) (chainFlowF v) ∧
      L.TwoWayFlowDest (layoutOfFinsets S0 S90 (Finset.univ.image v)) (chainFlowF v) := by
  let Sy := Finset.univ.image v
  have hsum := sum_chain_eq L hadj (fun i : Fin n ↦ ((n - i.1 : ℕ) : ℝ))
  have hsucc : Function.Injective (fun i : Fin n ↦ v i.succ) := fun i j h ↦
    Fin.ext (by have := Fin.ext_iff.mp (hv_inj h); dsimp [Fin.succ] at this; omega)
  have hcast : Function.Injective (fun i : Fin n ↦ v i.castSucc) := fun i j h ↦
    Fin.ext (by have := Fin.ext_iff.mp (hv_inj h); dsimp [Fin.castSucc] at this; exact this)
  rw [GridLot.twoWayFlowOrigin_def, GridLot.twoWayFlowDest_def]
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · simp only [chainFlowF_apply]; rw [hsum.1 u, hsum.2 u]
    by_cases huS : u ∈ Sy
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huS
      have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦
        (Finset.mem_sdiff.mp hu).2 (hent ▸ Finset.mem_singleton.mpr (congrArg v (Fin.ext h)))
      let i_out : Fin n := ⟨k.1 - 1, by omega⟩
      have hout : (∑ i : Fin n, if v k = v i.succ then ((n - i.1 : ℕ) : ℝ) else 0) =
          ((n - (k.1 - 1) : ℕ) : ℝ) := by
        rw [show v k = v i_out.succ from congrArg v (Fin.ext (by dsimp [i_out]; omega))]
        exact chain_ite_eq hsucc _ i_out
      have hin : (∑ i : Fin n, if v k = v i.castSucc then ((n - i.1 : ℕ) : ℝ) else 0) =
          if k.1 < n then ((n - k.1 : ℕ) : ℝ) else 0 := by
        split_ifs with hk
        · exact chain_ite_eq hcast _ (⟨k.1, hk⟩ : Fin n)
        · exact chain_ite_zero _ fun j heq ↦
            hk (by have := Fin.ext_iff.mp (hv_inj heq); dsimp [Fin.castSucc] at this; omega)
      rw [hout, hin, layoutOfFinsets_y_eq_one huS]
      split_ifs with hk
      · rw [Nat.cast_sub (by omega : k.1 - 1 ≤ n), Nat.cast_sub hk_pos, Nat.cast_one,
          Nat.cast_sub hk.le]; ring
      · rw [show k.1 = n by omega, show n - (n - 1) = 1 by omega, Nat.cast_one, sub_zero]
    · rw [layoutOfFinsets_y_eq_zero huS,
        chain_ite_zero _ (fun i h ↦ huS (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, h.symm⟩)),
        chain_ite_zero _
          (fun i h ↦ huS (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, h.symm⟩)),
        sub_self]
  · simp only [chainFlowF_apply]; rw [hsum.2 L.entrance, hsum_y, hent]
    let i0 : Fin n := ⟨0, hn⟩
    rw [show v 0 = v i0.castSucc from rfl, chain_ite_eq hcast _ i0]; simp [i0]

private lemma chain_g_balance (L : GridLot μ ν) (hn : 1 ≤ n) (v : Fin (n + 1) → Fin μ × Fin ν)
    (hv_inj : Function.Injective v) (hexit : L.exit = v ⟨n, Nat.lt_succ_self n⟩)
    (hadj : ∀ i : Fin n, L.driveDigraph.Adj (v i.succ) (v i.castSucc))
    {S0 S90 : Finset (Fin μ × Fin ν)}
    (hsum_y : ∑ u ∈ L.validDrive, (layoutOfFinsets S0 S90 (Finset.univ.image v)).y u =
      (n : ℝ) + 1) :
    L.OneWayExitDest (layoutOfFinsets S0 S90 (Finset.univ.image v)) (chainFlowG v) ∧
      L.OneWayExitOrigin (layoutOfFinsets S0 S90 (Finset.univ.image v)) (chainFlowG v) := by
  let Sy := Finset.univ.image v
  have hsum := sum_chain_eq L hadj (fun i : Fin n ↦ ((i.1 + 1 : ℕ) : ℝ))
  have hsucc : Function.Injective (fun i : Fin n ↦ v i.succ) := fun i j h ↦
    Fin.ext (by have := Fin.ext_iff.mp (hv_inj h); dsimp [Fin.succ] at this; omega)
  have hcast : Function.Injective (fun i : Fin n ↦ v i.castSucc) := fun i j h ↦
    Fin.ext (by have := Fin.ext_iff.mp (hv_inj h); dsimp [Fin.castSucc] at this; exact this)
  rw [GridLot.oneWayExitDest_def, GridLot.oneWayExitOrigin_def]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · simp only [chainFlowG_apply]; rw [hsum.1 L.exit, hsum_y, hexit]
    let ilast : Fin n := ⟨n - 1, by omega⟩
    rw [show v ⟨n, Nat.lt_succ_self n⟩ = v ilast.succ from
      congrArg v (Fin.ext (by dsimp [ilast, Fin.succ]; omega)), chain_ite_eq hsucc _ ilast]
    have : ((ilast.1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by dsimp [ilast]; omega)
    linarith
  · simp only [chainFlowG_apply]; rw [hsum.2 u, hsum.1 u]
    by_cases huS : u ∈ Sy
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huS
      have hk_lt : k.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) fun h ↦
        (Finset.mem_sdiff.mp hu).2 (hexit ▸ Finset.mem_singleton.mpr (congrArg v (Fin.ext h)))
      have hin : (∑ i : Fin n, if v k = v i.castSucc then ((i.1 + 1 : ℕ) : ℝ) else 0) =
          ((k.1 + 1 : ℕ) : ℝ) := chain_ite_eq hcast _ (⟨k.1, hk_lt⟩ : Fin n)
      have hout : (∑ i : Fin n, if v k = v i.succ then ((i.1 + 1 : ℕ) : ℝ) else 0) =
          if 0 < k.1 then ((k.1 : ℕ) : ℝ) else 0 := by
        split_ifs with hk
        · let i_out : Fin n := ⟨k.1 - 1, by omega⟩
          rw [show v k = v i_out.succ from congrArg v (Fin.ext (by dsimp [i_out]; omega)),
            chain_ite_eq hsucc _ i_out, show i_out.1 + 1 = k.1 by dsimp [i_out]; omega]
        · exact chain_ite_zero _ fun j heq ↦
            hk (by have := Fin.ext_iff.mp (hv_inj heq); dsimp [Fin.succ] at this; omega)
      rw [hin, hout, layoutOfFinsets_y_eq_one huS]
      split_ifs with hk
      · push_cast; ring
      · simp [show k.1 = 0 by omega]
    · rw [layoutOfFinsets_y_eq_zero huS,
        chain_ite_zero _
          (fun i h ↦ huS (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, h.symm⟩)),
        chain_ite_zero _ (fun i h ↦ huS (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, h.symm⟩)),
        sub_self]

/-- Complete `OneWayConnectivity`, flow integrality, and flow distinctness (`f ≠ g` for `2 ≤ n`)
along an injective grid path `v : Fin (n + 1) → Fin μ × Fin ν` from `exit` to `entrance`. -/
lemma chain_oneWayConnectivity (L : GridLot μ ν) (hn : 1 ≤ n) (v : Fin (n + 1) → Fin μ × Fin ν)
    (hv_inj : Function.Injective v) (hvD : ∀ k : Fin (n + 1), v k ∈ L.validDrive)
    (hent : L.entrance = v 0) (hexit : L.exit = v ⟨n, Nat.lt_succ_self n⟩)
    (hadj : ∀ i : Fin n, L.driveDigraph.Adj (v i.succ) (v i.castSucc))
    {M : ℝ} (hMn : (n : ℝ) ≤ M) (S0 S90 : Finset (Fin μ × Fin ν)) :
    let Sy : Finset (Fin μ × Fin ν) := Finset.univ.image v
    L.OneWayConnectivity (layoutOfFinsets S0 S90 Sy) (chainFlowF v) (chainFlowG v)
        (dirOfArcs (chainArcs v)) M ∧
      (∀ e, ∃ k : ℤ, (chainFlowF v).flow e = k) ∧
      (∀ e, ∃ k : ℤ, (chainFlowG v).flow e = k) ∧ (2 ≤ n → chainFlowF v ≠ chainFlowG v) := by
  intro Sy
  have hSyD : Sy ⊆ L.validDrive := fun u hu ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact hvD k
  have hsum_y : ∑ u ∈ L.validDrive, (layoutOfFinsets S0 S90 Sy).y u = (n : ℝ) + 1 := by
    rw [sum_validDrive_layoutOfFinsets L S0 S90 Sy hSyD,
      Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  have hpair_inj : Function.Injective (fun i : Fin n ↦ (v i.succ, v i.castSucc)) := by
    intro i j h
    have hval := congrArg Fin.val (hv_inj (congrArg Prod.snd h))
    simp only [Fin.val_castSucc] at hval
    exact Fin.ext hval
  have hf_val : ∀ i : Fin n, (chainFlowF v).flow (v i.succ, v i.castSucc) = ((n - i.1 : ℕ) : ℝ) :=
    chain_ite_eq hpair_inj _
  have hg_val : ∀ i : Fin n, (chainFlowG v).flow (v i.succ, v i.castSucc) = ((i.1 + 1 : ℕ) : ℝ) :=
    chain_ite_eq hpair_inj _
  have hf_zero : ∀ e ∉ chainArcs v, (chainFlowF v).flow e = 0 := fun e he ↦
    chain_ite_zero _ fun i h ↦ he (mem_chainArcs.mpr ⟨i, h.symm⟩)
  have hg_zero : ∀ e ∉ chainArcs v, (chainFlowG v).flow e = 0 := fun e he ↦
    chain_ite_zero _ fun i h ↦ he (mem_chainArcs.mpr ⟨i, h.symm⟩)
  have hanti : ∀ e ∈ chainArcs v, e.swap ∉ chainArcs v := fun e he hsw ↦ by
    obtain ⟨i, rfl⟩ := mem_chainArcs.mp he; obtain ⟨j, hj⟩ := mem_chainArcs.mp hsw
    have h1 := Fin.ext_iff.mp (hv_inj (congrArg Prod.fst hj))
    have h2 := Fin.ext_iff.mp (hv_inj (congrArg Prod.snd hj))
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at h1 h2; omega
  have h1_mem : ∀ e ∈ chainArcs v, e.1 ∈ Sy := fun e he ↦ by
    obtain ⟨i, rfl⟩ := mem_chainArcs.mp he
    exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
  have h2_mem : ∀ e ∈ chainArcs v, e.2 ∈ Sy := fun e he ↦ by
    obtain ⟨i, rfl⟩ := mem_chainArcs.mp he
    exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩
  have hth := dirTailHeadAnti_ofArcs L S0 S90 Sy (chainArcs v) h1_mem h2_mem hanti
  have hf_bal := chain_f_balance L hn v hv_inj hent hadj hsum_y
  have hg_bal := chain_g_balance L hn v hv_inj hexit hadj hsum_y
  rw [GridLot.oneWayConnectivity_def _ _ _ _ _ M, GridLot.flowNonneg_def L (chainFlowF v),
    GridLot.flowNonneg_def L (chainFlowG v), GridLot.oneWayFlowDirectionBounds_def _ _ _ M,
    GridLot.oneWayExitDirectionBounds_def _ _ _ M]
  refine ⟨⟨hf_bal.1, hf_bal.2, fun e _ ↦ ?_, hg_bal.1, hg_bal.2, fun e _ ↦ ?_,
    fun e _ ↦ ?_, fun e _ ↦ ?_, hth.1, hth.2.1, hth.2.2,
    binaryDirection_ofArcs L (chainArcs v)⟩, fun e ↦ ?_, fun e ↦ ?_, fun hn2 heq ↦ ?_⟩
  · dsimp [chainFlowF]; exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  · dsimp [chainFlowG]; exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  · by_cases heA : e ∈ chainArcs v
    · obtain ⟨i, rfl⟩ := mem_chainArcs.mp heA
      rw [hf_val i, dirOfArcs_eq_one heA, mul_one]
      exact ⟨by exact_mod_cast (show 1 ≤ n - i.1 by omega),
        by have : ((n - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.1
           linarith⟩
    · rw [hf_zero e heA, dirOfArcs_eq_zero heA, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · by_cases heA : e ∈ chainArcs v
    · obtain ⟨i, rfl⟩ := mem_chainArcs.mp heA
      rw [hg_val i, dirOfArcs_eq_one heA, mul_one]
      exact ⟨by exact_mod_cast (show 1 ≤ i.1 + 1 by omega),
        by have : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
           linarith⟩
    · rw [hg_zero e heA, dirOfArcs_eq_zero heA, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · refine ⟨∑ i : Fin n, if e = (v i.succ, v i.castSucc) then ((n - i.1 : ℕ) : ℤ) else 0, ?_⟩
    dsimp [chainFlowF]; rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  · refine ⟨∑ i : Fin n, if e = (v i.succ, v i.castSucc) then ((i.1 + 1 : ℕ) : ℤ) else 0, ?_⟩
    dsimp [chainFlowG]; rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  · let i0 : Fin n := ⟨0, hn⟩
    have hval := congrArg (fun fl : FlowAssignment μ ν ↦ fl.flow (v i0.succ, v i0.castSucc)) heq
    rw [hf_val i0, hg_val i0] at hval
    have hnat : n - (i0 : ℕ) = (i0 : ℕ) + 1 := by exact_mod_cast hval
    dsimp [i0] at hnat; omega

/-- One-way witness bundle for `0°`-only column-separated stalls paired with a valid path `v`. -/
lemma oneWayChain_of_valid (L : GridLot μ ν) (hn : 1 ≤ n) (S0 : Finset (Fin μ × Fin ν))
    (v : Fin (n + 1) → Fin μ × Fin ν) (k0 : ℕ) (hq : L.existingDrive = ∅)
    (hw1 : L.parkWidth = 1) (hpl : 1 ≤ L.parkLength) (hdw : 1 ≤ L.driveWidth)
    (hne : L.entrance ≠ L.exit) (hent : L.entrance = v 0)
    (hexit : L.exit = v ⟨n, Nat.lt_succ_self n⟩) (hv_inj : Function.Injective v)
    (hvD : ∀ k : Fin (n + 1), v k ∈ L.validDrive) (hS0D : S0 ⊆ L.validPark0)
    (hS0 : ∀ a ∈ S0, (a.2 : ℕ) = k0)
    (hSy : ∀ k : Fin (n + 1), ((v k).2 : ℕ) + L.driveWidth ≤ k0)
    (hadj : ∀ i : Fin n, L.driveDigraph.Adj (v i.succ) (v i.castSucc))
    {M : ℝ} (hMn : (n : ℝ) ≤ M) :
    let Sy : Finset (Fin μ × Fin ν) := Finset.univ.image v
    let vars := layoutOfFinsets S0 ∅ Sy
    let f := chainFlowF v; let g := chainFlowG v; let z := dirOfArcs (chainArcs v)
    Sy ⊆ L.validDrive ∧ L.OneWayAdmissible ∧ L.BinaryLayout vars ∧
      L.SinglePurpose vars ∧ L.FixedOneWayDrive vars ∧ L.OneWayConnectivity vars f g z M ∧
      (∀ e, ∃ k : ℤ, f.flow e = k) ∧ (∀ e, ∃ k : ℤ, g.flow e = k) ∧
      (2 ≤ n → f ≠ g) ∧ L.gridArcs.Nonempty ∧
      (L.activeDriveSet vars).card = n + 1 ∧ L.stallCount vars = (S0.card : ℝ) := by
  intro Sy vars f g z
  have hv_mem : ∀ k : Fin (n + 1), v k ∈ Sy :=
    fun k ↦ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hSyD : Sy ⊆ L.validDrive := fun a ha ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; exact hvD k
  have hL : L.OneWayAdmissible := (GridLot.oneWayAdmissible_def L).mpr
    ⟨hw1 ▸ zero_lt_one, hw1 ▸ hpl, by omega, hne, hent ▸ hvD 0,
     hexit ▸ hvD ⟨n, Nat.lt_succ_self n⟩, hq ▸ Finset.empty_subset _⟩
  obtain ⟨hconn, hf_int, hg_int, hfg⟩ :=
    chain_oneWayConnectivity L hn v hv_inj hvD hent hexit hadj hMn S0 ∅
  have hact : (L.activeDriveSet vars).card = n + 1 := by
    rw [activeDriveSet_layoutOfFinsets S0 ∅ hSyD, Finset.card_image_of_injective _ hv_inj,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hSyD, hL, binaryLayout_of_finsets L S0 ∅ Sy,
    singlePurpose0_of_colGap L S0 Sy k0 hw1 hS0 fun d hd' ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd'; exact hSy k,
    fixedOneWayDrive_empty L S0 ∅ Sy hq (hent ▸ hv_mem 0) (hexit ▸ hv_mem ⟨n, Nat.lt_succ_self n⟩),
    hconn, hf_int, hg_int, hfg,
    ⟨(v ⟨1, by omega⟩, v 0), GridLot.mem_gridArcs.mpr (hadj ⟨0, hn⟩)⟩, hact,
    stallCount_of_finsets0 L S0 Sy hS0D⟩

/-- Complete one-way witness bundle for unblocked `0°`-only column-separated stalls paired with
an injective grid-path driveway `v : Fin (n + 1) → Fin μ × Fin ν`. -/
lemma oneWayChain_core (L : GridLot μ ν) (hn : 1 ≤ n) (S0 : Finset (Fin μ × Fin ν))
    (v : Fin (n + 1) → Fin μ × Fin ν) (k0 : ℕ) (hb : L.blocked = ∅)
    (hq : L.existingDrive = ∅) (hw1 : L.parkWidth = 1) (hpl : 1 ≤ L.parkLength)
    (hdw : 1 ≤ L.driveWidth) (hne : L.entrance ≠ L.exit) (hent : L.entrance = v 0)
    (hexit : L.exit = v ⟨n, Nat.lt_succ_self n⟩) (hv_inj : Function.Injective v)
    (hd : ∀ k : Fin (n + 1), ((v k).1 : ℕ) + L.driveWidth ≤ μ ∧
      ((v k).2 : ℕ) + L.driveWidth ≤ ν)
    (hp : ∀ a ∈ S0, (a.1 : ℕ) + 1 ≤ μ ∧ (a.2 : ℕ) + L.parkLength ≤ ν)
    (hS0 : ∀ a ∈ S0, (a.2 : ℕ) = k0)
    (hSy : ∀ k : Fin (n + 1), ((v k).2 : ℕ) + L.driveWidth ≤ k0)
    (hstep : ∀ i : Fin n,
      ((v i.succ).1 = (v i.castSucc).1 ∧
        (((v i.succ).2 : ℕ) + 1 = (v i.castSucc).2 ∨
          ((v i.castSucc).2 : ℕ) + 1 = (v i.succ).2)) ∨
      ((v i.succ).2 = (v i.castSucc).2 ∧
        (((v i.succ).1 : ℕ) + 1 = (v i.castSucc).1 ∨
          ((v i.castSucc).1 : ℕ) + 1 = (v i.succ).1)))
    {M : ℝ} (hMn : (n : ℝ) ≤ M) :
    let Sy : Finset (Fin μ × Fin ν) := Finset.univ.image v
    let vars := layoutOfFinsets S0 ∅ Sy
    let f := chainFlowF v; let g := chainFlowG v; let z := dirOfArcs (chainArcs v)
    Sy ⊆ L.validDrive ∧ S0 ⊆ L.validPark0 ∧ L.OneWayAdmissible ∧ L.BinaryLayout vars ∧
      L.SinglePurpose vars ∧ L.FixedOneWayDrive vars ∧ L.OneWayConnectivity vars f g z M ∧
      (∀ e, ∃ k : ℤ, f.flow e = k) ∧ (∀ e, ∃ k : ℤ, g.flow e = k) ∧
      (2 ≤ n → f ≠ g) ∧ L.gridArcs.Nonempty ∧
      (L.activeDriveSet vars).card = n + 1 ∧ L.stallCount vars = (S0.card : ℝ) := by
  have hvD : ∀ k : Fin (n + 1), v k ∈ L.validDrive :=
    fun k ↦ mem_validDrive_rect hb (hd k).1 (hd k).2
  have hS0D := validPark0_of_decide hb fun a ha ↦ ⟨hw1 ▸ (hp a ha).1, (hp a ha).2⟩
  have hadj : ∀ i : Fin n, L.driveDigraph.Adj (v i.succ) (v i.castSucc) := fun i ↦
    (adj_iff_adjCoords L _ _).mpr ⟨hvD i.succ, hvD i.castSucc, hstep i⟩
  obtain ⟨hSyD, hL, hbin, hsp, hfix, hconn, hf, hg, hfg, harcs, hact, hstall⟩ :=
    oneWayChain_of_valid L hn S0 v k0 hq hw1 hpl hdw hne hent hexit hv_inj hvD hS0D hS0 hSy hadj
      hMn
  exact ⟨hSyD, hS0D, hL, hbin, hsp, hfix, hconn, hf, hg, hfg, harcs, hact, hstall⟩

end ChainFlows

end Papers.arxiv_2506_09961
