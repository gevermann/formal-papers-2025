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

public import Papers.arxiv_2506_09961.LotConstraints

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Designing Obstacle Locations: Shopping Cart Corrals and Tree Canopy (Appendix B)

This module formalizes the obstacle-placement extensions from Appendix B (`main_v3.tex:1664–1737`)
of `arXiv:2506.09961v3` (Thomas and Rambha, 2026, *A Branch-and-Cut Algorithm for the Optimal
Design of Parking Lots with One-way and Two-way Lanes*) under standard Lean axioms:

1. **Shopping cart corrals (`main_v3.tex:1666–1701`)**:
   - `Papers.arxiv_2506_09961.GridLot.FixedCorralStalls`,
     `Papers.arxiv_2506_09961.GridLot.netStallCount`,
     `GridLot.netStallCount_eq_remaining_sum`, `GridLot.netStallCount_nonneg`, and
     `GridLot.netStallCount_le_stallCount`.
2. **Planting islands and tree canopy (`main_v3.tex:1703–1737`)**:
   - `Papers.arxiv_2506_09961.CanopyAssignment`, `GridLot.canopyNeighborhood`,
     `GridLot.mem_canopyNeighborhood_symm`, `GridLot.CanopyUnitBox`, `GridLot.CanopyBinary`,
     `GridLot.CanopyLowerBound`, `GridLot.CanopyUpperBound`,
     `GridLot.SinglePurposeObstacleDisagg`, `GridLot.SinglePurposeObstacleZero`,
     `GridLot.SinglePurposeObstacle`, `GridLot.CanopyRegulatory`,
     `GridLot.disjoint_plantIslands_of_singlePurposeObstacle`, and exact binarization
     `GridLot.exists_binary_canopy_of_continuous`.

## Formalization Notes

As in Section 2.2, `eq:singlepurpose_zero_disaggregate_obstacle` omits the `|𝒟_{ij}| = 0` case
when `𝒟_{ij} = ∅`; `GridLot.SinglePurposeObstacle` pairs the literal disaggregate constraint with
`GridLot.SinglePurposeObstacleZero`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset

namespace GridLot

/-! ### 1. Appendix B: Shopping cart corrals (`main_v3.tex:1666–1701`) -/

section Corrals

variable {μ ν : ℕ}

/-- Fixing shopping cart corral locations `C0 ⊆ P⁰` and `C90 ⊆ P⁹⁰` by forcing their parking
field variables to `1` (`main_v3.tex:1666–1668`). -/
def FixedCorralStalls (L : GridLot μ ν) (vars : LayoutAssignment μ ν)
    (C0 C90 : Finset (Fin μ × Fin ν)) : Prop :=
  C0 ⊆ L.validPark0 ∧ C90 ⊆ L.validPark90 ∧
    (∀ a ∈ C0, vars.x0 a = 1) ∧ (∀ a ∈ C90, vars.x90 a = 1)

variable (L : GridLot μ ν)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.FixedCorralStalls`. -/
lemma fixedCorralStalls_def (vars : LayoutAssignment μ ν)
    (C0 C90 : Finset (Fin μ × Fin ν)) :
    L.FixedCorralStalls vars C0 C90 ↔
      C0 ⊆ L.validPark0 ∧ C90 ⊆ L.validPark90 ∧
        (∀ a ∈ C0, vars.x0 a = 1) ∧ (∀ a ∈ C90, vars.x90 a = 1) := Iff.rfl

/-- Remaining usable parking stalls after subtracting fixed shopping cart corrals `C0` and `C90`.
-/
@[expose] def netStallCount (vars : LayoutAssignment μ ν)
    (C0 C90 : Finset (Fin μ × Fin ν)) : ℝ :=
  L.stallCount vars - (C0.card : ℝ) - (C90.card : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.netStallCount`. -/
lemma netStallCount_def (vars : LayoutAssignment μ ν) (C0 C90 : Finset (Fin μ × Fin ν)) :
    L.netStallCount vars C0 C90 = L.stallCount vars - (C0.card : ℝ) - (C90.card : ℝ) := rfl

/-- Exact remaining-stall decomposition: when `C0 ⊆ P⁰`, `C90 ⊆ P⁹⁰`, and all corrals are fixed
active, `netStallCount` equals the sum of `x⁰` and `x⁹⁰` over the unallocated stalls. -/
theorem netStallCount_eq_remaining_sum {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {C0 C90 : Finset (Fin μ × Fin ν)} (hfix : L.FixedCorralStalls vars C0 C90) :
    L.netStallCount vars C0 C90 =
      (∑ a ∈ L.validPark0 \ C0, vars.x0 a) + ∑ a ∈ L.validPark90 \ C90, vars.x90 a := by
  have hsum0 : ∑ a ∈ L.validPark0, vars.x0 a =
      (∑ a ∈ L.validPark0 \ C0, vars.x0 a) + (C0.card : ℝ) := by
    have hs := Finset.sum_sdiff hfix.1 (f := vars.x0)
    have hcard : ∑ a ∈ C0, vars.x0 a = (C0.card : ℝ) := by
      rw [Finset.sum_congr rfl fun a ha ↦ hfix.2.2.1 a ha, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hsum90 : ∑ a ∈ L.validPark90, vars.x90 a =
      (∑ a ∈ L.validPark90 \ C90, vars.x90 a) + (C90.card : ℝ) := by
    have hs := Finset.sum_sdiff hfix.2.1 (f := vars.x90)
    have hcard : ∑ a ∈ C90, vars.x90 a = (C90.card : ℝ) := by
      rw [Finset.sum_congr rfl fun a ha ↦ hfix.2.2.2 a ha, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  rw [netStallCount_def, stallCount_def, hsum0, hsum90]
  ring

/-- On nonnegative layouts with valid fixed corrals, `netStallCount` is nonnegative. -/
theorem netStallCount_nonneg {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {C0 C90 : Finset (Fin μ × Fin ν)} (hfix : L.FixedCorralStalls vars C0 C90)
    (hnn : L.NonnegLayout vars) :
    0 ≤ L.netStallCount vars C0 C90 := by
  rw [netStallCount_eq_remaining_sum hfix]
  refine add_nonneg (Finset.sum_nonneg fun a ha ↦ ?_) (Finset.sum_nonneg fun a ha ↦ ?_)
  · exact ((L.nonnegLayout_def vars).mp hnn).1 a (Finset.mem_sdiff.mp ha).1
  · exact ((L.nonnegLayout_def vars).mp hnn).2.1 a (Finset.mem_sdiff.mp ha).1

/-- Adding shopping cart corrals never exceeds the total stall count. -/
theorem netStallCount_le_stallCount (vars : LayoutAssignment μ ν)
    (C0 C90 : Finset (Fin μ × Fin ν)) :
    L.netStallCount vars C0 C90 ≤ L.stallCount vars := by
  rw [netStallCount_def]
  linarith [show (0 : ℝ) ≤ (C0.card : ℝ) from Nat.cast_nonneg _,
    show (0 : ℝ) ≤ (C90.card : ℝ) from Nat.cast_nonneg _]

end Corrals

end GridLot

/-! ### 2. Appendix B: Planting islands and tree canopy (`main_v3.tex:1703–1737`) -/

/-- Assignment of tree canopy cover variables `a_{ij}` and planting island obstacle variables
`b_{ij}` on a `μ × ν` parking lot grid. -/
@[ext]
structure CanopyAssignment (μ ν : ℕ) where
  /-- Canopy cover decision variable `a_{ij}`. -/
  a : Fin μ × Fin ν → ℝ
  /-- Planting island obstacle decision variable `b_{ij}`. -/
  b : Fin μ × Fin ν → ℝ

namespace GridLot

section Canopy

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Tree crown neighborhood `T_{ij} = {(i+k, j+l) : k, l ∈ {-τ, ..., τ}} ∩ (L \ B)` of radius `τ`
around cell `c` (`main_v3.tex:1705`). -/
@[expose] def canopyNeighborhood (τ : ℕ) (c : Fin μ × Fin ν) : Finset (Fin μ × Fin ν) :=
  (Finset.univ \ L.blocked).filter fun k ↦
    Int.natAbs ((k.1 : ℤ) - (c.1 : ℤ)) ≤ τ ∧ Int.natAbs ((k.2 : ℤ) - (c.2 : ℤ)) ≤ τ

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.canopyNeighborhood`. -/
lemma canopyNeighborhood_def (τ : ℕ) (c : Fin μ × Fin ν) :
    L.canopyNeighborhood τ c =
      (Finset.univ \ L.blocked).filter fun k ↦
        Int.natAbs ((k.1 : ℤ) - (c.1 : ℤ)) ≤ τ ∧
          Int.natAbs ((k.2 : ℤ) - (c.2 : ℤ)) ≤ τ := rfl

/-- Membership characterization for
`Papers.arxiv_2506_09961.GridLot.canopyNeighborhood`. -/
@[simp] lemma mem_canopyNeighborhood {L : GridLot μ ν} {τ : ℕ} {c k : Fin μ × Fin ν} :
    k ∈ L.canopyNeighborhood τ c ↔
      k ∈ Finset.univ \ L.blocked ∧
        Int.natAbs ((k.1 : ℤ) - (c.1 : ℤ)) ≤ τ ∧
        Int.natAbs ((k.2 : ℤ) - (c.2 : ℤ)) ≤ τ := by
  simp [canopyNeighborhood_def]

/-- Every unblocked cell belongs to its own canopy neighborhood `T_{c}`. -/
lemma self_mem_canopyNeighborhood {L : GridLot μ ν} {τ : ℕ} {c : Fin μ × Fin ν}
    (hc : c ∈ Finset.univ \ L.blocked) : c ∈ L.canopyNeighborhood τ c := by
  simp [hc]

/-- Symmetry of the canopy neighborhood `T_{c}` (`main_v3.tex:1705`): for unblocked cells `c` and
`k`, `k ∈ T_{c}` if and only if `c ∈ T_{k}`. -/
theorem mem_canopyNeighborhood_symm {L : GridLot μ ν} {τ : ℕ} {c k : Fin μ × Fin ν}
    (hc : c ∈ Finset.univ \ L.blocked) (hk : k ∈ Finset.univ \ L.blocked) :
    k ∈ L.canopyNeighborhood τ c ↔ c ∈ L.canopyNeighborhood τ k := by
  simp only [mem_canopyNeighborhood, hc, hk, true_and]
  have h1 : Int.natAbs ((k.1 : ℤ) - (c.1 : ℤ)) = Int.natAbs ((c.1 : ℤ) - (k.1 : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  have h2 : Int.natAbs ((k.2 : ℤ) - (c.2 : ℤ)) = Int.natAbs ((c.2 : ℤ) - (k.2 : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [h1, h2]

/-- Continuous `[0, 1]` box bounds for canopy and planting-island variables on `L \ B`. -/
def CanopyUnitBox (canopy : CanopyAssignment μ ν) : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked,
    (0 ≤ canopy.a c ∧ canopy.a c ≤ 1) ∧ (0 ≤ canopy.b c ∧ canopy.b c ≤ 1)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.CanopyUnitBox`. -/
lemma canopyUnitBox_def (canopy : CanopyAssignment μ ν) :
    L.CanopyUnitBox canopy ↔
      ∀ c ∈ Finset.univ \ L.blocked,
        (0 ≤ canopy.a c ∧ canopy.a c ≤ 1) ∧ (0 ≤ canopy.b c ∧ canopy.b c ≤ 1) := Iff.rfl

/-- Binary `{0, 1}` constraints on canopy and planting-island variables on `L \ B`. -/
def CanopyBinary (canopy : CanopyAssignment μ ν) : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked,
    (canopy.a c = 0 ∨ canopy.a c = 1) ∧ (canopy.b c = 0 ∨ canopy.b c = 1)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.CanopyBinary`. -/
lemma canopyBinary_def (canopy : CanopyAssignment μ ν) :
    L.CanopyBinary canopy ↔
      ∀ c ∈ Finset.univ \ L.blocked,
        (canopy.a c = 0 ∨ canopy.a c = 1) ∧ (canopy.b c = 0 ∨ canopy.b c = 1) := Iff.rfl

/-- Binary canopy assignments satisfy `[0, 1]` box bounds. -/
lemma CanopyBinary.unitBox {L : GridLot μ ν} {canopy : CanopyAssignment μ ν}
    (hb : L.CanopyBinary canopy) : L.CanopyUnitBox canopy := by
  intro c hc
  obtain ⟨ha, hbc⟩ := hb c hc
  constructor
  · rcases ha with h | h <;> constructor <;> linarith
  · rcases hbc with h | h <;> constructor <;> linarith

/-- Canopy lower bound (`eq:canopy1`, `main_v3.tex:1707`): `a_{ij} ≥ b_{kl}` for all
`(i, j) ∈ L \ B` and `(k, l) ∈ T_{ij}`. -/
def CanopyLowerBound (τ : ℕ) (canopy : CanopyAssignment μ ν) : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked, ∀ k ∈ L.canopyNeighborhood τ c, canopy.b k ≤ canopy.a c

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.CanopyLowerBound`. -/
lemma canopyLowerBound_def (τ : ℕ) (canopy : CanopyAssignment μ ν) :
    L.CanopyLowerBound τ canopy ↔
      ∀ c ∈ Finset.univ \ L.blocked, ∀ k ∈ L.canopyNeighborhood τ c, canopy.b k ≤ canopy.a c :=
  Iff.rfl

/-- Canopy upper bound (`eq:canopy2`, `main_v3.tex:1708`): `a_{ij} ≤ ∑_{(k, l) ∈ T_{ij}} b_{kl}`
for all `(i, j) ∈ L \ B`. -/
def CanopyUpperBound (τ : ℕ) (canopy : CanopyAssignment μ ν) : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked, canopy.a c ≤ ∑ k ∈ L.canopyNeighborhood τ c, canopy.b k

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.CanopyUpperBound`. -/
lemma canopyUpperBound_def (τ : ℕ) (canopy : CanopyAssignment μ ν) :
    L.CanopyUpperBound τ canopy ↔
      ∀ c ∈ Finset.univ \ L.blocked, canopy.a c ≤ ∑ k ∈ L.canopyNeighborhood τ c, canopy.b k :=
  Iff.rfl

/-- Disaggregate single-purpose constraint with planting-island obstacles
(`eq:singlepurpose_zero_disaggregate_obstacle`, `main_v3.tex:1712`). -/
def SinglePurposeObstacleDisagg (vars : LayoutAssignment μ ν)
    (canopy : CanopyAssignment μ ν) : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDrive c,
    canopy.b c + vars.y m + (∑ a ∈ L.invPark0 c, vars.x0 a) +
      ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.SinglePurposeObstacleDisagg`. -/
lemma singlePurposeObstacleDisagg_def (vars : LayoutAssignment μ ν)
    (canopy : CanopyAssignment μ ν) :
    L.SinglePurposeObstacleDisagg vars canopy ↔
      ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDrive c,
        canopy.b c + vars.y m + (∑ a ∈ L.invPark0 c, vars.x0 a) +
          ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1 := Iff.rfl

/-- Repaired `|𝒟_{ij}| = 0` single-purpose obstacle guard:
`b_{ij} + ∑_{𝒫⁰_{ij}} x⁰ + ∑_{𝒫⁹⁰_{ij}} x⁹⁰ ≤ 1`. -/
def SinglePurposeObstacleZero (vars : LayoutAssignment μ ν)
    (canopy : CanopyAssignment μ ν) : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked, (L.invDrive c).card = 0 →
    canopy.b c + (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1

/-- Definitional unfolding of
`Papers.arxiv_2506_09961.GridLot.SinglePurposeObstacleZero`. -/
lemma singlePurposeObstacleZero_def (vars : LayoutAssignment μ ν)
    (canopy : CanopyAssignment μ ν) :
    L.SinglePurposeObstacleZero vars canopy ↔
      ∀ c ∈ Finset.univ \ L.blocked, (L.invDrive c).card = 0 →
        canopy.b c + (∑ a ∈ L.invPark0 c, vars.x0 a) +
          ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1 := Iff.rfl

/-- Combined single-purpose obstacle constraint handling both `|𝒟_{ij}| = 0` and `|𝒟_{ij}| > 0`.
-/
def SinglePurposeObstacle (vars : LayoutAssignment μ ν) (canopy : CanopyAssignment μ ν) :
    Prop :=
  L.SinglePurposeObstacleZero vars canopy ∧ L.SinglePurposeObstacleDisagg vars canopy

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.SinglePurposeObstacle`. -/
lemma singlePurposeObstacle_def (vars : LayoutAssignment μ ν) (canopy : CanopyAssignment μ ν) :
    L.SinglePurposeObstacle vars canopy ↔
      L.SinglePurposeObstacleZero vars canopy ∧ L.SinglePurposeObstacleDisagg vars canopy :=
  Iff.rfl

/-- With `b_{ij} ≥ 0`, `SinglePurposeObstacle` implies standard `SinglePurpose`. -/
lemma SinglePurposeObstacle.toSinglePurpose {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {canopy : CanopyAssignment μ ν} (hunit : L.CanopyUnitBox canopy)
    (hspo : L.SinglePurposeObstacle vars canopy) : L.SinglePurpose vars := by
  rw [singlePurpose_def, singlePurposeZero_def, singlePurposeDisagg_def]
  refine ⟨fun c hc hcard ↦ ?_, fun c hc m hm ↦ ?_⟩
  · have hbc : 0 ≤ canopy.b c := (hunit c hc).2.1
    linarith [hspo.1 c hc hcard]
  · have hbc : 0 ≤ canopy.b c := (hunit c hc).2.1
    linarith [hspo.2 c hc m hm]

/-- Regulatory minimum canopy fraction constraint (`eq:regulatory`, `main_v3.tex:1716`):
`∑_{(i, j) ∈ L \ B} a_{ij} ≥ γ |L \ B|`. -/
def CanopyRegulatory (γ : ℝ) (canopy : CanopyAssignment μ ν) : Prop :=
  γ * ((Finset.univ \ L.blocked).card : ℝ) ≤ ∑ c ∈ Finset.univ \ L.blocked, canopy.a c

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.CanopyRegulatory`. -/
lemma canopyRegulatory_def (γ : ℝ) (canopy : CanopyAssignment μ ν) :
    L.CanopyRegulatory γ canopy ↔
      γ * ((Finset.univ \ L.blocked).card : ℝ) ≤ ∑ c ∈ Finset.univ \ L.blocked, canopy.a c :=
  Iff.rfl

/-- Physical disjointness of planting islands: if `vars` is binary and satisfies
`SinglePurposeObstacle`, then any cell `c ∈ L \ B` with `canopy.b c > 0` cannot belong to any
active `0°` parking stall, any active `90°` parking stall, or any active driving field. -/
theorem disjoint_plantIslands_of_singlePurposeObstacle {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {canopy : CanopyAssignment μ ν}
    (hb : L.BinaryLayout vars) (hspo : L.SinglePurposeObstacle vars canopy)
    {c : Fin μ × Fin ν} (hc : c ∈ Finset.univ \ L.blocked) (hb_pos : 0 < canopy.b c) :
    (∀ a ∈ L.validPark0, vars.x0 a = 1 → c ∉ L.park0Cells a) ∧
      (∀ a ∈ L.validPark90, vars.x90 a = 1 → c ∉ L.park90Cells a) ∧
      (∀ d ∈ L.validDrive, vars.y d = 1 → c ∉ L.driveCells d) := by
  have hnn := hb.nonneg
  have hcell : (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a < 1 := by
    by_cases hcard : (L.invDrive c).card = 0
    · linarith [hspo.1 c hc hcard]
    · obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
      have hym : 0 ≤ vars.y m :=
        ((L.nonnegLayout_def vars).mp hnn).2.2 m (mem_invDrive.mp hm).1
      linarith [hspo.2 c hc m hm]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hxa hca
    have h0_ge : 1 ≤ ∑ u ∈ L.invPark0 c, vars.x0 u := by
      rw [← hxa]
      exact Finset.single_le_sum
        (fun u hu ↦ ((L.nonnegLayout_def vars).mp hnn).1 u (mem_invPark0.mp hu).1)
        (mem_invPark0.mpr ⟨ha, hca⟩)
    have h90_nn : 0 ≤ ∑ u ∈ L.invPark90 c, vars.x90 u := Finset.sum_nonneg fun u hu ↦
      ((L.nonnegLayout_def vars).mp hnn).2.1 u (mem_invPark90.mp hu).1
    linarith
  · intro a ha hxa hca
    have h90_ge : 1 ≤ ∑ u ∈ L.invPark90 c, vars.x90 u := by
      rw [← hxa]
      exact Finset.single_le_sum
        (fun u hu ↦ ((L.nonnegLayout_def vars).mp hnn).2.1 u (mem_invPark90.mp hu).1)
        (mem_invPark90.mpr ⟨ha, hca⟩)
    have h0_nn : 0 ≤ ∑ u ∈ L.invPark0 c, vars.x0 u := Finset.sum_nonneg fun u hu ↦
      ((L.nonnegLayout_def vars).mp hnn).1 u (mem_invPark0.mp hu).1
    linarith
  · intro d hd hyd hcd
    have hm := mem_invDrive.mpr ⟨hd, hcd⟩
    have h0_nn : 0 ≤ ∑ u ∈ L.invPark0 c, vars.x0 u := Finset.sum_nonneg fun u hu ↦
      ((L.nonnegLayout_def vars).mp hnn).1 u (mem_invPark0.mp hu).1
    have h90_nn : 0 ≤ ∑ u ∈ L.invPark90 c, vars.x90 u := Finset.sum_nonneg fun u hu ↦
      ((L.nonnegLayout_def vars).mp hnn).2.1 u (mem_invPark90.mp hu).1
    linarith [hspo.2 c hc d hm]

private lemma sum_binary_lt_one_eq_zero {s : Finset (Fin μ × Fin ν)} {f : Fin μ × Fin ν → ℝ}
    (hf : ∀ u ∈ s, f u = 0 ∨ f u = 1) (hsum : ∑ u ∈ s, f u < 1) :
    ∑ u ∈ s, f u = 0 := by
  have hnn : ∀ u ∈ s, 0 ≤ f u := fun u hu ↦ by rcases hf u hu with h | h <;> linarith
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rcases hf u hu with h0 | h1
  · exact h0
  · exfalso; linarith [Finset.single_le_sum hnn hu]

private lemma invPark_sums_zero_of_lt_one {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) {c : Fin μ × Fin ν}
    (hlt : (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a < 1) :
    (∑ a ∈ L.invPark0 c, vars.x0 a) = 0 ∧ (∑ a ∈ L.invPark90 c, vars.x90 a) = 0 := by
  have h0_nn : 0 ≤ ∑ a ∈ L.invPark0 c, vars.x0 a := Finset.sum_nonneg fun a ha ↦
    ((L.nonnegLayout_def vars).mp hb.nonneg).1 a (mem_invPark0.mp ha).1
  have h90_nn : 0 ≤ ∑ a ∈ L.invPark90 c, vars.x90 a := Finset.sum_nonneg fun a ha ↦
    ((L.nonnegLayout_def vars).mp hb.nonneg).2.1 a (mem_invPark90.mp ha).1
  exact ⟨sum_binary_lt_one_eq_zero
      (fun a ha ↦ ((L.binaryLayout_def vars).mp hb).1 a (mem_invPark0.mp ha).1) (by linarith),
    sum_binary_lt_one_eq_zero
      (fun a ha ↦ ((L.binaryLayout_def vars).mp hb).2.1 a (mem_invPark90.mp ha).1) (by linarith)⟩

/-- Exact binarization justifying Appendix B (`main_v3.tex:1705`): any continuous `[0, 1]`
canopy and planting-island assignment paired with a binary layout `vars` can be rounded up
(`a' := 1_{a > 0}`, `b' := 1_{b > 0}`) to a binary `{0, 1}` assignment preserving all canopy,
obstacle, and regulatory constraints without modifying `vars`. -/
theorem exists_binary_canopy_of_continuous {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {canopy : CanopyAssignment μ ν} {τ : ℕ} {γ : ℝ} (hb : L.BinaryLayout vars)
    (hunit : L.CanopyUnitBox canopy) (hlo : L.CanopyLowerBound τ canopy)
    (hhi : L.CanopyUpperBound τ canopy) (hspo : L.SinglePurposeObstacle vars canopy)
    (hreg : L.CanopyRegulatory γ canopy) :
    ∃ canopy' : CanopyAssignment μ ν,
      L.CanopyBinary canopy' ∧
        L.CanopyLowerBound τ canopy' ∧
        L.CanopyUpperBound τ canopy' ∧
        L.SinglePurposeObstacle vars canopy' ∧
        L.CanopyRegulatory γ canopy' ∧
        (∀ c ∈ Finset.univ \ L.blocked, canopy.a c ≤ canopy'.a c) := by
  classical
  let canopy' : CanopyAssignment μ ν :=
    { a := fun c ↦ if 0 < canopy.a c then 1 else 0
      b := fun c ↦ if 0 < canopy.b c then 1 else 0 }
  have ha_le : ∀ c ∈ Finset.univ \ L.blocked, canopy.a c ≤ canopy'.a c := by
    intro c hc
    obtain ⟨⟨ha0, ha1⟩, -⟩ := hunit c hc
    dsimp [canopy']
    split_ifs with hpos
    · exact ha1
    · linarith [le_antisymm (not_lt.mp hpos) ha0]
  refine ⟨canopy', ?_, ?_, ?_, ?_, ?_, ha_le⟩
  · intro c _; dsimp [canopy']; constructor <;> split_ifs <;> simp
  · intro c hc k hk
    dsimp [canopy']
    split_ifs with hkpos hcpos
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le hkpos (hlo c hc k hk)) hcpos
    · norm_num
    · exact le_rfl
  · intro c hc
    dsimp [canopy']
    split_ifs with hcpos
    · have hsum_pos : 0 < ∑ k ∈ L.canopyNeighborhood τ c, canopy.b k :=
        lt_of_lt_of_le hcpos (hhi c hc)
      obtain ⟨k, hk_mem, hk_pos⟩ : ∃ k ∈ L.canopyNeighborhood τ c, 0 < canopy.b k := by
        by_contra hnone; push Not at hnone
        exact absurd (lt_of_lt_of_le hsum_pos (Finset.sum_nonpos hnone)) (lt_irrefl _)
      have hb'_nn : ∀ k ∈ L.canopyNeighborhood τ c, 0 ≤ if 0 < canopy.b k then (1 : ℝ) else 0 :=
        fun k _ ↦ by split_ifs <;> norm_num
      have h1 : (if 0 < canopy.b k then (1 : ℝ) else 0) = 1 := by simp [hk_pos]
      calc (1 : ℝ) = if 0 < canopy.b k then (1 : ℝ) else 0 := h1.symm
        _ ≤ ∑ k' ∈ L.canopyNeighborhood τ c, if 0 < canopy.b k' then (1 : ℝ) else 0 :=
          Finset.single_le_sum hb'_nn hk_mem
    · exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  · constructor
    · intro c hc hcard
      obtain ⟨-, hb0, -⟩ := hunit c hc
      have horig := hspo.1 c hc hcard
      dsimp [canopy']
      split_ifs with hpos
      · obtain ⟨h0z, h90z⟩ := invPark_sums_zero_of_lt_one hb (by linarith)
        rw [h0z, h90z]; norm_num
      · linarith [le_antisymm (not_lt.mp hpos) hb0]
    · intro c hc m hm
      obtain ⟨-, hb0, -⟩ := hunit c hc
      have horig := hspo.2 c hc m hm
      dsimp [canopy']
      split_ifs with hpos
      · have hym_nn : 0 ≤ vars.y m :=
          ((L.nonnegLayout_def vars).mp hb.nonneg).2.2 m (mem_invDrive.mp hm).1
        obtain ⟨h0z, h90z⟩ := invPark_sums_zero_of_lt_one hb (by linarith)
        have hym0 : vars.y m = 0 := by
          rcases ((L.binaryLayout_def vars).mp hb).2.2 m (mem_invDrive.mp hm).1 with h0 | h1
          · exact h0
          · exfalso; linarith
        rw [hym0, h0z, h90z]; norm_num
      · linarith [le_antisymm (not_lt.mp hpos) hb0]
  · exact hreg.trans (Finset.sum_le_sum fun c hc ↦ ha_le c hc)

end Canopy

end GridLot

end Papers.arxiv_2506_09961
