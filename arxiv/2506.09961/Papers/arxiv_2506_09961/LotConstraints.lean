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

public import Papers.arxiv_2506_09961.LotGeometry

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Parking Lot Objective, Single-Purpose, Accessibility, and Benchmark Witnesses

This module formalizes the objective function, variable domains, single-purpose constraints,
accessibility constraints, fixed-driveway conditions, and Section 2.3 benchmark witnesses from
Sections 2.2–2.5 of Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the Optimal Design of
Parking Lots with One-way and Two-way Lanes* (`arXiv:2506.09961v3`):

- `Papers.arxiv_2506_09961.GridLot.stallCount`,
  `Papers.arxiv_2506_09961.GridLot.NonnegLayout`,
  `Papers.arxiv_2506_09961.GridLot.UnitBoxLayout`,
  `Papers.arxiv_2506_09961.GridLot.BinaryLayout`: total stall objective `(10)` and box/binary
  variable domains `(12)`–`(14)`.
- Single-purpose constraints `(1)`–`(3)` (`GridLot.SinglePurposeZero`,
  `GridLot.SinglePurposeNonzero`, `GridLot.SinglePurposeDisagg`, `GridLot.SinglePurpose`), proof
  that `(3)` implies `(2)` on all real assignments (`GridLot.singlePurposeNonzero_of_disagg`),
  binary equivalence `GridLot.singlePurposeDisagg_iff_of_binary`, and cell-disjointness
  `GridLot.disjoint_active_cells_of_singlePurpose`.
- Accessibility constraints `(4)`–`(5)` (`GridLot.AccessiblePark0`, `GridLot.AccessiblePark90`,
  `GridLot.Accessible`) and fixed-driveway predicates (`GridLot.FixedTwoWayDrive`,
  `GridLot.FixedOneWayDrive`).
- Section 2.3 benchmark instance `Papers.arxiv_2506_09961.sec23Lot` ($14 \times 16$,
  $\omega = 2$, $\ell = 3$, $\delta = 4$) verifying exact neighbor sets $N^0_{6,6}$ and
  $N^{90}_{6,6}$, one-way benchmark `Papers.arxiv_2506_09961.r2OneWayLot`, and strict LP
  relaxation tightening witness
  `Papers.arxiv_2506_09961.exists_unitBox_singlePurposeNonzero_not_disagg`.

## Source correspondence

- Section 2.2, `(1)`–`(3)` (`eq:singlepurpose_zero`, `eq:singlepurpose_nonzero`,
  `eq:singlepurpose_zero_disaggregate`): `GridLot.SinglePurposeZero`,
  `GridLot.SinglePurposeNonzero`, `GridLot.SinglePurposeDisagg`, `GridLot.SinglePurpose`,
  `GridLot.singlePurposeNonzero_of_disagg`, `GridLot.singlePurposeDisagg_iff_of_binary`,
  `GridLot.disjoint_active_cells_of_singlePurpose`.
- Section 2.3 (`sec:Perpendicular Accessibility constraints`), `(4)`–`(5)`
  (`eq:zeroparkdriveconnector`, `eq:ninetyparkdriveconnector`), and `(6,6)` neighbor example:
  `GridLot.AccessiblePark0`, `GridLot.AccessiblePark90`, `GridLot.Accessible`, `sec23Lot`,
  `sec23Lot_twoWayAdmissible`, `sec23Lot_park0Neighbors_six_six`,
  `sec23Lot_park90Neighbors_six_six`, `r2OneWayLot`, `r2OneWayLot_oneWayAdmissible`,
  `exists_unitBox_singlePurposeNonzero_not_disagg`.
- Sections 2.4–2.5, `(10)`–`(14)` and `(27)`: `GridLot.stallCount`, `GridLot.UnitBoxLayout`,
  `GridLot.BinaryLayout`, `GridLot.FixedTwoWayDrive`, `GridLot.FixedOneWayDrive`.

## Formalization Notes

Section 2.2 (after `(3)`) states that the disaggregate constraint `(3)` also captures `(1)` when
$\lvert \mathcal{D}_{ij} \rvert = 0$. When $\mathcal{D}_{ij} = \emptyset$, `(3)` quantifies
vacuously and fails to constrain the parking variables covering $(i, j)$; a sharp binary equivalence
`(1) ∧ (3) ↔ (1) ∧ (2)` is proved here and a binary counterexample is verified in
`Papers.arxiv_2506_09961.ErrataWitnesses`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset

namespace GridLot

/-! ### 6. Objective, variable bounds, single-purpose `(1)`–`(3)`, and accessibility `(4)`–`(5)` -/

section Constraints

variable {μ ν : ℕ} (L : GridLot μ ν) (vars : LayoutAssignment μ ν)

/-- Total number of parking stalls: `∑_{P⁰} x⁰ + ∑_{P⁹⁰} x⁹⁰`. -/
@[expose] def stallCount : ℝ :=
  (∑ a ∈ L.validPark0, vars.x0 a) + ∑ a ∈ L.validPark90, vars.x90 a

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.stallCount`. -/
lemma stallCount_def :
    L.stallCount vars = (∑ a ∈ L.validPark0, vars.x0 a) + ∑ a ∈ L.validPark90, vars.x90 a := rfl

/-- Nonnegativity of decision variables `(x⁰, x⁹⁰, y)` over their valid anchor domains. -/
def NonnegLayout : Prop :=
  (∀ a ∈ L.validPark0, 0 ≤ vars.x0 a) ∧
    (∀ a ∈ L.validPark90, 0 ≤ vars.x90 a) ∧
      (∀ a ∈ L.validDrive, 0 ≤ vars.y a)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.NonnegLayout`. -/
lemma nonnegLayout_def :
    L.NonnegLayout vars ↔
      (∀ a ∈ L.validPark0, 0 ≤ vars.x0 a) ∧
        (∀ a ∈ L.validPark90, 0 ≤ vars.x90 a) ∧
          (∀ a ∈ L.validDrive, 0 ≤ vars.y a) := by
  rfl

/-- Box relaxation constraints `0 ≤ v ≤ 1` (`[0, 1]` LP bounds) on `(x⁰, x⁹⁰, y)`. -/
def UnitBoxLayout : Prop :=
  (∀ a ∈ L.validPark0, 0 ≤ vars.x0 a ∧ vars.x0 a ≤ 1) ∧
    (∀ a ∈ L.validPark90, 0 ≤ vars.x90 a ∧ vars.x90 a ≤ 1) ∧
      (∀ a ∈ L.validDrive, 0 ≤ vars.y a ∧ vars.y a ≤ 1)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.UnitBoxLayout`. -/
lemma unitBoxLayout_def :
    L.UnitBoxLayout vars ↔
      (∀ a ∈ L.validPark0, 0 ≤ vars.x0 a ∧ vars.x0 a ≤ 1) ∧
        (∀ a ∈ L.validPark90, 0 ≤ vars.x90 a ∧ vars.x90 a ≤ 1) ∧
          (∀ a ∈ L.validDrive, 0 ≤ vars.y a ∧ vars.y a ≤ 1) := by
  rfl

/-- Integrality/binary constraints `(12)`–`(14)`: `x⁰_{a}, x⁹⁰_{a}, y_{a} ∈ {0, 1}`. -/
def BinaryLayout : Prop :=
  (∀ a ∈ L.validPark0, vars.x0 a = 0 ∨ vars.x0 a = 1) ∧
    (∀ a ∈ L.validPark90, vars.x90 a = 0 ∨ vars.x90 a = 1) ∧
      (∀ a ∈ L.validDrive, vars.y a = 0 ∨ vars.y a = 1)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.BinaryLayout`. -/
lemma binaryLayout_def :
    L.BinaryLayout vars ↔
      (∀ a ∈ L.validPark0, vars.x0 a = 0 ∨ vars.x0 a = 1) ∧
        (∀ a ∈ L.validPark90, vars.x90 a = 0 ∨ vars.x90 a = 1) ∧
          (∀ a ∈ L.validDrive, vars.y a = 0 ∨ vars.y a = 1) := by
  rfl

/-- Binary assignments satisfy nonnegativity. -/
lemma BinaryLayout.nonneg {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) : L.NonnegLayout vars := by
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases hb.1 a ha with h | h <;> linarith
  · rcases hb.2.1 a ha with h | h <;> linarith
  · rcases hb.2.2 a ha with h | h <;> linarith

/-- Binary assignments lie in the unit box `[0, 1]`. -/
lemma BinaryLayout.unitBox {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) : L.UnitBoxLayout vars := by
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases hb.1 a ha with h | h <;> constructor <;> linarith
  · rcases hb.2.1 a ha with h | h <;> constructor <;> linarith
  · rcases hb.2.2 a ha with h | h <;> constructor <;> linarith

/-- Single-purpose constraint `(1)` on unblocked cells not covered by any valid driving field
(`|𝒟_{ij}| = 0`). -/
def SinglePurposeZero : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked, (L.invDrive c).card = 0 →
    (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.SinglePurposeZero`. -/
lemma singlePurposeZero_def :
    L.SinglePurposeZero vars ↔
      ∀ c ∈ Finset.univ \ L.blocked, (L.invDrive c).card = 0 →
        (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1 := by
  rfl

/-- Single-purpose aggregate constraint `(2)` on unblocked cells covered by at least one valid
driving field (`|𝒟_{ij}| > 0`). -/
def SinglePurposeNonzero : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked, 0 < (L.invDrive c).card →
    (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a +
        (∑ a ∈ L.invDrive c, vars.y a) / ((L.invDrive c).card : ℝ) ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.SinglePurposeNonzero`. -/
lemma singlePurposeNonzero_def :
    L.SinglePurposeNonzero vars ↔
      ∀ c ∈ Finset.univ \ L.blocked, 0 < (L.invDrive c).card →
        (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a +
            (∑ a ∈ L.invDrive c, vars.y a) / ((L.invDrive c).card : ℝ) ≤ 1 := by
  rfl

/-- Disaggregate single-purpose constraint `(3)` across every `(m, n) ∈ 𝒟_{ij}` and unblocked
cell `(i, j) ∈ L \ B`. -/
def SinglePurposeDisagg : Prop :=
  ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDrive c,
    vars.y m + (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.SinglePurposeDisagg`. -/
lemma singlePurposeDisagg_def :
    L.SinglePurposeDisagg vars ↔
      ∀ c ∈ Finset.univ \ L.blocked, ∀ m ∈ L.invDrive c,
        vars.y m + (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1 := by
  rfl

/-- Combined single-purpose constraints `(1)` and `(3)` enforcing single-purpose occupancy on all
unblocked cells, regardless of whether `𝒟_{ij}` is empty. -/
def SinglePurpose : Prop :=
  L.SinglePurposeZero vars ∧ L.SinglePurposeDisagg vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.SinglePurpose`. -/
lemma singlePurpose_def :
    L.SinglePurpose vars ↔ L.SinglePurposeZero vars ∧ L.SinglePurposeDisagg vars := by
  rfl

/-- Accessibility constraint `(4)` for `0°` parking fields: `x⁰_{a} ≤ ∑_{b ∈ N⁰_{a}} y_{b}`. -/
def AccessiblePark0 : Prop :=
  ∀ a ∈ L.validPark0, vars.x0 a ≤ ∑ b ∈ L.park0Neighbors a, vars.y b

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.AccessiblePark0`. -/
lemma accessiblePark0_def :
    L.AccessiblePark0 vars ↔
      ∀ a ∈ L.validPark0, vars.x0 a ≤ ∑ b ∈ L.park0Neighbors a, vars.y b := by
  rfl

/-- Accessibility constraint `(5)` for `90°` parking fields: `x⁹⁰_{a} ≤ ∑_{b ∈ N⁹⁰_{a}} y_{b}`. -/
def AccessiblePark90 : Prop :=
  ∀ a ∈ L.validPark90, vars.x90 a ≤ ∑ b ∈ L.park90Neighbors a, vars.y b

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.AccessiblePark90`. -/
lemma accessiblePark90_def :
    L.AccessiblePark90 vars ↔
      ∀ a ∈ L.validPark90, vars.x90 a ≤ ∑ b ∈ L.park90Neighbors a, vars.y b := by
  rfl

/-- Combined accessibility constraints `(4)` and `(5)`. -/
def Accessible : Prop :=
  L.AccessiblePark0 vars ∧ L.AccessiblePark90 vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.Accessible`. -/
lemma accessible_def :
    L.Accessible vars ↔ L.AccessiblePark0 vars ∧ L.AccessiblePark90 vars := by
  rfl

/-- Two-way driveway anchor fixing `(11)`: `y_{a} = 1` for all `a ∈ Q ∪ {(p, q)}`. -/
def FixedTwoWayDrive : Prop :=
  ∀ a ∈ L.existingDrive ∪ {L.entrance}, vars.y a = 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.FixedTwoWayDrive`. -/
lemma fixedTwoWayDrive_def :
    L.FixedTwoWayDrive vars ↔ ∀ a ∈ L.existingDrive ∪ {L.entrance}, vars.y a = 1 := by
  rfl

/-- One-way driveway anchor fixing `(27)`: `y_{a} = 1` for all `a ∈ Q ∪ {(p, q), (r, s)}`. -/
def FixedOneWayDrive : Prop :=
  ∀ a ∈ L.existingDrive ∪ {L.entrance, L.exit}, vars.y a = 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.FixedOneWayDrive`. -/
lemma fixedOneWayDrive_def :
    L.FixedOneWayDrive vars ↔
      ∀ a ∈ L.existingDrive ∪ {L.entrance, L.exit}, vars.y a = 1 := by
  rfl

/-- The disaggregate constraint `(3)` implies the aggregate constraint `(2)` on every real
assignment `(x⁰, x⁹⁰, y)`. -/
theorem singlePurposeNonzero_of_disagg {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (h : L.SinglePurposeDisagg vars) : L.SinglePurposeNonzero vars := by
  intro c hc hcard
  have hsum :
      ∑ m ∈ L.invDrive c,
          (vars.y m + (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a) ≤
        ∑ _m ∈ L.invDrive c, (1 : ℝ) :=
    Finset.sum_le_sum fun m hm ↦ h c hc m hm
  have hcard_pos : (0 : ℝ) < (L.invDrive c).card := Nat.cast_pos.mpr hcard
  have hlhs :
      ∑ m ∈ L.invDrive c,
          (vars.y m + (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a) =
        (∑ m ∈ L.invDrive c, vars.y m) +
          ((L.invDrive c).card : ℝ) *
            ((∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hlhs, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hdiv :
      ((∑ m ∈ L.invDrive c, vars.y m) +
          ((L.invDrive c).card : ℝ) *
            ((∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a)) /
          ((L.invDrive c).card : ℝ) ≤
        ((L.invDrive c).card : ℝ) / ((L.invDrive c).card : ℝ) :=
    div_le_div_of_nonneg_right hsum hcard_pos.le
  rw [add_div, mul_div_cancel_left₀ _ hcard_pos.ne', div_self hcard_pos.ne'] at hdiv
  linarith

private lemma sum_binary_eq_nat_cast {s : Finset (Fin μ × Fin ν)} {f : Fin μ × Fin ν → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) : ∃ n : ℕ, (∑ a ∈ s, f a) = (n : ℝ) := by
  classical
  refine ⟨(s.filter fun a ↦ f a = 1).card, ?_⟩
  calc
    ∑ a ∈ s, f a = ∑ a ∈ s, if f a = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rcases hf a ha with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = ((s.filter fun a ↦ f a = 1).card : ℝ) := by simp

/-- On binary assignments `(12)–(14)`, aggregate single-purpose `(2)` implies disaggregate
single-purpose `(3)`. (Notice this can fail on fractional LP relaxations where `y` takes both
`0` and `1` inside `𝒟_{c}` and a parking variable takes a small fractional value.) -/
theorem singlePurposeDisagg_of_nonzero_binary {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) (h2 : L.SinglePurposeNonzero vars) :
    L.SinglePurposeDisagg vars := by
  intro c hc m hm
  have hcard : 0 < (L.invDrive c).card := Finset.card_pos.mpr ⟨m, hm⟩
  have hbound := h2 c hc hcard
  have hy_nn : ∀ a ∈ L.invDrive c, 0 ≤ vars.y a := fun a ha ↦
    hb.nonneg.2.2 a (mem_invDrive.mp ha).1
  have hsum_y_nn : 0 ≤ ∑ a ∈ L.invDrive c, vars.y a := Finset.sum_nonneg hy_nn
  have hcard_pos : (0 : ℝ) < (L.invDrive c).card := Nat.cast_pos.mpr hcard
  obtain ⟨n0, hn0⟩ := sum_binary_eq_nat_cast (s := L.invPark0 c)
    (fun a ha ↦ hb.1 a (mem_invPark0.mp ha).1)
  obtain ⟨n90, hn90⟩ := sum_binary_eq_nat_cast (s := L.invPark90 c)
    (fun a ha ↦ hb.2.1 a (mem_invPark90.mp ha).1)
  rcases hb.2.2 m (mem_invDrive.mp hm).1 with ym0 | ym1
  · have hdiv_nn : 0 ≤ (∑ a ∈ L.invDrive c, vars.y a) / ((L.invDrive c).card : ℝ) :=
      div_nonneg hsum_y_nn hcard_pos.le
    linarith
  · have hm_le : 1 ≤ ∑ a ∈ L.invDrive c, vars.y a := by
      calc
        (1 : ℝ) = vars.y m := ym1.symm
        _ ≤ ∑ a ∈ L.invDrive c, vars.y a := Finset.single_le_sum hy_nn hm
    have hdiv_pos : 0 < (∑ a ∈ L.invDrive c, vars.y a) / ((L.invDrive c).card : ℝ) :=
      div_pos (by linarith) hcard_pos
    have hlt_one : (n0 : ℝ) + (n90 : ℝ) < 1 := by linarith [hn0, hn90]
    have hlt_nat : n0 + n90 < 1 := by exact_mod_cast hlt_one
    have hzero : n0 + n90 = 0 := by omega
    have hn0z : n0 = 0 := by omega
    have hn90z : n90 = 0 := by omega
    rw [ym1, hn0, hn90, hn0z, hn90z]
    norm_num

/-- On binary assignments `(12)–(14)`, `(1) ∧ (3)` is equivalent to `(1) ∧ (2)`. -/
theorem singlePurposeDisagg_iff_of_binary {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) :
    (L.SinglePurposeZero vars ∧ L.SinglePurposeDisagg vars) ↔
      (L.SinglePurposeZero vars ∧ L.SinglePurposeNonzero vars) :=
  ⟨fun ⟨h1, h3⟩ ↦ ⟨h1, singlePurposeNonzero_of_disagg h3⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, singlePurposeDisagg_of_nonzero_binary hb h2⟩⟩

/-- Physical non-overlap guarantee: if `vars` is binary and satisfies `(1) ∧ (3)`, then all active
parking stalls (`0°` and `90°`) and active driving fields have mutually disjoint cell footprints
(except that two active driving fields may overlap, as intended). -/
theorem disjoint_active_cells_of_singlePurpose {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) (hsp : L.SinglePurpose vars) :
    (∀ a ∈ L.validPark0, ∀ b ∈ L.validPark0, a ≠ b →
        vars.x0 a = 1 → vars.x0 b = 1 → Disjoint (L.park0Cells a) (L.park0Cells b)) ∧
      (∀ a ∈ L.validPark90, ∀ b ∈ L.validPark90, a ≠ b →
        vars.x90 a = 1 → vars.x90 b = 1 → Disjoint (L.park90Cells a) (L.park90Cells b)) ∧
      (∀ a ∈ L.validPark0, ∀ b ∈ L.validPark90,
        vars.x0 a = 1 → vars.x90 b = 1 → Disjoint (L.park0Cells a) (L.park90Cells b)) ∧
      (∀ a ∈ L.validPark0, ∀ d ∈ L.validDrive,
        vars.x0 a = 1 → vars.y d = 1 → Disjoint (L.park0Cells a) (L.driveCells d)) ∧
      (∀ a ∈ L.validPark90, ∀ d ∈ L.validDrive,
        vars.x90 a = 1 → vars.y d = 1 → Disjoint (L.park90Cells a) (L.driveCells d)) := by
  have hnn := hb.nonneg
  have h2 := singlePurposeNonzero_of_disagg hsp.2
  have cell_bound : ∀ c ∈ Finset.univ \ L.blocked,
      (∑ a ∈ L.invPark0 c, vars.x0 a) + ∑ a ∈ L.invPark90 c, vars.x90 a ≤ 1 := by
    intro c hc
    by_cases hcard : (L.invDrive c).card = 0
    · exact hsp.1 c hc hcard
    · have hpos : 0 < (L.invDrive c).card := Nat.pos_of_ne_zero hcard
      have hdiv_nn : 0 ≤ (∑ a ∈ L.invDrive c, vars.y a) / ((L.invDrive c).card : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun d hd ↦ hnn.2.2 d (mem_invDrive.mp hd).1)
          (Nat.cast_nonneg _)
      linarith [h2 c hc hpos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb' hab hxa hxb
    rw [Finset.disjoint_left]
    intro c hca hcb
    have hc_unb : c ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c,
      notMem_blocked_of_mem_invPark0 (mem_invPark0.mpr ⟨ha, hca⟩)⟩
    have ha_inv : a ∈ L.invPark0 c := mem_invPark0.mpr ⟨ha, hca⟩
    have hb_inv : b ∈ L.invPark0 c := mem_invPark0.mpr ⟨hb', hcb⟩
    have hsum0 : (2 : ℝ) ≤ ∑ u ∈ L.invPark0 c, vars.x0 u := by
      have hp := Finset.add_le_sum (fun u hu ↦ hnn.1 u (mem_invPark0.mp hu).1)
        ha_inv hb_inv hab
      linarith
    have h90_nn : 0 ≤ ∑ u ∈ L.invPark90 c, vars.x90 u :=
      Finset.sum_nonneg fun u hu ↦ hnn.2.1 u (mem_invPark90.mp hu).1
    linarith [cell_bound c hc_unb]
  · intro a ha b hb' hab hxa hxb
    rw [Finset.disjoint_left]
    intro c hca hcb
    have hc_unb : c ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c,
      notMem_blocked_of_mem_invPark90 (mem_invPark90.mpr ⟨ha, hca⟩)⟩
    have ha_inv : a ∈ L.invPark90 c := mem_invPark90.mpr ⟨ha, hca⟩
    have hb_inv : b ∈ L.invPark90 c := mem_invPark90.mpr ⟨hb', hcb⟩
    have hsum90 : (2 : ℝ) ≤ ∑ u ∈ L.invPark90 c, vars.x90 u := by
      have hp := Finset.add_le_sum (fun u hu ↦ hnn.2.1 u (mem_invPark90.mp hu).1)
        ha_inv hb_inv hab
      linarith
    have h0_nn : 0 ≤ ∑ u ∈ L.invPark0 c, vars.x0 u :=
      Finset.sum_nonneg fun u hu ↦ hnn.1 u (mem_invPark0.mp hu).1
    linarith [cell_bound c hc_unb]
  · intro a ha b hb' hxa hxb
    rw [Finset.disjoint_left]
    intro c hca hcb
    have hc_unb : c ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c,
      notMem_blocked_of_mem_invPark0 (mem_invPark0.mpr ⟨ha, hca⟩)⟩
    have h0_ge : 1 ≤ ∑ u ∈ L.invPark0 c, vars.x0 u := by
      rw [← hxa]
      exact Finset.single_le_sum (fun u hu ↦ hnn.1 u (mem_invPark0.mp hu).1)
        (mem_invPark0.mpr ⟨ha, hca⟩)
    have h90_ge : 1 ≤ ∑ u ∈ L.invPark90 c, vars.x90 u := by
      rw [← hxb]
      exact Finset.single_le_sum (fun u hu ↦ hnn.2.1 u (mem_invPark90.mp hu).1)
        (mem_invPark90.mpr ⟨hb', hcb⟩)
    linarith [cell_bound c hc_unb]
  · intro a ha d hd hxa hyd
    rw [Finset.disjoint_left]
    intro c hca hcd
    have hc_unb : c ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c,
      notMem_blocked_of_mem_invPark0 (mem_invPark0.mpr ⟨ha, hca⟩)⟩
    have hd_inv : d ∈ L.invDrive c := mem_invDrive.mpr ⟨hd, hcd⟩
    have h0_ge : 1 ≤ ∑ u ∈ L.invPark0 c, vars.x0 u := by
      rw [← hxa]
      exact Finset.single_le_sum (fun u hu ↦ hnn.1 u (mem_invPark0.mp hu).1)
        (mem_invPark0.mpr ⟨ha, hca⟩)
    have h90_nn : 0 ≤ ∑ u ∈ L.invPark90 c, vars.x90 u :=
      Finset.sum_nonneg fun u hu ↦ hnn.2.1 u (mem_invPark90.mp hu).1
    linarith [hsp.2 c hc_unb d hd_inv]
  · intro a ha d hd hxa hyd
    rw [Finset.disjoint_left]
    intro c hca hcd
    have hc_unb : c ∈ Finset.univ \ L.blocked := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c,
      notMem_blocked_of_mem_invPark90 (mem_invPark90.mpr ⟨ha, hca⟩)⟩
    have hd_inv : d ∈ L.invDrive c := mem_invDrive.mpr ⟨hd, hcd⟩
    have h90_ge : 1 ≤ ∑ u ∈ L.invPark90 c, vars.x90 u := by
      rw [← hxa]
      exact Finset.single_le_sum (fun u hu ↦ hnn.2.1 u (mem_invPark90.mp hu).1)
        (mem_invPark90.mpr ⟨ha, hca⟩)
    have h0_nn : 0 ≤ ∑ u ∈ L.invPark0 c, vars.x0 u :=
      Finset.sum_nonneg fun u hu ↦ hnn.1 u (mem_invPark0.mp hu).1
    linarith [hsp.2 c hc_unb d hd_inv]

end Constraints

end GridLot

/-! ### 7. Concrete Section 2.3 benchmark and strict LP-tightening witness -/

section Examples

/-- The Section 2.3 benchmark parking lot (`μ = 14`, `ν = 16`, `ω = 2`, `ℓ = 3`, `δ = 4`, empty
obstructions, entrance at `(0, 5)`). -/
@[expose] def sec23Lot : GridLot 14 16 where
  parkWidth := 2
  parkLength := 3
  driveWidth := 4
  blocked := ∅
  existingDrive := ∅
  entrance := (0, 5)
  exit := (0, 5)

/-- `Papers.arxiv_2506_09961.sec23Lot` satisfies all two-way admissibility requirements. -/
theorem sec23Lot_twoWayAdmissible : sec23Lot.TwoWayAdmissible := by
  rw [GridLot.twoWayAdmissible_def]
  refine ⟨by decide, by decide, by decide, ?_, Finset.empty_subset _⟩
  rw [GridLot.mem_validDrive]
  exact ⟨⟨by decide, by decide⟩, Finset.disjoint_empty_right _⟩

/-- Exact verification of `N⁰_{6, 6} = {(4, 2), (5, 2), (6, 2), (4, 9), (5, 9), (6, 9)}` in Section
2.3 (`sec23Lot`). -/
theorem sec23Lot_park0Neighbors_six_six :
    sec23Lot.park0Neighbors (6, 6) =
      {(4, 2), (5, 2), (6, 2), (4, 9), (5, 9), (6, 9)} := by
  ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [GridLot.mem_park0Neighbors, GridLot.mem_validDrive, fitsRect_def, sec23Lot,
    Finset.disjoint_empty_right, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  simp only [Fin.ext_iff]
  norm_num
  omega

/-- Exact verification of `N⁹⁰_{6, 6} = {(2, 4), (2, 5), (2, 6), (9, 4), (9, 5), (9, 6)}` in
Section 2.3 (`sec23Lot`). -/
theorem sec23Lot_park90Neighbors_six_six :
    sec23Lot.park90Neighbors (6, 6) =
      {(2, 4), (2, 5), (2, 6), (9, 4), (9, 5), (9, 6)} := by
  ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [GridLot.mem_park90Neighbors, GridLot.mem_validDrive, fitsRect_def, sec23Lot,
    Finset.disjoint_empty_right, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  simp only [Fin.ext_iff]
  norm_num
  omega

/-- The NYC R2-resolution benchmark parameters (`μ = 14`, `ν = 16`, `ω = 1`, `ℓ = 2`, `δ = 1` for
one-way driveways, entrance `(0, 5)`, exit `(0, 7)`). -/
@[expose] def r2OneWayLot : GridLot 14 16 where
  parkWidth := 1
  parkLength := 2
  driveWidth := 1
  blocked := ∅
  existingDrive := ∅
  entrance := (0, 5)
  exit := (0, 7)

/-- `Papers.arxiv_2506_09961.r2OneWayLot` satisfies all one-way admissibility requirements. -/
theorem r2OneWayLot_oneWayAdmissible : r2OneWayLot.OneWayAdmissible := by
  rw [GridLot.oneWayAdmissible_def]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, Finset.empty_subset _⟩
  · rw [GridLot.mem_validDrive]; exact ⟨⟨by decide, by decide⟩, Finset.disjoint_empty_right _⟩
  · rw [GridLot.mem_validDrive]; exact ⟨⟨by decide, by decide⟩, Finset.disjoint_empty_right _⟩

/-- Strict LP-relaxation tightening of `(3)` over `(2)` on `sec23Lot`: there exists a fractional
`[0, 1]` assignment satisfying `(1)` and `(2)` everywhere that violates `(3)` at cell `(6, 7)`. -/
theorem exists_unitBox_singlePurposeNonzero_not_disagg :
    ∃ vars : LayoutAssignment 14 16,
      sec23Lot.UnitBoxLayout vars ∧
        sec23Lot.SinglePurposeZero vars ∧
          sec23Lot.SinglePurposeNonzero vars ∧
            ¬ sec23Lot.SinglePurposeDisagg vars := by
  let a : Fin 14 × Fin 16 := (6, 5)
  let c : Fin 14 × Fin 16 := (6, 7)
  let m : Fin 14 × Fin 16 := (6, 7)
  let vars : LayoutAssignment 14 16 :=
    { x0 := fun u ↦ if u = a then (1 / 2 : ℝ) else 0
      x90 := fun _ ↦ 0
      y := fun u ↦ if u = m then 1 else 0 }
  refine ⟨vars, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u _ ↦ ?_, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun u _ ↦ ?_⟩
    · dsimp [vars]; split_ifs <;> norm_num
    · dsimp [vars]; split_ifs <;> norm_num
  · intro u _ _
    have h90 : (∑ b ∈ sec23Lot.invPark90 u, vars.x90 b) = 0 := by simp [vars]
    rw [h90, add_zero]
    by_cases ha : a ∈ sec23Lot.invPark0 u
    · calc
        ∑ b ∈ sec23Lot.invPark0 u, vars.x0 b = vars.x0 a := by
          rw [Finset.sum_eq_single a]
          · intro b _ hba; simp [vars, hba]
          · intro h; exact absurd ha h
        _ ≤ 1 := by simp [vars]; norm_num
    · have : (∑ b ∈ sec23Lot.invPark0 u, vars.x0 b) = 0 := by
        apply Finset.sum_eq_zero; intro b hb
        simp only [vars]; split_ifs with hba
        · subst hba; exact absurd hb ha
        · rfl
      linarith
  · intro u _ hpos
    have h90 : (∑ b ∈ sec23Lot.invPark90 u, vars.x90 b) = 0 := by simp [vars]
    rw [h90, add_zero]
    have hsum_x0 : ∑ b ∈ sec23Lot.invPark0 u, vars.x0 b ≤ 1 / 2 := by
      by_cases ha : a ∈ sec23Lot.invPark0 u
      · rw [Finset.sum_eq_single a]
        · simp [vars]
        · intro b _ hba; simp [vars, hba]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro b hb
          simp only [vars]; split_ifs with hba
          · subst hba; exact absurd hb ha
          · rfl
    have hsum_y : ∑ d ∈ sec23Lot.invDrive u, vars.y d ≤ 1 := by
      by_cases hm : m ∈ sec23Lot.invDrive u
      · rw [Finset.sum_eq_single m]
        · simp [vars]
        · intro d _ hdm; simp [vars, hdm]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro d hd
          simp only [vars]; split_ifs with hdm
          · subst hdm; exact absurd hd hm
          · rfl
    by_cases hcard1 : (sec23Lot.invDrive u).card = 1
    · rw [Finset.card_eq_one] at hcard1
      obtain ⟨d, hd⟩ := hcard1
      have hdy : ∑ d' ∈ sec23Lot.invDrive u, vars.y d' = vars.y d := by
        rw [hd, Finset.sum_singleton]
      have hcard_one : ((sec23Lot.invDrive u).card : ℝ) = 1 := by rw [hd]; simp
      rw [hcard_one, div_one, hdy]
      have : vars.y d = 0 ∨ vars.y d = 1 := by dsimp [vars]; split_ifs <;> simp
      rcases this with hy0 | hy1
      · linarith
      · have hdm : d = m := by
          dsimp [vars] at hy1
          split_ifs at hy1 with h
          · exact h
          · norm_num at hy1
        subst hdm
        have hda : a ∉ sec23Lot.invPark0 u := by
          intro ha
          have ha_mem := (GridLot.mem_invPark0.mp ha).2
          have hm_mem := (GridLot.mem_invDrive.mp (by rw [hd]; exact Finset.mem_singleton_self m)).2
          rw [GridLot.mem_park0Cells] at ha_mem
          rw [GridLot.mem_driveCells] at hm_mem
          have hm'_inv : ((6, 6) : Fin 14 × Fin 16) ∈ sec23Lot.invDrive u := by
            rw [GridLot.mem_invDrive]
            refine ⟨?_, ?_⟩
            · rw [GridLot.mem_validDrive]
              exact ⟨⟨by decide, by decide⟩, Finset.disjoint_empty_right _⟩
            · rw [GridLot.mem_driveCells]; dsimp [sec23Lot, a, m] at *; omega
          have heq := Finset.mem_singleton.mp (hd ▸ hm'_inv)
          have : (6 : ℕ) = 7 := congrArg (fun p : Fin 14 × Fin 16 ↦ (p.2 : ℕ)) heq
          omega
        have hx0z : ∑ b ∈ sec23Lot.invPark0 u, vars.x0 b = 0 := by
          apply Finset.sum_eq_zero; intro b hb
          simp only [vars]; split_ifs with hba
          · subst hba; exact absurd hb hda
          · rfl
        linarith
    · have hge2 : (2 : ℝ) ≤ (sec23Lot.invDrive u).card := by
        have : 2 ≤ (sec23Lot.invDrive u).card := by omega
        exact_mod_cast this
      have hcard_pos : (0 : ℝ) < (sec23Lot.invDrive u).card := by linarith
      have hdiv_le : (∑ d ∈ sec23Lot.invDrive u, vars.y d) / ((sec23Lot.invDrive u).card : ℝ) ≤
          1 / 2 := by
        rw [div_le_iff₀ hcard_pos]
        linarith
      linarith
  · intro hdis
    have hc_unb : c ∈ Finset.univ \ sec23Lot.blocked := by simp [sec23Lot]
    have hm_inv : m ∈ sec23Lot.invDrive c := by
      rw [GridLot.mem_invDrive]
      refine ⟨?_, ?_⟩
      · rw [GridLot.mem_validDrive]
        exact ⟨⟨by decide, by decide⟩, Finset.disjoint_empty_right _⟩
      · rw [GridLot.mem_driveCells]; simp [c, m, sec23Lot]
    have ha_inv : a ∈ sec23Lot.invPark0 c := by
      rw [GridLot.mem_invPark0]
      refine ⟨?_, ?_⟩
      · rw [GridLot.mem_validPark0]
        exact ⟨⟨by decide, by decide⟩, Finset.disjoint_empty_right _⟩
      · rw [GridLot.mem_park0Cells]; simp [c, a, sec23Lot]
    have hbd := hdis c hc_unb m hm_inv
    have hx_le : (1 / 2 : ℝ) ≤ ∑ b ∈ sec23Lot.invPark0 c, vars.x0 b := by
      calc
        (1 / 2 : ℝ) = vars.x0 a := by simp [vars]
        _ ≤ ∑ b ∈ sec23Lot.invPark0 c, vars.x0 b := by
          refine Finset.single_le_sum (fun b _ ↦ ?_) ha_inv
          dsimp [vars]; split_ifs <;> norm_num
    have hy_m : vars.y m = 1 := by simp [vars]
    have h90_nn : 0 ≤ ∑ b ∈ sec23Lot.invPark90 c, vars.x90 b := by simp [vars]
    linarith

end Examples

end Papers.arxiv_2506_09961
