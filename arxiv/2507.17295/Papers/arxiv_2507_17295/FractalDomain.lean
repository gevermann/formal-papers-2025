module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Planar Lattice Domains, Boundary/Bulk Decomposition, and Vicsek Cross Fractals

This module formalizes finite planar lattice subsets $S \subset \mathbb{Z}^2$, their 4-neighbor
cardinal boundary/interior partition (`edgeSites S`, `bulkSites S`), their 8-neighbor Moore
boundary/interior partition (`mooreEdgeSites S`, `mooreBulkSites S`), rectangular lattice domains
`rectLattice Lx Ly`, and generation-$g$ Vicsek cross fractals `vicsekFractal g`, together with
exact closed-form site counts under standard Lean axioms.

## Main declarations

- Four-neighbor cardinal boundary/interior: `edgeSites`, `bulkSites`,
  `disjoint_edgeSites_bulkSites`, `edgeSites_union_bulkSites`, `card_edgeSites_add_card_bulkSites`.
- Eight-neighbor Moore boundary/interior: `mooreEdgeSites`, `mooreBulkSites`,
  `edgeSites_subset_mooreEdgeSites`, `mooreBulkSites_subset_bulkSites`,
  `disjoint_mooreEdgeSites_mooreBulkSites`, `mooreEdgeSites_union_mooreBulkSites`,
  `card_mooreEdgeSites_add_card_mooreBulkSites`.
- Rectangular lattices: `rectLattice`, `mem_rectLattice_iff`, `card_rectLattice`,
  `card_bulkSites_rectLattice`, `card_edgeSites_rectLattice`,
  `mooreEdgeSites_rectLattice_eq_edgeSites`, `mooreBulkSites_rectLattice_eq_bulkSites`.
- Vicsek cross fractals: `vicsekOffsets`, `vicsekBoxLen`, `vicsekFractal`,
  `vicsekFractal_subset_rect`, `card_vicsekFractal`, `card_edgeSites_vicsekFractal`,
  `card_bulkSites_vicsekFractal`, `card_mooreEdgeSites_vicsekFractal_zero`,
  `card_mooreBulkSites_vicsekFractal_zero`, `card_mooreEdgeSites_vicsekFractal`,
  `card_mooreBulkSites_vicsekFractal`.

## Source correspondence

* `arxiv_v3.tex`:
  * Eq. (2) (lines 185–190) & Fig. 2: 4-neighbor cardinal boundary (`edgeSites`) vs. bulk
    (`bulkSites`) decomposition on rectangular lattices (`rectLattice`), which agrees with the
    8-neighbor Moore decomposition (`mooreEdgeSites_rectLattice_eq_edgeSites`).
  * Fig. 5 & Fig. S8 (Supp. Mat. Section S11, lines 2012–2030, `fractal_2nd_snapshot_*.png`):
    generation-$g$ Vicsek cross fractal total site count $A = 16 \cdot 5^g$; 4-neighbor cardinal
    counts give $40$ edge and $40$ bulk sites at $g = 1$ ($36 \cdot 5^{g-1} + 4$ and
    $44 \cdot 5^{g-1} - 4$ for $g \ge 1$), whereas the gray-starred 8-neighbor Moore boundary
    includes the four inner concave corners and gives $44$ edge and $36$ bulk sites at $g = 1$
    ($40 \cdot 5^{g-1} + 4$ and $40 \cdot 5^{g-1} - 4$ for $g \ge 1$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

section LatticeDomains

/-- Four-neighbor cardinal boundary sites of a finite planar lattice subset
$S \subset \mathbb{Z}^2$: sites $(x, y) \in S$ lacking at least one of the four cardinal nearest
neighbors $(x \pm 1, y), (x, y \pm 1)$ in $S$. On `vicsekFractal 1` this yields $40$ boundary
sites (compare the 8-neighbor Moore boundary `mooreEdgeSites`). -/
def edgeSites (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.filter fun r ↦
    (r.1 + 1, r.2) ∉ S ∨ (r.1 - 1, r.2) ∉ S ∨ (r.1, r.2 + 1) ∉ S ∨ (r.1, r.2 - 1) ∉ S

/-- Definitional expansion of `edgeSites`. -/
theorem edgeSites_def (S : Finset (ℤ × ℤ)) :
    edgeSites S = S.filter fun r ↦
      (r.1 + 1, r.2) ∉ S ∨ (r.1 - 1, r.2) ∉ S ∨ (r.1, r.2 + 1) ∉ S ∨ (r.1, r.2 - 1) ∉ S := by
  rfl

/-- Membership characterization for `edgeSites`. -/
@[simp, grind =]
theorem mem_edgeSites_iff {S : Finset (ℤ × ℤ)} {r : ℤ × ℤ} :
    r ∈ edgeSites S ↔
      r ∈ S ∧
        ((r.1 + 1, r.2) ∉ S ∨ (r.1 - 1, r.2) ∉ S ∨ (r.1, r.2 + 1) ∉ S ∨ (r.1, r.2 - 1) ∉ S) :=
  Finset.mem_filter

/-- Every 4-neighbor cardinal boundary site of $S$ belongs to $S$. -/
theorem edgeSites_subset (S : Finset (ℤ × ℤ)) : edgeSites S ⊆ S :=
  Finset.filter_subset _ _

/-- Four-neighbor cardinal interior (bulk) sites of a finite planar lattice subset
$S \subset \mathbb{Z}^2$, defined as the complement `S \ edgeSites S`. On `vicsekFractal 1` this
yields $40$ bulk sites (compare the 8-neighbor Moore interior `mooreBulkSites`). -/
def bulkSites (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S \ edgeSites S

/-- Definitional expansion of `bulkSites`. -/
theorem bulkSites_def (S : Finset (ℤ × ℤ)) : bulkSites S = S \ edgeSites S := by
  rfl

/-- Membership characterization for `bulkSites`: a site belongs to `bulkSites S` if and only if
it and all four cardinal nearest neighbors belong to $S$. -/
@[simp, grind =]
theorem mem_bulkSites_iff {S : Finset (ℤ × ℤ)} {r : ℤ × ℤ} :
    r ∈ bulkSites S ↔
      r ∈ S ∧
        (r.1 + 1, r.2) ∈ S ∧ (r.1 - 1, r.2) ∈ S ∧ (r.1, r.2 + 1) ∈ S ∧ (r.1, r.2 - 1) ∈ S := by
  rw [bulkSites_def, Finset.mem_sdiff, mem_edgeSites_iff]
  tauto

/-- Every 4-neighbor cardinal bulk site of $S$ belongs to $S$. -/
theorem bulkSites_subset (S : Finset (ℤ × ℤ)) : bulkSites S ⊆ S :=
  Finset.sdiff_subset

/-- The 4-neighbor boundary and bulk subsets of $S$ are disjoint. -/
theorem disjoint_edgeSites_bulkSites (S : Finset (ℤ × ℤ)) :
    Disjoint (edgeSites S) (bulkSites S) :=
  disjoint_sdiff_self_right

/-- The 4-neighbor boundary and bulk subsets partition $S$. -/
theorem edgeSites_union_bulkSites (S : Finset (ℤ × ℤ)) :
    edgeSites S ∪ bulkSites S = S :=
  Finset.union_sdiff_of_subset (edgeSites_subset S)

/-- Sum of 4-neighbor boundary and bulk site counts equals the total site count of $S$. -/
theorem card_edgeSites_add_card_bulkSites (S : Finset (ℤ × ℤ)) :
    (edgeSites S).card + (bulkSites S).card = S.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_edgeSites_bulkSites S), edgeSites_union_bulkSites]

/-- Eight-neighbor (Moore) boundary sites of a finite planar lattice subset
$S \subset \mathbb{Z}^2$: sites $(x, y) \in S$ lacking at least one of the four cardinal
neighbors $(x \pm 1, y), (x, y \pm 1)$ or four diagonal neighbors $(x \pm 1, y \pm 1)$ in $S$.
Matches the gray-starred boundary sites in Fig. 5(b1) and Fig. S8 (`fractal_2nd_snapshot_*.png`),
giving $44$ boundary sites on `vicsekFractal 1`. -/
def mooreEdgeSites (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.filter fun r ↦
    (r.1 + 1, r.2) ∉ S ∨ (r.1 - 1, r.2) ∉ S ∨ (r.1, r.2 + 1) ∉ S ∨
      (r.1, r.2 - 1) ∉ S ∨ (r.1 + 1, r.2 + 1) ∉ S ∨ (r.1 + 1, r.2 - 1) ∉ S ∨
      (r.1 - 1, r.2 + 1) ∉ S ∨ (r.1 - 1, r.2 - 1) ∉ S

/-- Definitional expansion of `mooreEdgeSites`. -/
theorem mooreEdgeSites_def (S : Finset (ℤ × ℤ)) :
    mooreEdgeSites S = S.filter fun r ↦
      (r.1 + 1, r.2) ∉ S ∨ (r.1 - 1, r.2) ∉ S ∨ (r.1, r.2 + 1) ∉ S ∨
        (r.1, r.2 - 1) ∉ S ∨ (r.1 + 1, r.2 + 1) ∉ S ∨ (r.1 + 1, r.2 - 1) ∉ S ∨
        (r.1 - 1, r.2 + 1) ∉ S ∨ (r.1 - 1, r.2 - 1) ∉ S := by
  rfl

/-- Membership characterization for `mooreEdgeSites`. -/
@[simp, grind =]
theorem mem_mooreEdgeSites_iff {S : Finset (ℤ × ℤ)} {r : ℤ × ℤ} :
    r ∈ mooreEdgeSites S ↔
      r ∈ S ∧
        ((r.1 + 1, r.2) ∉ S ∨ (r.1 - 1, r.2) ∉ S ∨ (r.1, r.2 + 1) ∉ S ∨
          (r.1, r.2 - 1) ∉ S ∨ (r.1 + 1, r.2 + 1) ∉ S ∨ (r.1 + 1, r.2 - 1) ∉ S ∨
          (r.1 - 1, r.2 + 1) ∉ S ∨ (r.1 - 1, r.2 - 1) ∉ S) :=
  Finset.mem_filter

/-- Every 8-neighbor Moore boundary site of $S$ belongs to $S$. -/
theorem mooreEdgeSites_subset (S : Finset (ℤ × ℤ)) : mooreEdgeSites S ⊆ S :=
  Finset.filter_subset _ _

/-- Every 4-neighbor cardinal boundary site of $S$ is an 8-neighbor Moore boundary site of $S$. -/
theorem edgeSites_subset_mooreEdgeSites (S : Finset (ℤ × ℤ)) :
    edgeSites S ⊆ mooreEdgeSites S := by
  intro r hr
  rw [mem_edgeSites_iff] at hr
  rw [mem_mooreEdgeSites_iff]
  exact ⟨hr.1, by tauto⟩

/-- Eight-neighbor (Moore) interior (bulk) sites of a finite planar lattice subset
$S \subset \mathbb{Z}^2$, defined as the complement `S \ mooreEdgeSites S`. On `vicsekFractal 1`
this yields $36$ bulk sites. -/
def mooreBulkSites (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S \ mooreEdgeSites S

/-- Definitional expansion of `mooreBulkSites`. -/
theorem mooreBulkSites_def (S : Finset (ℤ × ℤ)) :
    mooreBulkSites S = S \ mooreEdgeSites S := by
  rfl

/-- Membership characterization for `mooreBulkSites`: a site belongs to `mooreBulkSites S` if and
only if it and all eight Moore neighbors belong to $S$. -/
@[simp, grind =]
theorem mem_mooreBulkSites_iff {S : Finset (ℤ × ℤ)} {r : ℤ × ℤ} :
    r ∈ mooreBulkSites S ↔
      r ∈ S ∧
        (r.1 + 1, r.2) ∈ S ∧ (r.1 - 1, r.2) ∈ S ∧ (r.1, r.2 + 1) ∈ S ∧
          (r.1, r.2 - 1) ∈ S ∧ (r.1 + 1, r.2 + 1) ∈ S ∧ (r.1 + 1, r.2 - 1) ∈ S ∧
          (r.1 - 1, r.2 + 1) ∈ S ∧ (r.1 - 1, r.2 - 1) ∈ S := by
  rw [mooreBulkSites_def, Finset.mem_sdiff, mem_mooreEdgeSites_iff]
  tauto

/-- Every 8-neighbor Moore bulk site of $S$ belongs to $S$. -/
theorem mooreBulkSites_subset (S : Finset (ℤ × ℤ)) : mooreBulkSites S ⊆ S :=
  Finset.sdiff_subset

/-- Every 8-neighbor Moore bulk site of $S$ is a 4-neighbor cardinal bulk site of $S$. -/
theorem mooreBulkSites_subset_bulkSites (S : Finset (ℤ × ℤ)) :
    mooreBulkSites S ⊆ bulkSites S := by
  intro r hr
  rw [mem_mooreBulkSites_iff] at hr
  rw [mem_bulkSites_iff]
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩

/-- The 8-neighbor Moore boundary and Moore bulk subsets of $S$ are disjoint. -/
theorem disjoint_mooreEdgeSites_mooreBulkSites (S : Finset (ℤ × ℤ)) :
    Disjoint (mooreEdgeSites S) (mooreBulkSites S) :=
  disjoint_sdiff_self_right

/-- The 8-neighbor Moore boundary and Moore bulk subsets partition $S$. -/
theorem mooreEdgeSites_union_mooreBulkSites (S : Finset (ℤ × ℤ)) :
    mooreEdgeSites S ∪ mooreBulkSites S = S :=
  Finset.union_sdiff_of_subset (mooreEdgeSites_subset S)

/-- Sum of 8-neighbor Moore boundary and Moore bulk site counts equals the total site count of
$S$. -/
theorem card_mooreEdgeSites_add_card_mooreBulkSites (S : Finset (ℤ × ℤ)) :
    (mooreEdgeSites S).card + (mooreBulkSites S).card = S.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_mooreEdgeSites_mooreBulkSites S),
    mooreEdgeSites_union_mooreBulkSites]

/-- Rectangular $L_x \times L_y$ integer lattice domain
$\{0, \dots, L_x - 1\} \times \{0, \dots, L_y - 1\} \subset \mathbb{Z}^2$. -/
def rectLattice (Lx Ly : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range Lx ×ˢ Finset.range Ly).image fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))

/-- Definitional expansion of `rectLattice`. -/
theorem rectLattice_def (Lx Ly : ℕ) :
    rectLattice Lx Ly =
      (Finset.range Lx ×ˢ Finset.range Ly).image fun p ↦ ((p.1 : ℤ), (p.2 : ℤ)) := by
  rfl

/-- Membership characterization for `rectLattice Lx Ly`. -/
@[simp, grind =]
theorem mem_rectLattice_iff {Lx Ly : ℕ} {r : ℤ × ℤ} :
    r ∈ rectLattice Lx Ly ↔ 0 ≤ r.1 ∧ r.1 < Lx ∧ 0 ≤ r.2 ∧ r.2 < Ly := by
  rw [rectLattice_def, Finset.mem_image]
  refine ⟨fun ⟨p, hp, hpr⟩ ↦ ?_, fun ⟨hx0, hxL, hy0, hyL⟩ ↦ ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [← hpr]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hp.1, Int.natCast_nonneg _, Int.ofNat_lt.mpr hp.2⟩
  · refine ⟨(r.1.toNat, r.2.toNat), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · ext <;> dsimp <;> rw [Int.toNat_of_nonneg (by omega)]

/-- Total number of sites in `rectLattice Lx Ly` is $L_x L_y$. -/
theorem card_rectLattice (Lx Ly : ℕ) : (rectLattice Lx Ly).card = Lx * Ly := by
  rw [rectLattice_def, Finset.card_image_of_injective, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro p q h
  ext <;> simp only [Prod.mk.injEq, Nat.cast_inj] at h <;> tauto

private lemma bulkSites_rectLattice_eq {Lx Ly : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    bulkSites (rectLattice Lx Ly) =
      (Finset.range (Lx - 2) ×ˢ Finset.range (Ly - 2)).image
        fun p ↦ ((p.1 + 1 : ℤ), (p.2 + 1 : ℤ)) := by
  ext r
  rw [mem_bulkSites_iff, Finset.mem_image]
  simp only [mem_rectLattice_iff, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ ⟨((r.1 - 1).toNat, (r.2 - 1).toNat), ⟨by omega, by omega⟩, ?_⟩,
    fun ⟨p, hp, hpr⟩ ↦ ?_⟩
  · ext <;> dsimp <;> rw [Int.toNat_of_nonneg (by omega)] <;> ring
  · rw [← hpr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- Number of 4-neighbor bulk sites in `rectLattice Lx Ly` for $2 \le L_x$ and $2 \le L_y$ is
$(L_x - 2)(L_y - 2)$. -/
theorem card_bulkSites_rectLattice {Lx Ly : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    (bulkSites (rectLattice Lx Ly)).card = (Lx - 2) * (Ly - 2) := by
  rw [bulkSites_rectLattice_eq hLx hLy, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range]
  intro p q h
  ext <;> simp only [Prod.mk.injEq] at h <;> omega

/-- Number of 4-neighbor boundary sites in `rectLattice Lx Ly` for $2 \le L_x$ and $2 \le L_y$ is
$2 L_x + 2 L_y - 4$. -/
theorem card_edgeSites_rectLattice {Lx Ly : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    (edgeSites (rectLattice Lx Ly)).card = 2 * Lx + 2 * Ly - 4 := by
  have hsum := card_edgeSites_add_card_bulkSites (rectLattice Lx Ly)
  rw [card_rectLattice, card_bulkSites_rectLattice hLx hLy] at hsum
  zify [hLx, hLy, show 4 ≤ 2 * Lx + 2 * Ly by omega] at hsum ⊢
  linarith

/-- On any rectangular lattice `rectLattice Lx Ly`, the 8-neighbor Moore boundary coincides with
the 4-neighbor cardinal boundary. -/
theorem mooreEdgeSites_rectLattice_eq_edgeSites (Lx Ly : ℕ) :
    mooreEdgeSites (rectLattice Lx Ly) = edgeSites (rectLattice Lx Ly) := by
  apply Finset.Subset.antisymm _ (edgeSites_subset_mooreEdgeSites _)
  intro r hr
  rw [mem_mooreEdgeSites_iff] at hr
  rw [mem_edgeSites_iff]
  refine ⟨hr.1, ?_⟩
  by_contra! hall
  rcases hall with ⟨h1, h2, h3, h4⟩
  rw [mem_rectLattice_iff] at h1 h2 h3 h4
  have hd1 : (r.1 + 1, r.2 + 1) ∈ rectLattice Lx Ly :=
    mem_rectLattice_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hd2 : (r.1 + 1, r.2 - 1) ∈ rectLattice Lx Ly :=
    mem_rectLattice_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hd3 : (r.1 - 1, r.2 + 1) ∈ rectLattice Lx Ly :=
    mem_rectLattice_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hd4 : (r.1 - 1, r.2 - 1) ∈ rectLattice Lx Ly :=
    mem_rectLattice_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  rcases hr.2 with h | h | h | h | h | h | h | h
  · exact h (mem_rectLattice_iff.mpr h1)
  · exact h (mem_rectLattice_iff.mpr h2)
  · exact h (mem_rectLattice_iff.mpr h3)
  · exact h (mem_rectLattice_iff.mpr h4)
  · exact h hd1
  · exact h hd2
  · exact h hd3
  · exact h hd4

/-- On any rectangular lattice `rectLattice Lx Ly`, the 8-neighbor Moore interior coincides with
the 4-neighbor cardinal interior. -/
theorem mooreBulkSites_rectLattice_eq_bulkSites (Lx Ly : ℕ) :
    mooreBulkSites (rectLattice Lx Ly) = bulkSites (rectLattice Lx Ly) := by
  rw [mooreBulkSites_def, bulkSites_def, mooreEdgeSites_rectLattice_eq_edgeSites]

/-- Five dimensionless block offsets $(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)$ forming the cross
generator of the Vicsek fractal. -/
def vicsekOffsets : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)}

/-- Definitional expansion of `vicsekOffsets`. -/
theorem vicsekOffsets_def :
    vicsekOffsets = {(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)} := by
  rfl

private lemma mem_vicsekOffsets_iff {b : ℤ × ℤ} :
    b ∈ vicsekOffsets ↔
      b = (1, 0) ∨ b = (0, 1) ∨ b = (1, 1) ∨ b = (2, 1) ∨ b = (1, 2) := by
  simp [vicsekOffsets]

/-- Side length $4 \cdot 3^g$ of the bounding square of the generation-$g$ Vicsek cross
fractal. -/
def vicsekBoxLen (g : ℕ) : ℤ := 4 * (3 : ℤ) ^ g

/-- Definitional expansion of `vicsekBoxLen`. -/
theorem vicsekBoxLen_def (g : ℕ) : vicsekBoxLen g = 4 * (3 : ℤ) ^ g := by
  rfl

private def vicsekTipStart (g : ℕ) : ℤ := 2 * (3 : ℤ) ^ g - 2

/-- Generation-$g$ Vicsek cross fractal lattice domain in $\mathbb{Z}^2$, starting from the
$4 \times 4$ base square at $g = 0$ and recursively assembling five translated copies of
generation $g$ at block offsets $(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)$ scaled by
$4 \cdot 3^g$. -/
def vicsekFractal : ℕ → Finset (ℤ × ℤ)
  | 0 => rectLattice 4 4
  | g + 1 =>
    vicsekOffsets.biUnion fun b ↦
      (vicsekFractal g).image fun r ↦
        (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g)

/-- Base generation $g = 0$ of `vicsekFractal` equals the $4 \times 4$ square `rectLattice 4 4`. -/
@[simp]
theorem vicsekFractal_zero : vicsekFractal 0 = rectLattice 4 4 := by
  rfl

/-- Recursive step of `vicsekFractal (g + 1)` as the disjoint union of five translated copies of
`vicsekFractal g`. -/
theorem vicsekFractal_succ (g : ℕ) :
    vicsekFractal (g + 1) =
      vicsekOffsets.biUnion fun b ↦
        (vicsekFractal g).image fun r ↦
          (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g) := by
  rfl

private lemma vicsekBoxLen_succ (g : ℕ) : vicsekBoxLen (g + 1) = 3 * vicsekBoxLen g := by
  dsimp [vicsekBoxLen]; ring

private lemma vicsekTipStart_succ (g : ℕ) :
    vicsekTipStart (g + 1) = vicsekBoxLen g + vicsekTipStart g := by
  dsimp [vicsekTipStart, vicsekBoxLen]; ring

private lemma four_le_vicsekBoxLen (g : ℕ) : 4 ≤ vicsekBoxLen g := by
  have h : (1 : ℤ) ≤ (3 : ℤ) ^ g := one_le_pow₀ (by omega)
  dsimp [vicsekBoxLen]; omega

private lemma four_le_vicsekTipStart {g : ℕ} (hg : 1 ≤ g) : 4 ≤ vicsekTipStart g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by omega)
  have hpow : (3 : ℤ) ^ (1 + k) = 3 * (3 : ℤ) ^ k := by ring
  dsimp [vicsekTipStart]; omega

private lemma vicsekTipStart_add_four_lt_vicsekBoxLen {g : ℕ} (hg : 1 ≤ g) :
    vicsekTipStart g + 4 < vicsekBoxLen g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by omega)
  have hpow : (3 : ℤ) ^ (1 + k) = 3 * (3 : ℤ) ^ k := by ring
  dsimp [vicsekTipStart, vicsekBoxLen]; omega

/-- Generation-$g$ Vicsek cross fractal sits inside the $(4 \cdot 3^g) \times (4 \cdot 3^g)$
rectangular lattice. -/
theorem vicsekFractal_subset_rect (g : ℕ) :
    vicsekFractal g ⊆ rectLattice (4 * 3 ^ g) (4 * 3 ^ g) := by
  induction g with
  | zero => intro r hr; simpa [vicsekFractal] using hr
  | succ g ih =>
    intro r hr
    simp only [vicsekFractal, Finset.mem_biUnion, Finset.mem_image, vicsekBoxLen] at hr
    obtain ⟨b, hb, r₀, hr₀, rfl⟩ := hr
    have hsub := mem_rectLattice_iff.mp (ih hr₀)
    rw [mem_rectLattice_iff]
    have hpow : (3 : ℤ) ^ (g + 1) = 3 * (3 : ℤ) ^ g := by ring
    rcases mem_vicsekOffsets_iff.mp hb with rfl | rfl | rfl | rfl | rfl <;>
      push_cast at hsub ⊢ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma mem_vicsekFractal_bounds {g : ℕ} {r : ℤ × ℤ} (hr : r ∈ vicsekFractal g) :
    0 ≤ r.1 ∧ r.1 < vicsekBoxLen g ∧ 0 ≤ r.2 ∧ r.2 < vicsekBoxLen g := by
  have h := mem_rectLattice_iff.mp (vicsekFractal_subset_rect g hr)
  dsimp [vicsekBoxLen]
  push_cast at h
  exact h

private lemma shift_injOn_vicsek (dx dy : ℤ) :
    Function.Injective (fun r : ℤ × ℤ ↦ (r.1 + dx, r.2 + dy)) := by
  intro r₁ r₂ h
  ext <;> simp only [Prod.mk.injEq] at h <;> omega

private lemma vicsek_shift_disjoint (S : Finset (ℤ × ℤ)) {g : ℕ} (hS : S ⊆ vicsekFractal g) :
    (vicsekOffsets : Set (ℤ × ℤ)).PairwiseDisjoint
      (fun b ↦ S.image fun r ↦ (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g)) := by
  intro b₁ hb₁ b₂ hb₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_image] at hp₁ hp₂
  obtain ⟨r₁, hr₁, rfl⟩ := hp₁
  obtain ⟨r₂, hr₂, hp₂⟩ := hp₂
  have hbnd₁ := mem_vicsekFractal_bounds (hS hr₁)
  have hbnd₂ := mem_vicsekFractal_bounds (hS hr₂)
  rcases mem_vicsekOffsets_iff.mp hb₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_vicsekOffsets_iff.mp hb₂ with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq, zero_mul, one_mul, add_zero] at hp₂ <;>
    first | exact absurd rfl hne | omega

/-- Total number of sites in the generation-$g$ Vicsek cross fractal is $16 \cdot 5^g$. -/
theorem card_vicsekFractal (g : ℕ) : (vicsekFractal g).card = 16 * 5 ^ g := by
  induction g with
  | zero => simpa [vicsekFractal] using card_rectLattice 4 4
  | succ g ih =>
    change (vicsekOffsets.biUnion _).card = 16 * 5 ^ (g + 1)
    rw [Finset.card_biUnion (vicsek_shift_disjoint _ (Finset.Subset.refl _))]
    have hcard : ∀ b : ℤ × ℤ,
        ((vicsekFractal g).image fun r ↦
          (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g)).card =
          (vicsekFractal g).card :=
      fun b ↦ Finset.card_image_of_injective _ (shift_injOn_vicsek _ _)
    simp_rw [hcard, Finset.sum_const, nsmul_eq_mul, ih]
    have hoff : vicsekOffsets.card = 5 := by decide
    rw [hoff]
    ring

private lemma mem_vicsekFractal_succ_iff {g : ℕ} {p : ℤ × ℤ} :
    p ∈ vicsekFractal (g + 1) ↔
      ∃ b ∈ vicsekOffsets,
        (p.1 - b.1 * vicsekBoxLen g, p.2 - b.2 * vicsekBoxLen g) ∈ vicsekFractal g := by
  simp only [vicsekFractal, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨fun ⟨b, hb, r, hr, hpr⟩ ↦ ⟨b, hb, ?_⟩, fun ⟨b, hb, hr⟩ ↦ ⟨b, hb, _, hr, ?_⟩⟩
  · have hsub : (p.1 - b.1 * vicsekBoxLen g, p.2 - b.2 * vicsekBoxLen g) = r := by
      ext <;> simp only [← hpr] <;> ring
    rwa [hsub]
  · ext <;> simp

private lemma mem_vicsekFractal_succ_cross_bounds {g : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ vicsekFractal (g + 1)) :
    (vicsekBoxLen g ≤ p.1 ∧ p.1 < 2 * vicsekBoxLen g ∧ 0 ≤ p.2 ∧ p.2 < 3 * vicsekBoxLen g) ∨
      (0 ≤ p.1 ∧ p.1 < 3 * vicsekBoxLen g ∧ vicsekBoxLen g ≤ p.2 ∧ p.2 < 2 * vicsekBoxLen g) := by
  rw [mem_vicsekFractal_succ_iff] at hp
  obtain ⟨b, hb, hr⟩ := hp
  have hbnd := mem_vicsekFractal_bounds hr
  rcases mem_vicsekOffsets_iff.mp hb with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mem_vicsekFractal_succ_shift {g : ℕ} (b : ℤ × ℤ) (hb : b ∈ vicsekOffsets)
    (x y : ℤ) {px py : ℤ} (hpx : px = x + b.1 * vicsekBoxLen g)
    (hpy : py = y + b.2 * vicsekBoxLen g) (hr : (x, y) ∈ vicsekFractal g) :
    (px, py) ∈ vicsekFractal (g + 1) := by
  have h : (px, py) = (x + b.1 * vicsekBoxLen g, y + b.2 * vicsekBoxLen g) := Prod.ext hpx hpy
  rw [h, mem_vicsekFractal_succ_iff]
  exact ⟨b, hb, by convert hr using 2 <;> ring⟩

private lemma mem_vicsekFractal_succ_of_box {g : ℕ} {b p : ℤ × ℤ} (hb : b ∈ vicsekOffsets)
    (hx₁ : b.1 * vicsekBoxLen g ≤ p.1) (hx₂ : p.1 < (b.1 + 1) * vicsekBoxLen g)
    (hy₁ : b.2 * vicsekBoxLen g ≤ p.2) (hy₂ : p.2 < (b.2 + 1) * vicsekBoxLen g) :
    p ∈ vicsekFractal (g + 1) ↔
      (p.1 - b.1 * vicsekBoxLen g, p.2 - b.2 * vicsekBoxLen g) ∈ vicsekFractal g := by
  rw [mem_vicsekFractal_succ_iff]
  refine ⟨fun ⟨b', hb', hr'⟩ ↦ ?_, fun h ↦ ⟨b, hb, h⟩⟩
  have hbnd := mem_vicsekFractal_bounds hr'
  have hL : 0 < vicsekBoxLen g := by have := four_le_vicsekBoxLen g; omega
  have hbx : b'.1 = b.1 := by nlinarith
  have hby : b'.2 = b.2 := by nlinarith
  have hbeq : b' = b := Prod.ext hbx hby
  rwa [hbeq] at hr'

private lemma mem_vicsekFractal_of_shift_in_box {g : ℕ} {b : ℤ × ℤ} (hb : b ∈ vicsekOffsets)
    {x y : ℤ} (hx0 : 0 ≤ x) (hxL : x < vicsekBoxLen g)
    (hy0 : 0 ≤ y) (hyL : y < vicsekBoxLen g)
    (hmem : (x + b.1 * vicsekBoxLen g, y + b.2 * vicsekBoxLen g) ∈ vicsekFractal (g + 1)) :
    (x, y) ∈ vicsekFractal g := by
  have hb1 : (b.1 + 1) * vicsekBoxLen g = b.1 * vicsekBoxLen g + vicsekBoxLen g := by ring
  have hb2 : (b.2 + 1) * vicsekBoxLen g = b.2 * vicsekBoxLen g + vicsekBoxLen g := by ring
  have h := (mem_vicsekFractal_succ_of_box hb (by omega) (by omega) (by omega) (by omega)).mp hmem
  convert h using 2 <;> ring

private def VicsekTipSpec (g : ℕ) : Prop :=
  (∀ x y : ℤ, vicsekTipStart g ≤ x → x < vicsekTipStart g + 4 → 0 ≤ y → y < 4 →
    (x, y) ∈ vicsekFractal g) ∧
  (∀ x : ℤ, (x, 0) ∈ vicsekFractal g ↔ vicsekTipStart g ≤ x ∧ x < vicsekTipStart g + 4) ∧
  (∀ x y : ℤ, vicsekTipStart g ≤ x → x < vicsekTipStart g + 4 →
    vicsekBoxLen g - 4 ≤ y → y < vicsekBoxLen g → (x, y) ∈ vicsekFractal g) ∧
  (∀ x : ℤ, (x, vicsekBoxLen g - 1) ∈ vicsekFractal g ↔
    vicsekTipStart g ≤ x ∧ x < vicsekTipStart g + 4) ∧
  (∀ x y : ℤ, 0 ≤ x → x < 4 → vicsekTipStart g ≤ y → y < vicsekTipStart g + 4 →
    (x, y) ∈ vicsekFractal g) ∧
  (∀ y : ℤ, (0, y) ∈ vicsekFractal g ↔ vicsekTipStart g ≤ y ∧ y < vicsekTipStart g + 4) ∧
  (∀ x y : ℤ, vicsekBoxLen g - 4 ≤ x → x < vicsekBoxLen g →
    vicsekTipStart g ≤ y → y < vicsekTipStart g + 4 → (x, y) ∈ vicsekFractal g) ∧
  (∀ y : ℤ, (vicsekBoxLen g - 1, y) ∈ vicsekFractal g ↔
    vicsekTipStart g ≤ y ∧ y < vicsekTipStart g + 4)

private lemma vicsekTipSpec_holds (g : ℕ) : VicsekTipSpec g := by
  induction g with
  | zero =>
    simp only [VicsekTipSpec, vicsekFractal, mem_rectLattice_iff, vicsekTipStart, vicsekBoxLen]
    refine ⟨fun x y _ _ _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩, fun x ↦ by omega,
      fun x y _ _ _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩, fun x ↦ by omega,
      fun x y _ _ _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩, fun y ↦ by omega,
      fun x y _ _ _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩, fun y ↦ by omega⟩
  | succ g ih =>
    rcases ih with ⟨hBSq, hBEdge, hTSq, hTEdge, hLSq, hLEdge, hRSq, hREdge⟩
    have hL4 := four_le_vicsekBoxLen g
    have hc0 : 0 ≤ vicsekTipStart g := by
      have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ g := one_le_pow₀ (by omega)
      dsimp [vicsekTipStart]; omega
    have hcL : vicsekTipStart g + 4 ≤ vicsekBoxLen g := by
      have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ g := one_le_pow₀ (by omega)
      dsimp [vicsekTipStart, vicsekBoxLen]; omega
    have hLsucc := vicsekBoxLen_succ g
    have hcsucc := vicsekTipStart_succ g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx₁ hx₂ hy₁ hy₂
      exact mem_vicsekFractal_succ_shift (1, 0) (by decide) (x - vicsekBoxLen g) y
        (by ring) (by ring) (hBSq _ _ (by omega) (by omega) hy₁ hy₂)
    · intro x
      by_cases hx : 1 * vicsekBoxLen g ≤ x ∧ x < (1 + 1) * vicsekBoxLen g
      · rw [mem_vicsekFractal_succ_of_box (b := (1, 0)) (by decide) hx.1 hx.2 (by omega) (by omega)]
        have hpt : ((x, (0 : ℤ)).1 - (1, (0 : ℤ)).1 * vicsekBoxLen g,
            (x, (0 : ℤ)).2 - (1, (0 : ℤ)).2 * vicsekBoxLen g) = (x - vicsekBoxLen g, 0) := by
          ext <;> simp
        rw [hpt, hBEdge, hcsucc]; omega
      · exact ⟨fun hm ↦ by have := mem_vicsekFractal_succ_cross_bounds hm; omega,
          fun h ↦ by rw [hcsucc] at h; omega⟩
    · intro x y hx₁ hx₂ hy₁ hy₂
      exact mem_vicsekFractal_succ_shift (1, 2) (by decide) (x - vicsekBoxLen g)
        (y - 2 * vicsekBoxLen g) (by ring) (by ring)
        (hTSq _ _ (by omega) (by omega) (by omega) (by omega))
    · intro x
      by_cases hx : 1 * vicsekBoxLen g ≤ x ∧ x < (1 + 1) * vicsekBoxLen g
      · rw [mem_vicsekFractal_succ_of_box (b := (1, 2)) (by decide) hx.1 hx.2 (by omega) (by omega)]
        have hpt : ((x, vicsekBoxLen (g + 1) - 1).1 - (1, (2 : ℤ)).1 * vicsekBoxLen g,
            (x, vicsekBoxLen (g + 1) - 1).2 - (1, (2 : ℤ)).2 * vicsekBoxLen g) =
            (x - vicsekBoxLen g, vicsekBoxLen g - 1) := by ext <;> simp; omega
        rw [hpt, hTEdge, hcsucc]; omega
      · exact ⟨fun hm ↦ by have := mem_vicsekFractal_succ_cross_bounds hm; omega,
          fun h ↦ by rw [hcsucc] at h; omega⟩
    · intro x y hx₁ hx₂ hy₁ hy₂
      exact mem_vicsekFractal_succ_shift (0, 1) (by decide) x (y - vicsekBoxLen g)
        (by ring) (by ring) (hLSq _ _ hx₁ hx₂ (by omega) (by omega))
    · intro y
      by_cases hy : 1 * vicsekBoxLen g ≤ y ∧ y < (1 + 1) * vicsekBoxLen g
      · rw [mem_vicsekFractal_succ_of_box (b := (0, 1)) (by decide) (by omega) (by omega) hy.1 hy.2]
        have hpt : (((0 : ℤ), y).1 - ((0 : ℤ), 1).1 * vicsekBoxLen g,
            ((0 : ℤ), y).2 - ((0 : ℤ), 1).2 * vicsekBoxLen g) = (0, y - vicsekBoxLen g) := by
          ext <;> simp
        rw [hpt, hLEdge, hcsucc]; omega
      · exact ⟨fun hm ↦ by have := mem_vicsekFractal_succ_cross_bounds hm; omega,
          fun h ↦ by rw [hcsucc] at h; omega⟩
    · intro x y hx₁ hx₂ hy₁ hy₂
      exact mem_vicsekFractal_succ_shift (2, 1) (by decide) (x - 2 * vicsekBoxLen g)
        (y - vicsekBoxLen g) (by ring) (by ring)
        (hRSq _ _ (by omega) (by omega) (by omega) (by omega))
    · intro y
      by_cases hy : 1 * vicsekBoxLen g ≤ y ∧ y < (1 + 1) * vicsekBoxLen g
      · rw [mem_vicsekFractal_succ_of_box (b := (2, 1)) (by decide) (by omega) (by omega) hy.1 hy.2]
        have hpt : ((vicsekBoxLen (g + 1) - 1, y).1 - ((2 : ℤ), 1).1 * vicsekBoxLen g,
            (vicsekBoxLen (g + 1) - 1, y).2 - ((2 : ℤ), 1).2 * vicsekBoxLen g) =
            (vicsekBoxLen g - 1, y - vicsekBoxLen g) := by ext <;> simp; omega
        rw [hpt, hREdge, hcsucc]; omega
      · exact ⟨fun hm ↦ by have := mem_vicsekFractal_succ_cross_bounds hm; omega,
          fun h ↦ by rw [hcsucc] at h; omega⟩

private def vicsekGluedSlice (L c t : ℤ) : Finset (ℤ × ℤ) :=
  { (L + c + t, L - 1), (L + c + t, L), (L + c + t, 2 * L - 1), (L + c + t, 2 * L),
    (L - 1, L + c + t), (L, L + c + t), (2 * L - 1, L + c + t), (2 * L, L + c + t) }

private def vicsekGluedSites (g : ℕ) : Finset (ℤ × ℤ) :=
  vicsekGluedSlice (vicsekBoxLen g) (vicsekTipStart g) 1 ∪
    vicsekGluedSlice (vicsekBoxLen g) (vicsekTipStart g) 2

private lemma card_vicsekGluedSlice {L c t : ℤ} (hc4 : 4 ≤ c) (hcL : c + 4 < L)
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ 2) : (vicsekGluedSlice L c t).card = 8 := by
  dsimp [vicsekGluedSlice]
  repeat'
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
      omega)]
  rfl

private lemma card_vicsekGluedSites {g : ℕ} (hg : 1 ≤ g) : (vicsekGluedSites g).card = 16 := by
  have hc4 := four_le_vicsekTipStart hg
  have hcL := vicsekTipStart_add_four_lt_vicsekBoxLen hg
  have hdisj : Disjoint (vicsekGluedSlice (vicsekBoxLen g) (vicsekTipStart g) 1)
      (vicsekGluedSlice (vicsekBoxLen g) (vicsekTipStart g) 2) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hp₁ hp₂
    simp only [vicsekGluedSlice, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp₁ hp₂
    omega
  rw [vicsekGluedSites, Finset.card_union_of_disjoint hdisj,
    card_vicsekGluedSlice hc4 hcL (by omega) (by omega),
    card_vicsekGluedSlice hc4 hcL (by omega) (by omega)]

private lemma tip_mid_mem_vicsekGluedSites {g : ℕ} {x y : ℤ}
    (hx : vicsekBoxLen g + vicsekTipStart g + 1 ≤ x ∧ x ≤ vicsekBoxLen g + vicsekTipStart g + 2)
    (hy : y = vicsekBoxLen g - 1 ∨ y = vicsekBoxLen g ∨
      y = 2 * vicsekBoxLen g - 1 ∨ y = 2 * vicsekBoxLen g) :
    (x, y) ∈ vicsekGluedSites g := by
  have h1 : x = vicsekBoxLen g + vicsekTipStart g + 1 ∨
      x = vicsekBoxLen g + vicsekTipStart g + 2 := by omega
  rcases h1 with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [vicsekGluedSites, vicsekGluedSlice]

private lemma tip_mid_mem_vicsekGluedSites' {g : ℕ} {x y : ℤ}
    (hx : x = vicsekBoxLen g - 1 ∨ x = vicsekBoxLen g ∨
      x = 2 * vicsekBoxLen g - 1 ∨ x = 2 * vicsekBoxLen g)
    (hy : vicsekBoxLen g + vicsekTipStart g + 1 ≤ y ∧ y ≤ vicsekBoxLen g + vicsekTipStart g + 2) :
    (x, y) ∈ vicsekGluedSites g := by
  have h1 : y = vicsekBoxLen g + vicsekTipStart g + 1 ∨
      y = vicsekBoxLen g + vicsekTipStart g + 2 := by omega
  rcases h1 with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;>
    simp [vicsekGluedSites, vicsekGluedSlice]

private def vicsekShiftedEdges (g : ℕ) : Finset (ℤ × ℤ) :=
  vicsekOffsets.biUnion fun b ↦
    (edgeSites (vicsekFractal g)).image fun r ↦
      (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g)

private lemma card_vicsekShiftedEdges (g : ℕ) :
    (vicsekShiftedEdges g).card = 5 * (edgeSites (vicsekFractal g)).card := by
  change (vicsekOffsets.biUnion _).card = 5 * (edgeSites (vicsekFractal g)).card
  rw [Finset.card_biUnion (vicsek_shift_disjoint _ (edgeSites_subset _))]
  have hcard : ∀ b : ℤ × ℤ,
      ((edgeSites (vicsekFractal g)).image fun r ↦
        (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g)).card =
        (edgeSites (vicsekFractal g)).card :=
    fun b ↦ Finset.card_image_of_injective _ (shift_injOn_vicsek _ _)
  simp_rw [hcard, Finset.sum_const, nsmul_eq_mul]
  have hoff : vicsekOffsets.card = 5 := by decide
  rw [hoff]
  simp

private lemma mem_vicsekShiftedEdges_shift {g : ℕ} (b : ℤ × ℤ) (hb : b ∈ vicsekOffsets)
    (x y : ℤ) {px py : ℤ} (hpx : px = x + b.1 * vicsekBoxLen g)
    (hpy : py = y + b.2 * vicsekBoxLen g) (hr : (x, y) ∈ edgeSites (vicsekFractal g)) :
    (px, py) ∈ vicsekShiftedEdges g := by
  have h : (px, py) = (x + b.1 * vicsekBoxLen g, y + b.2 * vicsekBoxLen g) := Prod.ext hpx hpy
  rw [h]
  simp only [vicsekShiftedEdges, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨b, hb, (x, y), hr, rfl⟩

private lemma vicsekGluedSites_subset_shiftedEdges {g : ℕ} (hg : 1 ≤ g) :
    vicsekGluedSites g ⊆ vicsekShiftedEdges g := by
  rcases vicsekTipSpec_holds g with ⟨hBSq, _, hTSq, _, hLSq, _, hRSq, _⟩
  have hc4 := four_le_vicsekTipStart hg
  have hcL := vicsekTipStart_add_four_lt_vicsekBoxLen hg
  intro p hp
  have hslice : ∃ t : ℤ, (1 ≤ t ∧ t ≤ 2) ∧
      p ∈ vicsekGluedSlice (vicsekBoxLen g) (vicsekTipStart g) t := by
    rw [vicsekGluedSites, Finset.mem_union] at hp
    rcases hp with h | h
    · exact ⟨1, ⟨by omega, by omega⟩, h⟩
    · exact ⟨2, ⟨by omega, by omega⟩, h⟩
  obtain ⟨t, ⟨ht₁, ht₂⟩, hpt⟩ := hslice
  simp only [vicsekGluedSlice, Finset.mem_insert, Finset.mem_singleton] at hpt
  rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_vicsekShiftedEdges_shift (1, 0) (by decide)
      (vicsekTipStart g + t) (vicsekBoxLen g - 1) (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hTSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inr (Or.inr (Or.inl fun h ↦ by have := (mem_vicsekFractal_bounds h).2.2.2; omega))⟩)
  · exact mem_vicsekShiftedEdges_shift (1, 1) (by decide)
      (vicsekTipStart g + t) 0 (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hBSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inr (Or.inr (Or.inr fun h ↦ by have := (mem_vicsekFractal_bounds h).2.2.1; omega))⟩)
  · exact mem_vicsekShiftedEdges_shift (1, 1) (by decide)
      (vicsekTipStart g + t) (vicsekBoxLen g - 1) (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hTSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inr (Or.inr (Or.inl fun h ↦ by have := (mem_vicsekFractal_bounds h).2.2.2; omega))⟩)
  · exact mem_vicsekShiftedEdges_shift (1, 2) (by decide)
      (vicsekTipStart g + t) 0 (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hBSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inr (Or.inr (Or.inr fun h ↦ by have := (mem_vicsekFractal_bounds h).2.2.1; omega))⟩)
  · exact mem_vicsekShiftedEdges_shift (0, 1) (by decide)
      (vicsekBoxLen g - 1) (vicsekTipStart g + t) (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hRSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inl fun h ↦ by have := (mem_vicsekFractal_bounds h).2.1; omega⟩)
  · exact mem_vicsekShiftedEdges_shift (1, 1) (by decide)
      0 (vicsekTipStart g + t) (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hLSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inr (Or.inl fun h ↦ by have := (mem_vicsekFractal_bounds h).1; omega)⟩)
  · exact mem_vicsekShiftedEdges_shift (1, 1) (by decide)
      (vicsekBoxLen g - 1) (vicsekTipStart g + t) (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hRSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inl fun h ↦ by have := (mem_vicsekFractal_bounds h).2.1; omega⟩)
  · exact mem_vicsekShiftedEdges_shift (2, 1) (by decide)
      0 (vicsekTipStart g + t) (by ring) (by ring)
      (mem_edgeSites_iff.mpr ⟨hLSq _ _ (by omega) (by omega) (by omega) (by omega),
        Or.inr (Or.inl fun h ↦ by have := (mem_vicsekFractal_bounds h).1; omega)⟩)

private lemma glued_not_mem_edgeSites {g : ℕ} (hg : 1 ≤ g) {p : ℤ × ℤ}
    (hp : p ∈ vicsekGluedSites g) : p ∉ edgeSites (vicsekFractal (g + 1)) := by
  rcases vicsekTipSpec_holds g with ⟨hBSq, _, hTSq, _, hLSq, _, hRSq, _⟩
  have hc4 := four_le_vicsekTipStart hg
  have hcL := vicsekTipStart_add_four_lt_vicsekBoxLen hg
  rw [mem_edgeSites_iff, not_and, not_or, not_or, not_or, not_not, not_not, not_not, not_not]
  intro _
  have hslice : ∃ t : ℤ, (1 ≤ t ∧ t ≤ 2) ∧
      p ∈ vicsekGluedSlice (vicsekBoxLen g) (vicsekTipStart g) t := by
    rw [vicsekGluedSites, Finset.mem_union] at hp
    rcases hp with h | h
    · exact ⟨1, ⟨by omega, by omega⟩, h⟩
    · exact ⟨2, ⟨by omega, by omega⟩, h⟩
  obtain ⟨t, ⟨ht₁, ht₂⟩, hpt⟩ := hslice
  have shB : ∀ (b : ℤ × ℤ) (hb : b ∈ vicsekOffsets) (x y : ℤ) {px py : ℤ},
      px = x + b.1 * vicsekBoxLen g → py = y + b.2 * vicsekBoxLen g →
      vicsekTipStart g ≤ x ∧ x < vicsekTipStart g + 4 ∧ 0 ≤ y ∧ y < 4 →
      (px, py) ∈ vicsekFractal (g + 1) :=
    fun b hb x y _ _ hpx hpy ⟨h1, h2, h3, h4⟩ ↦
      mem_vicsekFractal_succ_shift b hb x y hpx hpy (hBSq _ _ h1 h2 h3 h4)
  have shT : ∀ (b : ℤ × ℤ) (hb : b ∈ vicsekOffsets) (x y : ℤ) {px py : ℤ},
      px = x + b.1 * vicsekBoxLen g → py = y + b.2 * vicsekBoxLen g →
      vicsekTipStart g ≤ x ∧ x < vicsekTipStart g + 4 ∧
      vicsekBoxLen g - 4 ≤ y ∧ y < vicsekBoxLen g →
      (px, py) ∈ vicsekFractal (g + 1) :=
    fun b hb x y _ _ hpx hpy ⟨h1, h2, h3, h4⟩ ↦
      mem_vicsekFractal_succ_shift b hb x y hpx hpy (hTSq _ _ h1 h2 h3 h4)
  have shL : ∀ (b : ℤ × ℤ) (hb : b ∈ vicsekOffsets) (x y : ℤ) {px py : ℤ},
      px = x + b.1 * vicsekBoxLen g → py = y + b.2 * vicsekBoxLen g →
      0 ≤ x ∧ x < 4 ∧ vicsekTipStart g ≤ y ∧ y < vicsekTipStart g + 4 →
      (px, py) ∈ vicsekFractal (g + 1) :=
    fun b hb x y _ _ hpx hpy ⟨h1, h2, h3, h4⟩ ↦
      mem_vicsekFractal_succ_shift b hb x y hpx hpy (hLSq _ _ h1 h2 h3 h4)
  have shR : ∀ (b : ℤ × ℤ) (hb : b ∈ vicsekOffsets) (x y : ℤ) {px py : ℤ},
      px = x + b.1 * vicsekBoxLen g → py = y + b.2 * vicsekBoxLen g →
      vicsekBoxLen g - 4 ≤ x ∧ x < vicsekBoxLen g ∧
      vicsekTipStart g ≤ y ∧ y < vicsekTipStart g + 4 →
      (px, py) ∈ vicsekFractal (g + 1) :=
    fun b hb x y _ _ hpx hpy ⟨h1, h2, h3, h4⟩ ↦
      mem_vicsekFractal_succ_shift b hb x y hpx hpy (hRSq _ _ h1 h2 h3 h4)
  simp only [vicsekGluedSlice, Finset.mem_insert, Finset.mem_singleton] at hpt
  rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨shT (1, 0) (by decide) (vicsekTipStart g + t + 1) (vicsekBoxLen g - 1)
      (by ring) (by ring) (by omega),
      shT (1, 0) (by decide) (vicsekTipStart g + t - 1) (vicsekBoxLen g - 1)
        (by ring) (by ring) (by omega),
      shB (1, 1) (by decide) (vicsekTipStart g + t) 0 (by ring) (by ring) (by omega),
      shT (1, 0) (by decide) (vicsekTipStart g + t) (vicsekBoxLen g - 2)
        (by ring) (by ring) (by omega)⟩
  · exact ⟨shB (1, 1) (by decide) (vicsekTipStart g + t + 1) 0 (by ring) (by ring) (by omega),
      shB (1, 1) (by decide) (vicsekTipStart g + t - 1) 0 (by ring) (by ring) (by omega),
      shB (1, 1) (by decide) (vicsekTipStart g + t) 1 (by ring) (by ring) (by omega),
      shT (1, 0) (by decide) (vicsekTipStart g + t) (vicsekBoxLen g - 1)
        (by ring) (by ring) (by omega)⟩
  · exact ⟨shT (1, 1) (by decide) (vicsekTipStart g + t + 1) (vicsekBoxLen g - 1)
      (by ring) (by ring) (by omega),
      shT (1, 1) (by decide) (vicsekTipStart g + t - 1) (vicsekBoxLen g - 1)
        (by ring) (by ring) (by omega),
      shB (1, 2) (by decide) (vicsekTipStart g + t) 0 (by ring) (by ring) (by omega),
      shT (1, 1) (by decide) (vicsekTipStart g + t) (vicsekBoxLen g - 2)
        (by ring) (by ring) (by omega)⟩
  · exact ⟨shB (1, 2) (by decide) (vicsekTipStart g + t + 1) 0 (by ring) (by ring) (by omega),
      shB (1, 2) (by decide) (vicsekTipStart g + t - 1) 0 (by ring) (by ring) (by omega),
      shB (1, 2) (by decide) (vicsekTipStart g + t) 1 (by ring) (by ring) (by omega),
      shT (1, 1) (by decide) (vicsekTipStart g + t) (vicsekBoxLen g - 1)
        (by ring) (by ring) (by omega)⟩
  · exact ⟨shL (1, 1) (by decide) 0 (vicsekTipStart g + t) (by ring) (by ring) (by omega),
      shR (0, 1) (by decide) (vicsekBoxLen g - 2) (vicsekTipStart g + t)
        (by ring) (by ring) (by omega),
      shR (0, 1) (by decide) (vicsekBoxLen g - 1) (vicsekTipStart g + t + 1)
        (by ring) (by ring) (by omega),
      shR (0, 1) (by decide) (vicsekBoxLen g - 1) (vicsekTipStart g + t - 1)
        (by ring) (by ring) (by omega)⟩
  · exact ⟨shL (1, 1) (by decide) 1 (vicsekTipStart g + t) (by ring) (by ring) (by omega),
      shR (0, 1) (by decide) (vicsekBoxLen g - 1) (vicsekTipStart g + t)
        (by ring) (by ring) (by omega),
      shL (1, 1) (by decide) 0 (vicsekTipStart g + t + 1) (by ring) (by ring) (by omega),
      shL (1, 1) (by decide) 0 (vicsekTipStart g + t - 1) (by ring) (by ring) (by omega)⟩
  · exact ⟨shL (2, 1) (by decide) 0 (vicsekTipStart g + t) (by ring) (by ring) (by omega),
      shR (1, 1) (by decide) (vicsekBoxLen g - 2) (vicsekTipStart g + t)
        (by ring) (by ring) (by omega),
      shR (1, 1) (by decide) (vicsekBoxLen g - 1) (vicsekTipStart g + t + 1)
        (by ring) (by ring) (by omega),
      shR (1, 1) (by decide) (vicsekBoxLen g - 1) (vicsekTipStart g + t - 1)
        (by ring) (by ring) (by omega)⟩
  · exact ⟨shL (2, 1) (by decide) 1 (vicsekTipStart g + t) (by ring) (by ring) (by omega),
      shR (1, 1) (by decide) (vicsekBoxLen g - 1) (vicsekTipStart g + t)
        (by ring) (by ring) (by omega),
      shL (2, 1) (by decide) 0 (vicsekTipStart g + t + 1) (by ring) (by ring) (by omega),
      shL (2, 1) (by decide) 0 (vicsekTipStart g + t - 1) (by ring) (by ring) (by omega)⟩

private lemma vicsek_succ_vert_tip_mid {g : ℕ} (hg : 1 ≤ g) (x₀ : ℤ)
    (hx₀ : 0 ≤ x₀ ∧ x₀ < vicsekBoxLen g)
    (hEdge : ∀ y : ℤ, (x₀, y) ∈ vicsekFractal g ↔ vicsekTipStart g ≤ y ∧ y < vicsekTipStart g + 4)
    (bx y : ℤ) (hb : (bx, 1) ∈ vicsekOffsets)
    (hn3 : (bx * vicsekBoxLen g + x₀, y + 1 + vicsekBoxLen g) ∈ vicsekFractal (g + 1))
    (hn4 : (bx * vicsekBoxLen g + x₀, y - 1 + vicsekBoxLen g) ∈ vicsekFractal (g + 1))
    (hy : vicsekTipStart g ≤ y ∧ y < vicsekTipStart g + 4) :
    vicsekTipStart g + 1 ≤ y ∧ y ≤ vicsekTipStart g + 2 := by
  have hc4 := four_le_vicsekTipStart hg
  have hcL := vicsekTipStart_add_four_lt_vicsekBoxLen hg
  have hy1 : y ≠ vicsekTipStart g := fun h0 ↦ by
    have hm := (hEdge (y - 1)).mp (mem_vicsekFractal_of_shift_in_box hb
      hx₀.1 hx₀.2 (by omega) (by omega) (by convert hn4 using 2 <;> ring))
    omega
  have hy2 : y ≠ vicsekTipStart g + 3 := fun h3 ↦ by
    have hm := (hEdge (y + 1)).mp (mem_vicsekFractal_of_shift_in_box hb
      hx₀.1 hx₀.2 (by omega) (by omega) (by convert hn3 using 2 <;> ring))
    omega
  omega

private lemma vicsek_succ_horiz_tip_mid {g : ℕ} (hg : 1 ≤ g) (y₀ : ℤ)
    (hy₀ : 0 ≤ y₀ ∧ y₀ < vicsekBoxLen g)
    (hEdge : ∀ x : ℤ, (x, y₀) ∈ vicsekFractal g ↔ vicsekTipStart g ≤ x ∧ x < vicsekTipStart g + 4)
    (x by_ : ℤ) (hb : (1, by_) ∈ vicsekOffsets)
    (hn1 : (x + 1 + vicsekBoxLen g, by_ * vicsekBoxLen g + y₀) ∈ vicsekFractal (g + 1))
    (hn2 : (x - 1 + vicsekBoxLen g, by_ * vicsekBoxLen g + y₀) ∈ vicsekFractal (g + 1))
    (hx : vicsekTipStart g ≤ x ∧ x < vicsekTipStart g + 4) :
    vicsekTipStart g + 1 ≤ x ∧ x ≤ vicsekTipStart g + 2 := by
  have hc4 := four_le_vicsekTipStart hg
  have hcL := vicsekTipStart_add_four_lt_vicsekBoxLen hg
  have hx1 : x ≠ vicsekTipStart g := fun h0 ↦ by
    have hm := (hEdge (x - 1)).mp (mem_vicsekFractal_of_shift_in_box hb
      (by omega) (by omega) hy₀.1 hy₀.2 (by convert hn2 using 2 <;> ring))
    omega
  have hx2 : x ≠ vicsekTipStart g + 3 := fun h3 ↦ by
    have hm := (hEdge (x + 1)).mp (mem_vicsekFractal_of_shift_in_box hb
      (by omega) (by omega) hy₀.1 hy₀.2 (by convert hn1 using 2 <;> ring))
    omega
  omega

private lemma edgeSites_vicsekFractal_succ_eq {g : ℕ} (hg : 1 ≤ g) :
    edgeSites (vicsekFractal (g + 1)) = vicsekShiftedEdges g \ vicsekGluedSites g := by
  rcases vicsekTipSpec_holds g with ⟨_, hBEdge, _, hTEdge, _, hLEdge, _, hREdge⟩
  have hL4 := four_le_vicsekBoxLen g
  ext p
  rw [Finset.mem_sdiff]
  refine ⟨fun hp ↦ ⟨?_, fun hgl ↦ glued_not_mem_edgeSites hg hgl hp⟩, fun ⟨hp, hngl⟩ ↦ ?_⟩
  · rw [mem_edgeSites_iff] at hp
    obtain ⟨hpF, hmiss⟩ := hp
    rw [mem_vicsekFractal_succ_iff] at hpF
    obtain ⟨b, hb, hr⟩ := hpF
    refine mem_vicsekShiftedEdges_shift b hb (p.1 - b.1 * vicsekBoxLen g)
      (p.2 - b.2 * vicsekBoxLen g) (by ring) (by ring) (mem_edgeSites_iff.mpr ⟨hr, ?_⟩)
    rcases hmiss with h | h | h | h
    · exact Or.inl fun h' ↦ h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')
    · exact Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h'))
    · exact Or.inr (Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')))
    · exact Or.inr (Or.inr (Or.inr fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')))
  · simp only [vicsekShiftedEdges, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨b, hb, r, hr, rfl⟩ := hp
    rw [mem_edgeSites_iff] at hr
    obtain ⟨hrF, hmiss⟩ := hr
    have hbnd := mem_vicsekFractal_bounds hrF
    rw [mem_edgeSites_iff]
    refine ⟨mem_vicsekFractal_succ_shift b hb r.1 r.2 (by ring) (by ring) hrF, ?_⟩
    by_contra! hall
    rcases hall with ⟨hn1, hn2, hn3, hn4⟩
    dsimp only at hn1 hn2 hn3 hn4
    rcases hmiss with h | h | h | h
    · have hr1 : r.1 = vicsekBoxLen g - 1 := by
        by_contra hne
        exact h (mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn1 using 2; ring))
      have hy := (hREdge r.2).mp (hr1 ▸ hrF)
      rw [hr1] at hn1 hn3 hn4
      rcases mem_vicsekOffsets_iff.mp hb with rfl | rfl | rfl | rfl | rfl
      · have := mem_vicsekFractal_succ_cross_bounds hn1; omega
      · have hmid := vicsek_succ_vert_tip_mid hg (vicsekBoxLen g - 1) (by omega) hREdge 0 r.2
          (by decide) (by convert hn3 using 2 <;> omega) (by convert hn4 using 2 <;> omega) hy
        exact hngl (tip_mid_mem_vicsekGluedSites' (Or.inl (by omega)) (by omega))
      · have hmid := vicsek_succ_vert_tip_mid hg (vicsekBoxLen g - 1) (by omega) hREdge 1 r.2
          (by decide) (by convert hn3 using 2 <;> omega) (by convert hn4 using 2 <;> omega) hy
        exact hngl (tip_mid_mem_vicsekGluedSites' (Or.inr (Or.inr (Or.inl (by omega)))) (by omega))
      · have hmem := mem_vicsekFractal_bounds hn1; rw [vicsekBoxLen_succ] at hmem; omega
      · have := mem_vicsekFractal_succ_cross_bounds hn1; omega
    · have hr1 : r.1 = 0 := by
        by_contra hne
        exact h (mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn2 using 2; ring))
      have hy := (hLEdge r.2).mp (hr1 ▸ hrF)
      rw [hr1] at hn2 hn3 hn4
      rcases mem_vicsekOffsets_iff.mp hb with rfl | rfl | rfl | rfl | rfl
      · have := mem_vicsekFractal_succ_cross_bounds hn2; omega
      · have hmem := mem_vicsekFractal_bounds hn2; omega
      · have hmid := vicsek_succ_vert_tip_mid hg 0 (by omega) hLEdge 1 r.2
          (by decide) (by convert hn3 using 2 <;> omega) (by convert hn4 using 2 <;> omega) hy
        exact hngl (tip_mid_mem_vicsekGluedSites' (Or.inr (Or.inl (by omega))) (by omega))
      · have hmid := vicsek_succ_vert_tip_mid hg 0 (by omega) hLEdge 2 r.2
          (by decide) (by convert hn3 using 2 <;> omega) (by convert hn4 using 2 <;> omega) hy
        exact hngl (tip_mid_mem_vicsekGluedSites' (Or.inr (Or.inr (Or.inr (by omega)))) (by omega))
      · have := mem_vicsekFractal_succ_cross_bounds hn2; omega
    · have hr2 : r.2 = vicsekBoxLen g - 1 := by
        by_contra hne
        exact h (mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn3 using 2; ring))
      have hx := (hTEdge r.1).mp (hr2 ▸ hrF)
      rw [hr2] at hn1 hn2 hn3
      rcases mem_vicsekOffsets_iff.mp hb with rfl | rfl | rfl | rfl | rfl
      · have hmid := vicsek_succ_horiz_tip_mid hg (vicsekBoxLen g - 1) (by omega) hTEdge r.1 0
          (by decide) (by convert hn1 using 2 <;> omega) (by convert hn2 using 2 <;> omega) hx
        exact hngl (tip_mid_mem_vicsekGluedSites (by omega) (Or.inl (by omega)))
      · have := mem_vicsekFractal_succ_cross_bounds hn3; omega
      · have hmid := vicsek_succ_horiz_tip_mid hg (vicsekBoxLen g - 1) (by omega) hTEdge r.1 1
          (by decide) (by convert hn1 using 2 <;> omega) (by convert hn2 using 2 <;> omega) hx
        exact hngl (tip_mid_mem_vicsekGluedSites (by omega) (Or.inr (Or.inr (Or.inl (by omega)))))
      · have := mem_vicsekFractal_succ_cross_bounds hn3; omega
      · have hmem := mem_vicsekFractal_bounds hn3; rw [vicsekBoxLen_succ] at hmem; omega
    · have hr2 : r.2 = 0 := by
        by_contra hne
        exact h (mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn4 using 2; ring))
      have hx := (hBEdge r.1).mp (hr2 ▸ hrF)
      rw [hr2] at hn1 hn2 hn4
      rcases mem_vicsekOffsets_iff.mp hb with rfl | rfl | rfl | rfl | rfl
      · have hmem := mem_vicsekFractal_bounds hn4; omega
      · have := mem_vicsekFractal_succ_cross_bounds hn4; omega
      · have hmid := vicsek_succ_horiz_tip_mid hg 0 (by omega) hBEdge r.1 1
          (by decide) (by convert hn1 using 2 <;> omega) (by convert hn2 using 2 <;> omega) hx
        exact hngl (tip_mid_mem_vicsekGluedSites (by omega) (Or.inr (Or.inl (by omega))))
      · have := mem_vicsekFractal_succ_cross_bounds hn4; omega
      · have hmid := vicsek_succ_horiz_tip_mid hg 0 (by omega) hBEdge r.1 2
          (by decide) (by convert hn1 using 2 <;> omega) (by convert hn2 using 2 <;> omega) hx
        exact hngl (tip_mid_mem_vicsekGluedSites (by omega) (Or.inr (Or.inr (Or.inr (by omega)))))

private def shiftedRect (x₀ y₀ lx ly : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range lx ×ˢ Finset.range ly).image fun q ↦ ((x₀ + q.1 : ℤ), (y₀ + q.2 : ℤ))

private lemma mem_shiftedRect_iff {x₀ y₀ lx ly : ℕ} {p : ℤ × ℤ} :
    p ∈ shiftedRect x₀ y₀ lx ly ↔
      (x₀ : ℤ) ≤ p.1 ∧ p.1 < x₀ + lx ∧ (y₀ : ℤ) ≤ p.2 ∧ p.2 < y₀ + ly := by
  rw [shiftedRect, Finset.mem_image]
  refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun ⟨hx₁, hx₂, hy₁, hy₂⟩ ↦ ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    rw [← hqp]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · refine ⟨((p.1 - x₀).toNat, (p.2 - y₀).toNat), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    · ext <;> dsimp <;> rw [Int.toNat_of_nonneg (by omega)] <;> ring

private lemma card_shiftedRect (x₀ y₀ lx ly : ℕ) :
    (shiftedRect x₀ y₀ lx ly).card = lx * ly := by
  rw [shiftedRect, Finset.card_image_of_injective, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro q₁ q₂ h
  ext <;> simp only [Prod.mk.injEq] at h <;> omega

private lemma disjoint_shiftedRect {x₁ y₁ lx₁ ly₁ x₂ y₂ lx₂ ly₂ : ℕ}
    (h : (x₁ + lx₁ : ℤ) ≤ x₂ ∨ (x₂ + lx₂ : ℤ) ≤ x₁ ∨
      (y₁ + ly₁ : ℤ) ≤ y₂ ∨ (y₂ + ly₂ : ℤ) ≤ y₁) :
    Disjoint (shiftedRect x₁ y₁ lx₁ ly₁) (shiftedRect x₂ y₂ lx₂ ly₂) := by
  rw [Finset.disjoint_left]; intro p; simp only [mem_shiftedRect_iff]; omega

private lemma mem_vicsekFractal_one_iff {p : ℤ × ℤ} :
    p ∈ vicsekFractal 1 ↔
      (4 ≤ p.1 ∧ p.1 < 8 ∧ 0 ≤ p.2 ∧ p.2 < 12) ∨
        (0 ≤ p.1 ∧ p.1 < 12 ∧ 4 ≤ p.2 ∧ p.2 < 8) := by
  rw [mem_vicsekFractal_succ_iff]
  simp only [vicsekFractal, mem_rectLattice_iff, vicsekBoxLen, pow_zero, mul_one]
  refine ⟨fun ⟨b, hb, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_vicsekOffsets_iff.mp hb with rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · by_cases hy1 : p.2 < 4
      · exact ⟨(1, 0), by decide, by omega⟩
      · by_cases hy2 : p.2 < 8
        · exact ⟨(1, 1), by decide, by omega⟩
        · exact ⟨(1, 2), by decide, by omega⟩
    · by_cases hx1 : p.1 < 4
      · exact ⟨(0, 1), by decide, by omega⟩
      · by_cases hx2 : p.1 < 8
        · exact ⟨(1, 1), by decide, by omega⟩
        · exact ⟨(2, 1), by decide, by omega⟩

private lemma card_edgeSites_vicsekFractal_one : (edgeSites (vicsekFractal 1)).card = 40 := by
  have hbulk : bulkSites (vicsekFractal 1) =
      shiftedRect 4 4 4 4 ∪ shiftedRect 5 1 2 3 ∪ shiftedRect 5 8 2 3 ∪
        shiftedRect 1 5 3 2 ∪ shiftedRect 8 5 3 2 := by
    ext p
    rw [mem_bulkSites_iff]
    simp only [Finset.mem_union, mem_shiftedRect_iff, mem_vicsekFractal_one_iff]
    omega
  have hd1 : Disjoint (shiftedRect 4 4 4 4) (shiftedRect 5 1 2 3) :=
    disjoint_shiftedRect (by omega)
  have hd2 : Disjoint (shiftedRect 4 4 4 4 ∪ shiftedRect 5 1 2 3) (shiftedRect 5 8 2 3) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_shiftedRect (by omega), disjoint_shiftedRect (by omega)⟩
  have hd3 : Disjoint (shiftedRect 4 4 4 4 ∪ shiftedRect 5 1 2 3 ∪ shiftedRect 5 8 2 3)
      (shiftedRect 1 5 3 2) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disjoint_shiftedRect (by omega), disjoint_shiftedRect (by omega)⟩,
      disjoint_shiftedRect (by omega)⟩
  have hd4 : Disjoint
      (shiftedRect 4 4 4 4 ∪ shiftedRect 5 1 2 3 ∪ shiftedRect 5 8 2 3 ∪ shiftedRect 1 5 3 2)
      (shiftedRect 8 5 3 2) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disjoint_shiftedRect (by omega), disjoint_shiftedRect (by omega)⟩,
      disjoint_shiftedRect (by omega)⟩, disjoint_shiftedRect (by omega)⟩
  have hcardB : (bulkSites (vicsekFractal 1)).card = 40 := by
    rw [hbulk, Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      card_shiftedRect, card_shiftedRect, card_shiftedRect, card_shiftedRect, card_shiftedRect]
  have hsum := card_edgeSites_add_card_bulkSites (vicsekFractal 1)
  rw [hcardB, card_vicsekFractal 1] at hsum
  omega

/-- Number of 4-neighbor cardinal boundary sites in the generation-$g$ Vicsek cross fractal
($1 \le g$) is $36 \cdot 5^{g - 1} + 4$ ($40$ at $g = 1$). -/
theorem card_edgeSites_vicsekFractal {g : ℕ} (hg : 1 ≤ g) :
    (edgeSites (vicsekFractal g)).card = 36 * 5 ^ (g - 1) + 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  induction k with
  | zero => simpa using card_edgeSites_vicsekFractal_one
  | succ k ih =>
    have ih' := ih (by omega)
    have hk : 1 ≤ 1 + k := by omega
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
    rw [edgeSites_vicsekFractal_succ_eq hk,
      Finset.card_sdiff_of_subset (vicsekGluedSites_subset_shiftedEdges hk),
      card_vicsekShiftedEdges, card_vicsekGluedSites hk, ih']
    have h16 : 16 ≤ 5 * (36 * 5 ^ (1 + k - 1) + 4) := by omega
    zify [h16]
    have hpow : (5 : ℤ) ^ (1 + k + 1 - 1) = 5 * (5 : ℤ) ^ (1 + k - 1) := by
      conv_lhs => rw [show 1 + k + 1 - 1 = (1 + k - 1) + 1 by omega, pow_succ']
    linarith

/-- Number of 4-neighbor cardinal bulk sites in the generation-$g$ Vicsek cross fractal
($1 \le g$) is $44 \cdot 5^{g - 1} - 4$ ($40$ at $g = 1$). -/
theorem card_bulkSites_vicsekFractal {g : ℕ} (hg : 1 ≤ g) :
    (bulkSites (vicsekFractal g)).card = 44 * 5 ^ (g - 1) - 4 := by
  have hsum := card_edgeSites_add_card_bulkSites (vicsekFractal g)
  rw [card_vicsekFractal, card_edgeSites_vicsekFractal hg] at hsum
  have hpow : 5 ^ g = 5 * 5 ^ (g - 1) := by
    conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ']
  rw [hpow] at hsum
  have hle : 4 ≤ 44 * 5 ^ (g - 1) := by
    have : 1 ≤ 5 ^ (g - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  zify [hle] at hsum ⊢
  linarith

/-- Number of 8-neighbor Moore boundary sites in the generation-$0$ Vicsek square ($4 \times 4$)
is $12$. -/
theorem card_mooreEdgeSites_vicsekFractal_zero :
    (mooreEdgeSites (vicsekFractal 0)).card = 12 := by
  rw [vicsekFractal_zero, mooreEdgeSites_rectLattice_eq_edgeSites,
    card_edgeSites_rectLattice (by omega) (by omega)]

/-- Number of 8-neighbor Moore bulk sites in the generation-$0$ Vicsek square ($4 \times 4$) is
$4$. -/
theorem card_mooreBulkSites_vicsekFractal_zero :
    (mooreBulkSites (vicsekFractal 0)).card = 4 := by
  rw [vicsekFractal_zero, mooreBulkSites_rectLattice_eq_bulkSites,
    card_bulkSites_rectLattice (by omega) (by omega)]

private def vicsekMooreShiftedEdges (g : ℕ) : Finset (ℤ × ℤ) :=
  vicsekOffsets.biUnion fun b ↦
    (mooreEdgeSites (vicsekFractal g)).image fun r ↦
      (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g)

private lemma card_vicsekMooreShiftedEdges (g : ℕ) :
    (vicsekMooreShiftedEdges g).card = 5 * (mooreEdgeSites (vicsekFractal g)).card := by
  change (vicsekOffsets.biUnion _).card = 5 * (mooreEdgeSites (vicsekFractal g)).card
  rw [Finset.card_biUnion (vicsek_shift_disjoint _ (mooreEdgeSites_subset _))]
  have hcard : ∀ b : ℤ × ℤ,
      ((mooreEdgeSites (vicsekFractal g)).image fun r ↦
        (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g)).card =
        (mooreEdgeSites (vicsekFractal g)).card :=
    fun b ↦ Finset.card_image_of_injective _ (shift_injOn_vicsek _ _)
  simp_rw [hcard, Finset.sum_const, nsmul_eq_mul]
  have hoff : vicsekOffsets.card = 5 := by decide
  rw [hoff]
  simp

private lemma mem_vicsekMooreShiftedEdges_shift {g : ℕ} (b : ℤ × ℤ) (hb : b ∈ vicsekOffsets)
    (x y : ℤ) {px py : ℤ} (hpx : px = x + b.1 * vicsekBoxLen g)
    (hpy : py = y + b.2 * vicsekBoxLen g) (hr : (x, y) ∈ mooreEdgeSites (vicsekFractal g)) :
    (px, py) ∈ vicsekMooreShiftedEdges g := by
  have h : (px, py) = (x + b.1 * vicsekBoxLen g, y + b.2 * vicsekBoxLen g) := Prod.ext hpx hpy
  rw [h]
  simp only [vicsekMooreShiftedEdges, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨b, hb, (x, y), hr, rfl⟩

private lemma vicsekShiftedEdges_subset_mooreShiftedEdges (g : ℕ) :
    vicsekShiftedEdges g ⊆ vicsekMooreShiftedEdges g := by
  intro p hp
  simp only [vicsekShiftedEdges, Finset.mem_biUnion, Finset.mem_image] at hp
  obtain ⟨b, hb, r, hr, rfl⟩ := hp
  exact mem_vicsekMooreShiftedEdges_shift b hb r.1 r.2 rfl rfl
    (edgeSites_subset_mooreEdgeSites _ hr)

private lemma vicsekGluedSites_subset_mooreShiftedEdges {g : ℕ} (hg : 1 ≤ g) :
    vicsekGluedSites g ⊆ vicsekMooreShiftedEdges g :=
  Finset.Subset.trans (vicsekGluedSites_subset_shiftedEdges hg)
    (vicsekShiftedEdges_subset_mooreShiftedEdges g)

private lemma exists_slice_of_mem_vicsekGluedSites {g : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ vicsekGluedSites g) :
    ∃ t : ℤ, (1 ≤ t ∧ t ≤ 2) ∧ p ∈ vicsekGluedSlice (vicsekBoxLen g) (vicsekTipStart g) t := by
  rw [vicsekGluedSites, Finset.mem_union] at hp
  rcases hp with h | h
  · exact ⟨1, ⟨by omega, by omega⟩, h⟩
  · exact ⟨2, ⟨by omega, by omega⟩, h⟩

private lemma glued_not_mem_mooreEdgeSites {g : ℕ} (hg : 1 ≤ g) {p : ℤ × ℤ}
    (hp : p ∈ vicsekGluedSites g) : p ∉ mooreEdgeSites (vicsekFractal (g + 1)) := by
  rcases vicsekTipSpec_holds g with ⟨hBSq, _, hTSq, _, hLSq, _, hRSq, _⟩
  have hc4 := four_le_vicsekTipStart hg
  have hcL := vicsekTipStart_add_four_lt_vicsekBoxLen hg
  rw [mem_mooreEdgeSites_iff, not_and]
  simp only [not_or, not_not]
  intro _
  obtain ⟨t, ⟨ht₁, ht₂⟩, hpt⟩ := exists_slice_of_mem_vicsekGluedSites hp
  have fromGrid : ∀ x₀ y₀ : ℤ,
      (∀ dx dy : ℤ, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        (x₀ + dx, y₀ + dy) ∈ vicsekFractal (g + 1)) →
      (x₀ + 1, y₀) ∈ vicsekFractal (g + 1) ∧ (x₀ - 1, y₀) ∈ vicsekFractal (g + 1) ∧
      (x₀, y₀ + 1) ∈ vicsekFractal (g + 1) ∧ (x₀, y₀ - 1) ∈ vicsekFractal (g + 1) ∧
      (x₀ + 1, y₀ + 1) ∈ vicsekFractal (g + 1) ∧ (x₀ + 1, y₀ - 1) ∈ vicsekFractal (g + 1) ∧
      (x₀ - 1, y₀ + 1) ∈ vicsekFractal (g + 1) ∧
      (x₀ - 1, y₀ - 1) ∈ vicsekFractal (g + 1) := by
    intro x₀ y₀ H
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using H 1 0 (by omega) (by omega) (by omega) (by omega)
    · simpa [sub_eq_add_neg] using H (-1) 0 (by omega) (by omega) (by omega) (by omega)
    · simpa using H 0 1 (by omega) (by omega) (by omega) (by omega)
    · simpa [sub_eq_add_neg] using H 0 (-1) (by omega) (by omega) (by omega) (by omega)
    · simpa using H 1 1 (by omega) (by omega) (by omega) (by omega)
    · simpa [sub_eq_add_neg] using H 1 (-1) (by omega) (by omega) (by omega) (by omega)
    · simpa [sub_eq_add_neg] using H (-1) 1 (by omega) (by omega) (by omega) (by omega)
    · simpa [sub_eq_add_neg] using H (-1) (-1) (by omega) (by omega) (by omega) (by omega)
  have hTop : ∀ b : ℤ, (1, b - 1) ∈ vicsekOffsets → (1, b) ∈ vicsekOffsets →
      ∀ dx dy : ℤ, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      (vicsekBoxLen g + vicsekTipStart g + t + dx, b * vicsekBoxLen g - 1 + dy) ∈
        vicsekFractal (g + 1) := by
    intro b hb1 hb2 dx dy _ _ _ hdy
    rcases eq_or_lt_of_le hdy with rfl | hlt
    · exact mem_vicsekFractal_succ_shift (1, b) hb2 (vicsekTipStart g + t + dx) 0
        (by ring) (by ring) (hBSq _ _ (by omega) (by omega) (by omega) (by omega))
    · exact mem_vicsekFractal_succ_shift (1, b - 1) hb1 (vicsekTipStart g + t + dx)
        (vicsekBoxLen g - 1 + dy) (by ring) (by ring)
        (hTSq _ _ (by omega) (by omega) (by omega) (by omega))
  have hBot : ∀ b : ℤ, (1, b - 1) ∈ vicsekOffsets → (1, b) ∈ vicsekOffsets →
      ∀ dx dy : ℤ, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      (vicsekBoxLen g + vicsekTipStart g + t + dx, b * vicsekBoxLen g + dy) ∈
        vicsekFractal (g + 1) := by
    intro b hb1 hb2 dx dy _ _ hdy _
    rcases eq_or_lt_of_le hdy with rfl | hlt
    · exact mem_vicsekFractal_succ_shift (1, b - 1) hb1 (vicsekTipStart g + t + dx)
        (vicsekBoxLen g - 1) (by ring) (by ring)
        (hTSq _ _ (by omega) (by omega) (by omega) (by omega))
    · exact mem_vicsekFractal_succ_shift (1, b) hb2 (vicsekTipStart g + t + dx) dy
        (by ring) (by ring) (hBSq _ _ (by omega) (by omega) (by omega) (by omega))
  have hRight : ∀ b : ℤ, (b - 1, 1) ∈ vicsekOffsets → (b, 1) ∈ vicsekOffsets →
      ∀ dx dy : ℤ, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      (b * vicsekBoxLen g - 1 + dx, vicsekBoxLen g + vicsekTipStart g + t + dy) ∈
        vicsekFractal (g + 1) := by
    intro b hb1 hb2 dx dy _ hdx _ _
    rcases eq_or_lt_of_le hdx with rfl | hlt
    · exact mem_vicsekFractal_succ_shift (b, 1) hb2 0 (vicsekTipStart g + t + dy)
        (by ring) (by ring) (hLSq _ _ (by omega) (by omega) (by omega) (by omega))
    · exact mem_vicsekFractal_succ_shift (b - 1, 1) hb1 (vicsekBoxLen g - 1 + dx)
        (vicsekTipStart g + t + dy) (by ring) (by ring)
        (hRSq _ _ (by omega) (by omega) (by omega) (by omega))
  have hLeft : ∀ b : ℤ, (b - 1, 1) ∈ vicsekOffsets → (b, 1) ∈ vicsekOffsets →
      ∀ dx dy : ℤ, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      (b * vicsekBoxLen g + dx, vicsekBoxLen g + vicsekTipStart g + t + dy) ∈
        vicsekFractal (g + 1) := by
    intro b hb1 hb2 dx dy hdx _ _ _
    rcases eq_or_lt_of_le hdx with rfl | hlt
    · exact mem_vicsekFractal_succ_shift (b - 1, 1) hb1 (vicsekBoxLen g - 1)
        (vicsekTipStart g + t + dy) (by ring) (by ring)
        (hRSq _ _ (by omega) (by omega) (by omega) (by omega))
    · exact mem_vicsekFractal_succ_shift (b, 1) hb2 dx (vicsekTipStart g + t + dy)
        (by ring) (by ring) (hLSq _ _ (by omega) (by omega) (by omega) (by omega))
  simp only [vicsekGluedSlice, Finset.mem_insert, Finset.mem_singleton] at hpt
  rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fromGrid _ _ (by simpa [one_mul] using hTop 1 (by decide) (by decide))
  · exact fromGrid _ _ (by simpa [one_mul] using hBot 1 (by decide) (by decide))
  · exact fromGrid _ _ (hTop 2 (by decide) (by decide))
  · exact fromGrid _ _ (hBot 2 (by decide) (by decide))
  · exact fromGrid _ _ (by simpa [one_mul] using hRight 1 (by decide) (by decide))
  · exact fromGrid _ _ (by simpa [one_mul] using hLeft 1 (by decide) (by decide))
  · exact fromGrid _ _ (hRight 2 (by decide) (by decide))
  · exact fromGrid _ _ (hLeft 2 (by decide) (by decide))

private lemma mooreEdgeSites_vicsekFractal_succ_eq {g : ℕ} (hg : 1 ≤ g) :
    mooreEdgeSites (vicsekFractal (g + 1)) = vicsekMooreShiftedEdges g \ vicsekGluedSites g := by
  ext p
  rw [Finset.mem_sdiff]
  refine ⟨fun hp ↦ ⟨?_, fun hgl ↦ glued_not_mem_mooreEdgeSites hg hgl hp⟩, fun ⟨hp, hngl⟩ ↦ ?_⟩
  · rw [mem_mooreEdgeSites_iff] at hp
    obtain ⟨hpF, hmiss⟩ := hp
    rw [mem_vicsekFractal_succ_iff] at hpF
    obtain ⟨b, hb, hr⟩ := hpF
    refine mem_vicsekMooreShiftedEdges_shift b hb (p.1 - b.1 * vicsekBoxLen g)
      (p.2 - b.2 * vicsekBoxLen g) (by ring) (by ring) (mem_mooreEdgeSites_iff.mpr ⟨hr, ?_⟩)
    rcases hmiss with h | h | h | h | h | h | h | h
    · exact Or.inl fun h' ↦ h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')
    · exact Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h'))
    · exact Or.inr (Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h'))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun h' ↦
        h (mem_vicsekFractal_succ_shift b hb _ _ (by ring) (by ring) h')))))))
  · simp only [vicsekMooreShiftedEdges, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨b, hb, r, hr, rfl⟩ := hp
    have hrF : r ∈ vicsekFractal g := mooreEdgeSites_subset _ hr
    rw [mem_mooreEdgeSites_iff]
    refine ⟨mem_vicsekFractal_succ_shift b hb r.1 r.2 (by ring) (by ring) hrF, ?_⟩
    by_contra! hall
    rcases hall with ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8⟩
    dsimp only at hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8
    by_cases hre : r ∈ edgeSites (vicsekFractal g)
    · have hsh : (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g) ∈
          vicsekShiftedEdges g :=
        mem_vicsekShiftedEdges_shift b hb r.1 r.2 rfl rfl hre
      have he : (r.1 + b.1 * vicsekBoxLen g, r.2 + b.2 * vicsekBoxLen g) ∈
          edgeSites (vicsekFractal (g + 1)) := by
        rw [edgeSites_vicsekFractal_succ_eq hg, Finset.mem_sdiff]
        exact ⟨hsh, hngl⟩
      rw [mem_edgeSites_iff] at he
      rcases he.2 with h | h | h | h
      · exact h hn1
      · exact h hn2
      · exact h hn3
      · exact h hn4
    · have hrb : r ∈ bulkSites (vicsekFractal g) := by
        rw [bulkSites_def, Finset.mem_sdiff]
        exact ⟨hrF, hre⟩
      rw [mem_bulkSites_iff] at hrb
      have hb1 := mem_vicsekFractal_bounds hrb.2.1
      have hb2 := mem_vicsekFractal_bounds hrb.2.2.1
      have hb3 := mem_vicsekFractal_bounds hrb.2.2.2.1
      have hb4 := mem_vicsekFractal_bounds hrb.2.2.2.2
      have hd1 : (r.1 + 1, r.2 + 1) ∈ vicsekFractal g :=
        mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn5 using 2 <;> ring)
      have hd2 : (r.1 + 1, r.2 - 1) ∈ vicsekFractal g :=
        mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn6 using 2 <;> ring)
      have hd3 : (r.1 - 1, r.2 + 1) ∈ vicsekFractal g :=
        mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn7 using 2 <;> ring)
      have hd4 : (r.1 - 1, r.2 - 1) ∈ vicsekFractal g :=
        mem_vicsekFractal_of_shift_in_box hb (by omega) (by omega) (by omega) (by omega)
          (by convert hn8 using 2 <;> ring)
      rw [mem_mooreEdgeSites_iff] at hr
      rcases hr.2 with h | h | h | h | h | h | h | h
      · exact h hrb.2.1
      · exact h hrb.2.2.1
      · exact h hrb.2.2.2.1
      · exact h hrb.2.2.2.2
      · exact h hd1
      · exact h hd2
      · exact h hd3
      · exact h hd4

private lemma card_mooreEdgeSites_vicsekFractal_one :
    (mooreEdgeSites (vicsekFractal 1)).card = 44 := by
  have hbulk : mooreBulkSites (vicsekFractal 1) =
      shiftedRect 5 1 2 10 ∪ shiftedRect 1 5 4 2 ∪ shiftedRect 7 5 4 2 := by
    ext p
    rw [mem_mooreBulkSites_iff]
    simp only [Finset.mem_union, mem_shiftedRect_iff, mem_vicsekFractal_one_iff]
    refine ⟨fun ⟨hp, h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hx : 1 ≤ p.1 ∧ p.1 ≤ 10 := by
        rcases hp with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · omega
        · rcases h1 with h | h <;> rcases h2 with h' | h' <;> omega
      have hy : 1 ≤ p.2 ∧ p.2 ≤ 10 := by
        rcases hp with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · rcases h3 with h | h <;> rcases h4 with h' | h' <;> omega
        · omega
      rcases lt_trichotomy p.1 4 with hx4 | hx4eq | hx4
      · have : 4 ≤ p.2 + 1 ∧ p.2 + 1 < 8 ∧ 4 ≤ p.2 - 1 ∧ p.2 - 1 < 8 := by
          rcases h3 with h | h <;> rcases h4 with h' | h' <;> omega
        exact Or.inl (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
      · have : 4 ≤ p.2 + 1 ∧ p.2 + 1 < 8 ∧ 4 ≤ p.2 - 1 ∧ p.2 - 1 < 8 := by
          rcases h7 with h | h <;> rcases h8 with h' | h' <;> omega
        exact Or.inl (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
      · rcases lt_trichotomy p.1 7 with hx7 | hx7eq | hx7
        · exact Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
        · have : 4 ≤ p.2 + 1 ∧ p.2 + 1 < 8 ∧ 4 ≤ p.2 - 1 ∧ p.2 - 1 < 8 := by
            rcases h5 with h | h <;> rcases h6 with h' | h' <;> omega
          exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
        · have : 4 ≤ p.2 + 1 ∧ p.2 + 1 < 8 ∧ 4 ≤ p.2 - 1 ∧ p.2 - 1 < 8 := by
            rcases h3 with h | h <;> rcases h4 with h' | h' <;> omega
          exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
    · rcases h with (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _, _, _⟩ <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
              | exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
  have hd1 : Disjoint (shiftedRect 5 1 2 10) (shiftedRect 1 5 4 2) :=
    disjoint_shiftedRect (by omega)
  have hd2 : Disjoint (shiftedRect 5 1 2 10 ∪ shiftedRect 1 5 4 2) (shiftedRect 7 5 4 2) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_shiftedRect (by omega), disjoint_shiftedRect (by omega)⟩
  have hcardB : (mooreBulkSites (vicsekFractal 1)).card = 36 := by
    rw [hbulk, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      card_shiftedRect, card_shiftedRect, card_shiftedRect]
  have hsum := card_mooreEdgeSites_add_card_mooreBulkSites (vicsekFractal 1)
  rw [hcardB, card_vicsekFractal 1] at hsum
  omega

/-- Number of 8-neighbor Moore boundary sites in the generation-$g$ Vicsek cross fractal
($1 \le g$) is $40 \cdot 5^{g - 1} + 4$ ($44$ at $g = 1$, matching the gray stars in Fig. 5(b1)
and Fig. S8). -/
theorem card_mooreEdgeSites_vicsekFractal {g : ℕ} (hg : 1 ≤ g) :
    (mooreEdgeSites (vicsekFractal g)).card = 40 * 5 ^ (g - 1) + 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  induction k with
  | zero => simpa using card_mooreEdgeSites_vicsekFractal_one
  | succ k ih =>
    have ih' := ih (by omega)
    have hk : 1 ≤ 1 + k := by omega
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
    rw [mooreEdgeSites_vicsekFractal_succ_eq hk,
      Finset.card_sdiff_of_subset (vicsekGluedSites_subset_mooreShiftedEdges hk),
      card_vicsekMooreShiftedEdges, card_vicsekGluedSites hk, ih']
    have h16 : 16 ≤ 5 * (40 * 5 ^ (1 + k - 1) + 4) := by omega
    zify [h16]
    have hpow : (5 : ℤ) ^ (1 + k + 1 - 1) = 5 * (5 : ℤ) ^ (1 + k - 1) := by
      conv_lhs => rw [show 1 + k + 1 - 1 = (1 + k - 1) + 1 by omega, pow_succ']
    linarith

/-- Number of 8-neighbor Moore bulk sites in the generation-$g$ Vicsek cross fractal ($1 \le g$)
is $40 \cdot 5^{g - 1} - 4$ ($36$ at $g = 1$). -/
theorem card_mooreBulkSites_vicsekFractal {g : ℕ} (hg : 1 ≤ g) :
    (mooreBulkSites (vicsekFractal g)).card = 40 * 5 ^ (g - 1) - 4 := by
  have hsum := card_mooreEdgeSites_add_card_mooreBulkSites (vicsekFractal g)
  rw [card_vicsekFractal, card_mooreEdgeSites_vicsekFractal hg] at hsum
  have hpow : 5 ^ g = 5 * 5 ^ (g - 1) := by
    conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ']
  rw [hpow] at hsum
  have hle : 4 ≤ 40 * 5 ^ (g - 1) := by
    have : 1 ≤ 5 ^ (g - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  zify [hle] at hsum ⊢
  linarith

/-- Positive 4-neighbor boundary site count on `rectLattice Lx Ly` for $3 \le L_x$ and
$3 \le L_y$. -/
theorem card_edgeSites_rectLattice_pos {Lx Ly : ℕ} (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    0 < (edgeSites (rectLattice Lx Ly)).card := by
  rw [card_edgeSites_rectLattice (by omega) (by omega)]
  omega

/-- Positive 4-neighbor bulk site count on `rectLattice Lx Ly` for $3 \le L_x$ and
$3 \le L_y$. -/
theorem card_bulkSites_rectLattice_pos {Lx Ly : ℕ} (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    0 < (bulkSites (rectLattice Lx Ly)).card := by
  rw [card_bulkSites_rectLattice (by omega) (by omega)]
  exact Nat.mul_pos (by omega) (by omega)

/-- Positive 4-neighbor boundary site count on `vicsekFractal g` for $1 \le g$. -/
theorem card_edgeSites_vicsekFractal_pos {g : ℕ} (hg : 1 ≤ g) :
    0 < (edgeSites (vicsekFractal g)).card := by
  rw [card_edgeSites_vicsekFractal hg]
  omega

/-- Positive 4-neighbor bulk site count on `vicsekFractal g` for $1 \le g$. -/
theorem card_bulkSites_vicsekFractal_pos {g : ℕ} (hg : 1 ≤ g) :
    0 < (bulkSites (vicsekFractal g)).card := by
  rw [card_bulkSites_vicsekFractal hg]
  have : 1 ≤ 5 ^ (g - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Positive 8-neighbor Moore boundary site count on `vicsekFractal g` for $1 \le g$. -/
theorem card_mooreEdgeSites_vicsekFractal_pos {g : ℕ} (hg : 1 ≤ g) :
    0 < (mooreEdgeSites (vicsekFractal g)).card := by
  rw [card_mooreEdgeSites_vicsekFractal hg]
  omega

/-- Positive 8-neighbor Moore bulk site count on `vicsekFractal g` for $1 \le g$. -/
theorem card_mooreBulkSites_vicsekFractal_pos {g : ℕ} (hg : 1 ≤ g) :
    0 < (mooreBulkSites (vicsekFractal g)).card := by
  rw [card_mooreBulkSites_vicsekFractal hg]
  have : 1 ≤ 5 ^ (g - 1) := Nat.one_le_pow _ _ (by omega)
  omega

end LatticeDomains

end Papers.arxiv_2507_17295
