module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Adjoining universal
   inverses to families of elements of free monoids", arXiv:2510.07617,
   https://arxiv.org/abs/2510.07617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# Universal Two-Sided Inverses in Monoids and Free Monoids

This module develops one-sided and two-sided invertibility in general monoids, constructs the
monoid $M\langle \mathbf{i}(S)\rangle$ (`AdjoinInv M S`) obtained by adjoining universal two-sided
inverses to an arbitrary subset $S \subseteq M$, establishes inverse-equivalence of subsets
(`IsInverseEquiv`) together with its homomorphic characterization and element-deletion and
divisor-adjunction criteria, and specializes the construction to free monoids $\langle X :
\mathbf{i}(S)\rangle$ (`FreeAdjoinInv X S`) alongside word-overlap and overlap-freeness predicates
on $\langle X\rangle$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_07617.IsRightInvertible`, `Papers.arxiv_2510_07617.IsLeftInvertible`,
  `Papers.arxiv_2510_07617.IsOneSidedInverse`, `Papers.arxiv_2510_07617.IsOneSidedInvertible`,
  `Papers.arxiv_2510_07617.IsLeftDivisor`, `Papers.arxiv_2510_07617.IsRightDivisor`.
- `Papers.arxiv_2510_07617.eq_of_left_inv_of_right_inv`,
  `Papers.arxiv_2510_07617.isUnit_of_isRightInvertible_of_isLeftInvertible`,
  `Papers.arxiv_2510_07617.one_sided_inverses_eq_and_two_sided`,
  `Papers.arxiv_2510_07617.isUnit_of_isUnit_mul_self`,
  `Papers.arxiv_2510_07617.xyzOneRel`.
- `Papers.arxiv_2510_07617.AdjoinInvRel`, `Papers.arxiv_2510_07617.AdjoinInv`,
  `Papers.arxiv_2510_07617.AdjoinInv.of`, `Papers.arxiv_2510_07617.AdjoinInv.inv`,
  `Papers.arxiv_2510_07617.AdjoinInv.lift`, `Papers.arxiv_2510_07617.IsInverseEquiv`.
- `Papers.arxiv_2510_07617.FreeAdjoinInv`, `Papers.arxiv_2510_07617.FreeAdjoinInv.of_injective`,
  `Papers.arxiv_2510_07617.freeAdjoinInvMulEquiv`, `Papers.arxiv_2510_07617.OverlapsRight`,
  `Papers.arxiv_2510_07617.WordsOverlap`, `Papers.arxiv_2510_07617.OverlapsNoninclusivelyRight`,
  `Papers.arxiv_2510_07617.WordsOverlapNoninclusively`,
  `Papers.arxiv_2510_07617.IsOverlapFreeSet`.

## Source correspondence

- `monoids_and_invs.tex`:
  - Section 1 (`\label{S.intro}`, lines 105–116): `bicyclic_isUnit_p_mul_q`,
    `bicyclic_isUnit_p_mul_q_mul_p_mul_q`, `bicyclic_not_isUnit_q_mul_p`,
    `bicyclic_not_isUnit_q_mul_p_mul_q`, `bicyclic_not_isUnit_q_mul_p_mul_q_mul_p`,
    `isUnit_of_isUnit_mul_self`
  - Display `(2.1)`: `IsRightInvertible`, `IsLeftInvertible`,
    `IsOneSidedInverse`, `IsOneSidedInvertible`
  - Display `(2.2)`: `eq_of_left_inv_of_right_inv`,
    `isUnit_of_isRightInvertible_of_isLeftInvertible`,
    `isUnit_iff_isRightInvertible_and_isLeftInvertible`, `one_sided_inverses_eq_and_two_sided`
  - Display `(2.3)` and lines 173–177: `IsLeftDivisor`,
    `IsRightDivisor`, `IsRightInvertible.of_isLeftDivisor`, `IsLeftInvertible.of_isRightDivisor`,
    `xyzOneRel`, `xyzOne_isRightInvertible_xy`, `xyzOne_isRightDivisor_y_xy`,
    `xyzOne_isLeftInvertible_yz`, `xyzOne_isLeftDivisor_y_yz`, `xyzOne_not_isRightInvertible_y`,
    `xyzOne_not_isLeftInvertible_y`
  - Display `(2.4)`: `IsRightInvertible.of_isUnit_mul_left`,
    `IsLeftInvertible.of_isUnit_mul_right`
  - Displays `(2.5)`–`(2.6)` and lines 217–220:
    `AdjoinInvRel`, `AdjoinInv`, `AdjoinInv.of`, `AdjoinInv.inv`, `AdjoinInv.lift`,
    `bicyclic_adjoinInv_of_q_mul_p`, `bicyclic_adjoinInv_p_collapse`
  - Lemma 2.7 and Definition 2.8: `IsInverseEquiv`,
    `isInverseEquiv_iff_exists_hom`, `adjoinInv_hom_comp_eq_id`, `IsInverseEquiv.adjoinInvMulEquiv`,
    `adjoinInv_unique_mulEquiv`, `IsInverseEquiv.isUnit_adjoinInv_of_iff`
  - Lemma 2.9: `isInverseEquiv_diff_mul`, `isInverseEquiv_diff_left`,
    `isInverseEquiv_diff_right`, `isInverseEquiv_diff_of_mem_mul`
  - Lemma 2.10: `isInverseEquiv_union_singleton_of_divisors`
  - Definition 3.1 (`\label{D.main}`, lines 306–333): `embedWord`, `invGen`, `freeAdjoinInvRel`,
    `FreeAdjoinInv`, `FreeAdjoinInv.of_injective`, `freeAdjoinInvMulEquiv`, `OverlapsRight`,
    `WordsOverlap`, `OverlapsNoninclusivelyRight`, `WordsOverlapNoninclusively`,
    `IsOverlapFreeSet`, `wordsOverlap_mul_mid_self`, `wordsOverlap_sq_self`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_07617

universe u v

/-! ### 1. One-Sided Invertibility, Divisors, and Introductory Observations -/

section OneSidedInvertibility

variable {M : Type u} [Monoid M]

/-- An element $w$ of a monoid $M$ is right-invertible if $w r = 1$ for some $r \in M$. -/
def IsRightInvertible (w : M) : Prop := ∃ r : M, w * r = 1
lemma isRightInvertible_def (w : M) : IsRightInvertible w = ∃ r : M, w * r = 1 := rfl
@[simp, grind =] lemma isRightInvertible_iff {w : M} :
    IsRightInvertible w ↔ ∃ r : M, w * r = 1 := Iff.rfl

/-- The identity element of a monoid is right-invertible. -/
theorem IsRightInvertible.one : IsRightInvertible (1 : M) := ⟨1, one_mul 1⟩

/-- The product of two right-invertible elements in a monoid is right-invertible. -/
theorem IsRightInvertible.mul {u v : M} (hu : IsRightInvertible u) (hv : IsRightInvertible v) :
    IsRightInvertible (u * v) := by
  rcases hu with ⟨ru, hru⟩; rcases hv with ⟨rv, hrv⟩
  exact ⟨rv * ru, by rw [mul_assoc, ← mul_assoc v, hrv, one_mul, hru]⟩

/-- Every two-sided unit in a monoid is right-invertible. -/
theorem IsUnit.isRightInvertible {w : M} (hw : IsUnit w) : IsRightInvertible w :=
  ⟨↑(hw.unit⁻¹), hw.mul_val_inv⟩

/-- Monoid homomorphisms preserve right-invertibility. -/
theorem IsRightInvertible.map {N : Type v} [Monoid N] (φ : M →* N) {w : M}
    (hw : IsRightInvertible w) : IsRightInvertible (φ w) := by
  rcases hw with ⟨r, hr⟩; exact ⟨φ r, by rw [← map_mul, hr, map_one]⟩

/-- An element $w$ of a monoid $M$ is left-invertible if $l w = 1$ for some $l \in M$. -/
def IsLeftInvertible (w : M) : Prop := ∃ l : M, l * w = 1
lemma isLeftInvertible_def (w : M) : IsLeftInvertible w = ∃ l : M, l * w = 1 := rfl
@[simp, grind =] lemma isLeftInvertible_iff {w : M} :
    IsLeftInvertible w ↔ ∃ l : M, l * w = 1 := Iff.rfl

/-- The identity element of a monoid is left-invertible. -/
theorem IsLeftInvertible.one : IsLeftInvertible (1 : M) := ⟨1, one_mul 1⟩

/-- The product of two left-invertible elements in a monoid is left-invertible. -/
theorem IsLeftInvertible.mul {u v : M} (hu : IsLeftInvertible u) (hv : IsLeftInvertible v) :
    IsLeftInvertible (u * v) := by
  rcases hu with ⟨lu, hlu⟩; rcases hv with ⟨lv, hlv⟩
  exact ⟨lv * lu, by rw [mul_assoc, ← mul_assoc lu, hlu, one_mul, hlv]⟩

/-- Every two-sided unit in a monoid is left-invertible. -/
theorem IsUnit.isLeftInvertible {w : M} (hw : IsUnit w) : IsLeftInvertible w :=
  ⟨↑(hw.unit⁻¹), hw.val_inv_mul⟩

/-- Monoid homomorphisms preserve left-invertibility. -/
theorem IsLeftInvertible.map {N : Type v} [Monoid N] (φ : M →* N) {w : M}
    (hw : IsLeftInvertible w) : IsLeftInvertible (φ w) := by
  rcases hw with ⟨l, hl⟩; exact ⟨φ l, by rw [← map_mul, hl, map_one]⟩

/-- An element $v \in M$ is a one-sided inverse of $w \in M$ if $w v = 1$ or $v w = 1$. -/
def IsOneSidedInverse (w v : M) : Prop := w * v = 1 ∨ v * w = 1
lemma isOneSidedInverse_def (w v : M) : IsOneSidedInverse w v = (w * v = 1 ∨ v * w = 1) := rfl
@[simp, grind =] lemma isOneSidedInverse_iff {w v : M} :
    IsOneSidedInverse w v ↔ w * v = 1 ∨ v * w = 1 := Iff.rfl

/-- An element $w \in M$ is one-sided invertible if it is right-invertible or left-invertible. -/
def IsOneSidedInvertible (w : M) : Prop := IsRightInvertible w ∨ IsLeftInvertible w
lemma isOneSidedInvertible_def (w : M) :
    IsOneSidedInvertible w = (IsRightInvertible w ∨ IsLeftInvertible w) := rfl
@[simp, grind =] lemma isOneSidedInvertible_iff {w : M} :
    IsOneSidedInvertible w ↔ IsRightInvertible w ∨ IsLeftInvertible w := Iff.rfl

/-- An element $u \in M$ is a left divisor of $w \in M$ if $w = u v$ for some $v \in M$. -/
def IsLeftDivisor (u w : M) : Prop := ∃ v : M, w = u * v
lemma isLeftDivisor_def (u w : M) : IsLeftDivisor u w = ∃ v : M, w = u * v := rfl
@[simp, grind =] lemma isLeftDivisor_iff {u w : M} : IsLeftDivisor u w ↔ ∃ v : M, w = u * v :=
  Iff.rfl

/-- Left divisibility in a monoid is reflexive. -/
theorem IsLeftDivisor.refl (u : M) : IsLeftDivisor u u := ⟨1, (mul_one u).symm⟩

/-- Left divisibility in a monoid is transitive. -/
theorem IsLeftDivisor.trans {u v w : M} (huv : IsLeftDivisor u v) (hvw : IsLeftDivisor v w) :
    IsLeftDivisor u w := by
  rcases huv with ⟨a, rfl⟩; rcases hvw with ⟨b, rfl⟩; exact ⟨a * b, mul_assoc u a b⟩

/-- An element $v \in M$ is a right divisor of $w \in M$ if $w = u v$ for some $u \in M$. -/
def IsRightDivisor (v w : M) : Prop := ∃ u : M, w = u * v
lemma isRightDivisor_def (v w : M) : IsRightDivisor v w = ∃ u : M, w = u * v := rfl
@[simp, grind =] lemma isRightDivisor_iff {v w : M} : IsRightDivisor v w ↔ ∃ u : M, w = u * v :=
  Iff.rfl

/-- Right divisibility in a monoid is reflexive. -/
theorem IsRightDivisor.refl (v : M) : IsRightDivisor v v := ⟨1, (one_mul v).symm⟩

/-- Right divisibility in a monoid is transitive. -/
theorem IsRightDivisor.trans {u v w : M} (huv : IsRightDivisor u v) (hvw : IsRightDivisor v w) :
    IsRightDivisor u w := by
  rcases huv with ⟨a, rfl⟩; rcases hvw with ⟨b, rfl⟩; exact ⟨b * a, (mul_assoc b a u).symm⟩

/-- Any left inverse $l$ and right inverse $r$ of the same element $w \in M$ are equal. -/
theorem eq_of_left_inv_of_right_inv {w l r : M} (hl : l * w = 1) (hr : w * r = 1) : l = r := by
  rw [← mul_one l, ← hr, ← mul_assoc, hl, one_mul]

/-- An element of a monoid having both a right inverse and a left inverse is a two-sided unit. -/
theorem isUnit_of_isRightInvertible_of_isLeftInvertible {w : M}
    (hr : IsRightInvertible w) (hl : IsLeftInvertible w) : IsUnit w := by
  rcases hr with ⟨r, hr⟩; rcases hl with ⟨l, hl⟩
  exact ⟨⟨w, r, hr, eq_of_left_inv_of_right_inv hl hr ▸ hl⟩, rfl⟩

/-- Two-sided invertibility is equivalent to simultaneous right- and left-invertibility. -/
theorem isUnit_iff_isRightInvertible_and_isLeftInvertible {w : M} :
    IsUnit w ↔ IsRightInvertible w ∧ IsLeftInvertible w :=
  ⟨fun h ↦ ⟨IsUnit.isRightInvertible h, IsUnit.isLeftInvertible h⟩,
    fun ⟨hr, hl⟩ ↦ isUnit_of_isRightInvertible_of_isLeftInvertible hr hl⟩

/-- If $w \in M$ has both a right inverse and a left inverse, then there is a two-sided inverse
$u$ of $w$ to which every one-sided inverse of $w$ is equal. -/
theorem one_sided_inverses_eq_and_two_sided {w : M}
    (hr : IsRightInvertible w) (hl : IsLeftInvertible w) :
    ∃ u : M, w * u = 1 ∧ u * w = 1 ∧ ∀ v : M, IsOneSidedInverse w v → v = u := by
  rcases hr with ⟨r, hr⟩; rcases hl with ⟨l, hl⟩
  have hlr : l = r := eq_of_left_inv_of_right_inv hl hr
  refine ⟨r, hr, hlr ▸ hl, fun v hv ↦ ?_⟩
  rcases hv with hvr | hvl
  · exact (eq_of_left_inv_of_right_inv (hlr ▸ hl) hvr).symm
  · exact eq_of_left_inv_of_right_inv hvl hr

/-- If the sandwich product $x y x$ is a unit in a monoid $M$, then both $x$ and $y$ are units,
and the submonoid generated by $x$, $y$, and $(x y x)^{-1}$ consists entirely of units whose
inverses also belong to that submonoid. -/
theorem isUnit_of_isUnit_mul_self {x y : M} (h : IsUnit (x * y * x)) :
    IsUnit x ∧ IsUnit y ∧
      ∀ z ∈ Submonoid.closure ({x, y, ↑(h.unit⁻¹)} : Set M),
        ∃ hz : IsUnit z, (↑(hz.unit⁻¹) : M) ∈ Submonoid.closure ({x, y, ↑(h.unit⁻¹)} : Set M) := by
  let w : M := ↑(h.unit⁻¹)
  let rx : M := y * x * w
  have hw_r : (x * y * x) * w = 1 := h.mul_val_inv
  have hw_l : w * (x * y * x) = 1 := h.val_inv_mul
  have hx_r : x * rx = 1 := by simpa only [rx, mul_assoc] using hw_r
  have hx_l' : (w * x * y) * x = 1 := by simpa only [mul_assoc] using hw_l
  have hx_l : rx * x = 1 := eq_of_left_inv_of_right_inv hx_l' hx_r ▸ hx_l'
  have hx : IsUnit x := ⟨⟨x, rx, hx_r, hx_l⟩, rfl⟩
  have hy_r : y * (x * w * x) = 1 := by
    calc
      y * (x * w * x) = rx * x * (y * (x * w * x)) := by rw [hx_l, one_mul]
      _ = rx * ((x * y * x) * w) * x := by simp only [mul_assoc]
      _ = 1 := by rw [hw_r, mul_one, hx_l]
  have hy_l : (x * w * x) * y = 1 := by
    calc
      (x * w * x) * y = ((x * w * x) * y) * (x * rx) := by rw [hx_r, mul_one]
      _ = x * (w * (x * y * x)) * rx := by simp only [mul_assoc]
      _ = 1 := by rw [hw_l, mul_one, hx_r]
  have hy : IsUnit y := ⟨⟨y, x * w * x, hy_r, hy_l⟩, rfl⟩
  let C : Submonoid M := Submonoid.closure ({x, y, w} : Set M)
  have hxC : x ∈ C := Submonoid.subset_closure (by simp)
  have hyC : y ∈ C := Submonoid.subset_closure (by simp)
  have hwC : w ∈ C := Submonoid.subset_closure (by simp)
  refine ⟨hx, hy, fun z hz ↦ ?_⟩
  induction hz using Submonoid.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl
    · exact ⟨hx, eq_of_left_inv_of_right_inv hx.val_inv_mul hx_r ▸
        C.mul_mem (C.mul_mem hyC hxC) hwC⟩
    · exact ⟨hy, eq_of_left_inv_of_right_inv hy.val_inv_mul hy_r ▸
        C.mul_mem (C.mul_mem hxC hwC) hxC⟩
    · have hw : IsUnit w := ⟨h.unit⁻¹, rfl⟩
      refine ⟨hw, ?_⟩
      rw [eq_of_left_inv_of_right_inv hw.val_inv_mul hw_l]
      exact C.mul_mem (C.mul_mem hxC hyC) hxC
  | one => exact ⟨isUnit_one, by simp⟩
  | mul a b _ _ iha ihb =>
    rcases iha with ⟨ha, haC⟩; rcases ihb with ⟨hb, hbC⟩
    have hab_r : (a * b) * (↑(hb.unit⁻¹) * ↑(ha.unit⁻¹)) = 1 := by
      rw [mul_assoc, ← mul_assoc b, hb.mul_val_inv, one_mul, ha.mul_val_inv]
    exact ⟨ha.mul hb,
      eq_of_left_inv_of_right_inv (ha.mul hb).val_inv_mul hab_r ▸ C.mul_mem hbC haC⟩

/-- Every left divisor of a right-invertible element in a monoid is right-invertible. -/
theorem IsRightInvertible.of_isLeftDivisor {u w : M} (hw : IsRightInvertible w)
    (hdiv : IsLeftDivisor u w) : IsRightInvertible u := by
  rcases hw with ⟨r, hr⟩; rcases hdiv with ⟨v, rfl⟩; exact ⟨v * r, by rw [← mul_assoc, hr]⟩

/-- Every right divisor of a left-invertible element in a monoid is left-invertible. -/
theorem IsLeftInvertible.of_isRightDivisor {v w : M} (hw : IsLeftInvertible w)
    (hdiv : IsRightDivisor v w) : IsLeftInvertible v := by
  rcases hw with ⟨l, hl⟩; rcases hdiv with ⟨u, rfl⟩; exact ⟨l * u, by rw [mul_assoc, hl]⟩

/-- If $u v$ is right-invertible and $u$ is a two-sided unit, then $v$ is right-invertible. -/
theorem IsRightInvertible.of_isUnit_mul_left {u v : M} (huv : IsRightInvertible (u * v))
    (hu : IsUnit u) : IsRightInvertible v := by
  rcases huv with ⟨z, hz⟩
  refine ⟨z * u, ?_⟩
  calc
    v * (z * u) = (↑(hu.unit⁻¹) * u) * v * (z * u) := by rw [hu.val_inv_mul, one_mul]
    _ = ↑(hu.unit⁻¹) * ((u * v) * z) * u := by simp only [mul_assoc]
    _ = 1 := by rw [hz, mul_one, hu.val_inv_mul]

/-- If $v u$ is left-invertible and $u$ is a two-sided unit, then $v$ is left-invertible. -/
theorem IsLeftInvertible.of_isUnit_mul_right {v u : M} (hvu : IsLeftInvertible (v * u))
    (hu : IsUnit u) : IsLeftInvertible v := by
  rcases hvu with ⟨z, hz⟩
  refine ⟨u * z, ?_⟩
  calc
    (u * z) * v = u * z * v * (u * ↑(hu.unit⁻¹)) := by rw [hu.mul_val_inv, mul_one]
    _ = u * (z * (v * u)) * ↑(hu.unit⁻¹) := by simp only [mul_assoc]
    _ = 1 := by rw [hz, mul_one, hu.mul_val_inv]

end OneSidedInvertibility

/-! ### 2. Bicyclic Monoid and Three-Generator Counterexamples -/

section Counterexamples

open Semigroup

/-- An element of the bicyclic monoid $\mathcal{B}$ is a two-sided unit if and only if it equals
the identity element $(0, 0)$. -/
theorem bicyclic_isUnit_iff {x : BicyclicMonoid} : IsUnit x ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ isUnit_one⟩
  rcases IsUnit.isRightInvertible hx with ⟨r, hr⟩
  rcases IsUnit.isLeftInvertible hx with ⟨l, hl⟩
  have h1 := congrArg BicyclicMonoid.left hr
  have h2 := congrArg BicyclicMonoid.right hl
  simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
    BicyclicMonoid.one_left, BicyclicMonoid.one_right] at h1 h2
  ext <;> simp only [BicyclicMonoid.one_left, BicyclicMonoid.one_right] <;> omega

/-- In the bicyclic monoid $\mathcal{B}$, the product $p q$ is invertible. -/
theorem bicyclic_isUnit_p_mul_q : IsUnit (BicyclicMonoid.p * BicyclicMonoid.q) := by
  rw [BicyclicMonoid.p_mul_q]; exact isUnit_one

/-- In the bicyclic monoid $\mathcal{B}$, the fourfold product $p q p q$ is invertible. -/
theorem bicyclic_isUnit_p_mul_q_mul_p_mul_q :
    IsUnit (BicyclicMonoid.p * BicyclicMonoid.q * BicyclicMonoid.p * BicyclicMonoid.q) := by
  rw [BicyclicMonoid.p_mul_q, one_mul, BicyclicMonoid.p_mul_q]; exact isUnit_one

/-- In the bicyclic monoid $\mathcal{B}$, the reversed product $q p$ is not invertible. -/
theorem bicyclic_not_isUnit_q_mul_p : ¬ IsUnit (BicyclicMonoid.q * BicyclicMonoid.p) :=
  bicyclic_isUnit_iff.not.mpr BicyclicMonoid.q_mul_p_ne_one

/-- In the bicyclic monoid $\mathcal{B}$, the triple product $q p q$ is not invertible. -/
theorem bicyclic_not_isUnit_q_mul_p_mul_q :
    ¬ IsUnit (BicyclicMonoid.q * BicyclicMonoid.p * BicyclicMonoid.q) := by
  rw [bicyclic_isUnit_iff]; intro h
  have h1 := congrArg BicyclicMonoid.left h
  simp only [BicyclicMonoid.q_mul_p, BicyclicMonoid.mul_left, BicyclicMonoid.q_left,
    BicyclicMonoid.one_left] at h1
  omega

/-- In the bicyclic monoid $\mathcal{B}$, the fourfold product $q p q p$ is not invertible. -/
theorem bicyclic_not_isUnit_q_mul_p_mul_q_mul_p :
    ¬ IsUnit (BicyclicMonoid.q * BicyclicMonoid.p * BicyclicMonoid.q * BicyclicMonoid.p) := by
  rw [bicyclic_isUnit_iff]; intro h
  have h1 := congrArg BicyclicMonoid.left h
  simp only [BicyclicMonoid.q_mul_p, BicyclicMonoid.mul_left, BicyclicMonoid.mul_right,
    BicyclicMonoid.q_left, BicyclicMonoid.q_right, BicyclicMonoid.p_left,
    BicyclicMonoid.one_left] at h1
  omega

/-- Single defining relation $x y z = 1$ on three generators $0, 1, 2$ for the monoid
$\langle x, y, z \mid x y z = 1\rangle$. -/
inductive xyzOneRel : FreeMonoid (Fin 3) → FreeMonoid (Fin 3) → Prop
  /-- The triple product of the three generators equals $1$. -/
  | mk : xyzOneRel (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2) 1

@[simp, grind =] lemma xyzOneRel_iff {u v : FreeMonoid (Fin 3)} :
    xyzOneRel u v ↔ u = FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 ∧ v = 1 :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ xyzOneRel.mk⟩

private lemma xyzOne_mul_eq_one :
    PresentedMonoid.of xyzOneRel 0 * PresentedMonoid.of xyzOneRel 1 *
      PresentedMonoid.of xyzOneRel 2 = 1 := by
  change PresentedMonoid.mk xyzOneRel (.of 0) * PresentedMonoid.mk xyzOneRel (.of 1) *
    PresentedMonoid.mk xyzOneRel (.of 2) = PresentedMonoid.mk xyzOneRel 1
  rw [← map_mul, ← map_mul]; exact PresentedMonoid.mk_eq_mk_of_rel xyzOneRel.mk

/-- In $\langle x, y, z \mid x y z = 1\rangle$, the product $x y$ is right-invertible. -/
theorem xyzOne_isRightInvertible_xy :
    IsRightInvertible (PresentedMonoid.of xyzOneRel 0 * PresentedMonoid.of xyzOneRel 1) :=
  ⟨PresentedMonoid.of xyzOneRel 2, xyzOne_mul_eq_one⟩

/-- In $\langle x, y, z \mid x y z = 1\rangle$, $y$ is a right divisor of $x y$. -/
theorem xyzOne_isRightDivisor_y_xy :
    IsRightDivisor (PresentedMonoid.of xyzOneRel 1)
      (PresentedMonoid.of xyzOneRel 0 * PresentedMonoid.of xyzOneRel 1) :=
  ⟨PresentedMonoid.of xyzOneRel 0, rfl⟩

/-- In $\langle x, y, z \mid x y z = 1\rangle$, the product $y z$ is left-invertible. -/
theorem xyzOne_isLeftInvertible_yz :
    IsLeftInvertible (PresentedMonoid.of xyzOneRel 1 * PresentedMonoid.of xyzOneRel 2) :=
  ⟨PresentedMonoid.of xyzOneRel 0, by rw [← mul_assoc, xyzOne_mul_eq_one]⟩

/-- In $\langle x, y, z \mid x y z = 1\rangle$, $y$ is a left divisor of $y z$. -/
theorem xyzOne_isLeftDivisor_y_yz :
    IsLeftDivisor (PresentedMonoid.of xyzOneRel 1)
      (PresentedMonoid.of xyzOneRel 1 * PresentedMonoid.of xyzOneRel 2) :=
  ⟨PresentedMonoid.of xyzOneRel 2, rfl⟩

private def xyzOneEndGen : Fin 3 → Function.End ℕ
  | 0 => fun m ↦ (m - 2) / 2
  | 1 => fun k ↦ if k < 2 then 0 else k
  | 2 => fun n ↦ 2 * n + 2

private def xyzOneToEnd : PresentedMonoid xyzOneRel →* Function.End ℕ :=
  PresentedMonoid.lift xyzOneEndGen fun a b hab ↦ by
    cases hab; funext n
    change xyzOneEndGen 0 (xyzOneEndGen 1 (xyzOneEndGen 2 n)) = n
    have hn : ¬ 2 * n + 2 < 2 := by omega
    simp only [xyzOneEndGen, hn, ↓reduceIte, Nat.add_sub_cancel]; omega

/-- In $\langle x, y, z \mid x y z = 1\rangle$, the middle generator $y$ is not right-invertible,
showing that a right divisor of a right-invertible element need not be right-invertible. -/
theorem xyzOne_not_isRightInvertible_y : ¬ IsRightInvertible (PresentedMonoid.of xyzOneRel 1) := by
  intro hy; rcases hy.map xyzOneToEnd with ⟨r, hr⟩
  have h1 : xyzOneEndGen 1 (r 1) = 1 := congrFun hr 1
  by_cases hlt : r 1 < 2 <;> simp only [xyzOneEndGen, hlt, ↓reduceIte] at h1 <;> omega

/-- In $\langle x, y, z \mid x y z = 1\rangle$, the middle generator $y$ is not left-invertible,
showing that a left divisor of a left-invertible element need not be left-invertible. -/
theorem xyzOne_not_isLeftInvertible_y : ¬ IsLeftInvertible (PresentedMonoid.of xyzOneRel 1) := by
  intro hy; rcases hy.map xyzOneToEnd with ⟨l, hl⟩
  have h0 : l (xyzOneEndGen 1 0) = 0 := congrFun hl 0
  have h1 : l (xyzOneEndGen 1 1) = 1 := congrFun hl 1
  have hc0 : (0 : ℕ) < 2 := by omega
  have hc1 : (1 : ℕ) < 2 := by omega
  simp only [xyzOneEndGen, hc0, hc1, ↓reduceIte] at h0 h1
  exact absurd (h0.symm.trans h1) Nat.zero_ne_one

end Counterexamples

/-! ### 3. Universal Inverses $M\langle \mathbf{i}(S)\rangle$ and Inverse-Equivalence -/

/-- Defining relations on `FreeMonoid (M ⊕ S)` for the monoid $M\langle \mathbf{i}(S)\rangle$
obtained by universally adjoining two-sided inverses to every element of $S \subseteq M$. -/
inductive AdjoinInvRel (M : Type u) [Monoid M] (S : Set M) :
    FreeMonoid (M ⊕ S) → FreeMonoid (M ⊕ S) → Prop
  /-- The generator corresponding to $1_M$ equals the identity of the presented monoid. -/
  | one : AdjoinInvRel M S (.of (.inl 1)) 1
  /-- Generators from $M$ multiply according to the monoid operation of $M$. -/
  | mul (x y : M) : AdjoinInvRel M S (.of (.inl x) * .of (.inl y)) (.of (.inl (x * y)))
  /-- Right-inverse relation $s \cdot \mathbf{i}(s) = 1$ for $s \in S$. -/
  | mul_inv (s : S) : AdjoinInvRel M S (.of (.inl s.1) * .of (.inr s)) 1
  /-- Left-inverse relation $\mathbf{i}(s) \cdot s = 1$ for $s \in S$. -/
  | inv_mul (s : S) : AdjoinInvRel M S (.of (.inr s) * .of (.inl s.1)) 1

@[simp, grind =] lemma adjoinInvRel_iff {M : Type u} [Monoid M] {S : Set M}
    {u v : FreeMonoid (M ⊕ S)} :
    AdjoinInvRel M S u v ↔
      (u = .of (.inl 1) ∧ v = 1) ∨
      (∃ x y : M, u = .of (.inl x) * .of (.inl y) ∧ v = .of (.inl (x * y))) ∨
      (∃ s : S, u = .of (.inl s.1) * .of (.inr s) ∧ v = 1) ∨
      (∃ s : S, u = .of (.inr s) * .of (.inl s.1) ∧ v = 1) := by
  constructor
  · rintro (_ | ⟨x, y⟩ | ⟨s⟩ | ⟨s⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨x, y, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s, rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩)
    · exact .one
    · exact .mul x y
    · exact .mul_inv s
    · exact .inv_mul s

/-- The monoid $M\langle \mathbf{i}(S)\rangle$ obtained from a monoid $M$ by universally adjoining
two-sided inverses to all elements of $S \subseteq M$. -/
def AdjoinInv (M : Type u) [Monoid M] (S : Set M) : Type u := PresentedMonoid (AdjoinInvRel M S)

namespace AdjoinInv

variable {M : Type u} [Monoid M]

/-- Monoid structure on $M\langle \mathbf{i}(S)\rangle$. -/
instance instMonoid (S : Set M) : Monoid (AdjoinInv M S) :=
  inferInstanceAs (Monoid (PresentedMonoid (AdjoinInvRel M S)))

/-- Inhabited instance on $M\langle \mathbf{i}(S)\rangle$ pointed at $1$. -/
instance instInhabited (S : Set M) : Inhabited (AdjoinInv M S) := ⟨1⟩

/-- The canonical monoid homomorphism $M \to M\langle \mathbf{i}(S)\rangle$. -/
def of (S : Set M) : M →* AdjoinInv M S where
  toFun x := PresentedMonoid.of (AdjoinInvRel M S) (.inl x)
  map_one' := PresentedMonoid.mk_eq_mk_of_rel AdjoinInvRel.one
  map_mul' x y := (PresentedMonoid.mk_eq_mk_of_rel (AdjoinInvRel.mul x y)).symm

/-- The universally adjoined inverse $\mathbf{i}(s) \in M\langle \mathbf{i}(S)\rangle$ of an
element $s \in S$. -/
def inv (S : Set M) (s : S) : AdjoinInv M S := PresentedMonoid.of (AdjoinInvRel M S) (.inr s)

/-- Right-inverse identity $s \cdot \mathbf{i}(s) = 1$ in $M\langle \mathbf{i}(S)\rangle$. -/
@[simp, grind =] theorem of_mul_inv (S : Set M) (s : S) : of S s.1 * inv S s = 1 := by
  change PresentedMonoid.mk (AdjoinInvRel M S) (.of (.inl s.1)) *
    PresentedMonoid.mk (AdjoinInvRel M S) (.of (.inr s)) = PresentedMonoid.mk (AdjoinInvRel M S) 1
  rw [← map_mul]; exact PresentedMonoid.mk_eq_mk_of_rel (AdjoinInvRel.mul_inv s)

/-- Left-inverse identity $\mathbf{i}(s) \cdot s = 1$ in $M\langle \mathbf{i}(S)\rangle$. -/
@[simp, grind =] theorem inv_mul_of (S : Set M) (s : S) : inv S s * of S s.1 = 1 := by
  change PresentedMonoid.mk (AdjoinInvRel M S) (.of (.inr s)) *
    PresentedMonoid.mk (AdjoinInvRel M S) (.of (.inl s.1)) = PresentedMonoid.mk (AdjoinInvRel M S) 1
  rw [← map_mul]; exact PresentedMonoid.mk_eq_mk_of_rel (AdjoinInvRel.inv_mul s)

/-- Bundled unit in $(M\langle \mathbf{i}(S)\rangle)^\times$ attached to $w \in S$. -/
def unitOfMem (S : Set M) {w : M} (hw : w ∈ S) : (AdjoinInv M S)ˣ where
  val := of S w
  inv := inv S ⟨w, hw⟩
  val_inv := of_mul_inv S ⟨w, hw⟩
  inv_val := inv_mul_of S ⟨w, hw⟩

@[simp, grind =] lemma val_unitOfMem (S : Set M) {w : M} (hw : w ∈ S) :
    (unitOfMem S hw : AdjoinInv M S) = of S w := rfl
@[simp, grind =] lemma val_inv_unitOfMem (S : Set M) {w : M} (hw : w ∈ S) :
    (↑(unitOfMem S hw)⁻¹ : AdjoinInv M S) = inv S ⟨w, hw⟩ := rfl

/-- Every element of $S$ maps to a two-sided unit in $M\langle \mathbf{i}(S)\rangle$. -/
theorem isUnit_of_mem (S : Set M) {w : M} (hw : w ∈ S) : IsUnit (of S w) := ⟨unitOfMem S hw, rfl⟩

/-- Monoid homomorphisms out of $M\langle \mathbf{i}(S)\rangle$ are uniquely determined by their
precomposition with `AdjoinInv.of S`. -/
@[ext] theorem hom_ext {N : Type v} [Monoid N] {S : Set M} {f g : AdjoinInv M S →* N}
    (h : f.comp (of S) = g.comp (of S)) : f = g := by
  refine PresentedMonoid.ext (AdjoinInvRel M S) fun x ↦ ?_
  rcases x with m | s
  · exact DFunLike.congr_fun h m
  · have hm : f (of S s.1) = g (of S s.1) := DFunLike.congr_fun h s.1
    have hl : g (inv S s) * f (of S s.1) = 1 := by rw [hm, ← map_mul, inv_mul_of, map_one]
    have hr : f (of S s.1) * f (inv S s) = 1 := by rw [← map_mul, of_mul_inv, map_one]
    exact (eq_of_left_inv_of_right_inv hl hr).symm

/-- Universal property of $M\langle \mathbf{i}(S)\rangle$: any monoid homomorphism
$\varphi : M \to N$ sending every element of $S$ to a unit in $N$ extends to
$M\langle \mathbf{i}(S)\rangle \to N$. -/
noncomputable def lift {N : Type v} [Monoid N] (S : Set M) (φ : M →* N)
    (hφ : ∀ w ∈ S, IsUnit (φ w)) : AdjoinInv M S →* N :=
  PresentedMonoid.lift (Sum.elim φ fun s : S ↦ ↑((hφ s.1 s.2).unit⁻¹)) fun a b hab ↦ by
    rcases hab with _ | ⟨x, y⟩ | ⟨s⟩ | ⟨s⟩
    · simp only [FreeMonoid.lift_eval_of, Sum.elim_inl, map_one]
    · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl]
    · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl, Sum.elim_inr,
        IsUnit.mul_val_inv, map_one]
    · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl, Sum.elim_inr,
        IsUnit.val_inv_mul, map_one]

@[simp, grind =] lemma lift_of {N : Type v} [Monoid N] (S : Set M) (φ : M →* N)
    (hφ : ∀ w ∈ S, IsUnit (φ w)) (x : M) : lift S φ hφ (of S x) = φ x := rfl
@[simp, grind =] lemma lift_comp_of {N : Type v} [Monoid N] (S : Set M) (φ : M →* N)
    (hφ : ∀ w ∈ S, IsUnit (φ w)) : (lift S φ hφ).comp (of S) = φ := MonoidHom.ext (lift_of S φ hφ)
@[simp, grind =] lemma lift_inv {N : Type v} [Monoid N] (S : Set M) (φ : M →* N)
    (hφ : ∀ w ∈ S, IsUnit (φ w)) (s : S) : lift S φ hφ (inv S s) = ↑((hφ s.1 s.2).unit⁻¹) := rfl

/-- Uniqueness of the universal lift out of $M\langle \mathbf{i}(S)\rangle$. -/
theorem lift_unique {N : Type v} [Monoid N] {S : Set M} {φ : M →* N} (hφ : ∀ w ∈ S, IsUnit (φ w))
    {f : AdjoinInv M S →* N} (hf : f.comp (of S) = φ) : f = lift S φ hφ :=
  hom_ext (hf.trans (lift_comp_of S φ hφ).symm)

/-- Canonical monoid homomorphism $M\langle \mathbf{i}(S)\rangle \to M\langle \mathbf{i}(S')\rangle$
induced by an inclusion $S \subseteq S'$. -/
def mapSubset {S S' : Set M} (h : S ⊆ S') : AdjoinInv M S →* AdjoinInv M S' :=
  PresentedMonoid.lift (Sum.elim (of S') fun s : S ↦ inv S' ⟨s.1, h s.2⟩) fun a b hab ↦ by
    rcases hab with _ | ⟨x, y⟩ | ⟨s⟩ | ⟨s⟩
    · simp only [FreeMonoid.lift_eval_of, Sum.elim_inl, map_one]
    · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl]
    · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl, Sum.elim_inr, map_one]
      exact of_mul_inv S' ⟨s.1, h s.2⟩
    · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl, Sum.elim_inr, map_one]
      exact inv_mul_of S' ⟨s.1, h s.2⟩

@[simp, grind =] lemma mapSubset_of {S S' : Set M} (h : S ⊆ S') (x : M) :
    mapSubset h (of S x) = of S' x := rfl
@[simp, grind =] lemma mapSubset_comp_of {S S' : Set M} (h : S ⊆ S') :
    (mapSubset h).comp (of S) = of S' := rfl
@[simp, grind =] lemma mapSubset_inv {S S' : Set M} (h : S ⊆ S') (s : S) :
    mapSubset h (inv S s) = inv S' ⟨s.1, h s.2⟩ := rfl

end AdjoinInv

section InverseEquivalence

open Semigroup

/-- In the bicyclic monoid $\mathcal{B} = \langle p, q \mid p q = 1\rangle$, adjoining a universal
inverse to $p$ collapses the non-identity idempotent $q p$ to $1$. -/
theorem bicyclic_adjoinInv_of_q_mul_p :
    AdjoinInv.of ({BicyclicMonoid.p} : Set BicyclicMonoid)
      (BicyclicMonoid.q * BicyclicMonoid.p) =
    AdjoinInv.of ({BicyclicMonoid.p} : Set BicyclicMonoid) 1 := by
  let S : Set BicyclicMonoid := {BicyclicMonoid.p}
  have hip : AdjoinInv.inv S ⟨BicyclicMonoid.p, rfl⟩ * AdjoinInv.of S BicyclicMonoid.p = 1 :=
    AdjoinInv.inv_mul_of S ⟨BicyclicMonoid.p, rfl⟩
  have hpq : AdjoinInv.of S BicyclicMonoid.p * AdjoinInv.of S BicyclicMonoid.q = 1 := by
    rw [← map_mul, BicyclicMonoid.p_mul_q, map_one]
  rw [map_mul, ← eq_of_left_inv_of_right_inv hip hpq, hip, map_one]

/-- Distinct elements of a monoid $M$ may become equal in $M\langle \mathbf{i}(S)\rangle$: in the
bicyclic monoid $\mathcal{B}$, $q p \ne 1$ whereas their images in $\mathcal{B}\langle
\mathbf{i}(p)\rangle$ coincide. -/
theorem bicyclic_adjoinInv_p_collapse :
    BicyclicMonoid.q * BicyclicMonoid.p ≠ 1 ∧
      AdjoinInv.of ({BicyclicMonoid.p} : Set BicyclicMonoid)
        (BicyclicMonoid.q * BicyclicMonoid.p) =
      AdjoinInv.of ({BicyclicMonoid.p} : Set BicyclicMonoid) 1 :=
  ⟨BicyclicMonoid.q_mul_p_ne_one, bicyclic_adjoinInv_of_q_mul_p⟩

variable {M : Type u} [Monoid M]

/-- Two subsets $S, S' \subseteq M$ are inverse-equivalent if every element of $S'$ becomes a unit
in $M\langle \mathbf{i}(S)\rangle$ and every element of $S$ becomes a unit in
$M\langle \mathbf{i}(S')\rangle$. -/
def IsInverseEquiv (S S' : Set M) : Prop :=
  (∀ w ∈ S', IsUnit (AdjoinInv.of S w)) ∧ (∀ w ∈ S, IsUnit (AdjoinInv.of S' w))
lemma isInverseEquiv_def (S S' : Set M) :
    IsInverseEquiv S S' =
      ((∀ w ∈ S', IsUnit (AdjoinInv.of S w)) ∧ (∀ w ∈ S, IsUnit (AdjoinInv.of S' w))) := rfl
@[simp, grind =] lemma isInverseEquiv_iff {S S' : Set M} :
    IsInverseEquiv S S' ↔
      (∀ w ∈ S', IsUnit (AdjoinInv.of S w)) ∧ (∀ w ∈ S, IsUnit (AdjoinInv.of S' w)) := Iff.rfl

/-- Inverse-equivalence of subsets of $M$ is reflexive. -/
theorem IsInverseEquiv.refl (S : Set M) : IsInverseEquiv S S :=
  ⟨fun _ hw ↦ AdjoinInv.isUnit_of_mem S hw, fun _ hw ↦ AdjoinInv.isUnit_of_mem S hw⟩

/-- Inverse-equivalence of subsets of $M$ is symmetric. -/
theorem IsInverseEquiv.symm {S S' : Set M} (h : IsInverseEquiv S S') : IsInverseEquiv S' S :=
  ⟨h.2, h.1⟩

/-- Inverse-equivalence of subsets of $M$ is transitive. -/
theorem IsInverseEquiv.trans {S₁ S₂ S₃ : Set M} (h₁₂ : IsInverseEquiv S₁ S₂)
    (h₂₃ : IsInverseEquiv S₂ S₃) : IsInverseEquiv S₁ S₃ := by
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · let hhom := AdjoinInv.lift S₂ (AdjoinInv.of S₁) h₁₂.1
    simpa only [hhom, AdjoinInv.lift_of] using (h₂₃.1 w hw).map hhom
  · let hhom := AdjoinInv.lift S₂ (AdjoinInv.of S₃) h₂₃.2
    simpa only [hhom, AdjoinInv.lift_of] using (h₁₂.2 w hw).map hhom

/-- Deleting the identity element $1$ from $S \subseteq M$ preserves inverse-equivalence. -/
theorem isInverseEquiv_diff_singleton_one (S : Set M) : IsInverseEquiv (S \ {1}) S := by
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ AdjoinInv.isUnit_of_mem S hw.1⟩
  by_cases hw1 : w = 1
  · rw [hw1, map_one]; exact isUnit_one
  · exact AdjoinInv.isUnit_of_mem (S \ {1}) ⟨hw, hw1⟩

/-- Any pair of monoid homomorphisms between $M\langle \mathbf{i}(S)\rangle$ and
$M\langle \mathbf{i}(S')\rangle$ compatible with the canonical maps from $M$ are mutually
inverse. -/
theorem adjoinInv_hom_comp_eq_id {S S' : Set M}
    {f : AdjoinInv M S →* AdjoinInv M S'} {g : AdjoinInv M S' →* AdjoinInv M S}
    (hf : f.comp (AdjoinInv.of S) = AdjoinInv.of S')
    (hg : g.comp (AdjoinInv.of S') = AdjoinInv.of S) :
    g.comp f = MonoidHom.id (AdjoinInv M S) ∧ f.comp g = MonoidHom.id (AdjoinInv M S') :=
  ⟨AdjoinInv.hom_ext (by rw [MonoidHom.comp_assoc, hf, hg, MonoidHom.id_comp]),
    AdjoinInv.hom_ext (by rw [MonoidHom.comp_assoc, hg, hf, MonoidHom.id_comp])⟩

/-- Subsets $S, S' \subseteq M$ are inverse-equivalent if and only if there exist $M$-compatible
monoid homomorphisms in both directions between $M\langle \mathbf{i}(S)\rangle$ and
$M\langle \mathbf{i}(S')\rangle$. -/
theorem isInverseEquiv_iff_exists_hom {S S' : Set M} :
    IsInverseEquiv S S' ↔
      (∃ f : AdjoinInv M S →* AdjoinInv M S', f.comp (AdjoinInv.of S) = AdjoinInv.of S') ∧
      (∃ g : AdjoinInv M S' →* AdjoinInv M S, g.comp (AdjoinInv.of S') = AdjoinInv.of S) := by
  refine ⟨fun h ↦ ⟨⟨AdjoinInv.lift S (AdjoinInv.of S') h.2, AdjoinInv.lift_comp_of _ _ _⟩,
      ⟨AdjoinInv.lift S' (AdjoinInv.of S) h.1, AdjoinInv.lift_comp_of _ _ _⟩⟩, ?_⟩
  rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
  exact ⟨fun w hw ↦ DFunLike.congr_fun hg w ▸ (AdjoinInv.isUnit_of_mem S' hw).map g,
    fun w hw ↦ DFunLike.congr_fun hf w ▸ (AdjoinInv.isUnit_of_mem S hw).map f⟩

/-- Canonical monoid isomorphism $M\langle \mathbf{i}(S)\rangle \simeq^*
M\langle \mathbf{i}(S')\rangle$ associated to inverse-equivalent subsets $S$ and $S'$ of $M$. -/
noncomputable def IsInverseEquiv.adjoinInvMulEquiv {S S' : Set M} (h : IsInverseEquiv S S') :
    AdjoinInv M S ≃* AdjoinInv M S' :=
  let f := AdjoinInv.lift S (AdjoinInv.of S') h.2
  let g := AdjoinInv.lift S' (AdjoinInv.of S) h.1
  have hfg := adjoinInv_hom_comp_eq_id (AdjoinInv.lift_comp_of S (AdjoinInv.of S') h.2)
    (AdjoinInv.lift_comp_of S' (AdjoinInv.of S) h.1)
  MonoidHom.toMulEquiv f g hfg.1 hfg.2

@[simp, grind =] lemma IsInverseEquiv.adjoinInvMulEquiv_of {S S' : Set M}
    (h : IsInverseEquiv S S') (x : M) :
    h.adjoinInvMulEquiv (AdjoinInv.of S x) = AdjoinInv.of S' x := rfl
@[simp, grind =] lemma IsInverseEquiv.adjoinInvMulEquiv_comp_of {S S' : Set M}
    (h : IsInverseEquiv S S') :
    (h.adjoinInvMulEquiv : AdjoinInv M S →* AdjoinInv M S').comp (AdjoinInv.of S) =
      AdjoinInv.of S' :=
  MonoidHom.ext h.adjoinInvMulEquiv_of
@[simp, grind =] lemma IsInverseEquiv.adjoinInvMulEquiv_symm_of {S S' : Set M}
    (h : IsInverseEquiv S S') (x : M) :
    h.adjoinInvMulEquiv.symm (AdjoinInv.of S' x) = AdjoinInv.of S x := rfl

/-- Uniqueness of the $M$-compatible monoid isomorphism between $M\langle \mathbf{i}(S)\rangle$
and $M\langle \mathbf{i}(S')\rangle$. -/
theorem adjoinInv_unique_mulEquiv {S S' : Set M} (h : IsInverseEquiv S S')
    {e : AdjoinInv M S ≃* AdjoinInv M S'}
    (he : e.toMonoidHom.comp (AdjoinInv.of S) = AdjoinInv.of S') :
    e = h.adjoinInvMulEquiv := by
  have hhom : e.toMonoidHom = (h.adjoinInvMulEquiv : AdjoinInv M S →* AdjoinInv M S') :=
    AdjoinInv.hom_ext (he.trans h.adjoinInvMulEquiv_comp_of.symm)
  exact MulEquiv.ext fun x ↦ DFunLike.congr_fun hhom x

/-- Inverse-equivalent subsets $S, S' \subseteq M$ invert the exact same elements of $M$. -/
theorem IsInverseEquiv.isUnit_adjoinInv_of_iff {S S' : Set M} (h : IsInverseEquiv S S') (w : M) :
    IsUnit (AdjoinInv.of S w) ↔ IsUnit (AdjoinInv.of S' w) := by
  rw [← h.adjoinInvMulEquiv_of w]; exact (MulEquiv.isUnit_map h.adjoinInvMulEquiv).symm

/-- If $u, v \in S$ and $u v$ is distinct from both $u$ and $v$, then $S$ is inverse-equivalent to
$S \setminus \{u v\}$. -/
theorem isInverseEquiv_diff_mul {S : Set M} {u v : M} (hu : u ∈ S) (hv : v ∈ S)
    (huv_u : u * v ≠ u) (huv_v : u * v ≠ v) : IsInverseEquiv S (S \ {u * v}) := by
  refine ⟨fun w hw ↦ AdjoinInv.isUnit_of_mem S hw.1, fun w hw ↦ ?_⟩
  by_cases hw_eq : w = u * v
  · rw [hw_eq, map_mul]
    exact (AdjoinInv.isUnit_of_mem (S \ {u * v}) ⟨hu, huv_u.symm⟩).mul
      (AdjoinInv.isUnit_of_mem (S \ {u * v}) ⟨hv, huv_v.symm⟩)
  · exact AdjoinInv.isUnit_of_mem (S \ {u * v}) ⟨hw, hw_eq⟩

/-- If $v \in S$, $u v \in S$, and $u$ is distinct from both $v$ and $u v$, then $S$ is
inverse-equivalent to $S \setminus \{u\}$. -/
theorem isInverseEquiv_diff_left {S : Set M} {u v : M} (hv : v ∈ S) (huv : u * v ∈ S)
    (hu_v : u ≠ v) (hu_uv : u ≠ u * v) : IsInverseEquiv S (S \ {u}) := by
  let S' : Set M := S \ {u}
  refine ⟨fun w hw ↦ AdjoinInv.isUnit_of_mem S hw.1, fun w hw ↦ ?_⟩
  by_cases hw_eq : w = u
  · rw [hw_eq]
    have hv' : v ∈ S' := ⟨hv, hu_v.symm⟩
    have huv' : u * v ∈ S' := ⟨huv, hu_uv.symm⟩
    have hvi : AdjoinInv.of S' v * AdjoinInv.inv S' ⟨v, hv'⟩ = 1 := AdjoinInv.of_mul_inv S' ⟨v, hv'⟩
    have hfac : AdjoinInv.of S' u =
        AdjoinInv.of S' (u * v) * ↑((AdjoinInv.unitOfMem S' hv')⁻¹) := by
      change AdjoinInv.of S' u = AdjoinInv.of S' (u * v) * AdjoinInv.inv S' ⟨v, hv'⟩
      rw [map_mul, mul_assoc, hvi, mul_one]
    rw [hfac]; exact (AdjoinInv.isUnit_of_mem S' huv').mul (Units.isUnit _)
  · exact AdjoinInv.isUnit_of_mem S' ⟨hw, hw_eq⟩

/-- If $u \in S$, $u v \in S$, and $v$ is distinct from both $u$ and $u v$, then $S$ is
inverse-equivalent to $S \setminus \{v\}$. -/
theorem isInverseEquiv_diff_right {S : Set M} {u v : M} (hu : u ∈ S) (huv : u * v ∈ S)
    (hv_u : v ≠ u) (hv_uv : v ≠ u * v) : IsInverseEquiv S (S \ {v}) := by
  let S' : Set M := S \ {v}
  refine ⟨fun w hw ↦ AdjoinInv.isUnit_of_mem S hw.1, fun w hw ↦ ?_⟩
  by_cases hw_eq : w = v
  · rw [hw_eq]
    have hu' : u ∈ S' := ⟨hu, hv_u.symm⟩
    have huv' : u * v ∈ S' := ⟨huv, hv_uv.symm⟩
    have hui : AdjoinInv.inv S' ⟨u, hu'⟩ * AdjoinInv.of S' u = 1 := AdjoinInv.inv_mul_of S' ⟨u, hu'⟩
    have hfac : AdjoinInv.of S' v =
        ↑((AdjoinInv.unitOfMem S' hu')⁻¹) * AdjoinInv.of S' (u * v) := by
      change AdjoinInv.of S' v = AdjoinInv.inv S' ⟨u, hu'⟩ * AdjoinInv.of S' (u * v)
      rw [map_mul, ← mul_assoc, hui, one_mul]
    rw [hfac]; exact (Units.isUnit _).mul (AdjoinInv.isUnit_of_mem S' huv')
  · exact AdjoinInv.isUnit_of_mem S' ⟨hw, hw_eq⟩

/-- If $S \subseteq M$ contains $u$, $v$, and $u v$, then deleting any one element $x$ among
$u, v, u v$ that is distinct from both of the other two yields a set $S \setminus \{x\}$
inverse-equivalent to $S$. -/
theorem isInverseEquiv_diff_of_mem_mul {S : Set M} {u v x : M} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u * v ∈ S)
    (hx : (x = u ∧ u ≠ v ∧ u ≠ u * v) ∨ (x = v ∧ v ≠ u ∧ v ≠ u * v) ∨
      (x = u * v ∧ u * v ≠ u ∧ u * v ≠ v)) :
    IsInverseEquiv S (S \ {x}) := by
  rcases hx with ⟨rfl, huv1, huv2⟩ | ⟨rfl, hvu1, hvu2⟩ | ⟨rfl, hm1, hm2⟩
  · exact isInverseEquiv_diff_left hv huv huv1 huv2
  · exact isInverseEquiv_diff_right hu huv hvu1 hvu2
  · exact isInverseEquiv_diff_mul hu hv hm1 hm2

/-- If $w \in M$ is both a left divisor of some $u \in S$ and a right divisor of some $v \in S$,
then $S \cup \{w\}$ is inverse-equivalent to $S$. -/
theorem isInverseEquiv_union_singleton_of_divisors {S : Set M} {w u v : M}
    (hu : u ∈ S) (hv : v ∈ S) (hl : IsLeftDivisor w u) (hr : IsRightDivisor w v) :
    IsInverseEquiv (S ∪ {w}) S := by
  refine ⟨fun z hz ↦ AdjoinInv.isUnit_of_mem (S ∪ {w}) (Or.inl hz), fun z hz ↦ ?_⟩
  rcases hz with hzS | rfl
  · exact AdjoinInv.isUnit_of_mem S hzS
  · rcases hl with ⟨q, rfl⟩; rcases hr with ⟨p, hvp⟩
    have hw_right : IsRightInvertible (AdjoinInv.of S z) :=
      (IsUnit.isRightInvertible (AdjoinInv.isUnit_of_mem S hu)).of_isLeftDivisor
        ⟨AdjoinInv.of S q, map_mul (AdjoinInv.of S) z q⟩
    have hw_left : IsLeftInvertible (AdjoinInv.of S z) :=
      (IsUnit.isLeftInvertible (AdjoinInv.isUnit_of_mem S hv)).of_isRightDivisor
        ⟨AdjoinInv.of S p, by rw [hvp, map_mul]⟩
    exact isUnit_of_isRightInvertible_of_isLeftInvertible hw_right hw_left

end InverseEquivalence

/-! ### 4. Free Monoid Universal Inverses $\langle X : \mathbf{i}(S)\rangle$ and Word Overlap -/

/-- Embedding of words $\langle X\rangle \to \langle X \oplus S\rangle$ into the left summand of
generators for the free-monoid inverse presentation $\langle X : \mathbf{i}(S)\rangle$. -/
def embedWord (X : Type u) (S : Set (FreeMonoid X)) : FreeMonoid X →* FreeMonoid (X ⊕ S) :=
  FreeMonoid.map Sum.inl
lemma embedWord_def (X : Type u) (S : Set (FreeMonoid X)) :
    embedWord X S = FreeMonoid.map Sum.inl := rfl
@[simp, grind =] lemma embedWord_of (X : Type u) (S : Set (FreeMonoid X)) (x : X) :
    embedWord X S (FreeMonoid.of x) = FreeMonoid.of (.inl x) := rfl
@[simp, grind =] lemma toList_embedWord (X : Type u) (S : Set (FreeMonoid X)) (w : FreeMonoid X) :
    (embedWord X S w).toList = w.toList.map Sum.inl := rfl

/-- `embedWord` preserves word length. -/
theorem length_toList_embedWord (X : Type u) (S : Set (FreeMonoid X)) (w : FreeMonoid X) :
    (embedWord X S w).toList.length = w.toList.length := List.length_map Sum.inl

/-- `embedWord X S` is injective. -/
theorem embedWord_injective (X : Type u) (S : Set (FreeMonoid X)) :
    Function.Injective (embedWord X S) := fun _ _ huv ↦
  FreeMonoid.ext ((List.map_injective_iff.mpr Sum.inl_injective) (congrArg FreeMonoid.toList huv))

/-- `embedWord X S w` equals $1$ if and only if $w = 1$. -/
@[simp, grind =] theorem embedWord_eq_one_iff (X : Type u) (S : Set (FreeMonoid X))
    {w : FreeMonoid X} : embedWord X S w = 1 ↔ w = 1 :=
  (embedWord_injective X S).eq_iff' (map_one _)

/-- Formal inverse generator $\mathbf{i}(s) \in \langle X \oplus S\rangle$ attached to a word
$s \in S$. -/
def invGen {X : Type u} (S : Set (FreeMonoid X)) (s : S) : FreeMonoid (X ⊕ S) :=
  FreeMonoid.of (.inr s)
lemma invGen_def {X : Type u} (S : Set (FreeMonoid X)) (s : S) :
    invGen S s = FreeMonoid.of (.inr s) := rfl
@[simp, grind =] lemma toList_invGen {X : Type u} (S : Set (FreeMonoid X)) (s : S) :
    (invGen S s).toList = [Sum.inr s] := rfl

/-- Defining relations $s \cdot \mathbf{i}(s) = 1$ and $\mathbf{i}(s) \cdot s = 1$ on
`FreeMonoid (X ⊕ S)` for the monoid $\langle X : \mathbf{i}(S)\rangle$. -/
inductive freeAdjoinInvRel (X : Type u) (S : Set (FreeMonoid X)) :
    FreeMonoid (X ⊕ S) → FreeMonoid (X ⊕ S) → Prop
  /-- Right-inverse relation $s \cdot \mathbf{i}(s) = 1$ for $s \in S$. -/
  | mul_inv (s : S) : freeAdjoinInvRel X S (embedWord X S s.1 * invGen S s) 1
  /-- Left-inverse relation $\mathbf{i}(s) \cdot s = 1$ for $s \in S$. -/
  | inv_mul (s : S) : freeAdjoinInvRel X S (invGen S s * embedWord X S s.1) 1

@[simp, grind =] lemma freeAdjoinInvRel_iff {X : Type u} {S : Set (FreeMonoid X)}
    {u v : FreeMonoid (X ⊕ S)} :
    freeAdjoinInvRel X S u v ↔
      (∃ s : S, (u = embedWord X S s.1 * invGen S s ∨ u = invGen S s * embedWord X S s.1) ∧
        v = 1) :=
  ⟨fun h ↦ by cases h with
    | mul_inv s => exact ⟨s, Or.inl rfl, rfl⟩
    | inv_mul s => exact ⟨s, Or.inr rfl, rfl⟩,
   fun ⟨s, h, hv⟩ ↦ hv ▸ h.elim (· ▸ .mul_inv s) (· ▸ .inv_mul s)⟩

/-- The monoid $\langle X : \mathbf{i}(S)\rangle$ presented by generators $X$ together with formal
inverses $\mathbf{i}(s)$ for $s \in S \subseteq \langle X\rangle$ subject to $s \cdot \mathbf{i}(s)
= 1 = \mathbf{i}(s) \cdot s$. -/
def FreeAdjoinInv (X : Type u) (S : Set (FreeMonoid X)) : Type u :=
  PresentedMonoid (freeAdjoinInvRel X S)

namespace FreeAdjoinInv

variable {X : Type u}

/-- Monoid structure on $\langle X : \mathbf{i}(S)\rangle$. -/
instance instMonoid (S : Set (FreeMonoid X)) : Monoid (FreeAdjoinInv X S) :=
  inferInstanceAs (Monoid (PresentedMonoid (freeAdjoinInvRel X S)))

/-- Inhabited instance on $\langle X : \mathbf{i}(S)\rangle$ pointed at $1$. -/
instance instInhabited (S : Set (FreeMonoid X)) : Inhabited (FreeAdjoinInv X S) := ⟨1⟩

/-- Quotient homomorphism $\langle X \oplus S\rangle \to \langle X : \mathbf{i}(S)\rangle$ from
formal words in generators and formal inverses. -/
def mk (S : Set (FreeMonoid X)) : FreeMonoid (X ⊕ S) →* FreeAdjoinInv X S :=
  PresentedMonoid.mk (freeAdjoinInvRel X S)

/-- Two formal words represent the same element of $\langle X : \mathbf{i}(S)\rangle$ if and only if
they are related by the congruence generated by `freeAdjoinInvRel X S`. -/
theorem mk_eq_mk_iff {S : Set (FreeMonoid X)} {u v : FreeMonoid (X ⊕ S)} :
    mk S u = mk S v ↔ conGen (freeAdjoinInvRel X S) u v := PresentedMonoid.mk_eq_mk_iff

/-- `FreeAdjoinInv.mk S` is surjective. -/
theorem mk_surjective (S : Set (FreeMonoid X)) : Function.Surjective (mk S) :=
  PresentedMonoid.surjective_mk

/-- Canonical monoid homomorphism $\langle X\rangle \to \langle X : \mathbf{i}(S)\rangle$. -/
def of (S : Set (FreeMonoid X)) : FreeMonoid X →* FreeAdjoinInv X S :=
  (mk S).comp (embedWord X S)
lemma of_def (S : Set (FreeMonoid X)) : of S = (mk S).comp (embedWord X S) := rfl
@[simp, grind =] lemma mk_embedWord (S : Set (FreeMonoid X)) (w : FreeMonoid X) :
    mk S (embedWord X S w) = of S w := rfl

/-- Image in $\langle X : \mathbf{i}(S)\rangle$ of a single generator $x \in X$. -/
def ofGen (S : Set (FreeMonoid X)) (x : X) : FreeAdjoinInv X S := of S (FreeMonoid.of x)
lemma ofGen_def (S : Set (FreeMonoid X)) (x : X) : ofGen S x = of S (FreeMonoid.of x) := rfl

/-- Universally adjoined inverse $\mathbf{i}(s) \in \langle X : \mathbf{i}(S)\rangle$ for
$s \in S$. -/
def inv (S : Set (FreeMonoid X)) (s : S) : FreeAdjoinInv X S := mk S (invGen S s)
lemma inv_def (S : Set (FreeMonoid X)) (s : S) : inv S s = mk S (invGen S s) := rfl
@[simp, grind =] lemma mk_invGen (S : Set (FreeMonoid X)) (s : S) : mk S (invGen S s) = inv S s :=
  rfl

/-- Right-inverse identity $s \cdot \mathbf{i}(s) = 1$ in $\langle X : \mathbf{i}(S)\rangle$. -/
@[simp, grind =] theorem of_mul_inv (S : Set (FreeMonoid X)) (s : S) : of S s.1 * inv S s = 1 := by
  change mk S (embedWord X S s.1) * mk S (invGen S s) = mk S 1
  rw [← map_mul]; exact PresentedMonoid.mk_eq_mk_of_rel (freeAdjoinInvRel.mul_inv s)

/-- Left-inverse identity $\mathbf{i}(s) \cdot s = 1$ in $\langle X : \mathbf{i}(S)\rangle$. -/
@[simp, grind =] theorem inv_mul_of (S : Set (FreeMonoid X)) (s : S) : inv S s * of S s.1 = 1 := by
  change mk S (invGen S s) * mk S (embedWord X S s.1) = mk S 1
  rw [← map_mul]; exact PresentedMonoid.mk_eq_mk_of_rel (freeAdjoinInvRel.inv_mul s)

/-- Bundled unit in $\langle X : \mathbf{i}(S)\rangle^\times$ attached to $w \in S$. -/
def unitOfMem (S : Set (FreeMonoid X)) {w : FreeMonoid X} (hw : w ∈ S) :
    (FreeAdjoinInv X S)ˣ where
  val := of S w
  inv := inv S ⟨w, hw⟩
  val_inv := of_mul_inv S ⟨w, hw⟩
  inv_val := inv_mul_of S ⟨w, hw⟩

@[simp, grind =] lemma val_unitOfMem (S : Set (FreeMonoid X)) {w : FreeMonoid X} (hw : w ∈ S) :
    (unitOfMem S hw : FreeAdjoinInv X S) = of S w := rfl
@[simp, grind =] lemma val_inv_unitOfMem (S : Set (FreeMonoid X)) {w : FreeMonoid X} (hw : w ∈ S) :
    (↑(unitOfMem S hw)⁻¹ : FreeAdjoinInv X S) = inv S ⟨w, hw⟩ := rfl

/-- Every word $w \in S$ maps to a two-sided unit in $\langle X : \mathbf{i}(S)\rangle$. -/
theorem isUnit_of_mem (S : Set (FreeMonoid X)) {w : FreeMonoid X} (hw : w ∈ S) :
    IsUnit (of S w) := ⟨unitOfMem S hw, rfl⟩

/-- Monoid homomorphisms out of $\langle X : \mathbf{i}(S)\rangle$ are uniquely determined by their
precomposition with `FreeAdjoinInv.of S`. -/
@[ext] theorem hom_ext {N : Type v} [Monoid N] {S : Set (FreeMonoid X)}
    {f g : FreeAdjoinInv X S →* N} (h : f.comp (of S) = g.comp (of S)) : f = g := by
  refine PresentedMonoid.ext (freeAdjoinInvRel X S) fun z ↦ ?_
  rcases z with x | s
  · exact DFunLike.congr_fun h (FreeMonoid.of x)
  · have hs : f (of S s.1) = g (of S s.1) := DFunLike.congr_fun h s.1
    have hl : g (inv S s) * f (of S s.1) = 1 := by rw [hs, ← map_mul, inv_mul_of, map_one]
    have hr : f (of S s.1) * f (inv S s) = 1 := by rw [← map_mul, of_mul_inv, map_one]
    exact (eq_of_left_inv_of_right_inv hl hr).symm

private lemma liftAux_embedWord {N : Type v} [Monoid N] {S : Set (FreeMonoid X)}
    (φ : FreeMonoid X →* N) (invMap : S → N) (w : FreeMonoid X) :
    FreeMonoid.lift (Sum.elim (fun x ↦ φ (FreeMonoid.of x)) invMap) (embedWord X S w) = φ w :=
  DFunLike.congr_fun (FreeMonoid.hom_eq fun _ ↦ rfl :
    (FreeMonoid.lift (Sum.elim (fun x ↦ φ (FreeMonoid.of x)) invMap)).comp (embedWord X S) = φ) w

/-- Universal property of $\langle X : \mathbf{i}(S)\rangle$: any monoid homomorphism $\varphi :
\langle X\rangle \to N$ sending every word of $S$ to a unit in $N$ extends to
$\langle X : \mathbf{i}(S)\rangle \to N$. -/
noncomputable def lift {N : Type v} [Monoid N] (S : Set (FreeMonoid X)) (φ : FreeMonoid X →* N)
    (hφ : ∀ w ∈ S, IsUnit (φ w)) : FreeAdjoinInv X S →* N :=
  PresentedMonoid.lift
    (Sum.elim (fun x ↦ φ (FreeMonoid.of x)) fun s : S ↦ ↑((hφ s.1 s.2).unit⁻¹))
    fun a b hab ↦ by
      rcases hab with ⟨s⟩ | ⟨s⟩
      · simp only [map_mul, liftAux_embedWord, invGen_def, FreeMonoid.lift_eval_of, Sum.elim_inr,
          IsUnit.mul_val_inv, map_one]
      · simp only [map_mul, liftAux_embedWord, invGen_def, FreeMonoid.lift_eval_of, Sum.elim_inr,
          IsUnit.val_inv_mul, map_one]

@[simp, grind =] lemma lift_comp_of {N : Type v} [Monoid N] (S : Set (FreeMonoid X))
    (φ : FreeMonoid X →* N) (hφ : ∀ w ∈ S, IsUnit (φ w)) : (lift S φ hφ).comp (of S) = φ :=
  FreeMonoid.hom_eq fun _ ↦ rfl
@[simp, grind =] lemma lift_of {N : Type v} [Monoid N] (S : Set (FreeMonoid X))
    (φ : FreeMonoid X →* N) (hφ : ∀ w ∈ S, IsUnit (φ w)) (w : FreeMonoid X) :
    lift S φ hφ (of S w) = φ w := DFunLike.congr_fun (lift_comp_of S φ hφ) w
@[simp, grind =] lemma lift_inv {N : Type v} [Monoid N] (S : Set (FreeMonoid X))
    (φ : FreeMonoid X →* N) (hφ : ∀ w ∈ S, IsUnit (φ w)) (s : S) :
    lift S φ hφ (inv S s) = ↑((hφ s.1 s.2).unit⁻¹) := rfl

/-- Uniqueness of the universal lift out of $\langle X : \mathbf{i}(S)\rangle$. -/
theorem lift_unique {N : Type v} [Monoid N] {S : Set (FreeMonoid X)} {φ : FreeMonoid X →* N}
    (hφ : ∀ w ∈ S, IsUnit (φ w)) {f : FreeAdjoinInv X S →* N} (hf : f.comp (of S) = φ) :
    f = lift S φ hφ :=
  hom_ext (hf.trans (lift_comp_of S φ hφ).symm)

/-- Canonical monoid homomorphism $\langle X : \mathbf{i}(S)\rangle \to
\langle X : \mathbf{i}(S')\rangle$ induced by an inclusion $S \subseteq S'$. -/
def mapSubset {S S' : Set (FreeMonoid X)} (h : S ⊆ S') :
    FreeAdjoinInv X S →* FreeAdjoinInv X S' :=
  PresentedMonoid.lift
    (Sum.elim (fun x ↦ of S' (FreeMonoid.of x)) fun s : S ↦ inv S' ⟨s.1, h s.2⟩)
    fun a b hab ↦ by
      rcases hab with ⟨s⟩ | ⟨s⟩
      · simp only [map_mul, liftAux_embedWord, invGen_def, FreeMonoid.lift_eval_of, Sum.elim_inr,
          map_one]
        exact of_mul_inv S' ⟨s.1, h s.2⟩
      · simp only [map_mul, liftAux_embedWord, invGen_def, FreeMonoid.lift_eval_of, Sum.elim_inr,
          map_one]
        exact inv_mul_of S' ⟨s.1, h s.2⟩

@[simp, grind =] lemma mapSubset_comp_of {S S' : Set (FreeMonoid X)} (h : S ⊆ S') :
    (mapSubset h).comp (of S) = of S' := FreeMonoid.hom_eq fun _ ↦ rfl
@[simp, grind =] lemma mapSubset_of {S S' : Set (FreeMonoid X)} (h : S ⊆ S') (w : FreeMonoid X) :
    mapSubset h (of S w) = of S' w := DFunLike.congr_fun (mapSubset_comp_of h) w
@[simp, grind =] lemma mapSubset_inv {S S' : Set (FreeMonoid X)} (h : S ⊆ S') (s : S) :
    mapSubset h (inv S s) = inv S' ⟨s.1, h s.2⟩ := rfl

private lemma lift_freeGroupOf_ofList (l : List X) :
    FreeMonoid.lift (FreeGroup.of : X → FreeGroup X) (FreeMonoid.ofList l) =
      FreeGroup.mk (l.map fun x ↦ (x, true)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, ih]; rfl

private lemma isReduced_map_true :
    ∀ l : List X, FreeGroup.IsReduced (l.map fun x ↦ (x, true))
  | [] => .nil
  | [_] => .singleton
  | _ :: y :: ys => FreeGroup.isReduced_cons_cons.mpr ⟨fun _ ↦ rfl, isReduced_map_true (y :: ys)⟩

private lemma freeMonoid_lift_freeGroupOf_injective :
    Function.Injective (FreeMonoid.lift (FreeGroup.of : X → FreeGroup X)) := by
  intro u v huv
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v,
    lift_freeGroupOf_ofList, lift_freeGroupOf_ofList, FreeGroup.Red.exact] at huv
  rcases huv with ⟨L, huL, hvL⟩
  have hmap : (u.toList.map fun x ↦ (x, true)) = (v.toList.map fun x ↦ (x, true)) :=
    (((isReduced_map_true u.toList).red_iff_eq).mp huL).symm.trans
      (((isReduced_map_true v.toList).red_iff_eq).mp hvL)
  exact FreeMonoid.ext ((List.map_injective_iff.mpr fun _ _ h ↦ (Prod.mk.inj h).1) hmap)

/-- The canonical homomorphism $\langle X\rangle \to \langle X : \mathbf{i}(S)\rangle$ is injective
for every generating type $X$ and every subset $S \subseteq \langle X\rangle$. -/
theorem of_injective (S : Set (FreeMonoid X)) : Function.Injective (of S) := by
  let ψ : FreeMonoid X →* FreeGroup X := FreeMonoid.lift FreeGroup.of
  let Φ : FreeAdjoinInv X S →* FreeGroup X := lift S ψ fun w _ ↦ Group.isUnit (ψ w)
  intro u v huv
  exact freeMonoid_lift_freeGroupOf_injective (by simpa only [Φ, lift_of] using congrArg Φ huv)

end FreeAdjoinInv

/-- Canonical monoid isomorphism $\langle X : \mathbf{i}(S)\rangle \simeq^*
\langle X\rangle\langle \mathbf{i}(S)\rangle$ identifying the free-monoid inverse presentation with
the general universal-inverse construction on `FreeMonoid X`. -/
noncomputable def freeAdjoinInvMulEquiv (X : Type u) (S : Set (FreeMonoid X)) :
    FreeAdjoinInv X S ≃* AdjoinInv (FreeMonoid X) S :=
  let toFun : FreeAdjoinInv X S →* AdjoinInv (FreeMonoid X) S :=
    PresentedMonoid.lift
      (Sum.elim (fun x ↦ AdjoinInv.of S (FreeMonoid.of x)) (AdjoinInv.inv S))
      fun a b hab ↦ by
        rcases hab with ⟨s⟩ | ⟨s⟩
        · simp only [map_mul, FreeAdjoinInv.liftAux_embedWord, invGen_def,
            FreeMonoid.lift_eval_of, Sum.elim_inr, AdjoinInv.of_mul_inv, map_one]
        · simp only [map_mul, FreeAdjoinInv.liftAux_embedWord, invGen_def,
            FreeMonoid.lift_eval_of, Sum.elim_inr, AdjoinInv.inv_mul_of, map_one]
  let invFun : AdjoinInv (FreeMonoid X) S →* FreeAdjoinInv X S :=
    PresentedMonoid.lift (Sum.elim (FreeAdjoinInv.of S) (FreeAdjoinInv.inv S)) fun a b hab ↦ by
      rcases hab with _ | ⟨x, y⟩ | ⟨s⟩ | ⟨s⟩
      · simp only [FreeMonoid.lift_eval_of, Sum.elim_inl, map_one]
      · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl]
      · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl, Sum.elim_inr,
          FreeAdjoinInv.of_mul_inv, map_one]
      · simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inl, Sum.elim_inr,
          FreeAdjoinInv.inv_mul_of, map_one]
  have hto_of : toFun.comp (FreeAdjoinInv.of S) = AdjoinInv.of S := FreeMonoid.hom_eq fun _ ↦ rfl
  have hinv_of : invFun.comp (AdjoinInv.of S) = FreeAdjoinInv.of S := MonoidHom.ext fun _ ↦ rfl
  MonoidHom.toMulEquiv toFun invFun
    (FreeAdjoinInv.hom_ext (by rw [MonoidHom.comp_assoc, hto_of, hinv_of, MonoidHom.id_comp]))
    (AdjoinInv.hom_ext (by rw [MonoidHom.comp_assoc, hinv_of, hto_of, MonoidHom.id_comp]))

@[simp, grind =] lemma freeAdjoinInvMulEquiv_of (X : Type u) (S : Set (FreeMonoid X))
    (w : FreeMonoid X) : freeAdjoinInvMulEquiv X S (FreeAdjoinInv.of S w) = AdjoinInv.of S w :=
  DFunLike.congr_fun (FreeMonoid.hom_eq fun _ ↦ rfl :
    (freeAdjoinInvMulEquiv X S).toMonoidHom.comp (FreeAdjoinInv.of S) = AdjoinInv.of S) w
@[simp, grind =] lemma freeAdjoinInvMulEquiv_inv (X : Type u) (S : Set (FreeMonoid X)) (s : S) :
    freeAdjoinInvMulEquiv X S (FreeAdjoinInv.inv S s) = AdjoinInv.inv S s := rfl
@[simp, grind =] lemma freeAdjoinInvMulEquiv_symm_of (X : Type u) (S : Set (FreeMonoid X))
    (w : FreeMonoid X) :
    (freeAdjoinInvMulEquiv X S).symm (AdjoinInv.of S w) = FreeAdjoinInv.of S w := rfl
@[simp, grind =] lemma freeAdjoinInvMulEquiv_symm_inv (X : Type u) (S : Set (FreeMonoid X))
    (s : S) : (freeAdjoinInvMulEquiv X S).symm (AdjoinInv.inv S s) = FreeAdjoinInv.inv S s := rfl

/-- Characterization of `IsInverseEquiv` on subsets of `FreeMonoid X` directly in terms of units in
`FreeAdjoinInv X S` and `FreeAdjoinInv X S'`. -/
theorem isInverseEquiv_freeMonoid_iff {X : Type u} {S S' : Set (FreeMonoid X)} :
    IsInverseEquiv S S' ↔
      (∀ w ∈ S', IsUnit (FreeAdjoinInv.of S w)) ∧ (∀ w ∈ S, IsUnit (FreeAdjoinInv.of S' w)) := by
  simp only [isInverseEquiv_iff]
  refine and_congr (forall₂_congr fun w _ ↦ ?_) (forall₂_congr fun w _ ↦ ?_)
  · rw [← freeAdjoinInvMulEquiv_of X S w]; exact MulEquiv.isUnit_map (freeAdjoinInvMulEquiv X S)
  · rw [← freeAdjoinInvMulEquiv_of X S' w]; exact MulEquiv.isUnit_map (freeAdjoinInvMulEquiv X S')

/-- Canonical monoid isomorphism $\langle X : \mathbf{i}(S)\rangle \simeq^*
\langle X : \mathbf{i}(S')\rangle$ associated to inverse-equivalent subsets $S, S' \subseteq
\langle X\rangle$. -/
noncomputable def IsInverseEquiv.freeAdjoinInvMulEquiv {X : Type u} {S S' : Set (FreeMonoid X)}
    (h : IsInverseEquiv S S') : FreeAdjoinInv X S ≃* FreeAdjoinInv X S' :=
  (Papers.arxiv_2510_07617.freeAdjoinInvMulEquiv X S).trans
    (h.adjoinInvMulEquiv.trans (Papers.arxiv_2510_07617.freeAdjoinInvMulEquiv X S').symm)

@[simp, grind =] lemma IsInverseEquiv.freeAdjoinInvMulEquiv_of {X : Type u}
    {S S' : Set (FreeMonoid X)} (h : IsInverseEquiv S S') (w : FreeMonoid X) :
    h.freeAdjoinInvMulEquiv (FreeAdjoinInv.of S w) = FreeAdjoinInv.of S' w := by
  simp only [IsInverseEquiv.freeAdjoinInvMulEquiv, MulEquiv.trans_apply,
    Papers.arxiv_2510_07617.freeAdjoinInvMulEquiv_of, IsInverseEquiv.adjoinInvMulEquiv_of,
    Papers.arxiv_2510_07617.freeAdjoinInvMulEquiv_symm_of]
@[simp, grind =] lemma IsInverseEquiv.freeAdjoinInvMulEquiv_comp_of {X : Type u}
    {S S' : Set (FreeMonoid X)} (h : IsInverseEquiv S S') :
    (h.freeAdjoinInvMulEquiv : FreeAdjoinInv X S →* FreeAdjoinInv X S').comp
      (FreeAdjoinInv.of S) = FreeAdjoinInv.of S' :=
  MonoidHom.ext h.freeAdjoinInvMulEquiv_of
@[simp, grind =] lemma IsInverseEquiv.freeAdjoinInvMulEquiv_symm_of {X : Type u}
    {S S' : Set (FreeMonoid X)} (h : IsInverseEquiv S S') (w : FreeMonoid X) :
    h.freeAdjoinInvMulEquiv.symm (FreeAdjoinInv.of S' w) = FreeAdjoinInv.of S w := by
  simp only [IsInverseEquiv.freeAdjoinInvMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    Papers.arxiv_2510_07617.freeAdjoinInvMulEquiv_of, IsInverseEquiv.adjoinInvMulEquiv_symm_of,
    Papers.arxiv_2510_07617.freeAdjoinInvMulEquiv_symm_of]

/-- Inverse-equivalent subsets $S, S' \subseteq \langle X\rangle$ invert the exact same words in
$\langle X : \mathbf{i}(S)\rangle$ and $\langle X : \mathbf{i}(S')\rangle$. -/
theorem IsInverseEquiv.isUnit_freeAdjoinInv_of_iff {X : Type u} {S S' : Set (FreeMonoid X)}
    (h : IsInverseEquiv S S') (w : FreeMonoid X) :
    IsUnit (FreeAdjoinInv.of S w) ↔ IsUnit (FreeAdjoinInv.of S' w) := by
  rw [← h.freeAdjoinInvMulEquiv_of w]; exact (MulEquiv.isUnit_map h.freeAdjoinInvMulEquiv).symm

section WordOverlap

variable {X : Type u}

/-- Directed word overlap: $u$ overlaps $v$ on the right if $u = a b$ and $v = b c$ for words
$a, b, c \in \langle X\rangle$ with $b \ne 1$ and at most one of $a, c$ equal to $1$. -/
def OverlapsRight (u v : FreeMonoid X) : Prop :=
  ∃ a b c : FreeMonoid X, b ≠ 1 ∧ (a ≠ 1 ∨ c ≠ 1) ∧ u = a * b ∧ v = b * c
lemma overlapsRight_def (u v : FreeMonoid X) :
    OverlapsRight u v =
      (∃ a b c : FreeMonoid X, b ≠ 1 ∧ (a ≠ 1 ∨ c ≠ 1) ∧ u = a * b ∧ v = b * c) := rfl
@[simp, grind =] lemma overlapsRight_iff {u v : FreeMonoid X} :
    OverlapsRight u v ↔
      ∃ a b c : FreeMonoid X, b ≠ 1 ∧ (a ≠ 1 ∨ c ≠ 1) ∧ u = a * b ∧ v = b * c := Iff.rfl

/-- Two words $u, v \in \langle X\rangle$ overlap if either $u$ overlaps $v$ on the right or $v$
overlaps $u$ on the right. -/
def WordsOverlap (u v : FreeMonoid X) : Prop := OverlapsRight u v ∨ OverlapsRight v u
lemma wordsOverlap_def (u v : FreeMonoid X) :
    WordsOverlap u v = (OverlapsRight u v ∨ OverlapsRight v u) := rfl
@[simp, grind =] lemma wordsOverlap_iff {u v : FreeMonoid X} :
    WordsOverlap u v ↔ OverlapsRight u v ∨ OverlapsRight v u := Iff.rfl

/-- Word overlap is symmetric. -/
theorem WordsOverlap.symm {u v : FreeMonoid X} (h : WordsOverlap u v) : WordsOverlap v u :=
  Or.symm h

/-- Symmetry equivalence for `WordsOverlap`. -/
theorem wordsOverlap_comm {u v : FreeMonoid X} : WordsOverlap u v ↔ WordsOverlap v u :=
  ⟨WordsOverlap.symm, WordsOverlap.symm⟩

private lemma mul_ne_one_of_right_ne_one {a b : FreeMonoid X} (hb : b ≠ 1) : a * b ≠ 1 :=
  fun hab ↦ hb (FreeMonoid.ext (List.append_eq_nil_iff.mp (congrArg FreeMonoid.toList hab)).2)

private lemma mul_ne_one_of_left_ne_one {b c : FreeMonoid X} (hb : b ≠ 1) : b * c ≠ 1 :=
  fun hbc ↦ hb (FreeMonoid.ext (List.append_eq_nil_iff.mp (congrArg FreeMonoid.toList hbc)).1)

/-- The left factor in any overlapping pair of words is non-identity. -/
theorem WordsOverlap.ne_one_left {u v : FreeMonoid X} (h : WordsOverlap u v) : u ≠ 1 := by
  rcases h with ⟨_, b, _, hb, _, rfl, _⟩ | ⟨_, b, _, hb, _, _, rfl⟩
  · exact mul_ne_one_of_right_ne_one hb
  · exact mul_ne_one_of_left_ne_one hb

/-- The right factor in any overlapping pair of words is non-identity. -/
theorem WordsOverlap.ne_one_right {u v : FreeMonoid X} (h : WordsOverlap u v) : v ≠ 1 :=
  h.symm.ne_one_left

/-- Directed noninclusive word overlap: $u = a b$ and $v = b c$ with $a \ne 1$, $b \ne 1$, and
$c \ne 1$. -/
def OverlapsNoninclusivelyRight (u v : FreeMonoid X) : Prop :=
  ∃ a b c : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ u = a * b ∧ v = b * c
lemma overlapsNoninclusivelyRight_def (u v : FreeMonoid X) :
    OverlapsNoninclusivelyRight u v =
      (∃ a b c : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ u = a * b ∧ v = b * c) := rfl
@[simp, grind =] lemma overlapsNoninclusivelyRight_iff {u v : FreeMonoid X} :
    OverlapsNoninclusivelyRight u v ↔
      ∃ a b c : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ u = a * b ∧ v = b * c := Iff.rfl

/-- Directed noninclusive overlap implies directed overlap. -/
theorem OverlapsNoninclusivelyRight.overlapsRight {u v : FreeMonoid X}
    (h : OverlapsNoninclusivelyRight u v) : OverlapsRight u v := by
  rcases h with ⟨a, b, c, ha, hb, _, hu, hv⟩; exact ⟨a, b, c, hb, Or.inl ha, hu, hv⟩

/-- Two words $u, v \in \langle X\rangle$ overlap noninclusively if one can be written $a b$ and
the other $b c$ with $a \ne 1$, $b \ne 1$, and $c \ne 1$. -/
def WordsOverlapNoninclusively (u v : FreeMonoid X) : Prop :=
  OverlapsNoninclusivelyRight u v ∨ OverlapsNoninclusivelyRight v u
lemma wordsOverlapNoninclusively_def (u v : FreeMonoid X) :
    WordsOverlapNoninclusively u v =
      (OverlapsNoninclusivelyRight u v ∨ OverlapsNoninclusivelyRight v u) := rfl
@[simp, grind =] lemma wordsOverlapNoninclusively_iff {u v : FreeMonoid X} :
    WordsOverlapNoninclusively u v ↔
      OverlapsNoninclusivelyRight u v ∨ OverlapsNoninclusivelyRight v u := Iff.rfl

/-- Noninclusive word overlap is symmetric. -/
theorem WordsOverlapNoninclusively.symm {u v : FreeMonoid X}
    (h : WordsOverlapNoninclusively u v) : WordsOverlapNoninclusively v u := Or.symm h

/-- Noninclusive word overlap implies word overlap. -/
theorem WordsOverlapNoninclusively.wordsOverlap {u v : FreeMonoid X}
    (h : WordsOverlapNoninclusively u v) : WordsOverlap u v :=
  h.imp OverlapsNoninclusivelyRight.overlapsRight OverlapsNoninclusivelyRight.overlapsRight

/-- A subset $T \subseteq \langle X\rangle$ is overlap-free if $T \subseteq \langle X\rangle
\setminus \{1\}$ and no pair of words in $T$ (distinct or equal) overlap. -/
def IsOverlapFreeSet (T : Set (FreeMonoid X)) : Prop :=
  (∀ w ∈ T, w ≠ 1) ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ WordsOverlap u v
lemma isOverlapFreeSet_def (T : Set (FreeMonoid X)) :
    IsOverlapFreeSet T = ((∀ w ∈ T, w ≠ 1) ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ WordsOverlap u v) := rfl
@[simp, grind =] lemma isOverlapFreeSet_iff {T : Set (FreeMonoid X)} :
    IsOverlapFreeSet T ↔ (∀ w ∈ T, w ≠ 1) ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ WordsOverlap u v := Iff.rfl

/-- Every word in an overlap-free set is distinct from $1$. -/
theorem IsOverlapFreeSet.ne_one {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {w : FreeMonoid X} (hw : w ∈ T) : w ≠ 1 := hT.1 w hw

/-- No two words (distinct or equal) in an overlap-free set overlap. -/
theorem IsOverlapFreeSet.not_wordsOverlap {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {u v : FreeMonoid X} (hu : u ∈ T) (hv : v ∈ T) : ¬ WordsOverlap u v := hT.2 u hu v hv

/-- Overlap-freeness is hereditary under taking subsets. -/
theorem IsOverlapFreeSet.subset {T T' : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (hsub : T' ⊆ T) : IsOverlapFreeSet T' :=
  ⟨fun w hw ↦ hT.1 w (hsub hw), fun u hu v hv ↦ hT.2 u (hsub hu) v (hsub hv)⟩

/-- The empty subset of $\langle X\rangle$ is overlap-free. -/
theorem isOverlapFreeSet_empty : IsOverlapFreeSet (∅ : Set (FreeMonoid X)) :=
  ⟨fun _ h ↦ False.elim h, fun _ h _ _ ↦ False.elim h⟩

/-- Every singleton $\{x\}$ consisting of a single generator $x \in X$ is overlap-free. -/
theorem isOverlapFreeSet_singleton_of (x : X) :
    IsOverlapFreeSet ({FreeMonoid.of x} : Set (FreeMonoid X)) := by
  refine ⟨fun w hw ↦ hw ▸ FreeMonoid.of_ne_one x, fun u hu v hv hov ↦ ?_⟩
  rcases hu with rfl; rcases hv with rfl
  rcases hov.elim id id with ⟨a, b, c, hb, hac, hab, hbc⟩
  have hlen_b : b.toList.length ≠ 0 :=
    mt List.length_eq_zero_iff.mp (fun h ↦ hb (FreeMonoid.ext h))
  have hlen1 : 1 = a.toList.length + b.toList.length := by
    simpa using congrArg (fun w : FreeMonoid X ↦ w.toList.length) hab
  have hlen2 : 1 = b.toList.length + c.toList.length := by
    simpa using congrArg (fun w : FreeMonoid X ↦ w.toList.length) hbc
  rcases hac with ha | hc
  · exact ha (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  · exact hc (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))

/-- For any generators $x, y \in X$, the word $x y x$ overlaps itself. -/
theorem wordsOverlap_mul_mid_self (x y : X) :
    WordsOverlap (FreeMonoid.of x * .of y * .of x) (FreeMonoid.of x * .of y * .of x) :=
  Or.inl ⟨FreeMonoid.of x * .of y, .of x, .of y * .of x, FreeMonoid.of_ne_one x,
    Or.inl (mul_ne_one_of_left_ne_one (FreeMonoid.of_ne_one x)), rfl, mul_assoc _ _ _⟩

/-- For any generator $x \in X$, the square word $x x$ overlaps itself. -/
theorem wordsOverlap_sq_self (x : X) :
    WordsOverlap (FreeMonoid.of x * .of x) (FreeMonoid.of x * .of x) :=
  Or.inl ⟨FreeMonoid.of x, .of x, .of x, FreeMonoid.of_ne_one x,
    Or.inl (FreeMonoid.of_ne_one x), rfl, rfl⟩

end WordOverlap

end Papers.arxiv_2510_07617
