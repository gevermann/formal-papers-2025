module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Schmutz, Michael Tait, "Cardinalities
   of $g$-difference sets", arXiv:2501.11736 (v1), https://arxiv.org/abs/2501.11736v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Difference Bases, Sum Bases, Bounded-Representation Sets, and Crude Bounds

Foundational definitions and elementary bounds for $g$-difference sets, $g$-difference bases,
bounded-difference sets, and their additive-sum counterparts from Eric Schmutz and Michael Tait,
*Cardinalities of $g$-difference sets* (`arXiv:2501.11736v1`), proved under standard Lean axioms.

## Main declarations

* `diffRep`: difference representation count $r_{A - A}(d)$ with counting, symmetry, translation,
  equivalence, and product lemmas.
* `IsDiffBasisFor`, `IsDiffBasis`, `eta`, `etaGroup`, `etaInt`: $g$-difference bases and
  minimum basis size functions $\eta_g(S)$, $\eta_g(G)$, $\eta_g(n)$.
* `isDiffBasisFor_product`, `isDiffBasis_product`, `etaGroup_prod_le`: product stability.
* `IsBoundedDiffSet`, `alpha`, `alphaInt`, `not_bddAbove_unrestricted_alpha_Icc`,
  `not_bddAbove_unrestricted_alpha_all`: bounded-difference sets and Errata 1 counterexamples.
* `mul_card_le_card_of_preimage_ge`, `sqrt_two_mul_le_etaInt_div_sqrt`, `redeiRenyiBasis`,
  `shiftBasis`, `etaInt_div_sqrt_le`, `etaInt_one_le_and_le_mul`: Subsection 2.1 crude bounds.
* `sumRep`, `IsSumBasisFor`, `IsSumBasis`, `nu`, `nuGroup`, `nuInt`, `IsBoundedSumSet`, `beta`,
  `betaInt`, `isAddSidon_coe_iff_forall_ne_zero_diffRep_le_one`,
  `isAddSidon_coe_iff_forall_sumRep_le_two`, `alphaInt_one_eq_betaInt_two`,
  `nuGroup_eq_etaGroup_of_add_self_eq_zero`: Section 5.1 sum representations and Sidon
  equivalences.

## Source correspondence

* Section 1 (`arXiv:2501.11736v1`, lines 84–101, 120): `diffRep`, `IsDiffBasisFor`,
  `IsDiffBasis`, `eta`, `etaGroup`, `etaInt`, `IsBoundedDiffSet`, `alpha`, `alphaInt`.
* Section 2.1: `mul_card_le_card_of_preimage_ge`,
  `sqrt_two_mul_le_etaInt_div_sqrt`, `redeiRenyiStep`, `redeiRenyiBasis`, `card_redeiRenyiBasis`,
  `isDiffBasisFor_redeiRenyiBasis`, `shiftBasis`, `isDiffBasisFor_shiftBasis`,
  `etaInt_div_sqrt_le`, `etaInt_one_le_and_le_mul`.
* Section 3: `isDiffBasis_product`, `etaGroup_prod_le`.
* Section 5.1 (lines 716–731, 763): `sumRep`, `IsSumBasisFor`, `IsSumBasis`, `nu`, `nuGroup`,
  `nuInt`, `IsBoundedSumSet`, `beta`, `betaInt`, `isAddSidon_coe_iff_forall_ne_zero_diffRep_le_one`,
  `isAddSidon_coe_iff_forall_sumRep_le_two`, `alphaInt_one_eq_betaInt_two`,
  `nuGroup_eq_etaGroup_of_add_self_eq_zero`.

## Formalization Notes

* Section 1 (lines 99–101 of `arXiv:2501.11736v1`) writes $\alpha_g(S)$ with $A \subseteq G$
  rather than $A \subseteq S$, contrary to the abstract (lines 71–72) and Section 4 (lines 600,
  677, 696). Without $A \subseteq S$, the set of cardinalities is unbounded above for all
  $g, n \ge 1$ (`not_bddAbove_unrestricted_alpha_Icc`, `not_bddAbove_unrestricted_alpha_all`).
-/

@[expose] public section

namespace Papers.arxiv_2501_11736

open Finset
open scoped Pointwise

section DiffRep

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Difference representation count $r_{A - A}(d)$ of `A : Finset G` at `d : G`. -/
noncomputable def diffRep (A : Finset G) (d : G) : ℕ :=
  Set.ncard {p : G × G | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = d}

/-- Definitional equality unfolding `diffRep`. -/
theorem diffRep_def (A : Finset G) (d : G) :
    diffRep A d = Set.ncard {p : G × G | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = d} := rfl

/-- Characterization of `diffRep` as a filtered product cardinality when `[DecidableEq G]`. -/
theorem diffRep_eq_card_filter [DecidableEq G] (A : Finset G) (d : G) :
    diffRep A d = #((A ×ˢ A).filter fun p ↦ p.1 - p.2 = d) := by
  rw [diffRep_def, ← Set.ncard_coe_finset]; congr 1; ext ⟨a, b⟩; simp [and_assoc]

/-- Relation between `diffRep` and Mathlib's `A.addConvolution (-A)`. -/
theorem diffRep_eq_addConvolution_neg [DecidableEq G] (A : Finset G) (d : G) :
    diffRep A d = A.addConvolution (-A) d := by
  rw [diffRep_eq_card_filter, Finset.card_sub_eq]

/-- The empty finset has zero difference representations at every element. -/
@[simp] theorem diffRep_empty (d : G) : diffRep (∅ : Finset G) d = 0 := by
  classical simp [diffRep_eq_card_filter]

/-- The number of difference representations of `0` from `A` equals `#A`. -/
theorem diffRep_zero (A : Finset G) : diffRep A 0 = #A := by
  classical
  rw [diffRep_eq_card_filter]
  refine Finset.card_nbij' Prod.fst (fun a ↦ (a, a)) ?_ (fun a ha ↦ by simpa using ha) ?_
    (fun _ _ ↦ rfl)
  · intro ⟨a, b⟩ hab; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
    exact hab.1.1
  · intro ⟨a, b⟩ hab; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      sub_eq_zero] at hab; exact Prod.ext rfl hab.2

/-- Difference representation counts are even: `diffRep A (-d) = diffRep A d`. -/
theorem diffRep_neg (A : Finset G) (d : G) : diffRep A (-d) = diffRep A d := by
  classical
  simp_rw [diffRep_eq_card_filter]
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro ⟨a, b⟩ hab; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab ⊢
    exact ⟨⟨hab.1.2, hab.1.1⟩, by dsimp; rw [← neg_sub a b, hab.2, neg_neg]⟩
  · intro ⟨a, b⟩ hab; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab ⊢
    exact ⟨⟨hab.1.2, hab.1.1⟩, by dsimp; rw [← neg_sub a b, hab.2]⟩

/-- Every element has at most `#A` difference representations from `A`. -/
theorem diffRep_le_card (A : Finset G) (d : G) : diffRep A d ≤ #A := by
  classical rw [diffRep_eq_addConvolution_neg]; exact Finset.addConvolution_le_card_left

/-- For nonempty `B : Finset ℤ` and `0 < x`, `diffRep B x ≤ #B - 1`. -/
theorem diffRep_le_card_sub_one_of_pos {B : Finset ℤ} (hB : B.Nonempty) {x : ℤ} (hx : 0 < x) :
    diffRep B x ≤ #B - 1 := by
  let m : ℤ := B.min' hB; rw [diffRep_eq_card_filter]
  have hinj : (((B ×ˢ B).filter fun p ↦ p.1 - p.2 = x) : Set (ℤ × ℤ)).InjOn Prod.fst := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; exact Prod.ext rfl (by omega)
  have hsub : ((B ×ˢ B).filter fun p ↦ p.1 - p.2 = x).image Prod.fst ⊆ B.erase m := by
    intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨⟨a', b'⟩, hp, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have hmb : m ≤ b' := B.min'_le b' hp.1.2
    exact Finset.mem_erase.mpr ⟨by omega, hp.1.1⟩
  calc #((B ×ˢ B).filter fun p ↦ p.1 - p.2 = x)
      = #(((B ×ˢ B).filter fun p ↦ p.1 - p.2 = x).image Prod.fst) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(B.erase m) := Finset.card_le_card hsub
    _ = #B - 1 := Finset.card_erase_of_mem (B.min'_mem hB)

/-- Every element of a finite abelian group `G` has `Fintype.card G` representations from `univ`. -/
theorem diffRep_univ [Fintype G] (x : G) : diffRep (Finset.univ : Finset G) x = Fintype.card G := by
  classical rw [diffRep_eq_addConvolution_neg]; simp

/-- In a finite abelian group `G`, `∑ d : G, diffRep A d = #A ^ 2`. -/
theorem sum_diffRep_eq_card_sq [Fintype G] (A : Finset G) : ∑ d : G, diffRep A d = #A ^ 2 := by
  classical
  simp_rw [diffRep_eq_card_filter]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 - p.2)
    (s := A ×ˢ A) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_product, sq]

/-- In a finite abelian group `G`, `∑ d ∈ univ.erase 0, diffRep A d = #A * (#A - 1)`. -/
theorem sum_diffRep_erase_zero [Fintype G] [DecidableEq G] (A : Finset G) :
    ∑ d ∈ Finset.univ.erase 0, diffRep A d = #A * (#A - 1) := by
  have hsum := Finset.add_sum_erase Finset.univ (fun d ↦ diffRep A d) (Finset.mem_univ (0 : G))
  rw [sum_diffRep_eq_card_sq, diffRep_zero] at hsum
  have hle : #A ≤ #A ^ 2 := by rw [sq]; exact Nat.le_mul_self #A
  rw [Nat.mul_sub_left_distrib, mul_one, ← sq]; omega

/-- Monotonicity of `diffRep` in the subset `A`. -/
theorem diffRep_mono {A B : Finset G} (hAB : A ⊆ B) (d : G) : diffRep A d ≤ diffRep B d := by
  classical
  simp_rw [diffRep_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hAB hAB))

/-- Positivity characterization of `diffRep A d`. -/
theorem diffRep_pos_iff (A : Finset G) (d : G) :
    0 < diffRep A d ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = d := by
  classical
  rw [diffRep_eq_card_filter, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Vanishing characterization of `diffRep A d`. -/
theorem diffRep_eq_zero_iff (A : Finset G) (d : G) :
    diffRep A d = 0 ↔ ∀ a ∈ A, ∀ b ∈ A, a - b ≠ d := by
  rw [← not_iff_not, ← ne_eq, Nat.ne_zero_iff_zero_lt, diffRep_pos_iff]; push Not; rfl

/-- Left translation invariance of `diffRep`. -/
theorem diffRep_image_add_left [DecidableEq G] (A : Finset G) (t d : G) :
    diffRep (A.image fun a ↦ t + a) d = diffRep A d := by
  simp_rw [diffRep_eq_card_filter]
  refine Finset.card_nbij' (fun p ↦ (p.1 - t, p.2 - t)) (fun p ↦ (t + p.1, t + p.2))
    ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hxy ⊢
    rcases hxy with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hsub⟩
    exact ⟨⟨by simpa using ha, by simpa using hb⟩, by simpa [add_sub_add_left_eq_sub] using hsub⟩
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hab ⊢
    exact ⟨⟨⟨a, hab.1.1, rfl⟩, ⟨b, hab.1.2, rfl⟩⟩, by simpa [add_sub_add_left_eq_sub] using hab.2⟩

/-- Right translation invariance of `diffRep`. -/
theorem diffRep_image_add_right [DecidableEq G] (A : Finset G) (t d : G) :
    diffRep (A.image fun a ↦ a + t) d = diffRep A d := by
  simpa [add_comm] using diffRep_image_add_left A t d

/-- Preservation of `diffRep` under additive group equivalences. -/
theorem diffRep_map_addEquiv (e : G ≃+ H) (A : Finset G) (d : G) :
    diffRep (A.map e.toEmbedding) (e d) = diffRep A d := by
  classical simp_rw [diffRep_eq_card_filter]
  refine Finset.card_nbij' (fun p ↦ (e.symm p.1, e.symm p.2)) (fun p ↦ (e p.1, e p.2))
    ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hxy ⊢
    rcases hxy with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hsub⟩
    exact ⟨⟨by simpa using ha, by simpa using hb⟩,
      by simpa [map_sub] using congrArg e.symm hsub⟩
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hab ⊢
    exact ⟨⟨⟨a, hab.1.1, rfl⟩, ⟨b, hab.1.2, rfl⟩⟩, by simpa [map_sub] using congrArg e hab.2⟩

/-- Additive group equivalence transport of `diffRep` evaluated at an arbitrary target element. -/
theorem diffRep_map_addEquiv_symm (e : G ≃+ H) (A : Finset G) (y : H) :
    diffRep (A.map e.toEmbedding) y = diffRep A (e.symm y) := by
  simpa using diffRep_map_addEquiv e A (e.symm y)

/-- Pushforward of positivity of difference representations along an additive homomorphism. -/
theorem diffRep_image_pos_of_pos [DecidableEq H] (f : G →+ H) {A : Finset G} {d : G}
    (hd : 0 < diffRep A d) : 0 < diffRep (A.image f) (f d) := by
  rw [diffRep_pos_iff] at hd ⊢; rcases hd with ⟨a, ha, b, hb, rfl⟩
  exact ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb, (map_sub f a b).symm⟩

/-- Difference representation counts multiply over Cartesian products of finite sets. -/
theorem diffRep_product {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (A₁ : Finset G₁) (A₂ : Finset G₂) (x₁ : G₁) (x₂ : G₂) :
    diffRep (A₁ ×ˢ A₂) (x₁, x₂) = diffRep A₁ x₁ * diffRep A₂ x₂ := by
  classical simp_rw [diffRep_eq_card_filter]; rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.mk_sub_mk,
      Prod.mk.injEq] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩, ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩⟩
  · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.mk_sub_mk,
      Prod.mk.injEq] at hq ⊢
    exact ⟨⟨⟨hq.1.1.1, hq.2.1.1⟩, ⟨hq.1.1.2, hq.2.1.2⟩⟩, ⟨hq.1.2, hq.2.2⟩⟩

end DiffRep

section DiffBasis

/-- Minimum cardinality `\eta_g(S)` of a `g`-difference basis for `S ⊆ G`. -/
noncomputable def eta (g : ℕ) {G : Type*} [AddCommGroup G] (S : Set G) : ℕ :=
  sInf (Finset.card '' {A : Finset G | ∀ x ∈ S, g ≤ diffRep A x})

/-- Minimum cardinality `\eta_g(G)` of a `g`-difference basis of an abelian group `G`. -/
noncomputable def etaGroup (G : Type*) [AddCommGroup G] (g : ℕ) : ℕ :=
  eta g (Set.univ : Set G)

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- `A` is a `$g$-difference basis` for `S ⊆ G` if every `x ∈ S` satisfies `g ≤ diffRep A x`. -/
def IsDiffBasisFor (g : ℕ) (S : Set G) (A : Finset G) : Prop := ∀ x ∈ S, g ≤ diffRep A x

/-- Definitional equality unfolding `IsDiffBasisFor`. -/
theorem isDiffBasisFor_def (g : ℕ) (S : Set G) (A : Finset G) :
    IsDiffBasisFor g S A = (∀ x ∈ S, g ≤ diffRep A x) := rfl

/-- Logical characterization of `IsDiffBasisFor`. -/
@[simp, grind =] theorem isDiffBasisFor_iff {g : ℕ} {S : Set G} {A : Finset G} :
    IsDiffBasisFor g S A ↔ ∀ x ∈ S, g ≤ diffRep A x := Iff.rfl

/-- `A` is a `$g$-difference basis` of `G` if `IsDiffBasisFor g univ A`. -/
def IsDiffBasis (g : ℕ) (A : Finset G) : Prop := IsDiffBasisFor g Set.univ A

/-- Definitional equality unfolding `IsDiffBasis`. -/
theorem isDiffBasis_def (g : ℕ) (A : Finset G) :
    IsDiffBasis g A = IsDiffBasisFor g Set.univ A := rfl

/-- Logical characterization of `IsDiffBasis`. -/
@[simp, grind =] theorem isDiffBasis_iff {g : ℕ} {A : Finset G} :
    IsDiffBasis g A ↔ ∀ x : G, g ≤ diffRep A x := by simp [IsDiffBasis, IsDiffBasisFor]

/-- Equivalence between `IsDiffBasis g A` and `IsDiffBasisFor g Set.univ A`. -/
theorem isDiffBasis_iff_isDiffBasisFor {g : ℕ} {A : Finset G} :
    IsDiffBasis g A ↔ IsDiffBasisFor g Set.univ A := Iff.rfl

/-- Every finite set is a `0`-difference basis for any set `S`. -/
theorem isDiffBasisFor_zero (S : Set G) (A : Finset G) : IsDiffBasisFor 0 S A :=
  fun _ _ ↦ Nat.zero_le _

/-- Every finite set is a `0`-difference basis of `G`. -/
theorem isDiffBasis_zero (A : Finset G) : IsDiffBasis 0 A :=
  isDiffBasisFor_zero Set.univ A

/-- Every finite set is a `g`-difference basis for `∅`. -/
theorem isDiffBasisFor_empty_set (g : ℕ) (A : Finset G) : IsDiffBasisFor g ∅ A :=
  fun _ hx ↦ hx.elim

/-- Monotonicity of `IsDiffBasisFor` under decreasing `g`. -/
theorem IsDiffBasisFor.anti_left {g₁ g₂ : ℕ} {S : Set G} {A : Finset G}
    (hg : g₁ ≤ g₂) (hA : IsDiffBasisFor g₂ S A) : IsDiffBasisFor g₁ S A :=
  fun x hx ↦ hg.trans (hA x hx)

/-- Monotonicity of `IsDiffBasisFor` under shrinking `S`. -/
theorem IsDiffBasisFor.anti_set {g : ℕ} {S₁ S₂ : Set G} {A : Finset G}
    (hS : S₁ ⊆ S₂) (hA : IsDiffBasisFor g S₂ A) : IsDiffBasisFor g S₁ A :=
  fun x hx ↦ hA x (hS hx)

/-- Monotonicity of `IsDiffBasisFor` under enlarging `A`. -/
theorem IsDiffBasisFor.mono {g : ℕ} {S : Set G} {A B : Finset G}
    (hAB : A ⊆ B) (hA : IsDiffBasisFor g S A) : IsDiffBasisFor g S B :=
  fun x hx ↦ (hA x hx).trans (diffRep_mono hAB x)

/-- Monotonicity of `IsDiffBasis` under decreasing `g`. -/
theorem IsDiffBasis.anti_left {g₁ g₂ : ℕ} {A : Finset G}
    (hg : g₁ ≤ g₂) (hA : IsDiffBasis g₂ A) : IsDiffBasis g₁ A := IsDiffBasisFor.anti_left hg hA

/-- Monotonicity of `IsDiffBasis` under enlarging `A`. -/
theorem IsDiffBasis.mono {g : ℕ} {A B : Finset G}
    (hAB : A ⊆ B) (hA : IsDiffBasis g A) : IsDiffBasis g B := IsDiffBasisFor.mono hAB hA

/-- Additive group equivalences transport `IsDiffBasisFor` onto the image set. -/
theorem IsDiffBasisFor.map_addEquiv (e : G ≃+ H) {g : ℕ} {S : Set G} {A : Finset G}
    (hA : IsDiffBasisFor g S A) : IsDiffBasisFor g (e '' S) (A.map e.toEmbedding) := by
  rintro _ ⟨x, hx, rfl⟩; rw [diffRep_map_addEquiv]; exact hA x hx

/-- Additive group equivalences preserve `IsDiffBasis`. -/
theorem IsDiffBasis.map_addEquiv (e : G ≃+ H) {g : ℕ} {A : Finset G} (hA : IsDiffBasis g A) :
    IsDiffBasis g (A.map e.toEmbedding) := by
  rw [isDiffBasis_iff]; intro y; rw [diffRep_map_addEquiv_symm]
  exact hA (e.symm y) (Set.mem_univ _)

/-- If `1 ≤ v` and `B` is a `g`-difference basis for `[1, v]`, then `g ≤ #B`. -/
theorem card_ge_of_isDiffBasisFor_Icc {g v : ℕ} (hv : 1 ≤ v) {B : Finset ℤ}
    (hB : IsDiffBasisFor g (Set.Icc (1 : ℤ) v) B) : g ≤ #B :=
  (hB 1 ⟨le_rfl, Int.ofNat_le.mpr hv⟩).trans (diffRep_le_card B 1)

/-- If `1 ≤ g` and `1 ≤ v`, any `g`-difference basis `B` for `[1, v]` satisfies `g + 1 ≤ #B`. -/
theorem add_one_le_card_of_isDiffBasisFor_Icc {g v : ℕ} (hg : 1 ≤ g) (hv : 1 ≤ v) {B : Finset ℤ}
    (hB : IsDiffBasisFor g (Set.Icc (1 : ℤ) v) B) : g + 1 ≤ #B := by
  have h1 : g ≤ diffRep B 1 := hB 1 ⟨le_rfl, Int.ofNat_le.mpr hv⟩
  have hB_ne : B.Nonempty := by
    obtain ⟨a, ha, _, _, _⟩ := (diffRep_pos_iff B 1).mp (Nat.le_trans hg h1); exact ⟨a, ha⟩
  have hle := h1.trans (diffRep_le_card_sub_one_of_pos hB_ne zero_lt_one); omega

/-- Definitional equality unfolding `eta`. -/
theorem eta_def (g : ℕ) (S : Set G) :
    eta g S = sInf (Finset.card '' {A : Finset G | IsDiffBasisFor g S A}) := rfl

/-- At `g = 0`, `eta 0 S = 0`. -/
@[simp] theorem eta_zero_left (S : Set G) : eta 0 S = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, isDiffBasisFor_zero S ∅, Finset.card_empty⟩)

/-- Upper bound on `eta g S` from any `g`-difference basis for `S`. -/
theorem eta_le_card_of_isDiffBasisFor {g : ℕ} {S : Set G} {A : Finset G}
    (hA : IsDiffBasisFor g S A) : eta g S ≤ #A := Nat.sInf_le ⟨A, hA, rfl⟩

/-- Existence of a `g`-difference basis for `S` attaining `eta g S` when one exists. -/
theorem exists_isDiffBasisFor_card_eq_eta {g : ℕ} {S : Set G}
    (hex : ∃ A : Finset G, IsDiffBasisFor g S A) :
    ∃ A : Finset G, IsDiffBasisFor g S A ∧ #A = eta g S := by
  obtain ⟨A₀, hA₀⟩ := hex
  exact Nat.sInf_mem (s := Finset.card '' {A : Finset G | IsDiffBasisFor g S A}) ⟨#A₀, A₀, hA₀, rfl⟩

/-- Monotonicity of `eta g S` in `g`. -/
theorem eta_mono_left {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {S : Set G}
    (hex : ∃ A : Finset G, IsDiffBasisFor g₂ S A) : eta g₁ S ≤ eta g₂ S := by
  obtain ⟨A, hA, hcard⟩ := exists_isDiffBasisFor_card_eq_eta hex
  exact (eta_le_card_of_isDiffBasisFor (hA.anti_left hg)).trans_eq hcard

/-- Monotonicity of `eta g S` in `S`. -/
theorem eta_mono_set {g : ℕ} {S₁ S₂ : Set G} (hS : S₁ ⊆ S₂)
    (hex : ∃ A : Finset G, IsDiffBasisFor g S₂ A) : eta g S₁ ≤ eta g S₂ := by
  obtain ⟨A, hA, hcard⟩ := exists_isDiffBasisFor_card_eq_eta hex
  exact (eta_le_card_of_isDiffBasisFor (hA.anti_set hS)).trans_eq hcard

end DiffBasis

section EtaGroupAndInt

/-- Definitional equality unfolding `etaGroup`. -/
theorem etaGroup_def (G : Type*) [AddCommGroup G] (g : ℕ) :
    etaGroup G g = eta g (Set.univ : Set G) := rfl

/-- At `g = 0`, `etaGroup G 0 = 0`. -/
@[simp] theorem etaGroup_zero (G : Type*) [AddCommGroup G] : etaGroup G 0 = 0 :=
  eta_zero_left Set.univ

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Upper bound on `etaGroup G g` from any `g`-difference basis of `G`. -/
theorem etaGroup_le_card_of_isDiffBasis {g : ℕ} {A : Finset G} (hA : IsDiffBasis g A) :
    etaGroup G g ≤ #A := eta_le_card_of_isDiffBasisFor hA

/-- In a finite abelian group `G`, `univ` is a `g`-difference basis when `g ≤ Fintype.card G`. -/
theorem isDiffBasis_univ [Fintype G] {g : ℕ} (hg : g ≤ Fintype.card G) :
    IsDiffBasis g (Finset.univ : Finset G) := by
  rw [isDiffBasis_iff]; intro x; rw [diffRep_univ]; exact hg

/-- Existence of an optimal `g`-difference basis of a finite abelian group `G`. -/
theorem exists_isDiffBasis_card_eq_etaGroup [Fintype G] {g : ℕ} (hg : g ≤ Fintype.card G) :
    ∃ A : Finset G, IsDiffBasis g A ∧ #A = etaGroup G g :=
  exists_isDiffBasisFor_card_eq_eta ⟨Finset.univ, isDiffBasis_univ hg⟩

/-- Invariance of `etaGroup` under additive group equivalences. -/
theorem etaGroup_congr_addEquiv (e : G ≃+ H) (g : ℕ) : etaGroup G g = etaGroup H g := by
  simp only [etaGroup_def, eta_def]; congr 1; ext n; constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A.map e.toEmbedding, IsDiffBasis.map_addEquiv e hA, Finset.card_map e.toEmbedding⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B.map e.symm.toEmbedding, IsDiffBasis.map_addEquiv e.symm hB,
      Finset.card_map e.symm.toEmbedding⟩

/-- Monotonicity of `etaGroup G g` in `g` for finite abelian groups. -/
theorem etaGroup_mono [Fintype G] {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) (hg₂ : g₂ ≤ Fintype.card G) :
    etaGroup G g₁ ≤ etaGroup G g₂ := eta_mono_left hg ⟨Finset.univ, isDiffBasis_univ hg₂⟩

/-- Counting lower bound `Fintype.card G * g ≤ etaGroup G g ^ 2` for `g ≤ Fintype.card G`. -/
theorem card_mul_le_etaGroup_sq [Fintype G] {g : ℕ} (hg : g ≤ Fintype.card G) :
    Fintype.card G * g ≤ etaGroup G g ^ 2 := by
  obtain ⟨A, hA, hcard⟩ := exists_isDiffBasis_card_eq_etaGroup hg
  calc Fintype.card G * g = ∑ _ : G, g := by simp
    _ ≤ ∑ d : G, diffRep A d := Finset.sum_le_sum fun d _ ↦ hA d (Set.mem_univ d)
    _ = #A ^ 2 := sum_diffRep_eq_card_sq A
    _ = etaGroup G g ^ 2 := by rw [hcard]

/-- Finite-group translate upper bound `etaGroup G g ≤ g * etaGroup G 1`. -/
theorem etaGroup_le_mul_etaGroup_one [Fintype G] {g : ℕ} (hg : g ≤ Fintype.card G) :
    etaGroup G g ≤ g * etaGroup G 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | _
  · simp
  classical
  obtain ⟨B, hB, hBcard⟩ := exists_isDiffBasis_card_eq_etaGroup (G := G) (g := 1) Fintype.card_pos
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset G))
    (by simpa using hg)
  let C : Finset G := (T ×ˢ B).image fun p ↦ p.1 + p.2
  have hC_basis : IsDiffBasis g C := by
    rw [isDiffBasis_iff]; intro x
    obtain ⟨b₁, hb₁, b₂, hb₂, hbx⟩ := (diffRep_pos_iff B x).mp (hB x (Set.mem_univ x))
    rw [diffRep_eq_card_filter]
    have hcard_le : #T ≤ #((C ×ˢ C).filter fun p ↦ p.1 - p.2 = x) := by
      refine Finset.card_le_card_of_injOn (fun t ↦ (t + b₁, t + b₂)) ?_
        (fun _ _ _ _ hEq ↦ add_right_cancel (Prod.mk.inj hEq).1)
      intro t ht; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, C,
        Finset.mem_image]
      exact ⟨⟨⟨(t, b₁), ⟨ht, hb₁⟩, rfl⟩, ⟨(t, b₂), ⟨ht, hb₂⟩, rfl⟩⟩,
        by simpa [add_sub_add_left_eq_sub] using hbx⟩
    simpa [hTcard] using hcard_le
  calc etaGroup G g ≤ #C := etaGroup_le_card_of_isDiffBasis hC_basis
    _ ≤ #(T ×ˢ B) := Finset.card_image_le
    _ = g * etaGroup G 1 := by rw [Finset.card_product, hTcard, hBcard]

/-- Minimum cardinality `\eta_g(n)` of a `g`-difference basis for `{1, ..., n}` in `ℤ`. -/
noncomputable def etaInt (g n : ℕ) : ℕ := eta g (Set.Icc (1 : ℤ) n)

/-- Definitional equality unfolding `etaInt`. -/
theorem etaInt_def (g n : ℕ) : etaInt g n = eta g (Set.Icc (1 : ℤ) n) := rfl

/-- At `g = 0`, `etaInt 0 n = 0`. -/
@[simp] theorem etaInt_zero_left (n : ℕ) : etaInt 0 n = 0 := eta_zero_left (Set.Icc (1 : ℤ) n)

/-- At `n = 0`, `etaInt g 0 = 0`. -/
@[simp] theorem etaInt_zero_right (g : ℕ) : etaInt g 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, by simp, Finset.card_empty⟩)

/-- Upper bound on `etaInt g n` from any `g`-difference basis for `{1, ..., n}`. -/
theorem etaInt_le_card_of_isDiffBasisFor {g n : ℕ} {A : Finset ℤ}
    (hA : IsDiffBasisFor g (Set.Icc (1 : ℤ) n) A) : etaInt g n ≤ #A :=
  eta_le_card_of_isDiffBasisFor hA

/-- The interval `Finset.Icc (0 : ℤ) (g + n)` is a `g`-difference basis for `{1, ..., n}`. -/
theorem isDiffBasisFor_Icc_int (g n : ℕ) :
    IsDiffBasisFor g (Set.Icc (1 : ℤ) n) (Finset.Icc (0 : ℤ) (g + n)) := by
  intro x hx; rw [Set.mem_Icc] at hx; rw [diffRep_eq_card_filter]
  have hcard : #(Finset.range g) ≤
      #(((Finset.Icc (0 : ℤ) (g + n)) ×ˢ (Finset.Icc (0 : ℤ) (g + n))).filter
        fun p ↦ p.1 - p.2 = x) := by
    refine Finset.card_le_card_of_injOn (fun k : ℕ ↦ ((k : ℤ) + x, (k : ℤ))) ?_
      (fun _ _ _ _ hEq ↦ Int.ofNat.inj (Prod.mk.inj hEq).2)
    intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  simpa using hcard

/-- Unconditional existence of an optimal `g`-difference basis for `{1, ..., n}` of size
`etaInt g n`. -/
theorem exists_isDiffBasisFor_card_eq_etaInt (g n : ℕ) :
    ∃ A : Finset ℤ, IsDiffBasisFor g (Set.Icc (1 : ℤ) n) A ∧ #A = etaInt g n :=
  exists_isDiffBasisFor_card_eq_eta ⟨Finset.Icc (0 : ℤ) (g + n), isDiffBasisFor_Icc_int g n⟩

/-- Monotonicity of `etaInt g n` in `g`. -/
theorem etaInt_mono_left {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) (n : ℕ) : etaInt g₁ n ≤ etaInt g₂ n :=
  eta_mono_left hg ⟨Finset.Icc (0 : ℤ) (g₂ + n), isDiffBasisFor_Icc_int g₂ n⟩

/-- Monotonicity of `etaInt g n` in `n`. -/
theorem etaInt_mono_right (g : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : etaInt g n₁ ≤ etaInt g n₂ :=
  eta_mono_set (Set.Icc_subset_Icc_right (Int.ofNat_le.mpr hn))
    ⟨Finset.Icc (0 : ℤ) (g + n₂), isDiffBasisFor_Icc_int g n₂⟩

/-- For `1 ≤ n`, `g ≤ etaInt g n`. -/
theorem le_etaInt {g n : ℕ} (hn : 1 ≤ n) : g ≤ etaInt g n := by
  obtain ⟨A, hA, hcard⟩ := exists_isDiffBasisFor_card_eq_etaInt g n
  exact (card_ge_of_isDiffBasisFor_Icc hn hA).trans_eq hcard

/-- For `1 ≤ g` and `1 ≤ n`, `g + 1 ≤ etaInt g n`. -/
theorem add_one_le_etaInt {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n) : g + 1 ≤ etaInt g n := by
  obtain ⟨A, hA, hcard⟩ := exists_isDiffBasisFor_card_eq_etaInt g n
  exact (add_one_le_card_of_isDiffBasisFor_Icc hg hn hA).trans_eq hcard

end EtaGroupAndInt

section ProductBasis

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]

/-- Cartesian product of difference bases for sets `S₁` and `S₂`. -/
theorem isDiffBasisFor_product {g₁ g₂ : ℕ} {S₁ : Set G₁} {S₂ : Set G₂}
    {A₁ : Finset G₁} {A₂ : Finset G₂} (h₁ : IsDiffBasisFor g₁ S₁ A₁)
    (h₂ : IsDiffBasisFor g₂ S₂ A₂) : IsDiffBasisFor (g₁ * g₂) (S₁ ×ˢ S₂) (A₁ ×ˢ A₂) := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩; rw [diffRep_product]
  exact Nat.mul_le_mul (h₁ x₁ hx₁) (h₂ x₂ hx₂)

/-- Product of difference bases of abelian groups `G₁` and `G₂`. -/
theorem isDiffBasis_product {g₁ g₂ : ℕ} {A₁ : Finset G₁} {A₂ : Finset G₂}
    (h₁ : IsDiffBasis g₁ A₁) (h₂ : IsDiffBasis g₂ A₂) : IsDiffBasis (g₁ * g₂) (A₁ ×ˢ A₂) := by
  rw [isDiffBasis_iff_isDiffBasisFor, ← Set.univ_prod_univ]; exact isDiffBasisFor_product h₁ h₂

/-- Submultiplicativity of `etaGroup` under Cartesian product of finite abelian groups. -/
theorem etaGroup_prod_le [Fintype G₁] [Fintype G₂] {g₁ g₂ : ℕ}
    (h₁ : g₁ ≤ Fintype.card G₁) (h₂ : g₂ ≤ Fintype.card G₂) :
    etaGroup (G₁ × G₂) (g₁ * g₂) ≤ etaGroup G₁ g₁ * etaGroup G₂ g₂ := by
  obtain ⟨A₁, hA₁, hc₁⟩ := exists_isDiffBasis_card_eq_etaGroup h₁
  obtain ⟨A₂, hA₂, hc₂⟩ := exists_isDiffBasis_card_eq_etaGroup h₂
  calc etaGroup (G₁ × G₂) (g₁ * g₂) ≤ #(A₁ ×ˢ A₂) :=
        etaGroup_le_card_of_isDiffBasis (isDiffBasis_product hA₁ hA₂)
    _ = etaGroup G₁ g₁ * etaGroup G₂ g₂ := by rw [Finset.card_product, hc₁, hc₂]

/-- Specialization of `etaGroup_prod_le` to `g₂ = 1` for any finite abelian group `G₂`. -/
theorem etaGroup_prod_le_mul_etaGroup_one [Fintype G₁] [Finite G₂] {g : ℕ}
    (hg : g ≤ Fintype.card G₁) : etaGroup (G₁ × G₂) g ≤ etaGroup G₁ g * etaGroup G₂ 1 := by
  have := Fintype.ofFinite G₂
  simpa using etaGroup_prod_le hg (Fintype.card_pos (α := G₂))

/-- Submultiplicativity of `etaGroup · 1` under Cartesian product of finite abelian groups. -/
theorem etaGroup_prod_one_le [Finite G₁] [Finite G₂] :
    etaGroup (G₁ × G₂) 1 ≤ etaGroup G₁ 1 * etaGroup G₂ 1 := by
  have := Fintype.ofFinite G₁; exact etaGroup_prod_le_mul_etaGroup_one Fintype.card_pos

end ProductBasis

section BoundedDiff

variable {G : Type*} [AddCommGroup G]

/-- `A ⊆ S` has `$g$-bounded differences` if `diffRep A x ≤ g` for every `x ≠ 0`. -/
def IsBoundedDiffSet (g : ℕ) (S : Set G) (A : Finset G) : Prop :=
  (A : Set G) ⊆ S ∧ ∀ x : G, x ≠ 0 → diffRep A x ≤ g

/-- Definitional equality unfolding `IsBoundedDiffSet`. -/
theorem isBoundedDiffSet_def (g : ℕ) (S : Set G) (A : Finset G) :
    IsBoundedDiffSet g S A = ((A : Set G) ⊆ S ∧ ∀ x : G, x ≠ 0 → diffRep A x ≤ g) := rfl

/-- Logical characterization of `IsBoundedDiffSet`. -/
@[simp, grind =] theorem isBoundedDiffSet_iff {g : ℕ} {S : Set G} {A : Finset G} :
    IsBoundedDiffSet g S A ↔ (A : Set G) ⊆ S ∧ ∀ x : G, x ≠ 0 → diffRep A x ≤ g := Iff.rfl

/-- The empty finset has `g`-bounded differences in every set `S`. -/
theorem isBoundedDiffSet_empty (g : ℕ) (S : Set G) : IsBoundedDiffSet g S ∅ :=
  ⟨by simp, fun _ _ ↦ by simp⟩

/-- Increasing `g` preserves `IsBoundedDiffSet`. -/
theorem IsBoundedDiffSet.mono_left {g₁ g₂ : ℕ} {S : Set G} {A : Finset G}
    (hg : g₁ ≤ g₂) (hA : IsBoundedDiffSet g₁ S A) : IsBoundedDiffSet g₂ S A :=
  ⟨hA.1, fun x hx ↦ (hA.2 x hx).trans hg⟩

/-- Enlarging `S` preserves `IsBoundedDiffSet`. -/
theorem IsBoundedDiffSet.mono_set {g : ℕ} {S₁ S₂ : Set G} {A : Finset G}
    (hS : S₁ ⊆ S₂) (hA : IsBoundedDiffSet g S₁ A) : IsBoundedDiffSet g S₂ A :=
  ⟨hA.1.trans hS, hA.2⟩

/-- Taking subsets preserves `IsBoundedDiffSet`. -/
theorem IsBoundedDiffSet.mono {g : ℕ} {S : Set G} {A B : Finset G}
    (hBA : B ⊆ A) (hA : IsBoundedDiffSet g S A) : IsBoundedDiffSet g S B :=
  ⟨(Finset.coe_subset.mpr hBA).trans hA.1, fun x hx ↦ (diffRep_mono hBA x).trans (hA.2 x hx)⟩

/-- On `{1, ..., n} ⊆ ℤ`, bounding `diffRep A x ≤ g` for nonzero `x : ℤ` is equivalent to
bounding `diffRep A x ≤ g` on `{1, ..., n}` once `A ⊆ {1, ..., n}`. -/
theorem isBoundedDiffSet_Icc_iff {g n : ℕ} {A : Finset ℤ} :
    IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) A ↔
      (A : Set ℤ) ⊆ Set.Icc (1 : ℤ) n ∧ ∀ x ∈ Set.Icc (1 : ℤ) n, diffRep A x ≤ g := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx ↦ h.2 x (by have := hx.1; omega)⟩, fun ⟨hsub, hle⟩ ↦ ⟨hsub, ?_⟩⟩
  have hpos : ∀ x : ℤ, 0 < x → diffRep A x ≤ g := by
    intro x hx; by_cases hxn : x ≤ n
    · exact hle x ⟨hx, hxn⟩
    · have hzero : diffRep A x = 0 := by
        rw [diffRep_eq_zero_iff]; intro a ha b hb
        have haI := Set.mem_Icc.mp (hsub ha); have hbI := Set.mem_Icc.mp (hsub hb); omega
      rw [hzero]; exact Nat.zero_le g
  intro x hx; rcases lt_or_gt_of_ne hx with hneg | hgt
  · rw [← diffRep_neg A x]; exact hpos (-x) (neg_pos.mpr hneg)
  · exact hpos x hgt

/-- Maximum cardinality `\alpha_g(S)` of a `g`-bounded-difference subset `A ⊆ S`. -/
noncomputable def alpha (g : ℕ) (S : Set G) : ℕ :=
  sSup (Finset.card '' {A : Finset G | IsBoundedDiffSet g S A})

/-- Definitional equality unfolding `alpha`. -/
theorem alpha_def (g : ℕ) (S : Set G) :
    alpha g S = sSup (Finset.card '' {A : Finset G | IsBoundedDiffSet g S A}) := rfl

/-- For finite `S`, cardinalities of `g`-bounded-difference subsets of `S` are bounded above. -/
theorem bddAbove_card_isBoundedDiffSet {g : ℕ} {S : Set G} (hS : S.Finite) :
    BddAbove (Finset.card '' {A : Finset G | IsBoundedDiffSet g S A}) := by
  refine ⟨hS.toFinset.card, ?_⟩; rintro _ ⟨A, hA, rfl⟩
  exact Finset.card_le_card fun a ha ↦ hS.mem_toFinset.mpr (hA.1 ha)

/-- Any `g`-bounded-difference subset `A` of a finite set `S` satisfies `#A ≤ alpha g S`. -/
theorem card_le_alpha_of_isBoundedDiffSet {g : ℕ} {S : Set G} (hS : S.Finite) {A : Finset G}
    (hA : IsBoundedDiffSet g S A) : #A ≤ alpha g S :=
  le_csSup (bddAbove_card_isBoundedDiffSet hS) ⟨A, hA, rfl⟩

/-- Existence of a `g`-bounded-difference subset of finite `S` achieving `alpha g S`. -/
theorem exists_isBoundedDiffSet_card_eq_alpha {g : ℕ} {S : Set G} (hS : S.Finite) :
    ∃ A : Finset G, IsBoundedDiffSet g S A ∧ #A = alpha g S :=
  Nat.sSup_mem (s := Finset.card '' {A : Finset G | IsBoundedDiffSet g S A})
    ⟨0, ∅, isBoundedDiffSet_empty g S, Finset.card_empty⟩ (bddAbove_card_isBoundedDiffSet hS)

/-- Maximum cardinality `\alpha_g(n)` of a `g`-bounded-difference subset of `{1, ..., n}` in `ℤ`. -/
noncomputable def alphaInt (g n : ℕ) : ℕ := alpha g (Set.Icc (1 : ℤ) n)

/-- Definitional equality unfolding `alphaInt`. -/
theorem alphaInt_def (g n : ℕ) : alphaInt g n = alpha g (Set.Icc (1 : ℤ) n) := rfl

/-- At `n = 0`, `alphaInt g 0 = 0`. -/
@[simp] theorem alphaInt_zero_right (g : ℕ) : alphaInt g 0 = 0 := by
  have h0 : Finset.card '' {A : Finset ℤ | IsBoundedDiffSet g (Set.Icc (1 : ℤ) (0 : ℕ)) A} =
      {0} := by
    ext k; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, isBoundedDiffSet_iff]
    refine ⟨?_, by rintro rfl; exact ⟨∅, ⟨by simp, fun _ _ ↦ by simp⟩, Finset.card_empty⟩⟩
    rintro ⟨A, ⟨hsub, _⟩, rfl⟩
    have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      have := Set.mem_Icc.mp (hsub ha); omega
    simp [hA]
  rw [alphaInt_def, alpha_def, h0, csSup_singleton]

/-- Any `g`-bounded-difference subset `A ⊆ {1, ..., n}` satisfies `#A ≤ alphaInt g n`. -/
theorem card_le_alphaInt {g n : ℕ} {A : Finset ℤ}
    (hA : IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) A) : #A ≤ alphaInt g n :=
  card_le_alpha_of_isBoundedDiffSet (Set.finite_Icc (1 : ℤ) n) hA

/-- Existence of a `g`-bounded-difference subset of `{1, ..., n}` achieving `alphaInt g n`. -/
theorem exists_isBoundedDiffSet_card_eq_alphaInt (g n : ℕ) :
    ∃ A : Finset ℤ, IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) A ∧ #A = alphaInt g n :=
  exists_isBoundedDiffSet_card_eq_alpha (Set.finite_Icc (1 : ℤ) n)

/-- For `1 ≤ n`, `1 ≤ alphaInt g n` (witnessed by `{1}`). -/
theorem one_le_alphaInt {g n : ℕ} (hn : 1 ≤ n) : 1 ≤ alphaInt g n := by
  have h1 : IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) {1} := by
    refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at hy; subst hy; exact ⟨le_rfl, Int.ofNat_le.mpr hn⟩
    · have hzero : diffRep ({1} : Finset ℤ) x = 0 := by
        rw [diffRep_eq_zero_iff]; intro a ha b hb
        rw [Finset.mem_singleton] at ha hb; subst ha hb; simpa using hx.symm
      rw [hzero]; exact Nat.zero_le g
  simpa using card_le_alphaInt h1

/-- Trivial upper bound `alphaInt g n ≤ n`. -/
theorem alphaInt_le_self (g n : ℕ) : alphaInt g n ≤ n := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoundedDiffSet_card_eq_alphaInt g n
  calc alphaInt g n = #A := hcard.symm
    _ ≤ #(Finset.Icc (1 : ℤ) n) := Finset.card_le_card fun a ha ↦ Finset.mem_Icc.mpr (hA.1 ha)
    _ = n := by simp

/-- Monotonicity of `alphaInt g n` in `g`. -/
theorem alphaInt_mono_left {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) (n : ℕ) : alphaInt g₁ n ≤ alphaInt g₂ n := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoundedDiffSet_card_eq_alphaInt g₁ n
  exact hcard.symm.trans_le (card_le_alphaInt (hA.mono_left hg))

/-- Monotonicity of `alphaInt g n` in `n`. -/
theorem alphaInt_mono_right (g : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    alphaInt g n₁ ≤ alphaInt g n₂ := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoundedDiffSet_card_eq_alphaInt g n₁
  exact hcard.symm.trans_le (card_le_alphaInt (hA.mono_set (Set.Icc_subset_Icc_right (by omega))))

private lemma pow_two_mul_odd_eq {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  wlog hab : a ≤ b generalizing a b u v
  · obtain ⟨rfl, rfl⟩ := this hv hu h.symm (Nat.le_of_not_ge hab); exact ⟨rfl, rfl⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨rfl, Nat.mul_left_cancel (Nat.pow_pos (by decide)) h⟩
  · exfalso
    have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have hmul : 2 ^ a * u = 2 ^ a * (2 ^ (b - a) * v) := by rw [h, hpow, mul_assoc]
    have hmul' : u = 2 ^ (b - a) * v := Nat.mul_left_cancel (Nat.pow_pos (by decide)) hmul
    have hmod : (2 ^ (b - a) * v) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp
        (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hlt)) v)
    omega

private lemma pow_two_add_pow_two_eq_add_ordered {m n p q : ℕ} (hmn : m ≤ n) (hpq : p ≤ q)
    (heq : 2 ^ m + 2 ^ n = 2 ^ p + 2 ^ q) : m = p ∧ n = q := by
  have odd_one_add : ∀ d : ℕ, 0 < d → (1 + 2 ^ d) % 2 = 1 := fun d hd ↦ by
    have : 2 ^ d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (Nat.ne_of_gt hd)); omega
  have factor_eq : ∀ a b : ℕ, a < b → 2 ^ a + 2 ^ b = 2 ^ a * (1 + 2 ^ (b - a)) := fun a b h ↦ by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' h.le]
  rcases eq_or_lt_of_le hmn with rfl | hmn_lt <;> rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · have h2 : 2 ^ (m + 1) = 2 ^ (p + 1) := by simp only [pow_succ']; omega
    have := Nat.pow_right_injective (by decide : 1 < 2) h2; exact ⟨by omega, by omega⟩
  · have h2 : 2 ^ (m + 1) * 1 = 2 ^ p * (1 + 2 ^ (q - p)) := by
      rw [← factor_eq p q hpq_lt]; simp only [pow_succ']; omega
    obtain ⟨_, h1⟩ := pow_two_mul_odd_eq rfl (odd_one_add (q - p) (by omega)) h2
    have hpow := Nat.one_le_pow (q - p) 2 (by decide); omega
  · have h2 : 2 ^ m * (1 + 2 ^ (n - m)) = 2 ^ (p + 1) * 1 := by
      rw [← factor_eq m n hmn_lt]; simp only [pow_succ']; omega
    obtain ⟨_, h1⟩ := pow_two_mul_odd_eq (odd_one_add (n - m) (by omega)) rfl h2
    have hpow := Nat.one_le_pow (n - m) 2 (by decide); omega
  · have h2 : 2 ^ m * (1 + 2 ^ (n - m)) = 2 ^ p * (1 + 2 ^ (q - p)) := by
      rw [← factor_eq m n hmn_lt, ← factor_eq p q hpq_lt]; exact heq
    obtain ⟨rfl, h1⟩ :=
      pow_two_mul_odd_eq (odd_one_add (n - m) (by omega)) (odd_one_add (q - p) (by omega)) h2
    have hnq : 2 ^ (n - m) = 2 ^ (q - m) := by omega
    have hsub := Nat.pow_right_injective (by decide : 1 < 2) hnq; exact ⟨rfl, by omega⟩

private lemma pow_two_add_pow_two_eq_add {m n p q : ℕ}
    (heq : 2 ^ m + 2 ^ n = 2 ^ p + 2 ^ q) : (m = p ∧ n = q) ∨ (m = q ∧ n = p) := by
  rcases le_total m n with hmn | hnm <;> rcases le_total p q with hpq | hqp
  · exact Or.inl (pow_two_add_pow_two_eq_add_ordered hmn hpq heq)
  · rw [add_comm (2 ^ p) (2 ^ q)] at heq
    obtain ⟨rfl, rfl⟩ := pow_two_add_pow_two_eq_add_ordered hmn hqp heq; exact Or.inr ⟨rfl, rfl⟩
  · rw [add_comm (2 ^ m) (2 ^ n)] at heq
    obtain ⟨rfl, rfl⟩ := pow_two_add_pow_two_eq_add_ordered hnm hpq heq; exact Or.inr ⟨rfl, rfl⟩
  · rw [add_comm (2 ^ m) (2 ^ n), add_comm (2 ^ p) (2 ^ q)] at heq
    obtain ⟨rfl, rfl⟩ := pow_two_add_pow_two_eq_add_ordered hnm hqp heq; exact Or.inl ⟨rfl, rfl⟩

/-- Erratum counterexample 1a: dropping `A ⊆ [1, n]` in `alpha` over `[1, n]` yields an
unbounded set of cardinalities for all `g ≥ 1` and `n ≥ 1`. -/
theorem not_bddAbove_unrestricted_alpha_Icc {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n) :
    ¬ BddAbove (Finset.card ''
      {A : Finset ℤ | ∀ x ∈ Set.Icc (1 : ℤ) n, x ≠ 0 → diffRep A x ≤ g}) := by
  rintro ⟨M, hM⟩
  let A : Finset ℤ := (Finset.range (M + 1)).image fun k : ℕ ↦ ((n + 1 : ℕ) : ℤ) * k
  have hinj : Function.Injective fun k : ℕ ↦ ((n + 1 : ℕ) : ℤ) * k := fun k₁ k₂ hEq ↦
    Int.ofNat.inj (mul_left_cancel₀ (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0) hEq)
  have hAcard : #A = M + 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hAvalid : ∀ x ∈ Set.Icc (1 : ℤ) n, x ≠ 0 → diffRep A x ≤ g := by
    intro x hx _
    have hzero : diffRep A x = 0 := by
      rw [diffRep_eq_zero_iff]; intro a ha b hb hsub
      rw [Finset.mem_image] at ha hb; rcases ha with ⟨k₁, _, rfl⟩; rcases hb with ⟨k₂, _, rfl⟩
      have hdvd : ((n : ℤ) + 1) ∣ x :=
        ⟨(k₁ : ℤ) - k₂, by push_cast at hsub; linear_combination -hsub⟩
      have hle : (n : ℤ) + 1 ≤ x := Int.le_of_dvd (by have := hx.1; omega) hdvd
      have := hx.2; omega
    rw [hzero]; exact le_trans (Nat.zero_le 1) hg
  have hle : #A ≤ M := hM ⟨A, hAvalid, rfl⟩; omega

/-- Erratum counterexample 1b: allowing arbitrary finite subsets of `ℤ` with `diffRep A x ≤ g`
for all `x ≠ 0` yields an unbounded set of cardinalities for all `g ≥ 1`. -/
theorem not_bddAbove_unrestricted_alpha_all {g : ℕ} (hg : 1 ≤ g) :
    ¬ BddAbove (Finset.card '' {A : Finset ℤ | ∀ x : ℤ, x ≠ 0 → diffRep A x ≤ g}) := by
  rintro ⟨M, hM⟩
  let A : Finset ℤ := (Finset.range (M + 1)).image fun k : ℕ ↦ (2 : ℤ) ^ k
  have hinj : Function.Injective fun k : ℕ ↦ (2 : ℤ) ^ k := fun k₁ k₂ hEq ↦ by
    dsimp only at hEq; exact Nat.pow_right_injective (by decide : 1 < 2) (by exact_mod_cast hEq)
  have hAcard : #A = M + 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hAvalid : ∀ x : ℤ, x ≠ 0 → diffRep A x ≤ g := by
    intro x hx
    have hle1 : diffRep A x ≤ 1 := by
      rw [diffRep_eq_card_filter, Finset.card_le_one_iff]
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_product, A, Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨⟨⟨m, _, rfl⟩, ⟨n, _, rfl⟩⟩, hsub₁⟩
      rcases h₂ with ⟨⟨⟨p, _, rfl⟩, ⟨q, _, rfl⟩⟩, hsub₂⟩
      have heq_nat : 2 ^ m + 2 ^ q = 2 ^ p + 2 ^ n := by zify; linear_combination hsub₁ - hsub₂
      rcases pow_two_add_pow_two_eq_add heq_nat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso; simp only [sub_self] at hsub₁; exact hx hsub₁.symm
    exact hle1.trans hg
  have hle : #A ≤ M := hM ⟨A, hAvalid, rfl⟩; omega

end BoundedDiff

section CrudeBounds

/-- Pigeonhole counting inequality: `g * #S ≤ #D` when each `y ∈ S` has `≥ g` preimages. -/
theorem mul_card_le_card_of_preimage_ge {α β : Type*} [DecidableEq β]
    (D : Finset α) (S : Finset β) (f : α → β) (g : ℕ)
    (hf : ∀ y ∈ S, g ≤ #(D.filter fun x ↦ f x = y)) : g * #S ≤ #D := by
  calc g * #S = ∑ _ ∈ S, g := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ S, #(D.filter fun x ↦ f x = y) := Finset.sum_le_sum hf
    _ = ∑ y ∈ S, #((D.filter fun x ↦ f x ∈ S).filter fun x ↦ f x = y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_; congr 1; ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hxD, hfx⟩ ↦ ⟨⟨hxD, hfx ▸ hy⟩, hfx⟩, fun ⟨⟨hxD, _⟩, hfx⟩ ↦ ⟨hxD, hfx⟩⟩
    _ = #(D.filter fun x ↦ f x ∈ S) := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := D.filter fun x ↦ f x ∈ S) (t := S)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)]
    _ ≤ #D := Finset.card_le_card (Finset.filter_subset _ _)

/-- Integral lower bound `2 * g * n ≤ etaInt g n * (etaInt g n - 1)`. -/
theorem two_mul_le_etaInt_mul_pred (g n : ℕ) :
    2 * g * n ≤ etaInt g n * (etaInt g n - 1) := by
  obtain ⟨A, hA, hcard⟩ := exists_isDiffBasisFor_card_eq_etaInt g n
  let S : Finset ℤ := Finset.Icc (1 : ℤ) n ∪ Finset.Icc (-(n : ℤ)) (-1)
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) n) (Finset.Icc (-(n : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂; rw [Finset.mem_Icc] at hx₁ hx₂; omega
  have hScard : #S = 2 * n := by
    rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]; omega
  have hf : ∀ y ∈ S, g ≤ #(A.offDiag.filter fun p ↦ p.1 - p.2 = y) := by
    intro y hy
    have hgy : g ≤ diffRep A y := by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hy
      rcases hy with hy | hy
      · exact hA y hy
      · rw [← diffRep_neg A y]; exact hA (-y) ⟨by omega, by omega⟩
    have hy0 : y ≠ 0 := by rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hy; omega
    have hfilter_eq : (A ×ˢ A).filter (fun p ↦ p.1 - p.2 = y) =
        A.offDiag.filter (fun p ↦ p.1 - p.2 = y) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      refine ⟨fun ⟨⟨ha, hb⟩, hsub⟩ ↦ ⟨⟨ha, hb, ?_⟩, hsub⟩,
        fun ⟨⟨ha, hb, _⟩, hsub⟩ ↦ ⟨⟨ha, hb⟩, hsub⟩⟩
      rintro rfl; exact hy0 (by simpa using hsub.symm)
    rwa [diffRep_eq_card_filter, hfilter_eq] at hgy
  have hbound := mul_card_le_card_of_preimage_ge A.offDiag S (fun p ↦ p.1 - p.2) g hf
  rw [hScard, Finset.offDiag_card, hcard] at hbound
  calc 2 * g * n = g * (2 * n) := by ring
    _ ≤ etaInt g n * etaInt g n - etaInt g n := hbound
    _ = etaInt g n * (etaInt g n - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]

/-- Integral square lower bound `2 * g * n ≤ etaInt g n ^ 2`. -/
theorem two_mul_le_etaInt_sq (g n : ℕ) : 2 * g * n ≤ etaInt g n ^ 2 := by
  rw [sq]; exact (two_mul_le_etaInt_mul_pred g n).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))

/-- Crude square-root lower bound on `etaInt g n / Real.sqrt n` for `1 ≤ n`. -/
theorem sqrt_two_mul_le_etaInt_div_sqrt_of_pos {g n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * (g : ℝ)) ≤ (etaInt g n : ℝ) / Real.sqrt (n : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsq : 2 * (g : ℝ) * (n : ℝ) ≤ (etaInt g n : ℝ) ^ 2 := by
    exact_mod_cast two_mul_le_etaInt_sq g n
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)] at hsqrt
  exact (le_div_iff₀ hsqrt_pos).mpr hsqrt

/-- Crude square-root lower bound on `etaInt g n / Real.sqrt n` for `1 < n`. -/
theorem sqrt_two_mul_le_etaInt_div_sqrt {g n : ℕ} (hn : 1 < n) :
    Real.sqrt (2 * (g : ℝ)) ≤ (etaInt g n : ℝ) / Real.sqrt (n : ℝ) :=
  sqrt_two_mul_le_etaInt_div_sqrt_of_pos (Nat.le_of_lt hn)

/-- Step size `k_n = ⌈√n⌉₊` in the explicit Rédei–Rényi `1`-difference basis `B_n`. -/
noncomputable def redeiRenyiStep (n : ℕ) : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊

/-- Definitional equality unfolding `redeiRenyiStep`. -/
theorem redeiRenyiStep_def (n : ℕ) : redeiRenyiStep n = ⌈Real.sqrt (n : ℝ)⌉₊ := rfl

/-- Positivity of `redeiRenyiStep n` for `1 ≤ n`. -/
theorem redeiRenyiStep_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ redeiRenyiStep n :=
  Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))

/-- Square upper bound `n ≤ redeiRenyiStep n ^ 2`. -/
theorem le_redeiRenyiStep_sq (n : ℕ) : n ≤ redeiRenyiStep n ^ 2 := by
  have hle : Real.sqrt (n : ℝ) ≤ (redeiRenyiStep n : ℝ) := Nat.le_ceil (Real.sqrt (n : ℝ))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; exact_mod_cast hsq

/-- Real upper bound `(redeiRenyiStep n : ℝ) < Real.sqrt n + 1`. -/
theorem redeiRenyiStep_lt_sqrt_add_one (n : ℕ) :
    (redeiRenyiStep n : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n)

/-- Explicit Rédei–Rényi `1`-difference basis `B_n` for `{1, ..., n}` of size `2 * ⌈√n⌉₊`. -/
noncomputable def redeiRenyiBasis (n : ℕ) : Finset ℤ :=
  Finset.Icc (1 : ℤ) ((redeiRenyiStep n : ℤ) - 1) ∪
    (Finset.Icc 1 (redeiRenyiStep n + 1)).image fun j : ℕ ↦ ((j * redeiRenyiStep n : ℕ) : ℤ)

/-- Definitional equality unfolding `redeiRenyiBasis`. -/
theorem redeiRenyiBasis_def (n : ℕ) :
    redeiRenyiBasis n = Finset.Icc (1 : ℤ) ((redeiRenyiStep n : ℤ) - 1) ∪
      (Finset.Icc 1 (redeiRenyiStep n + 1)).image
        fun j : ℕ ↦ ((j * redeiRenyiStep n : ℕ) : ℤ) := rfl

/-- `redeiRenyiBasis n` is always nonempty. -/
theorem redeiRenyiBasis_nonempty (n : ℕ) : (redeiRenyiBasis n).Nonempty :=
  ⟨((1 * redeiRenyiStep n : ℕ) : ℤ), Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 _⟩))⟩

/-- For `1 ≤ n`, `#(redeiRenyiBasis n) = 2 * redeiRenyiStep n`. -/
theorem card_redeiRenyiBasis {n : ℕ} (hn : 1 ≤ n) :
    #(redeiRenyiBasis n) = 2 * redeiRenyiStep n := by
  let k := redeiRenyiStep n
  have hk : 1 ≤ k := redeiRenyiStep_pos hn
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((k : ℤ) - 1))
      ((Finset.Icc 1 (k + 1)).image fun j : ℕ ↦ ((j * k : ℕ) : ℤ)) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁; rw [Finset.mem_image] at hx₂; rcases hx₂ with ⟨j, hj, rfl⟩
    have hjk : k ≤ j * k := Nat.le_mul_of_pos_left k (Finset.mem_Icc.mp hj).1; omega
  have hinj : Function.Injective fun j : ℕ ↦ ((j * k : ℕ) : ℤ) := fun j₁ j₂ hEq ↦
    Nat.mul_right_cancel hk (Int.ofNat.inj hEq)
  rw [redeiRenyiBasis_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, Int.card_Icc, Nat.card_Icc]; omega

/-- For every `n : ℕ`, `redeiRenyiBasis n` is a `1`-difference basis for `{1, ..., n}`. -/
theorem isDiffBasisFor_redeiRenyiBasis (n : ℕ) :
    IsDiffBasisFor 1 (Set.Icc (1 : ℤ) n) (redeiRenyiBasis n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let k := redeiRenyiStep n; have hk : 1 ≤ k := redeiRenyiStep_pos hn
  have mem_left : ∀ m : ℕ, 1 ≤ m → m < k → (m : ℤ) ∈ redeiRenyiBasis n := fun m hm₁ hmk ↦ by
    rw [redeiRenyiBasis_def]
    exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have mem_right : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ((j * k : ℕ) : ℤ) ∈ redeiRenyiBasis n :=
    fun j hj₁ hjk ↦ by
      rw [redeiRenyiBasis_def]; exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj₁, hjk⟩))
  intro x hx; rw [Set.mem_Icc] at hx
  refine Nat.succ_le_of_lt ((diffRep_pos_iff (redeiRenyiBasis n) x).mpr ?_)
  lift x to ℕ using (by omega); have hxn : x ≤ n := by omega
  rcases lt_trichotomy x k with hlt | rfl | hgt
  · exact ⟨(k : ℤ), by simpa using mem_right 1 le_rfl (Nat.le_add_left 1 k),
      ((k - x : ℕ) : ℤ), mem_left (k - x) (by omega) (by omega), by omega⟩
  · refine ⟨((2 * k : ℕ) : ℤ), mem_right 2 (by omega) (by omega),
      ((1 * k : ℕ) : ℤ), mem_right 1 le_rfl (Nat.le_add_left 1 k), ?_⟩
    push_cast; omega
  · have hdiv : x / k * k + x % k = x := by simpa [Nat.mul_comm] using Nat.div_add_mod x k
    have hr_lt : x % k < k := Nat.mod_lt x hk
    have hq_le : x / k ≤ k :=
      Nat.div_le_of_le_mul (hxn.trans (by simpa [sq] using le_redeiRenyiStep_sq n))
    have hkr_mem : ((k - x % k : ℕ) : ℤ) ∈ redeiRenyiBasis n := by
      rcases Nat.eq_zero_or_pos (x % k) with hr0 | _
      · simpa [hr0] using mem_right 1 le_rfl (Nat.le_add_left 1 k)
      · exact mem_left (k - x % k) (by omega) (by omega)
    refine ⟨(((x / k + 1) * k : ℕ) : ℤ),
      mem_right (x / k + 1) (Nat.le_add_left 1 _) (Nat.add_le_add_right hq_le 1),
      ((k - x % k : ℕ) : ℤ), hkr_mem, ?_⟩
    have hq_eq : (((x / k + 1) * k : ℕ) : ℤ) = ((x / k * k : ℕ) : ℤ) + k := by push_cast; ring
    have hkr_cast : ((k - x % k : ℕ) : ℤ) = (k : ℤ) - (x % k : ℕ) := by omega
    have hdiv_int : ((x / k * k : ℕ) : ℤ) + ((x % k : ℕ) : ℤ) = (x : ℤ) := by
      exact_mod_cast hdiv
    rw [hq_eq, hkr_cast]; linarith

/-- Union of `g` unit integer translates `{t + b | 0 ≤ t < g, b ∈ S}` of `S : Finset ℤ`. -/
def shiftBasis (g : ℕ) (S : Finset ℤ) : Finset ℤ :=
  ((Finset.range g) ×ˢ S).image fun p : ℕ × ℤ ↦ (p.1 : ℤ) + p.2

/-- Definitional equality unfolding `shiftBasis`. -/
theorem shiftBasis_def (g : ℕ) (S : Finset ℤ) :
    shiftBasis g S = ((Finset.range g) ×ˢ S).image fun p : ℕ × ℤ ↦ (p.1 : ℤ) + p.2 := rfl

/-- `shiftBasis 0 S = ∅`. -/
@[simp] theorem shiftBasis_zero (S : Finset ℤ) : shiftBasis 0 S = ∅ := by simp [shiftBasis_def]

/-- `shiftBasis g ∅ = ∅`. -/
@[simp] theorem shiftBasis_empty (g : ℕ) : shiftBasis g ∅ = ∅ := by simp [shiftBasis_def]

/-- Membership characterization for `shiftBasis`. -/
theorem mem_shiftBasis_iff {g : ℕ} {S : Finset ℤ} {z : ℤ} :
    z ∈ shiftBasis g S ↔ ∃ t < g, ∃ b ∈ S, (t : ℤ) + b = z := by
  simp only [shiftBasis_def, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨t, b, ⟨ht, hb⟩, h⟩ ↦ ⟨t, ht, b, hb, h⟩,
    fun ⟨t, ht, b, hb, h⟩ ↦ ⟨t, b, ⟨ht, hb⟩, h⟩⟩

/-- Cardinality upper bound `#(shiftBasis g S) ≤ g * #S`. -/
theorem card_shiftBasis_le (g : ℕ) (S : Finset ℤ) : #(shiftBasis g S) ≤ g * #S :=
  Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_range])

/-- Shifting a `1`-difference basis for `U ⊆ ℤ` yields a `g`-difference basis for `U`. -/
theorem IsDiffBasisFor.shift {U : Set ℤ} (g : ℕ) {S : Finset ℤ} (hS : IsDiffBasisFor 1 U S) :
    IsDiffBasisFor g U (shiftBasis g S) := by
  intro x hx; obtain ⟨b₁, hb₁, b₂, hb₂, hbx⟩ := (diffRep_pos_iff S x).mp (hS x hx)
  rw [diffRep_eq_card_filter]
  have hcard : #(Finset.range g) ≤
      #((shiftBasis g S ×ˢ shiftBasis g S).filter fun p ↦ p.1 - p.2 = x) := by
    refine Finset.card_le_card_of_injOn (fun t : ℕ ↦ ((t : ℤ) + b₁, (t : ℤ) + b₂)) ?_ ?_
    · intro t ht; rw [Finset.mem_coe, Finset.mem_range] at ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_shiftBasis_iff]
      exact ⟨⟨⟨t, ht, b₁, hb₁, rfl⟩, ⟨t, ht, b₂, hb₂, rfl⟩⟩, by omega⟩
    · intro _ _ _ _ hEq; exact Int.ofNat.inj (add_right_cancel (Prod.mk.inj hEq).1)
  simpa using hcard

/-- Shifting a `1`-difference basis for `{1, ..., n}` yields a `g`-difference basis. -/
theorem isDiffBasisFor_shiftBasis {n : ℕ} (g : ℕ) {S : Finset ℤ}
    (hS : IsDiffBasisFor 1 (Set.Icc (1 : ℤ) n) S) :
    IsDiffBasisFor g (Set.Icc (1 : ℤ) n) (shiftBasis g S) := hS.shift g

/-- Integral upper bound `etaInt g n ≤ 2 * redeiRenyiStep n * g` for `1 ≤ n`. -/
theorem etaInt_le_two_mul_redeiRenyiStep_mul {g n : ℕ} (hn : 1 ≤ n) :
    etaInt g n ≤ 2 * redeiRenyiStep n * g := by
  have hB := isDiffBasisFor_shiftBasis g (isDiffBasisFor_redeiRenyiBasis n)
  calc etaInt g n ≤ #(shiftBasis g (redeiRenyiBasis n)) := etaInt_le_card_of_isDiffBasisFor hB
    _ ≤ g * #(redeiRenyiBasis n) := card_shiftBasis_le g (redeiRenyiBasis n)
    _ = 2 * redeiRenyiStep n * g := by rw [card_redeiRenyiBasis hn]; ring

/-- Crude upper bound on `etaInt g n / Real.sqrt n` for `1 ≤ n`. -/
theorem etaInt_div_sqrt_le {g n : ℕ} (hn : 1 ≤ n) :
    (etaInt g n : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * (1 + 1 / Real.sqrt (n : ℝ)) * (g : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h1 : (etaInt g n : ℝ) ≤ 2 * (redeiRenyiStep n : ℝ) * (g : ℝ) := by
    exact_mod_cast etaInt_le_two_mul_redeiRenyiStep_mul (g := g) hn
  have h3 : (etaInt g n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) + 1) * (g : ℝ) := by
    have h2 := (redeiRenyiStep_lt_sqrt_add_one n).le
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g; nlinarith
  calc (etaInt g n : ℝ) / Real.sqrt (n : ℝ)
      ≤ (2 * (Real.sqrt (n : ℝ) + 1) * (g : ℝ)) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right h3 hsqrt_pos.le
    _ = 2 * (1 + 1 / Real.sqrt (n : ℝ)) * (g : ℝ) := by field_simp

/-- Monotonicity lower bound `etaInt 1 n ≤ etaInt g n` for `1 ≤ g`. -/
theorem etaInt_one_le_etaInt {g : ℕ} (hg : 1 ≤ g) (n : ℕ) : etaInt 1 n ≤ etaInt g n :=
  etaInt_mono_left hg n

/-- Translate upper bound `etaInt g n ≤ g * etaInt 1 n` for all `g, n : ℕ`. -/
theorem etaInt_le_mul_etaInt_one (g n : ℕ) : etaInt g n ≤ g * etaInt 1 n := by
  obtain ⟨S, hS, hcard⟩ := exists_isDiffBasisFor_card_eq_etaInt 1 n
  calc etaInt g n ≤ #(shiftBasis g S) := etaInt_le_card_of_isDiffBasisFor (hS.shift g)
    _ ≤ g * #S := card_shiftBasis_le g S
    _ = g * etaInt 1 n := by rw [hcard]

/-- Comparison inequalities `etaInt 1 n ≤ etaInt g n ≤ g * etaInt 1 n` for all `g ≥ 1` and
`n : ℕ`. -/
theorem etaInt_one_le_and_le_mul {g n : ℕ} (hg : 1 ≤ g) :
    etaInt 1 n ≤ etaInt g n ∧ etaInt g n ≤ g * etaInt 1 n :=
  ⟨etaInt_one_le_etaInt hg n, etaInt_le_mul_etaInt_one g n⟩

end CrudeBounds

section SumRepresentations

section NuGroupParam

variable {G : Type*} [AddCommGroup G]

/-- Sum representation count `r_{A + A}(s)` of `A : Finset G` at `s : G`. -/
noncomputable def sumRep (A : Finset G) (s : G) : ℕ :=
  Set.ncard {p : G × G | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = s}

/-- Minimum cardinality `\nu_g(S)` of a `g`-sum basis for `S ⊆ G`. -/
noncomputable def nu (g : ℕ) (S : Set G) : ℕ :=
  sInf (Finset.card '' {A : Finset G | ∀ x ∈ S, g ≤ sumRep A x})

end NuGroupParam

/-- Minimum cardinality `\nu_g(G)` of a `g`-sum basis of an abelian group `G`. -/
noncomputable def nuGroup (G : Type*) [AddCommGroup G] (g : ℕ) : ℕ := nu g (Set.univ : Set G)

/-- Definitional equality unfolding `nuGroup`. -/
theorem nuGroup_def (G : Type*) [AddCommGroup G] (g : ℕ) :
    nuGroup G g = nu g (Set.univ : Set G) := rfl

/-- At `g = 0`, `nuGroup G 0 = 0`. -/
@[simp] theorem nuGroup_zero (G : Type*) [AddCommGroup G] : nuGroup G 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, fun _ _ ↦ Nat.zero_le _, Finset.card_empty⟩)

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Definitional equality unfolding `sumRep`. -/
theorem sumRep_def (A : Finset G) (s : G) :
    sumRep A s = Set.ncard {p : G × G | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = s} := rfl

/-- Characterization of `sumRep` as a filtered product cardinality when `[DecidableEq G]`. -/
theorem sumRep_eq_card_filter [DecidableEq G] (A : Finset G) (s : G) :
    sumRep A s = #((A ×ˢ A).filter fun p ↦ p.1 + p.2 = s) := by
  rw [sumRep_def, ← Set.ncard_coe_finset]; congr 1; ext ⟨a, b⟩; simp [and_assoc]

/-- Relation between `sumRep` and Mathlib's `A.addConvolution A`. -/
theorem sumRep_eq_addConvolution [DecidableEq G] (A : Finset G) (s : G) :
    sumRep A s = A.addConvolution A s := by
  rw [sumRep_eq_card_filter, Finset.card_add_eq]

/-- The empty finset has zero sum representations at every element. -/
@[simp] theorem sumRep_empty (s : G) : sumRep (∅ : Finset G) s = 0 := by
  classical simp [sumRep_eq_card_filter]

/-- Every element has at most `#A` sum representations from `A`. -/
theorem sumRep_le_card (A : Finset G) (s : G) : sumRep A s ≤ #A := by
  classical rw [sumRep_eq_addConvolution]; exact Finset.addConvolution_le_card_left

/-- Monotonicity of `sumRep` in `A`. -/
theorem sumRep_mono {A B : Finset G} (hAB : A ⊆ B) (s : G) : sumRep A s ≤ sumRep B s := by
  classical
  simp_rw [sumRep_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hAB hAB))

/-- Positivity characterization of `sumRep A s`. -/
theorem sumRep_pos_iff (A : Finset G) (s : G) :
    0 < sumRep A s ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = s := by
  classical
  rw [sumRep_eq_card_filter, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Preservation of `sumRep` under additive group equivalences. -/
theorem sumRep_map_addEquiv (e : G ≃+ H) (A : Finset G) (s : G) :
    sumRep (A.map e.toEmbedding) (e s) = sumRep A s := by
  classical
  simp_rw [sumRep_eq_card_filter]
  refine Finset.card_nbij' (fun p ↦ (e.symm p.1, e.symm p.2)) (fun p ↦ (e p.1, e p.2))
    ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hxy ⊢
    rcases hxy with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hadd⟩
    exact ⟨⟨by simpa using ha, by simpa using hb⟩,
      by simpa [map_add] using congrArg e.symm hadd⟩
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hab ⊢
    exact ⟨⟨⟨a, hab.1.1, rfl⟩, ⟨b, hab.1.2, rfl⟩⟩, by simpa [map_add] using congrArg e hab.2⟩

/-- Additive group equivalence transport of `sumRep` at an arbitrary target element. -/
theorem sumRep_map_addEquiv_symm (e : G ≃+ H) (A : Finset G) (y : H) :
    sumRep (A.map e.toEmbedding) y = sumRep A (e.symm y) := by
  simpa using sumRep_map_addEquiv e A (e.symm y)

/-- In a finite abelian group `G`, `∑ s : G, sumRep A s = #A ^ 2`. -/
theorem sum_sumRep_eq_card_sq [Fintype G] (A : Finset G) : ∑ s : G, sumRep A s = #A ^ 2 := by
  classical
  simp_rw [sumRep_eq_card_filter]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 + p.2)
    (s := A ×ˢ A) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_product, sq]

/-- `A` is a `$g$-sum basis` for `S ⊆ G` if every `x ∈ S` satisfies `g ≤ sumRep A x`. -/
def IsSumBasisFor (g : ℕ) (S : Set G) (A : Finset G) : Prop := ∀ x ∈ S, g ≤ sumRep A x

/-- Definitional equality unfolding `IsSumBasisFor`. -/
theorem isSumBasisFor_def (g : ℕ) (S : Set G) (A : Finset G) :
    IsSumBasisFor g S A = (∀ x ∈ S, g ≤ sumRep A x) := rfl

/-- Logical characterization of `IsSumBasisFor`. -/
@[simp, grind =] theorem isSumBasisFor_iff {g : ℕ} {S : Set G} {A : Finset G} :
    IsSumBasisFor g S A ↔ ∀ x ∈ S, g ≤ sumRep A x := Iff.rfl

/-- `A` is a `$g$-sum basis` of `G` if `IsSumBasisFor g univ A`. -/
def IsSumBasis (g : ℕ) (A : Finset G) : Prop := IsSumBasisFor g Set.univ A

/-- Definitional equality unfolding `IsSumBasis`. -/
theorem isSumBasis_def (g : ℕ) (A : Finset G) :
    IsSumBasis g A = IsSumBasisFor g Set.univ A := rfl

/-- Logical characterization of `IsSumBasis`. -/
@[simp, grind =] theorem isSumBasis_iff {g : ℕ} {A : Finset G} :
    IsSumBasis g A ↔ ∀ x : G, g ≤ sumRep A x := by simp [IsSumBasis, IsSumBasisFor]

/-- Every finite set is a `0`-sum basis for any set `S`. -/
theorem isSumBasisFor_zero (S : Set G) (A : Finset G) : IsSumBasisFor 0 S A :=
  fun _ _ ↦ Nat.zero_le _

/-- Every finite set is a `0`-sum basis of `G`. -/
theorem isSumBasis_zero (A : Finset G) : IsSumBasis 0 A :=
  isSumBasisFor_zero Set.univ A

/-- Every finite set is a `g`-sum basis for `∅`. -/
theorem isSumBasisFor_empty_set (g : ℕ) (A : Finset G) : IsSumBasisFor g ∅ A :=
  fun _ hx ↦ hx.elim

/-- Monotonicity of `IsSumBasisFor` under decreasing `g`. -/
theorem IsSumBasisFor.anti_left {g₁ g₂ : ℕ} {S : Set G} {A : Finset G}
    (hg : g₁ ≤ g₂) (hA : IsSumBasisFor g₂ S A) : IsSumBasisFor g₁ S A :=
  fun x hx ↦ hg.trans (hA x hx)

/-- Monotonicity of `IsSumBasisFor` under shrinking `S`. -/
theorem IsSumBasisFor.anti_set {g : ℕ} {S₁ S₂ : Set G} {A : Finset G}
    (hS : S₁ ⊆ S₂) (hA : IsSumBasisFor g S₂ A) : IsSumBasisFor g S₁ A :=
  fun x hx ↦ hA x (hS hx)

/-- Monotonicity of `IsSumBasisFor` under enlarging `A`. -/
theorem IsSumBasisFor.mono {g : ℕ} {S : Set G} {A B : Finset G}
    (hAB : A ⊆ B) (hA : IsSumBasisFor g S A) : IsSumBasisFor g S B :=
  fun x hx ↦ (hA x hx).trans (sumRep_mono hAB x)

/-- Definitional equality unfolding `nu`. -/
theorem nu_def (g : ℕ) (S : Set G) :
    nu g S = sInf (Finset.card '' {A : Finset G | IsSumBasisFor g S A}) := rfl

/-- At `g = 0`, `nu 0 S = 0`. -/
@[simp] theorem nu_zero_left (S : Set G) : nu 0 S = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, isSumBasisFor_zero S ∅, Finset.card_empty⟩)

/-- Upper bound on `nu g S` from any `g`-sum basis for `S`. -/
theorem nu_le_card_of_isSumBasisFor {g : ℕ} {S : Set G} {A : Finset G}
    (hA : IsSumBasisFor g S A) : nu g S ≤ #A := Nat.sInf_le ⟨A, hA, rfl⟩

/-- Existence of a `g`-sum basis for `S` attaining `nu g S` when one exists. -/
theorem exists_isSumBasisFor_card_eq_nu {g : ℕ} {S : Set G}
    (hex : ∃ A : Finset G, IsSumBasisFor g S A) :
    ∃ A : Finset G, IsSumBasisFor g S A ∧ #A = nu g S := by
  obtain ⟨A₀, hA₀⟩ := hex
  exact Nat.sInf_mem (s := Finset.card '' {A : Finset G | IsSumBasisFor g S A}) ⟨#A₀, A₀, hA₀, rfl⟩

/-- Upper bound on `nuGroup G g` from any `g`-sum basis of `G`. -/
theorem nuGroup_le_card_of_isSumBasis {g : ℕ} {A : Finset G} (hA : IsSumBasis g A) :
    nuGroup G g ≤ #A := nu_le_card_of_isSumBasisFor hA

/-- Invariance of `nuGroup` under additive group equivalences. -/
theorem nuGroup_congr_addEquiv (e : G ≃+ H) (g : ℕ) : nuGroup G g = nuGroup H g := by
  simp only [nuGroup_def, nu_def]; congr 1; ext n; constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map e.toEmbedding, fun y _ ↦ ?_, Finset.card_map e.toEmbedding⟩
    rw [sumRep_map_addEquiv_symm]; exact hA (e.symm y) (Set.mem_univ _)
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B.map e.symm.toEmbedding, fun x _ ↦ ?_, Finset.card_map e.symm.toEmbedding⟩
    rw [sumRep_map_addEquiv_symm, AddEquiv.symm_symm]; exact hB (e x) (Set.mem_univ _)

/-- Minimum cardinality `\nu_g(n)` of a `g`-sum basis for `{1, ..., n}` in `ℤ`. -/
noncomputable def nuInt (g n : ℕ) : ℕ := nu g (Set.Icc (1 : ℤ) n)

/-- Definitional equality unfolding `nuInt`. -/
theorem nuInt_def (g n : ℕ) : nuInt g n = nu g (Set.Icc (1 : ℤ) n) := rfl

/-- At `g = 0`, `nuInt 0 n = 0`. -/
@[simp] theorem nuInt_zero_left (n : ℕ) : nuInt 0 n = 0 := nu_zero_left (Set.Icc (1 : ℤ) n)

/-- At `n = 0`, `nuInt g 0 = 0`. -/
@[simp] theorem nuInt_zero_right (g : ℕ) : nuInt g 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, by simp, Finset.card_empty⟩)

/-- Upper bound on `nuInt g n` from any `g`-sum basis for `{1, ..., n}`. -/
theorem nuInt_le_card_of_isSumBasisFor {g n : ℕ} {A : Finset ℤ}
    (hA : IsSumBasisFor g (Set.Icc (1 : ℤ) n) A) : nuInt g n ≤ #A :=
  nu_le_card_of_isSumBasisFor hA

/-- `A ⊆ S` has `$g$-bounded sums` if `sumRep A s ≤ g` for every `s : G`. -/
def IsBoundedSumSet (g : ℕ) (S : Set G) (A : Finset G) : Prop :=
  (A : Set G) ⊆ S ∧ ∀ s : G, sumRep A s ≤ g

/-- Definitional equality unfolding `IsBoundedSumSet`. -/
theorem isBoundedSumSet_def (g : ℕ) (S : Set G) (A : Finset G) :
    IsBoundedSumSet g S A = ((A : Set G) ⊆ S ∧ ∀ s : G, sumRep A s ≤ g) := rfl

/-- Logical characterization of `IsBoundedSumSet`. -/
@[simp, grind =] theorem isBoundedSumSet_iff {g : ℕ} {S : Set G} {A : Finset G} :
    IsBoundedSumSet g S A ↔ (A : Set G) ⊆ S ∧ ∀ s : G, sumRep A s ≤ g := Iff.rfl

/-- The empty finset has `g`-bounded sums in every set `S`. -/
theorem isBoundedSumSet_empty (g : ℕ) (S : Set G) : IsBoundedSumSet g S ∅ :=
  ⟨by simp, fun _ ↦ by simp⟩

/-- Increasing `g` preserves `IsBoundedSumSet`. -/
theorem IsBoundedSumSet.mono_left {g₁ g₂ : ℕ} {S : Set G} {A : Finset G}
    (hg : g₁ ≤ g₂) (hA : IsBoundedSumSet g₁ S A) : IsBoundedSumSet g₂ S A :=
  ⟨hA.1, fun s ↦ (hA.2 s).trans hg⟩

/-- Enlarging `S` preserves `IsBoundedSumSet`. -/
theorem IsBoundedSumSet.mono_set {g : ℕ} {S₁ S₂ : Set G} {A : Finset G}
    (hS : S₁ ⊆ S₂) (hA : IsBoundedSumSet g S₁ A) : IsBoundedSumSet g S₂ A :=
  ⟨hA.1.trans hS, hA.2⟩

/-- Taking subsets preserves `IsBoundedSumSet`. -/
theorem IsBoundedSumSet.mono {g : ℕ} {S : Set G} {A B : Finset G}
    (hBA : B ⊆ A) (hA : IsBoundedSumSet g S A) : IsBoundedSumSet g S B :=
  ⟨(Finset.coe_subset.mpr hBA).trans hA.1, fun s ↦ (sumRep_mono hBA s).trans (hA.2 s)⟩

/-- Maximum cardinality `\beta_g(S)` of a `g`-bounded-sum subset `A ⊆ S`. -/
noncomputable def beta (g : ℕ) (S : Set G) : ℕ :=
  sSup (Finset.card '' {A : Finset G | IsBoundedSumSet g S A})

/-- Definitional equality unfolding `beta`. -/
theorem beta_def (g : ℕ) (S : Set G) :
    beta g S = sSup (Finset.card '' {A : Finset G | IsBoundedSumSet g S A}) := rfl

/-- For finite `S`, cardinalities of `g`-bounded-sum subsets of `S` are bounded above. -/
theorem bddAbove_card_isBoundedSumSet {g : ℕ} {S : Set G} (hS : S.Finite) :
    BddAbove (Finset.card '' {A : Finset G | IsBoundedSumSet g S A}) := by
  refine ⟨hS.toFinset.card, ?_⟩; rintro _ ⟨A, hA, rfl⟩
  exact Finset.card_le_card fun a ha ↦ hS.mem_toFinset.mpr (hA.1 ha)

/-- Any `g`-bounded-sum subset `A` of a finite set `S` satisfies `#A ≤ beta g S`. -/
theorem card_le_beta_of_isBoundedSumSet {g : ℕ} {S : Set G} (hS : S.Finite) {A : Finset G}
    (hA : IsBoundedSumSet g S A) : #A ≤ beta g S :=
  le_csSup (bddAbove_card_isBoundedSumSet hS) ⟨A, hA, rfl⟩

/-- Existence of a `g`-bounded-sum subset of finite `S` achieving `beta g S`. -/
theorem exists_isBoundedSumSet_card_eq_beta {g : ℕ} {S : Set G} (hS : S.Finite) :
    ∃ A : Finset G, IsBoundedSumSet g S A ∧ #A = beta g S :=
  Nat.sSup_mem (s := Finset.card '' {A : Finset G | IsBoundedSumSet g S A})
    ⟨0, ∅, isBoundedSumSet_empty g S, Finset.card_empty⟩ (bddAbove_card_isBoundedSumSet hS)

/-- Maximum cardinality `\beta_g(n)` of a `g`-bounded-sum subset of `{1, ..., n}` in `ℤ`. -/
noncomputable def betaInt (g n : ℕ) : ℕ := beta g (Set.Icc (1 : ℤ) n)

/-- Definitional equality unfolding `betaInt`. -/
theorem betaInt_def (g n : ℕ) : betaInt g n = beta g (Set.Icc (1 : ℤ) n) := rfl

/-- At `n = 0`, `betaInt g 0 = 0`. -/
@[simp] theorem betaInt_zero_right (g : ℕ) : betaInt g 0 = 0 := by
  have h0 : Finset.card '' {A : Finset ℤ | IsBoundedSumSet g (Set.Icc (1 : ℤ) (0 : ℕ)) A} =
      {0} := by
    ext k; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, isBoundedSumSet_iff]
    refine ⟨?_, by rintro rfl; exact ⟨∅, ⟨by simp, fun _ ↦ by simp⟩, Finset.card_empty⟩⟩
    rintro ⟨A, ⟨hsub, _⟩, rfl⟩
    have hA : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      have := Set.mem_Icc.mp (hsub ha); omega
    simp [hA]
  rw [betaInt_def, beta_def, h0, csSup_singleton]

/-- Any `g`-bounded-sum subset `A ⊆ {1, ..., n}` satisfies `#A ≤ betaInt g n`. -/
theorem card_le_betaInt {g n : ℕ} {A : Finset ℤ}
    (hA : IsBoundedSumSet g (Set.Icc (1 : ℤ) n) A) : #A ≤ betaInt g n :=
  card_le_beta_of_isBoundedSumSet (Set.finite_Icc (1 : ℤ) n) hA

/-- Existence of a `g`-bounded-sum subset of `{1, ..., n}` achieving `betaInt g n`. -/
theorem exists_isBoundedSumSet_card_eq_betaInt (g n : ℕ) :
    ∃ A : Finset ℤ, IsBoundedSumSet g (Set.Icc (1 : ℤ) n) A ∧ #A = betaInt g n :=
  exists_isBoundedSumSet_card_eq_beta (Set.finite_Icc (1 : ℤ) n)

/-- Trivial upper bound `betaInt g n ≤ n`. -/
theorem betaInt_le_self (g n : ℕ) : betaInt g n ≤ n := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoundedSumSet_card_eq_betaInt g n
  calc betaInt g n = #A := hcard.symm
    _ ≤ #(Finset.Icc (1 : ℤ) n) := Finset.card_le_card fun a ha ↦ Finset.mem_Icc.mpr (hA.1 ha)
    _ = n := by simp

/-- Monotonicity of `betaInt g n` in `g`. -/
theorem betaInt_mono_left {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) (n : ℕ) : betaInt g₁ n ≤ betaInt g₂ n := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoundedSumSet_card_eq_betaInt g₁ n
  exact hcard.symm.trans_le (card_le_betaInt (hA.mono_left hg))

/-- Monotonicity of `betaInt g n` in `n`. -/
theorem betaInt_mono_right (g : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : betaInt g n₁ ≤ betaInt g n₂ := by
  obtain ⟨A, hA, hcard⟩ := exists_isBoundedSumSet_card_eq_betaInt g n₁
  exact hcard.symm.trans_le (card_le_betaInt (hA.mono_set (Set.Icc_subset_Icc_right (by omega))))

/-- `A` is an additive Sidon set iff `diffRep A x ≤ 1` for every nonzero `x : G`. -/
theorem isAddSidon_coe_iff_forall_ne_zero_diffRep_le_one (A : Finset G) :
    Set.IsAddSidon (A : Set G) ↔ ∀ x : G, x ≠ 0 → diffRep A x ≤ 1 := by
  classical
  simp_rw [diffRep_eq_addConvolution_neg]
  exact Finset.isAddSidon_coe_iff_addConvolution_neg_le_one (A := A)

/-- In an abelian group `G` without `2`-torsion (`x + x = 0 → x = 0`), `A` is an additive Sidon
set iff `sumRep A s ≤ 2` for every `s : G`. -/
theorem isAddSidon_coe_iff_forall_sumRep_le_two (h2 : ∀ x : G, x + x = 0 → x = 0)
    (A : Finset G) : Set.IsAddSidon (A : Set G) ↔ ∀ s : G, sumRep A s ≤ 2 := by
  classical
  simp_rw [sumRep_eq_card_filter]
  refine ⟨fun hS s ↦ ?_, fun hsum a ha b hb c hc d hd habcd ↦ ?_⟩
  · let F := (A ×ˢ A).filter fun p ↦ p.1 + p.2 = s
    rcases F.eq_empty_or_nonempty with hF | ⟨⟨a, b⟩, hab⟩
    · simp [F, hF]
    · simp only [F, Finset.mem_filter, Finset.mem_product] at hab
      have hsub : F ⊆ ({(a, b), (b, a)} : Finset (G × G)) := by
        rintro ⟨c, d⟩ hcd; simp only [F, Finset.mem_filter, Finset.mem_product] at hcd
        rcases hS hab.1.1 hab.1.2 hcd.1.1 hcd.1.2 (hab.2.trans hcd.2.symm) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · let F := (A ×ˢ A).filter fun p ↦ p.1 + p.2 = a + b
    have hF_le : #F ≤ 2 := hsum (a + b)
    have hab_m : (a, b) ∈ F := Finset.mem_filter.mpr ⟨Finset.mk_mem_product ha hb, rfl⟩
    have hba_m : (b, a) ∈ F := Finset.mem_filter.mpr ⟨Finset.mk_mem_product hb ha, add_comm b a⟩
    have hcd_m : (c, d) ∈ F := Finset.mem_filter.mpr ⟨Finset.mk_mem_product hc hd, habcd.symm⟩
    have hdc_m : (d, c) ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mk_mem_product hd hc, (add_comm d c).trans habcd.symm⟩
    by_cases hab : a = b
    · subst hab; by_cases hcd : c = d
      · subst hcd
        have hac : a = c := sub_eq_zero.mp (h2 (a - c) (by
          calc (a - c) + (a - c) = (a + a) - (c + c) := by abel
            _ = 0 := sub_eq_zero.mpr habcd))
        exact Or.inl ⟨hac, hac⟩
      · exfalso
        have hsub : ({(a, a), (c, d), (d, c)} : Finset (G × G)) ⊆ F := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        have hne3 : (c, d) ∉ ({(d, c)} : Finset (G × G)) := by simp [hcd]
        have hne1 : (a, a) ∉ ({(c, d), (d, c)} : Finset (G × G)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hcd rfl
        have hcard3 : #({(a, a), (c, d), (d, c)} : Finset (G × G)) = 3 := by
          rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne3,
            Finset.card_singleton]
        have h3le := hcard3 ▸ Finset.card_le_card hsub; omega
    · have hpair_card : #({(a, b), (b, a)} : Finset (G × G)) = 2 :=
        Finset.card_pair fun h ↦ hab (Prod.mk.inj h).1
      have hpair_sub : ({(a, b), (b, a)} : Finset (G × G)) ⊆ F := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hFeq : ({(a, b), (b, a)} : Finset (G × G)) = F :=
        Finset.eq_of_subset_of_card_le hpair_sub (by omega)
      rw [← hFeq, Finset.mem_insert, Finset.mem_singleton] at hcd_m
      rcases hcd_m with h1 | h2'
      · exact Or.inl ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h1).2.symm⟩
      · exact Or.inr ⟨(Prod.mk.inj h2').2.symm, (Prod.mk.inj h2').1.symm⟩

/-- Over `ℤ`, `diffRep A x ≤ 1` for nonzero `x` is equivalent to `sumRep A s ≤ 2` for all `s`. -/
theorem forall_ne_zero_diffRep_le_one_iff_forall_sumRep_le_two (A : Finset ℤ) :
    (∀ x : ℤ, x ≠ 0 → diffRep A x ≤ 1) ↔ (∀ s : ℤ, sumRep A s ≤ 2) :=
  (isAddSidon_coe_iff_forall_ne_zero_diffRep_le_one A).symm.trans
    (isAddSidon_coe_iff_forall_sumRep_le_two (fun _ hx ↦ by omega) A)

/-- Equality `alphaInt 1 n = betaInt 2 n` for maximum Sidon subsets of `{1, ..., n}`. -/
theorem alphaInt_one_eq_betaInt_two (n : ℕ) : alphaInt 1 n = betaInt 2 n := by
  simp only [alphaInt_def, betaInt_def, alpha_def, beta_def]; congr 1; ext k; refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, ⟨hA.1, (forall_ne_zero_diffRep_le_one_iff_forall_sumRep_le_two A).mp hA.2⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, ⟨hA.1, (forall_ne_zero_diffRep_le_one_iff_forall_sumRep_le_two A).mpr hA.2⟩, rfl⟩

/-- In characteristic `2` (`∀ x : G, x + x = 0`), sum and difference counts coincide. -/
theorem sumRep_eq_diffRep_of_add_self_eq_zero (h2 : ∀ x : G, x + x = 0)
    (A : Finset G) (x : G) : sumRep A x = diffRep A x := by
  have hneg : ∀ y : G, -y = y := fun y ↦ eq_neg_iff_add_eq_zero.mpr (h2 y) |>.symm
  simp only [sumRep_def, diffRep_def, sub_eq_add_neg, hneg]

/-- In characteristic `2`, `g`-sum bases and `g`-difference bases for `S` coincide. -/
theorem isSumBasisFor_iff_isDiffBasisFor_of_add_self_eq_zero (h2 : ∀ x : G, x + x = 0)
    {g : ℕ} {S : Set G} {A : Finset G} : IsSumBasisFor g S A ↔ IsDiffBasisFor g S A := by
  simp only [IsSumBasisFor, IsDiffBasisFor, sumRep_eq_diffRep_of_add_self_eq_zero h2]

/-- In characteristic `2`, `g`-sum bases and `g`-difference bases of `G` coincide. -/
theorem isSumBasis_iff_isDiffBasis_of_add_self_eq_zero (h2 : ∀ x : G, x + x = 0)
    {g : ℕ} {A : Finset G} : IsSumBasis g A ↔ IsDiffBasis g A :=
  isSumBasisFor_iff_isDiffBasisFor_of_add_self_eq_zero h2

/-- In characteristic `2`, `nu g S = eta g S`. -/
theorem nu_eq_eta_of_add_self_eq_zero (h2 : ∀ x : G, x + x = 0) (g : ℕ) (S : Set G) :
    nu g S = eta g S := by
  simp only [nu_def, eta_def, isSumBasisFor_iff_isDiffBasisFor_of_add_self_eq_zero h2]

/-- In characteristic `2`, `nuGroup G g = etaGroup G g`. -/
theorem nuGroup_eq_etaGroup_of_add_self_eq_zero (h2 : ∀ x : G, x + x = 0) (g : ℕ) :
    nuGroup G g = etaGroup G g :=
  nu_eq_eta_of_add_self_eq_zero h2 g Set.univ

end SumRepresentations

end Papers.arxiv_2501_11736
