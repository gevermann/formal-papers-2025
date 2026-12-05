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

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Papers.arxiv_2510_07617.UniversalInverses

/-!
# Free-Product Specializations, Singleton Reduction, Bicyclic Endomorphisms, and Special Monoids

This module establishes the structural and universal-property results surrounding universal
inverses in free monoids $\langle X : \mathbf{i}(S)\rangle$ (`FreeAdjoinInv X S`) when $S$ consists
of single-letter generators or finite families of words, together with bicyclic-pair conjugation
endomorphisms on monoids and rings, one-relator special monoid presentations, and the comparison
homomorphism to general special monoids:

1. Every subset of the generator set $X \subseteq \langle X\rangle$ is overlap-free, $\langle X :
   \mathbf{i}(X)\rangle \simeq^* \mathrm{FreeGroup}(X)$, and for any $X_0 \subseteq X$ one has
   $\langle X : \mathbf{i}(X_0)\rangle \simeq^* \mathrm{FreeGroup}(X_0) * \langle X \setminus
   X_0\rangle$. Factoring an inverted word $w = w_1 w_2 \in T$ yields a right-invertible element
   $w_1$ with right inverse $w_2 \mathbf{i}(w)$, and any pair $x y = 1$ with $y x \ne 1$ in a monoid
   embeds the bicyclic monoid $\mathcal{B}$ with non-identity idempotent $y x$.
2. Every finite subset $S \subseteq M$ of a monoid (and in particular every finite $S \subseteq
   \langle X\rangle$) is inverse-equivalent to a singleton $\{w\}$ formed by the iterated
   palindromic product $w_1 \cdots w_{n - 1} w_n w_{n - 1} \cdots w_1$.
3. For any $x, y$ in a monoid $M$ (or ring $R$) with $x y = 1$ and $y x \ne 1$, the map $z \mapsto
   y z x$ is an injective semigroup (or non-unital ring) endomorphism that is not unital.
4. For any word $w \in \langle X\rangle$, $\langle X : \mathbf{i}(w)\rangle \simeq^* \langle X
   \cup \{z\} \mid w z w = 1\rangle$, so every $\langle X : \mathbf{i}(S)\rangle$ with finite $S$
   admits a one-relator special monoid presentation, and the quotient homomorphism $\langle X :
   \mathbf{i}(S)\rangle \to \langle X \mid w = 1 \;(w \in S)\rangle$ carries invertible words of
   $\langle X : \mathbf{i}(S)\rangle$ into invertible words of the special monoid.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_07617.isOverlapFreeSet_range_of`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_image_of`,
  `Papers.arxiv_2510_07617.freeAdjoinInvRangeOfMulEquivFreeGroup`,
  `Papers.arxiv_2510_07617.freeAdjoinInvImageOfMulEquivCoprod`,
  `Papers.arxiv_2510_07617.freeAdjoinInvSubsetRangeOfMulEquivCoprod`,
  `Papers.arxiv_2510_07617.bicyclicSubmonoidHom`.
- `Papers.arxiv_2510_07617.palindromicProd`,
  `Papers.arxiv_2510_07617.palindromicProd_eq_dropLast_mul_getLast`,
  `Papers.arxiv_2510_07617.isInverseEquiv_singleton_palindromicProd`,
  `Papers.arxiv_2510_07617.exists_singleton_isInverseEquiv_of_finite_monoid`,
  `Papers.arxiv_2510_07617.exists_singleton_isInverseEquiv_of_finite`.
- `Papers.arxiv_2510_07617.bicyclicConjEndo`,
  `Papers.arxiv_2510_07617.bicyclicConjEndo_injective`,
  `Papers.arxiv_2510_07617.not_exists_monoidHom_eq_bicyclicConjEndo`,
  `Papers.arxiv_2510_07617.bicyclicConjNonUnitalRingHom`,
  `Papers.arxiv_2510_07617.bicyclicConjNonUnitalRingHom_injective`,
  `Papers.arxiv_2510_07617.not_exists_ringHom_eq_bicyclicConjNonUnitalRingHom`.
- `Papers.arxiv_2510_07617.OneRelSpecialMonoid`,
  `Papers.arxiv_2510_07617.freeAdjoinInvSingletonMulEquivOneRelSpecial`,
  `Papers.arxiv_2510_07617.exists_mulEquiv_oneRelSpecial_of_finite`,
  `Papers.arxiv_2510_07617.SpecialMonoid`,
  `Papers.arxiv_2510_07617.toSpecialMonoidHom`,
  `Papers.arxiv_2510_07617.invertible_subset_specialMonoid_invertible`.

## Source correspondence

- `monoids_and_invs.tex`:
  - Section 4 (`\label{S.observations}`, lines 736–758): `isOverlapFreeSet_range_of`,
    `isOverlapFreeSet_image_of`, `freeAdjoinInvRangeOfMulEquivFreeGroup`,
    `freeAdjoinInvImageOfMulEquivCoprod`, `freeAdjoinInvSubsetRangeOfMulEquivCoprod`,
    `freeAdjoinInv_of_mul_right_inv`, `bicyclicSubmonoidHom`, `bicyclicSubmonoidHom_injective_iff`
  - Lemma 4.1 and display `(4.2)` (`\label{d.w=}`, lines 769–806):
    `palindromicProd`, `palindromicProd_eq_dropLast_mul_getLast`,
    `wordsOverlapNoninclusively_mul_mid_self`, `isInverseEquiv_singleton_palindromicProd`,
    `exists_singleton_isInverseEquiv_of_finite_monoid`,
    `exists_singleton_isInverseEquiv_of_finite`
  - Lemma 4.3, display `(4.4)`, and line 833 (lines
    813–834): `bicyclicConjEndo`, `bicyclicConjEndo_injective`, `bicyclicConjEndo_one_ne_one`,
    `not_exists_monoidHom_eq_bicyclicConjEndo`, `bicyclicConjNonUnitalRingHom`,
    `bicyclicConjNonUnitalRingHom_injective`, `bicyclicConjNonUnitalRingHom_one_ne_one`,
    `not_exists_ringHom_eq_bicyclicConjNonUnitalRingHom`
  - Section 6 (`\label{S.special}`, lines 1070–1084): `oneRelSpecialRel`, `OneRelSpecialMonoid`,
    `freeAdjoinInvSingletonMulEquivOneRelSpecial`, `exists_mulEquiv_oneRelSpecial_of_finite`,
    `oneRelSpecialMonoidMulEquivSpecialMonoid`
  - Section 6 and display `(6.1)` (`\label{d.inclusion}`, lines 1098–1121):
    `specialMonoidRel`, `SpecialMonoid`, `toSpecialMonoidHom`, `toSpecialMonoidHom_surjective`,
    `invertible_subset_specialMonoid_invertible`, `specialMonoid_forall_isUnit_mk_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07617

universe u v

/-! ### 1. Free Group, Free Product, and Bicyclic Submonoid Observations -/

section FreeGroupAndCoprod

private lemma not_overlapsRight_of_of {X : Type u} (x y : X) :
    ¬ OverlapsRight (FreeMonoid.of x) (FreeMonoid.of y) := by
  rw [overlapsRight_iff]
  rintro ⟨a, b, c, hb, hac, hab, hbc⟩
  have hlen_b : b.toList.length ≠ 0 :=
    mt List.length_eq_zero_iff.mp (fun h ↦ hb (FreeMonoid.ext h))
  have hlen1 : 1 = a.toList.length + b.toList.length := by
    simpa using congrArg (fun w : FreeMonoid X ↦ w.toList.length) hab
  have hlen2 : 1 = b.toList.length + c.toList.length := by
    simpa using congrArg (fun w : FreeMonoid X ↦ w.toList.length) hbc
  rcases hac with ha | hc
  · exact ha (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  · exact hc (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))

/-- The full set of single-letter generators `Set.range FreeMonoid.of` in $\langle X\rangle$ is
overlap-free. -/
theorem isOverlapFreeSet_range_of (X : Type u) :
    IsOverlapFreeSet (Set.range (FreeMonoid.of : X → FreeMonoid X)) := by
  rw [isOverlapFreeSet_iff]
  refine ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ FreeMonoid.of_ne_one x, fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ hov ↦ ?_⟩
  rw [← hx, ← hy, wordsOverlap_iff] at hov
  exact hov.elim (not_overlapsRight_of_of x y) (not_overlapsRight_of_of y x)

/-- For every subset $X_0 \subseteq X$, the image `FreeMonoid.of '' X₀` of length-one generators in
$\langle X\rangle$ is overlap-free. -/
theorem isOverlapFreeSet_image_of {X : Type u} (X₀ : Set X) :
    IsOverlapFreeSet (FreeMonoid.of '' X₀) :=
  (isOverlapFreeSet_range_of X).subset (Set.image_subset_range _ _)

private lemma freeGroup_monoidHom_ext {α : Type*} {P : Type*} [Monoid P]
    {f g : FreeGroup α →* P} (h : ∀ x : α, f (FreeGroup.of x) = g (FreeGroup.of x)) :
    f = g := by
  let H : Subgroup (FreeGroup α) :=
    { carrier := {w | f w = g w}
      mul_mem' := fun {a b} ha hb ↦ by change f (a * b) = g (a * b); rw [map_mul, map_mul, ha, hb]
      one_mem' := by change f 1 = g 1; rw [map_one, map_one]
      inv_mem' := fun {a} ha ↦ by
        change f a⁻¹ = g a⁻¹
        have ha' : f a = g a := ha
        have hl : g a⁻¹ * f a = 1 := by rw [ha', ← map_mul, inv_mul_cancel, map_one]
        have hr : f a * f a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact (eq_of_left_inv_of_right_inv hl hr).symm }
  have hle : Set.range (FreeGroup.of : α → FreeGroup α) ⊆ (H : Set (FreeGroup α)) := by
    rintro _ ⟨x, rfl⟩; exact h x
  have htop : H = ⊤ := top_unique (FreeGroup.closure_range_of α ▸ (Subgroup.closure_le H).mpr hle)
  exact MonoidHom.ext fun w ↦ show w ∈ H from htop ▸ Subgroup.mem_top w

private noncomputable def rangeOfToFreeGroup (X : Type u) :
    FreeAdjoinInv X (Set.range FreeMonoid.of) →* FreeGroup X :=
  FreeAdjoinInv.lift (Set.range FreeMonoid.of) (FreeMonoid.lift FreeGroup.of)
    fun _ _ ↦ Group.isUnit _

@[simp] private lemma rangeOfToFreeGroup_of (X : Type u) (w : FreeMonoid X) :
    rangeOfToFreeGroup X (FreeAdjoinInv.of (Set.range FreeMonoid.of) w) =
      FreeMonoid.lift FreeGroup.of w :=
  FreeAdjoinInv.lift_of (Set.range FreeMonoid.of) (FreeMonoid.lift FreeGroup.of)
    (fun _ _ ↦ Group.isUnit _) w

private def freeGroupToRangeOf (X : Type u) :
    FreeGroup X →* FreeAdjoinInv X (Set.range FreeMonoid.of) :=
  (Units.coeHom (FreeAdjoinInv X (Set.range FreeMonoid.of))).comp
    (FreeGroup.lift fun x ↦ FreeAdjoinInv.unitOfMem (Set.range FreeMonoid.of) ⟨x, rfl⟩)

@[simp] private lemma freeGroupToRangeOf_of (X : Type u) (x : X) :
    freeGroupToRangeOf X (FreeGroup.of x) =
      FreeAdjoinInv.of (Set.range FreeMonoid.of) (FreeMonoid.of x) := by
  simp only [freeGroupToRangeOf, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Units.coeHom_apply]
  rfl

/-- Adjoining universal two-sided inverses to all generators $X$ of the free monoid
$\langle X\rangle$ yields the free group on $X$:
$\langle X : \mathbf{i}(X)\rangle \simeq^* \mathrm{FreeGroup}(X)$. -/
noncomputable def freeAdjoinInvRangeOfMulEquivFreeGroup (X : Type u) :
    FreeAdjoinInv X (Set.range FreeMonoid.of) ≃* FreeGroup X :=
  MonoidHom.toMulEquiv (rangeOfToFreeGroup X) (freeGroupToRangeOf X)
    (FreeAdjoinInv.hom_ext <| FreeMonoid.hom_eq fun _ ↦ by simp)
    (freeGroup_monoidHom_ext fun _ ↦ by simp)

@[simp, grind =] lemma freeAdjoinInvRangeOfMulEquivFreeGroup_of (X : Type u) (w : FreeMonoid X) :
    freeAdjoinInvRangeOfMulEquivFreeGroup X
      (FreeAdjoinInv.of (Set.range FreeMonoid.of) w) = FreeMonoid.lift FreeGroup.of w := by
  exact rangeOfToFreeGroup_of X w

@[simp, grind =] lemma freeAdjoinInvRangeOfMulEquivFreeGroup_comp_of (X : Type u) :
    (freeAdjoinInvRangeOfMulEquivFreeGroup X :
      FreeAdjoinInv X (Set.range FreeMonoid.of) →* FreeGroup X).comp
        (FreeAdjoinInv.of (Set.range FreeMonoid.of)) = FreeMonoid.lift FreeGroup.of :=
  MonoidHom.ext (freeAdjoinInvRangeOfMulEquivFreeGroup_of X)

@[simp, grind =] lemma freeAdjoinInvRangeOfMulEquivFreeGroup_ofGen (X : Type u) (x : X) :
    freeAdjoinInvRangeOfMulEquivFreeGroup X
      (FreeAdjoinInv.ofGen (Set.range FreeMonoid.of) x) = FreeGroup.of x := by
  rw [FreeAdjoinInv.ofGen_def, freeAdjoinInvRangeOfMulEquivFreeGroup_of, FreeMonoid.lift_eval_of]

@[simp, grind =] lemma freeAdjoinInvRangeOfMulEquivFreeGroup_inv (X : Type u)
    (s : Set.range (FreeMonoid.of : X → FreeMonoid X)) :
    freeAdjoinInvRangeOfMulEquivFreeGroup X
      (FreeAdjoinInv.inv (Set.range FreeMonoid.of) s) =
        (FreeMonoid.lift FreeGroup.of s.1)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← freeAdjoinInvRangeOfMulEquivFreeGroup_of, ← map_mul, FreeAdjoinInv.of_mul_inv, map_one]

@[simp, grind =] lemma freeAdjoinInvRangeOfMulEquivFreeGroup_symm_of (X : Type u) (x : X) :
    (freeAdjoinInvRangeOfMulEquivFreeGroup X).symm (FreeGroup.of x) =
      FreeAdjoinInv.of (Set.range FreeMonoid.of) (FreeMonoid.of x) := by
  exact freeGroupToRangeOf_of X x

private noncomputable def genToCoprod {X : Type u} (X₀ : Set X) (x : X) :
    Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)) :=
  have : Decidable (x ∈ X₀) := Classical.propDecidable (x ∈ X₀)
  if hx : x ∈ X₀ then Monoid.Coprod.inl (FreeGroup.of ⟨x, hx⟩)
  else Monoid.Coprod.inr (FreeMonoid.of ⟨x, hx⟩)

private lemma genToCoprod_of_mem {X : Type u} {X₀ : Set X} {x : X} (hx : x ∈ X₀) :
    genToCoprod X₀ x = Monoid.Coprod.inl (FreeGroup.of ⟨x, hx⟩) := by
  dsimp only [genToCoprod]; split_ifs; rfl

private lemma genToCoprod_of_notMem {X : Type u} {X₀ : Set X} {x : X} (hx : x ∉ X₀) :
    genToCoprod X₀ x = Monoid.Coprod.inr (FreeMonoid.of ⟨x, hx⟩) := by
  dsimp only [genToCoprod]; split_ifs; rfl

private lemma isUnit_lift_genToCoprod {X : Type u} (X₀ : Set X) :
    ∀ w ∈ FreeMonoid.of '' X₀, IsUnit (FreeMonoid.lift (genToCoprod X₀) w) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [FreeMonoid.lift_eval_of, genToCoprod_of_mem hx]
  exact (Group.isUnit (FreeGroup.of ⟨x, hx⟩)).map
    (Monoid.Coprod.inl : FreeGroup X₀ →*
      Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)))

private noncomputable def imageOfToCoprod (X : Type u) (X₀ : Set X) :
    FreeAdjoinInv X (FreeMonoid.of '' X₀) →*
      Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)) :=
  FreeAdjoinInv.lift (FreeMonoid.of '' X₀) (FreeMonoid.lift (genToCoprod X₀))
    (isUnit_lift_genToCoprod X₀)

@[simp] private lemma imageOfToCoprod_of (X : Type u) (X₀ : Set X) (w : FreeMonoid X) :
    imageOfToCoprod X X₀ (FreeAdjoinInv.of (FreeMonoid.of '' X₀) w) =
      FreeMonoid.lift (genToCoprod X₀) w :=
  FreeAdjoinInv.lift_of (FreeMonoid.of '' X₀) (FreeMonoid.lift (genToCoprod X₀))
    (isUnit_lift_genToCoprod X₀) w

private def coprodToImageOf (X : Type u) (X₀ : Set X) :
    Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)) →*
      FreeAdjoinInv X (FreeMonoid.of '' X₀) :=
  Monoid.Coprod.lift
    ((Units.coeHom (FreeAdjoinInv X (FreeMonoid.of '' X₀))).comp
      (FreeGroup.lift fun x₀ : X₀ ↦
        FreeAdjoinInv.unitOfMem (FreeMonoid.of '' X₀) ⟨x₀.1, x₀.2, rfl⟩))
    (FreeMonoid.lift fun x₁ : (X₀ᶜ : Set X) ↦
      FreeAdjoinInv.of (FreeMonoid.of '' X₀) (FreeMonoid.of x₁.1))

@[simp] private lemma coprodToImageOf_inl_of (X : Type u) (X₀ : Set X) (x₀ : X₀) :
    coprodToImageOf X X₀ (Monoid.Coprod.inl (FreeGroup.of x₀)) =
      FreeAdjoinInv.of (FreeMonoid.of '' X₀) (FreeMonoid.of x₀.1) := by
  simp only [coprodToImageOf, Monoid.Coprod.lift_apply_inl, MonoidHom.comp_apply,
    FreeGroup.lift_apply_of, Units.coeHom_apply]
  rfl

@[simp] private lemma coprodToImageOf_inr_of (X : Type u) (X₀ : Set X) (x₁ : (X₀ᶜ : Set X)) :
    coprodToImageOf X X₀ (Monoid.Coprod.inr (FreeMonoid.of x₁)) =
      FreeAdjoinInv.of (FreeMonoid.of '' X₀) (FreeMonoid.of x₁.1) := by
  simp only [coprodToImageOf, Monoid.Coprod.lift_apply_inr, FreeMonoid.lift_eval_of]

/-- For any subset $X_0 \subseteq X$, adjoining universal two-sided inverses to the generators in
$X_0$ yields the monoid free product of the free group on $X_0$ and the free monoid on
$X \setminus X_0$:
$\langle X : \mathbf{i}(X_0)\rangle \simeq^* \mathrm{FreeGroup}(X_0) * \langle X \setminus
X_0\rangle$. -/
noncomputable def freeAdjoinInvImageOfMulEquivCoprod (X : Type u) (X₀ : Set X) :
    FreeAdjoinInv X (FreeMonoid.of '' X₀) ≃*
      Monoid.Coprod (FreeGroup X₀) (FreeMonoid (X₀ᶜ : Set X)) :=
  MonoidHom.toMulEquiv (imageOfToCoprod X X₀) (coprodToImageOf X X₀)
    (FreeAdjoinInv.hom_ext <| FreeMonoid.hom_eq fun x ↦ by
      classical
      by_cases hx : x ∈ X₀
      · simp [genToCoprod_of_mem hx]
      · simp [genToCoprod_of_notMem hx])
    (Monoid.Coprod.hom_ext
      (freeGroup_monoidHom_ext fun ⟨x, hx⟩ ↦ by simp [genToCoprod_of_mem hx])
      (FreeMonoid.hom_eq fun ⟨x, hx⟩ ↦ by simp [genToCoprod_of_notMem hx]))

/-- Evaluation of `freeAdjoinInvImageOfMulEquivCoprod` on a generator $x \in X_0$. -/
theorem freeAdjoinInvImageOfMulEquivCoprod_ofGen_of_mem (X : Type u) (X₀ : Set X) {x : X}
    (hx : x ∈ X₀) :
    freeAdjoinInvImageOfMulEquivCoprod X X₀ (FreeAdjoinInv.ofGen (FreeMonoid.of '' X₀) x) =
      Monoid.Coprod.inl (FreeGroup.of ⟨x, hx⟩) := by
  rw [FreeAdjoinInv.ofGen_def]
  change imageOfToCoprod X X₀ (FreeAdjoinInv.of (FreeMonoid.of '' X₀) (FreeMonoid.of x)) = _
  rw [imageOfToCoprod_of, FreeMonoid.lift_eval_of, genToCoprod_of_mem hx]

/-- Evaluation of `freeAdjoinInvImageOfMulEquivCoprod` on a generator $x \notin X_0$. -/
theorem freeAdjoinInvImageOfMulEquivCoprod_ofGen_of_notMem (X : Type u) (X₀ : Set X) {x : X}
    (hx : x ∉ X₀) :
    freeAdjoinInvImageOfMulEquivCoprod X X₀ (FreeAdjoinInv.ofGen (FreeMonoid.of '' X₀) x) =
      Monoid.Coprod.inr (FreeMonoid.of ⟨x, hx⟩) := by
  rw [FreeAdjoinInv.ofGen_def]
  change imageOfToCoprod X X₀ (FreeAdjoinInv.of (FreeMonoid.of '' X₀) (FreeMonoid.of x)) = _
  rw [imageOfToCoprod_of, FreeMonoid.lift_eval_of, genToCoprod_of_notMem hx]

@[simp, grind =] lemma freeAdjoinInvImageOfMulEquivCoprod_symm_inl_of (X : Type u) (X₀ : Set X)
    (x₀ : X₀) :
    (freeAdjoinInvImageOfMulEquivCoprod X X₀).symm (Monoid.Coprod.inl (FreeGroup.of x₀)) =
      FreeAdjoinInv.of (FreeMonoid.of '' X₀) (FreeMonoid.of x₀.1) := by
  exact coprodToImageOf_inl_of X X₀ x₀

@[simp, grind =] lemma freeAdjoinInvImageOfMulEquivCoprod_symm_inr_of (X : Type u) (X₀ : Set X)
    (x₁ : (X₀ᶜ : Set X)) :
    (freeAdjoinInvImageOfMulEquivCoprod X X₀).symm (Monoid.Coprod.inr (FreeMonoid.of x₁)) =
      FreeAdjoinInv.of (FreeMonoid.of '' X₀) (FreeMonoid.of x₁.1) := by
  exact coprodToImageOf_inr_of X X₀ x₁

private lemma isInverseEquiv_of_eq {M : Type u} [Monoid M] {S S' : Set M} (h : S = S') :
    IsInverseEquiv S S' :=
  h ▸ IsInverseEquiv.refl S

/-- For any subset $T \subseteq \mathrm{range}(\mathrm{of})$ of length-one generators in
$\langle X\rangle$, $\langle X : \mathbf{i}(T)\rangle$ is canonically isomorphic to the monoid
free product of the free group on $\mathrm{of}^{-1}(T)$ and the free monoid on its complement, and
$T$ is overlap-free. -/
noncomputable def freeAdjoinInvSubsetRangeOfMulEquivCoprod {X : Type u}
    (T : Set (FreeMonoid X)) (hT : T ⊆ Set.range FreeMonoid.of) :
    FreeAdjoinInv X T ≃*
      Monoid.Coprod (FreeGroup (FreeMonoid.of ⁻¹' T))
        (FreeMonoid ((FreeMonoid.of ⁻¹' T)ᶜ : Set X)) :=
  (isInverseEquiv_of_eq (Set.image_preimage_eq_of_subset hT).symm).freeAdjoinInvMulEquiv.trans
    (freeAdjoinInvImageOfMulEquivCoprod X (FreeMonoid.of ⁻¹' T))

@[simp, grind =] lemma freeAdjoinInvSubsetRangeOfMulEquivCoprod_symm_inl_of {X : Type u}
    (T : Set (FreeMonoid X)) (hT : T ⊆ Set.range FreeMonoid.of)
    (x₀ : (FreeMonoid.of ⁻¹' T : Set X)) :
    (freeAdjoinInvSubsetRangeOfMulEquivCoprod T hT).symm (Monoid.Coprod.inl (FreeGroup.of x₀)) =
      FreeAdjoinInv.of T (FreeMonoid.of x₀.1) := by
  simp [freeAdjoinInvSubsetRangeOfMulEquivCoprod]

@[simp, grind =] lemma freeAdjoinInvSubsetRangeOfMulEquivCoprod_symm_inr_of {X : Type u}
    (T : Set (FreeMonoid X)) (hT : T ⊆ Set.range FreeMonoid.of)
    (x₁ : ((FreeMonoid.of ⁻¹' T)ᶜ : Set X)) :
    (freeAdjoinInvSubsetRangeOfMulEquivCoprod T hT).symm (Monoid.Coprod.inr (FreeMonoid.of x₁)) =
      FreeAdjoinInv.of T (FreeMonoid.of x₁.1) := by
  simp [freeAdjoinInvSubsetRangeOfMulEquivCoprod]

/-- If an inverted word $w \in T$ factors as $w = w_1 w_2$ in $\langle X\rangle$, then in
$\langle X : \mathbf{i}(T)\rangle$ the prefix $w_1$ admits $w_2 \mathbf{i}(w)$ as a right
inverse. -/
theorem freeAdjoinInv_of_mul_right_inv {X : Type u} {T : Set (FreeMonoid X)} {w : FreeMonoid X}
    (hw : w ∈ T) {w₁ w₂ : FreeMonoid X} (hw₁₂ : w = w₁ * w₂) :
    FreeAdjoinInv.of T w₁ * (FreeAdjoinInv.of T w₂ * FreeAdjoinInv.inv T ⟨w, hw⟩) = 1 := by
  rw [← mul_assoc, ← map_mul, ← hw₁₂]
  exact FreeAdjoinInv.of_mul_inv T ⟨w, hw⟩

private lemma relPow_one_eq_pow {M : Type u} [Monoid M] (a : M) :
    ∀ n : ℕ, Semigroup.relPow 1 a n = a ^ n
  | 0 => by simp
  | n + 1 => by rw [Semigroup.relPow_succ, relPow_one_eq_pow a n, pow_succ]

/-- Canonical monoid homomorphism $\mathcal{B} \to M$ from the bicyclic monoid into any monoid $M$
associated to a right-invertible pair $x y = 1$, sending $(a, b) \mapsto y^a x^b$. -/
def bicyclicSubmonoidHom {M : Type u} [Monoid M] (x y : M) (hxy : x * y = 1) :
    Semigroup.BicyclicMonoid →* M where
  toFun z := y ^ z.left * x ^ z.right
  map_one' := by simp
  map_mul' z₁ z₂ := by
    let φ := Semigroup.bicyclicEvalHom 1 x y (one_mul 1) (one_mul x) (mul_one x)
      (one_mul y) (mul_one y) hxy
    simpa only [φ, Semigroup.bicyclicEvalHom_apply, relPow_one_eq_pow] using map_mul φ z₁ z₂

@[simp, grind =] lemma bicyclicSubmonoidHom_apply {M : Type u} [Monoid M] (x y : M)
    (hxy : x * y = 1) (z : Semigroup.BicyclicMonoid) :
    bicyclicSubmonoidHom x y hxy z = y ^ z.left * x ^ z.right := by rfl

/-- The monoid homomorphism $\mathcal{B} \to M$ determined by $x y = 1$ is injective (so all
elements $y^m x^n$ for $m, n \ge 0$ are pairwise distinct) if and only if $y x \ne 1$, in which
case $y x$ is a non-identity idempotent of $M$. -/
theorem bicyclicSubmonoidHom_injective_iff {M : Type u} [Monoid M] {x y : M} (hxy : x * y = 1) :
    (Function.Injective (bicyclicSubmonoidHom x y hxy) ↔ y * x ≠ 1) ∧
      (y * x) * (y * x) = y * x := by
  have hiff := Semigroup.bicyclic_mulHom_injective_iff (bicyclicSubmonoidHom x y hxy).toMulHom
  change Function.Injective (bicyclicSubmonoidHom x y hxy) ↔
    bicyclicSubmonoidHom x y hxy ⟨1, 1⟩ ≠ bicyclicSubmonoidHom x y hxy ⟨0, 0⟩ at hiff
  refine ⟨?_, by rw [mul_assoc y, ← mul_assoc x, hxy, one_mul]⟩
  simpa only [bicyclicSubmonoidHom_apply, pow_one, pow_zero, mul_one] using hiff

end FreeGroupAndCoprod

/-! ### 2. Singleton Inverse-Equivalence via Palindromic Products -/

section SingletonReduction

/-- Iterated palindromic product of a list $[w_1, \dots, w_n]$ in a monoid $M$, defined by
$[] \mapsto 1$, $[w] \mapsto w$, and $w_1 :: w_2 :: ws \mapsto w_1 \cdot \mathrm{palindromicProd}
(w_2 :: ws) \cdot w_1$, yielding $w_1 \cdots w_{n - 1} w_n w_{n - 1} \cdots w_1$ for $n \ge 1$. -/
def palindromicProd {M : Type u} [Monoid M] : List M → M
  | [] => 1
  | [w] => w
  | w :: u :: ws => w * palindromicProd (u :: ws) * w

@[simp, grind =] lemma palindromicProd_nil {M : Type u} [Monoid M] :
    palindromicProd ([] : List M) = 1 := by rfl

@[simp, grind =] lemma palindromicProd_singleton {M : Type u} [Monoid M] (w : M) :
    palindromicProd [w] = w := by rfl

@[simp, grind =] lemma palindromicProd_cons_cons {M : Type u} [Monoid M] (w u : M) (ws : List M) :
    palindromicProd (w :: u :: ws) = w * palindromicProd (u :: ws) * w := by rfl

/-- Explicit closed-form factorization of `palindromicProd` on any nonempty list $L = [w_1, \dots,
w_n]$: $\mathrm{palindromicProd}(L) = (w_1 \cdots w_{n - 1}) \cdot w_n \cdot (w_{n - 1} \cdots
w_1)$. -/
theorem palindromicProd_eq_dropLast_mul_getLast {M : Type u} [Monoid M] :
    (L : List M) → (hL : L ≠ []) →
      palindromicProd L = L.dropLast.prod * L.getLast hL * L.dropLast.reverse.prod
  | [], hL => absurd rfl hL
  | [_], _ => by simp
  | w :: u :: ws, _ => by
    have hne : u :: ws ≠ [] := List.cons_ne_nil u ws
    rw [palindromicProd_cons_cons, palindromicProd_eq_dropLast_mul_getLast (u :: ws) hne,
      List.dropLast_cons_of_ne_nil hne, List.getLast_cons hne, List.prod_cons, List.reverse_cons,
      List.prod_append, List.prod_singleton]
    simp only [mul_assoc]

/-- For any two non-identity words $w, m \in \langle X\rangle$, the sandwich word $w m w$ overlaps
itself noninclusively via its initial and final factor $w$. -/
theorem wordsOverlapNoninclusively_mul_mid_self {X : Type u} {w m : FreeMonoid X}
    (hw : w ≠ 1) (hm : m ≠ 1) :
    WordsOverlapNoninclusively (w * m * w) (w * m * w) := by
  rw [wordsOverlapNoninclusively_iff, overlapsNoninclusivelyRight_iff]
  have hwm : w * m ≠ 1 := fun h ↦
    hw (FreeMonoid.ext (List.append_eq_nil_iff.mp (congrArg FreeMonoid.toList h)).1)
  have hmw : m * w ≠ 1 := fun h ↦
    hm (FreeMonoid.ext (List.append_eq_nil_iff.mp (congrArg FreeMonoid.toList h)).1)
  exact Or.inl ⟨w * m, w, m * w, hwm, hw, hmw, rfl, mul_assoc w m w⟩

/-- For every finite list $L$ of elements in a monoid $M$, the singleton $\{\mathrm{palindromicProd}
(L)\}$ is inverse-equivalent to the set of elements occurring in $L$. -/
theorem isInverseEquiv_singleton_palindromicProd {M : Type u} [Monoid M] :
    (L : List M) → IsInverseEquiv ({palindromicProd L} : Set M) {w | w ∈ L}
  | [] =>
    isInverseEquiv_iff.mpr
      ⟨fun _ h ↦ False.elim (List.not_mem_nil h), fun _ hw ↦ by
        rw [Set.mem_singleton_iff.mp hw, palindromicProd_nil, map_one]
        exact isUnit_one⟩
  | [w] => by
    have hset : {z : M | z ∈ [w]} = {w} := by ext; simp
    rw [palindromicProd_singleton, hset]
    exact IsInverseEquiv.refl {w}
  | w :: u :: ws => by
    let m : M := palindromicProd (u :: ws)
    have ih := isInverseEquiv_singleton_palindromicProd (u :: ws)
    rw [palindromicProd_cons_cons, isInverseEquiv_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hwmw : IsUnit (AdjoinInv.of {w * m * w} w * AdjoinInv.of {w * m * w} m *
          AdjoinInv.of {w * m * w} w) := by
        rw [← map_mul, ← map_mul]
        exact AdjoinInv.isUnit_of_mem {w * m * w} (Set.mem_singleton _)
      obtain ⟨hw_unit, hm_unit, _⟩ := isUnit_of_isUnit_mul_self hwmw
      rcases List.mem_cons.mp hz with rfl | hzu
      · exact hw_unit
      · exact ((isInverseEquiv_iff.mp ih).1 z hzu).map
          (AdjoinInv.lift {m} (AdjoinInv.of {w * m * w})
            fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ hm_unit)
    · rw [Set.mem_singleton_iff.mp hz, map_mul, map_mul]
      let S' : Set M := {x | x ∈ w :: u :: ws}
      have hw_unit : IsUnit (AdjoinInv.of S' w) :=
        AdjoinInv.isUnit_of_mem S' (List.mem_cons_self ..)
      have hm_unit : IsUnit (AdjoinInv.of S' m) :=
        ((isInverseEquiv_iff.mp ih).2 m (Set.mem_singleton m)).map
          (AdjoinInv.mapSubset (S := {x | x ∈ u :: ws}) (S' := S')
            fun x hx ↦ List.mem_cons_of_mem w hx)
      exact (hw_unit.mul hm_unit).mul hw_unit

/-- Every finite subset $S$ of a monoid $M$ is inverse-equivalent to a singleton $\{w\} \subseteq
M$. -/
theorem exists_singleton_isInverseEquiv_of_finite_monoid {M : Type u} [Monoid M] {S : Set M}
    (hS : S.Finite) : ∃ w : M, IsInverseEquiv ({w} : Set M) S := by
  let L : List M := hS.toFinset.toList
  have hL : IsInverseEquiv ({palindromicProd L} : Set M) {z | z ∈ L} :=
    isInverseEquiv_singleton_palindromicProd L
  have hset : {z : M | z ∈ L} = S := by
    ext z; simp only [L, Set.mem_ofPred_eq, Finset.mem_toList, Set.Finite.mem_toFinset]
  rw [hset] at hL
  exact ⟨palindromicProd L, hL⟩

/-- Every finite subset $S$ of the free monoid $\langle X\rangle$ is inverse-equivalent to a
singleton $\{w\} \subseteq \langle X\rangle$. -/
theorem exists_singleton_isInverseEquiv_of_finite {X : Type u} {S : Set (FreeMonoid X)}
    (hS : S.Finite) : ∃ w : FreeMonoid X, IsInverseEquiv ({w} : Set (FreeMonoid X)) S :=
  exists_singleton_isInverseEquiv_of_finite_monoid hS

end SingletonReduction

/-! ### 3. Bicyclic-Pair Semigroup and Non-Unital Ring Endomorphisms -/

section BicyclicConjugation

private lemma bicyclicConj_map_mul {M : Type u} [Monoid M] {x y : M} (hxy : x * y = 1)
    (z₁ z₂ : M) : y * (z₁ * z₂) * x = (y * z₁ * x) * (y * z₂ * x) := by
  calc
    y * (z₁ * z₂) * x = y * z₁ * (x * y) * z₂ * x := by rw [hxy, mul_one]; simp only [mul_assoc]
    _ = (y * z₁ * x) * (y * z₂ * x) := by simp only [mul_assoc]

/-- Semigroup endomorphism $z \mapsto y z x$ of a monoid $M$ associated to a pair $x, y \in M$
satisfying $x y = 1$. -/
def bicyclicConjEndo {M : Type u} [Monoid M] (x y : M) (hxy : x * y = 1) : M →ₙ* M where
  toFun z := y * z * x
  map_mul' := bicyclicConj_map_mul hxy

lemma bicyclicConjEndo_def {M : Type u} [Monoid M] (x y : M) (hxy : x * y = 1) :
    (bicyclicConjEndo x y hxy : M → M) = fun z ↦ y * z * x := by rfl

@[simp, grind =] lemma bicyclicConjEndo_apply {M : Type u} [Monoid M] (x y : M)
    (hxy : x * y = 1) (z : M) : bicyclicConjEndo x y hxy z = y * z * x := by rfl

/-- Left-right retraction identity $x (y z x) y = z$ for `bicyclicConjEndo`. -/
theorem mul_bicyclicConjEndo_mul {M : Type u} [Monoid M] {x y : M} (hxy : x * y = 1) (z : M) :
    x * bicyclicConjEndo x y hxy z * y = z := by
  calc
    x * (y * z * x) * y = (x * y) * z * (x * y) := by simp only [mul_assoc]
    _ = z := by rw [hxy, one_mul, mul_one]

/-- If $x y = 1$ in a monoid $M$, then the semigroup endomorphism $z \mapsto y z x$ is injective. -/
theorem bicyclicConjEndo_injective {M : Type u} [Monoid M] {x y : M} (hxy : x * y = 1) :
    Function.Injective (bicyclicConjEndo x y hxy) := fun z₁ z₂ hz ↦ by
  rw [← mul_bicyclicConjEndo_mul hxy z₁, hz, mul_bicyclicConjEndo_mul hxy z₂]

/-- If $x y = 1$ and $y x \ne 1$ in a monoid $M$, then `bicyclicConjEndo x y hxy` does not preserve
the identity element $1$. -/
theorem bicyclicConjEndo_one_ne_one {M : Type u} [Monoid M] {x y : M} (hxy : x * y = 1)
    (hyx : y * x ≠ 1) : bicyclicConjEndo x y hxy 1 ≠ 1 := by
  simpa only [bicyclicConjEndo_apply, mul_one] using hyx

/-- If $x y = 1$ and $y x \ne 1$ in a monoid $M$, then the injective semigroup endomorphism
$z \mapsto y z x$ does not arise from any unital monoid homomorphism $M \to^* M$. -/
theorem not_exists_monoidHom_eq_bicyclicConjEndo {M : Type u} [Monoid M] {x y : M}
    (hxy : x * y = 1) (hyx : y * x ≠ 1) :
    ¬ ∃ φ : M →* M, ∀ z : M, φ z = bicyclicConjEndo x y hxy z := by
  rintro ⟨φ, hφ⟩
  exact bicyclicConjEndo_one_ne_one hxy hyx ((hφ 1).symm.trans φ.map_one)

/-- Non-vacuity witness on the bicyclic monoid $\mathcal{B}$: conjugation $z \mapsto q z p$ is an
injective semigroup endomorphism of $\mathcal{B}$ that is not a monoid homomorphism. -/
theorem bicyclic_bicyclicConjEndo_injective_and_non_unital :
    Function.Injective
      (bicyclicConjEndo Semigroup.BicyclicMonoid.p Semigroup.BicyclicMonoid.q
        Semigroup.BicyclicMonoid.p_mul_q) ∧
    ¬ ∃ φ : Semigroup.BicyclicMonoid →* Semigroup.BicyclicMonoid,
      ∀ z, φ z = bicyclicConjEndo Semigroup.BicyclicMonoid.p Semigroup.BicyclicMonoid.q
        Semigroup.BicyclicMonoid.p_mul_q z :=
  ⟨bicyclicConjEndo_injective Semigroup.BicyclicMonoid.p_mul_q,
    not_exists_monoidHom_eq_bicyclicConjEndo Semigroup.BicyclicMonoid.p_mul_q
      Semigroup.BicyclicMonoid.q_mul_p_ne_one⟩

/-- Non-unital ring endomorphism $z \mapsto y z x$ of a ring $R$ associated to a pair $x, y \in R$
satisfying $x y = 1$. -/
def bicyclicConjNonUnitalRingHom {R : Type u} [Ring R] (x y : R) (hxy : x * y = 1) :
    R →ₙ+* R where
  toFun z := y * z * x
  map_mul' := bicyclicConj_map_mul hxy
  map_zero' := by simp
  map_add' z₁ z₂ := by rw [mul_add, add_mul]

lemma bicyclicConjNonUnitalRingHom_def {R : Type u} [Ring R] (x y : R) (hxy : x * y = 1) :
    (bicyclicConjNonUnitalRingHom x y hxy : R → R) = fun z ↦ y * z * x := by rfl

@[simp, grind =] lemma bicyclicConjNonUnitalRingHom_apply {R : Type u} [Ring R] (x y : R)
    (hxy : x * y = 1) (z : R) :
    bicyclicConjNonUnitalRingHom x y hxy z = y * z * x := by rfl

/-- If $x y = 1$ in a ring $R$, then the non-unital ring endomorphism $z \mapsto y z x$ is
injective. -/
theorem bicyclicConjNonUnitalRingHom_injective {R : Type u} [Ring R] {x y : R} (hxy : x * y = 1) :
    Function.Injective (bicyclicConjNonUnitalRingHom x y hxy) :=
  bicyclicConjEndo_injective hxy

/-- If $x y = 1$ and $y x \ne 1$ in a ring $R$, then `bicyclicConjNonUnitalRingHom x y hxy` does
not send $1$ to $1$. -/
theorem bicyclicConjNonUnitalRingHom_one_ne_one {R : Type u} [Ring R] {x y : R} (hxy : x * y = 1)
    (hyx : y * x ≠ 1) : bicyclicConjNonUnitalRingHom x y hxy 1 ≠ 1 :=
  bicyclicConjEndo_one_ne_one hxy hyx

/-- If $x y = 1$ and $y x \ne 1$ in a ring $R$, then the injective non-unital ring endomorphism
$z \mapsto y z x$ does not arise from any unital ring homomorphism $R \to^{+*} R$. -/
theorem not_exists_ringHom_eq_bicyclicConjNonUnitalRingHom {R : Type u} [Ring R] {x y : R}
    (hxy : x * y = 1) (hyx : y * x ≠ 1) :
    ¬ ∃ φ : R →+* R, ∀ z : R, φ z = bicyclicConjNonUnitalRingHom x y hxy z := by
  rintro ⟨φ, hφ⟩
  exact bicyclicConjNonUnitalRingHom_one_ne_one hxy hyx ((hφ 1).symm.trans φ.map_one)

private def seqLeftShift : Module.End ℤ (ℕ → ℤ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def seqRightShift : Module.End ℤ (ℕ → ℤ) where
  toFun f
    | 0 => 0
    | n + 1 => f n
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp

private lemma seqLeftShift_mul_seqRightShift : seqLeftShift * seqRightShift = 1 := by ext; rfl

private lemma seqRightShift_mul_seqLeftShift_ne_one : seqRightShift * seqLeftShift ≠ 1 := fun h ↦ by
  have h0 : ((seqRightShift * seqLeftShift) (fun _ ↦ 1)) 0 =
      (1 : Module.End ℤ (ℕ → ℤ)) (fun _ ↦ 1) 0 := by rw [h]
  exact absurd h0 (by decide)

/-- Non-vacuity witness for the ring observation on the endomorphism ring
$\mathrm{End}_{\mathbb{Z}}(\mathbb{Z}^{\mathbb{N}})$: there exist $x, y$ in a nontrivial ring
satisfying $x y = 1$ and $y x \ne 1$, yielding an injective non-unital ring endomorphism that is
not a unital ring homomorphism. -/
theorem exists_ring_bicyclicConjNonUnitalRingHom_injective_and_non_unital :
    ∃ (x y : Module.End ℤ (ℕ → ℤ)) (hxy : x * y = 1),
      y * x ≠ 1 ∧
      Function.Injective (bicyclicConjNonUnitalRingHom x y hxy) ∧
      ¬ ∃ φ : Module.End ℤ (ℕ → ℤ) →+* Module.End ℤ (ℕ → ℤ),
        ∀ z, φ z = bicyclicConjNonUnitalRingHom x y hxy z :=
  ⟨seqLeftShift, seqRightShift, seqLeftShift_mul_seqRightShift,
    seqRightShift_mul_seqLeftShift_ne_one,
    bicyclicConjNonUnitalRingHom_injective seqLeftShift_mul_seqRightShift,
    not_exists_ringHom_eq_bicyclicConjNonUnitalRingHom seqLeftShift_mul_seqRightShift
      seqRightShift_mul_seqLeftShift_ne_one⟩

end BicyclicConjugation

/-! ### 4. One-Relator Special Monoid Presentation and Special Monoid Quotient -/

section SpecialMonoids

/-- Single defining relation $w z w = 1$ on `Option X` (`some x` for $x \in X$ and `none` for the
adjoined generator $z$) presenting $\langle X \cup \{z\} \mid w z w = 1\rangle$. -/
def oneRelSpecialRel {X : Type u} (w : FreeMonoid X) (l r : FreeMonoid (Option X)) : Prop :=
  l = FreeMonoid.map some w * FreeMonoid.of none * FreeMonoid.map some w ∧ r = 1

lemma oneRelSpecialRel_def {X : Type u} (w : FreeMonoid X) (l r : FreeMonoid (Option X)) :
    oneRelSpecialRel w l r =
      (l = FreeMonoid.map some w * FreeMonoid.of none * FreeMonoid.map some w ∧ r = 1) := by rfl

@[simp, grind =] lemma oneRelSpecialRel_iff {X : Type u} {w : FreeMonoid X}
    {l r : FreeMonoid (Option X)} :
    oneRelSpecialRel w l r ↔
      l = FreeMonoid.map some w * FreeMonoid.of none * FreeMonoid.map some w ∧ r = 1 := by
  exact Iff.rfl

/-- The one-relator special monoid $\langle X \cup \{z\} \mid w z w = 1\rangle$ associated to a word
$w \in \langle X\rangle$, modeled on generator type `Option X`. -/
@[expose] def OneRelSpecialMonoid {X : Type u} (w : FreeMonoid X) : Type u :=
  PresentedMonoid (oneRelSpecialRel w)

namespace OneRelSpecialMonoid

variable {X : Type u}

/-- Monoid structure on $\langle X \cup \{z\} \mid w z w = 1\rangle$. -/
instance instMonoid (w : FreeMonoid X) : Monoid (OneRelSpecialMonoid w) :=
  inferInstanceAs (Monoid (PresentedMonoid (oneRelSpecialRel w)))

/-- Inhabited instance on $\langle X \cup \{z\} \mid w z w = 1\rangle$ pointed at $1$. -/
instance instInhabited (w : FreeMonoid X) : Inhabited (OneRelSpecialMonoid w) := ⟨1⟩

/-- Quotient homomorphism $\langle \mathrm{Option}(X)\rangle \to \langle X \cup \{z\} \mid w z w =
1\rangle$. -/
def mk (w : FreeMonoid X) : FreeMonoid (Option X) →* OneRelSpecialMonoid w :=
  PresentedMonoid.mk (oneRelSpecialRel w)

/-- `OneRelSpecialMonoid.mk w` is surjective. -/
theorem mk_surjective (w : FreeMonoid X) : Function.Surjective (mk w) :=
  PresentedMonoid.surjective_mk

/-- Canonical monoid homomorphism $\langle X\rangle \to \langle X \cup \{z\} \mid w z w = 1\rangle$
mapping each generator $x \in X$ to `some x`. -/
def ofOption {w : FreeMonoid X} : FreeMonoid X →* OneRelSpecialMonoid w :=
  (mk w).comp (FreeMonoid.map some)

lemma ofOption_def {w : FreeMonoid X} :
    (ofOption : FreeMonoid X →* OneRelSpecialMonoid w) = (mk w).comp (FreeMonoid.map some) := by rfl

@[simp, grind =] lemma mk_map_some (w u : FreeMonoid X) :
    mk w (FreeMonoid.map some u) = ofOption u := by rfl

/-- The adjoined generator $z \in \langle X \cup \{z\} \mid w z w = 1\rangle$ corresponding to
`none : Option X`. -/
def z {w : FreeMonoid X} : OneRelSpecialMonoid w :=
  PresentedMonoid.of (oneRelSpecialRel w) none

lemma z_def {w : FreeMonoid X} :
    (z : OneRelSpecialMonoid w) = PresentedMonoid.of (oneRelSpecialRel w) none := by rfl

@[simp, grind =] lemma mk_of_none (w : FreeMonoid X) :
    mk w (FreeMonoid.of none) = z := by rfl

/-- Defining identity $w z w = 1$ in $\langle X \cup \{z\} \mid w z w = 1\rangle$. -/
@[simp, grind =] theorem of_mul_z_mul_of (w : FreeMonoid X) :
    (ofOption w : OneRelSpecialMonoid w) * z * ofOption w = 1 := by
  change mk w (FreeMonoid.map some w) * mk w (FreeMonoid.of none) *
      mk w (FreeMonoid.map some w) = mk w 1
  rw [← map_mul, ← map_mul]
  exact PresentedMonoid.mk_eq_mk_of_rel (oneRelSpecialRel_iff.mpr ⟨rfl, rfl⟩)

/-- In $\langle X \cup \{z\} \mid w z w = 1\rangle$, the elements $w$ and $z$ commute:
$w z = z w$, so $(z w) w = 1$. -/
theorem z_mul_of_mul_of (w : FreeMonoid X) :
    (z : OneRelSpecialMonoid w) * ofOption w * ofOption w = 1 := by
  have hcomm : (ofOption w : OneRelSpecialMonoid w) * z = z * ofOption w :=
    eq_of_left_inv_of_right_inv (of_mul_z_mul_of w) (by rw [← mul_assoc, of_mul_z_mul_of])
  rw [← hcomm, of_mul_z_mul_of]

/-- In $\langle X \cup \{z\} \mid w z w = 1\rangle$, the image of $w$ is a two-sided unit with
inverse $z w$. -/
theorem isUnit_ofOption_self (w : FreeMonoid X) :
    IsUnit (ofOption w : OneRelSpecialMonoid w) :=
  ⟨⟨ofOption w, z * ofOption w, by rw [← mul_assoc, of_mul_z_mul_of], z_mul_of_mul_of w⟩, rfl⟩

/-- In $\langle X \cup \{z\} \mid w z w = 1\rangle$, the adjoined generator $z$ equals the square
$(z w)^2$ of the two-sided inverse $z w = w^{-1}$. -/
theorem z_eq_inv_sq (w : FreeMonoid X) :
    (z : OneRelSpecialMonoid w) = (z * ofOption w) * (z * ofOption w) := by
  calc
    (z : OneRelSpecialMonoid w) = z * ((ofOption w : OneRelSpecialMonoid w) * z * ofOption w) := by
      rw [of_mul_z_mul_of, mul_one]
    _ = (z * ofOption w) * (z * ofOption w) := by simp only [mul_assoc]

/-- Monoid homomorphisms out of `OneRelSpecialMonoid w` are uniquely determined by their values on
`OneRelSpecialMonoid.ofOption` and `OneRelSpecialMonoid.z`. -/
@[ext] theorem hom_ext {N : Type v} [Monoid N] {w : FreeMonoid X}
    {f g : OneRelSpecialMonoid w →* N}
    (hsome : f.comp ofOption = g.comp ofOption) (hz : f z = g z) : f = g :=
  PresentedMonoid.ext (oneRelSpecialRel w) fun o ↦ by
    cases o with
    | none => exact hz
    | some x => exact DFunLike.congr_fun hsome (FreeMonoid.of x)

end OneRelSpecialMonoid

private lemma lift_optionRec_map_some {X : Type u} {N : Type v} [Monoid N] (zVal : N)
    (genMap : X → N) (u : FreeMonoid X) :
    FreeMonoid.lift (fun o : Option X ↦ o.elim zVal genMap) (FreeMonoid.map some u) =
      FreeMonoid.lift genMap u :=
  DFunLike.congr_fun (FreeMonoid.hom_eq fun _ ↦ rfl :
    (FreeMonoid.lift (fun o : Option X ↦ o.elim zVal genMap)).comp (FreeMonoid.map some) =
      FreeMonoid.lift genMap) u

private lemma lift_ofGen_eq_of {X : Type u} (S : Set (FreeMonoid X)) (u : FreeMonoid X) :
    FreeMonoid.lift (FreeAdjoinInv.ofGen S) u = FreeAdjoinInv.of S u :=
  DFunLike.congr_fun (FreeMonoid.hom_eq fun x ↦ FreeAdjoinInv.ofGen_def S x :
    FreeMonoid.lift (FreeAdjoinInv.ofGen S) = FreeAdjoinInv.of S) u

private noncomputable def toOneRelSpecial {X : Type u} (w : FreeMonoid X) :
    FreeAdjoinInv X {w} →* OneRelSpecialMonoid w :=
  FreeAdjoinInv.lift {w} OneRelSpecialMonoid.ofOption fun _ hu ↦
    Set.mem_singleton_iff.mp hu ▸ OneRelSpecialMonoid.isUnit_ofOption_self w

@[simp] private lemma toOneRelSpecial_of {X : Type u} (w u : FreeMonoid X) :
    toOneRelSpecial w (FreeAdjoinInv.of {w} u) = OneRelSpecialMonoid.ofOption u :=
  FreeAdjoinInv.lift_of {w} OneRelSpecialMonoid.ofOption
    (fun _ hu ↦ Set.mem_singleton_iff.mp hu ▸ OneRelSpecialMonoid.isUnit_ofOption_self w) u

private lemma toOneRelSpecial_inv {X : Type u} (w : FreeMonoid X)
    (s : ({w} : Set (FreeMonoid X))) :
    toOneRelSpecial w (FreeAdjoinInv.inv {w} s) =
      OneRelSpecialMonoid.z * OneRelSpecialMonoid.ofOption w := by
  have hs : s.1 = w := s.2
  have hl : (OneRelSpecialMonoid.z * OneRelSpecialMonoid.ofOption w) *
      toOneRelSpecial w (FreeAdjoinInv.of {w} s.1) = 1 := by
    rw [toOneRelSpecial_of, hs]; exact OneRelSpecialMonoid.z_mul_of_mul_of w
  have hr : toOneRelSpecial w (FreeAdjoinInv.of {w} s.1) *
      toOneRelSpecial w (FreeAdjoinInv.inv {w} s) = 1 := by
    rw [← map_mul, FreeAdjoinInv.of_mul_inv, map_one]
  exact (eq_of_left_inv_of_right_inv hl hr).symm

private def fromOneRelSpecial {X : Type u} (w : FreeMonoid X) :
    OneRelSpecialMonoid w →* FreeAdjoinInv X {w} :=
  PresentedMonoid.lift
    (fun o : Option X ↦
      o.elim (FreeAdjoinInv.inv {w} ⟨w, rfl⟩ * FreeAdjoinInv.inv {w} ⟨w, rfl⟩)
        (FreeAdjoinInv.ofGen {w}))
    fun l r hlr ↦ by
      rcases oneRelSpecialRel_iff.mp hlr with ⟨rfl, rfl⟩
      simp only [map_mul, map_one, lift_optionRec_map_some, lift_ofGen_eq_of,
        FreeMonoid.lift_eval_of, Option.elim_none]
      calc
        FreeAdjoinInv.of {w} w *
            (FreeAdjoinInv.inv {w} ⟨w, rfl⟩ * FreeAdjoinInv.inv {w} ⟨w, rfl⟩) *
            FreeAdjoinInv.of {w} w
          = (FreeAdjoinInv.of {w} w * FreeAdjoinInv.inv {w} ⟨w, rfl⟩) *
              (FreeAdjoinInv.inv {w} ⟨w, rfl⟩ * FreeAdjoinInv.of {w} w) := by
              simp only [mul_assoc]
        _ = 1 := by
          rw [FreeAdjoinInv.of_mul_inv {w} ⟨w, rfl⟩,
            FreeAdjoinInv.inv_mul_of {w} ⟨w, rfl⟩, mul_one]

@[simp] private lemma fromOneRelSpecial_ofOption {X : Type u} (w : FreeMonoid X) (x : X) :
    fromOneRelSpecial w (OneRelSpecialMonoid.ofOption (FreeMonoid.of x)) =
      FreeAdjoinInv.of {w} (FreeMonoid.of x) :=
  FreeAdjoinInv.ofGen_def {w} x

@[simp] private lemma fromOneRelSpecial_z {X : Type u} (w : FreeMonoid X) :
    fromOneRelSpecial w OneRelSpecialMonoid.z =
      FreeAdjoinInv.inv {w} ⟨w, rfl⟩ * FreeAdjoinInv.inv {w} ⟨w, rfl⟩ :=
  rfl

/-- Canonical monoid isomorphism $\langle X : \mathbf{i}(w)\rangle \simeq^* \langle X \cup \{z\}
\mid w z w = 1\rangle$ identifying universal inversion of a single word $w \in \langle X\rangle$
with the one-relator special monoid presentation where $z = \mathbf{i}(w)^2$. -/
noncomputable def freeAdjoinInvSingletonMulEquivOneRelSpecial {X : Type u} (w : FreeMonoid X) :
    FreeAdjoinInv X {w} ≃* OneRelSpecialMonoid w :=
  MonoidHom.toMulEquiv (toOneRelSpecial w) (fromOneRelSpecial w)
    (FreeAdjoinInv.hom_ext <| FreeMonoid.hom_eq fun _ ↦ by simp)
    (OneRelSpecialMonoid.hom_ext (FreeMonoid.hom_eq fun _ ↦ by simp)
      (by simp [toOneRelSpecial_inv, ← OneRelSpecialMonoid.z_eq_inv_sq]))

@[simp, grind =] lemma freeAdjoinInvSingletonMulEquivOneRelSpecial_of {X : Type u}
    (w u : FreeMonoid X) :
    freeAdjoinInvSingletonMulEquivOneRelSpecial w (FreeAdjoinInv.of {w} u) =
      OneRelSpecialMonoid.ofOption u := by
  exact toOneRelSpecial_of w u

@[simp, grind =] lemma freeAdjoinInvSingletonMulEquivOneRelSpecial_comp_of {X : Type u}
    (w : FreeMonoid X) :
    (freeAdjoinInvSingletonMulEquivOneRelSpecial w :
      FreeAdjoinInv X {w} →* OneRelSpecialMonoid w).comp (FreeAdjoinInv.of {w}) =
        OneRelSpecialMonoid.ofOption :=
  MonoidHom.ext (freeAdjoinInvSingletonMulEquivOneRelSpecial_of w)

@[simp, grind =] lemma freeAdjoinInvSingletonMulEquivOneRelSpecial_ofGen {X : Type u}
    (w : FreeMonoid X) (x : X) :
    freeAdjoinInvSingletonMulEquivOneRelSpecial w (FreeAdjoinInv.ofGen {w} x) =
      OneRelSpecialMonoid.ofOption (FreeMonoid.of x) := by
  rw [FreeAdjoinInv.ofGen_def, freeAdjoinInvSingletonMulEquivOneRelSpecial_of]

@[simp, grind =] lemma freeAdjoinInvSingletonMulEquivOneRelSpecial_inv {X : Type u}
    (w : FreeMonoid X) (s : ({w} : Set (FreeMonoid X))) :
    freeAdjoinInvSingletonMulEquivOneRelSpecial w (FreeAdjoinInv.inv {w} s) =
      OneRelSpecialMonoid.z * OneRelSpecialMonoid.ofOption w := by
  exact toOneRelSpecial_inv w s

@[simp, grind =] lemma freeAdjoinInvSingletonMulEquivOneRelSpecial_symm_ofOption {X : Type u}
    (w u : FreeMonoid X) :
    (freeAdjoinInvSingletonMulEquivOneRelSpecial w).symm (OneRelSpecialMonoid.ofOption u) =
      FreeAdjoinInv.of {w} u := by
  apply (freeAdjoinInvSingletonMulEquivOneRelSpecial w).injective
  rw [MulEquiv.apply_symm_apply, freeAdjoinInvSingletonMulEquivOneRelSpecial_of]

@[simp, grind =] lemma freeAdjoinInvSingletonMulEquivOneRelSpecial_symm_comp_ofOption {X : Type u}
    (w : FreeMonoid X) :
    ((freeAdjoinInvSingletonMulEquivOneRelSpecial w).symm :
      OneRelSpecialMonoid w →* FreeAdjoinInv X {w}).comp OneRelSpecialMonoid.ofOption =
        FreeAdjoinInv.of {w} :=
  MonoidHom.ext (freeAdjoinInvSingletonMulEquivOneRelSpecial_symm_ofOption w)

@[simp, grind =] lemma freeAdjoinInvSingletonMulEquivOneRelSpecial_symm_z {X : Type u}
    (w : FreeMonoid X) :
    (freeAdjoinInvSingletonMulEquivOneRelSpecial w).symm OneRelSpecialMonoid.z =
      FreeAdjoinInv.inv {w} ⟨w, rfl⟩ * FreeAdjoinInv.inv {w} ⟨w, rfl⟩ := by
  exact fromOneRelSpecial_z w

/-- For every finite subset $S \subseteq \langle X\rangle$, there exists a word $w \in \langle
X\rangle$ such that $\langle X : \mathbf{i}(S)\rangle$ is $\langle X\rangle$-compatibly isomorphic
to the one-relator special monoid $\langle X \cup \{z\} \mid w z w = 1\rangle$. -/
theorem exists_mulEquiv_oneRelSpecial_of_finite {X : Type u} {S : Set (FreeMonoid X)}
    (hS : S.Finite) :
    ∃ w : FreeMonoid X, ∃ e : FreeAdjoinInv X S ≃* OneRelSpecialMonoid w,
      ∀ u : FreeMonoid X, e (FreeAdjoinInv.of S u) = OneRelSpecialMonoid.ofOption u := by
  obtain ⟨w, hw⟩ := exists_singleton_isInverseEquiv_of_finite hS
  exact ⟨w, hw.symm.freeAdjoinInvMulEquiv.trans
    (freeAdjoinInvSingletonMulEquivOneRelSpecial w), fun u ↦ by simp⟩

/-- Defining relations $w = 1$ ($w \in S$) on $\langle X\rangle$ for the special monoid
$\langle X \mid w = 1 \;(w \in S)\rangle$. -/
def specialMonoidRel {X : Type u} (S : Set (FreeMonoid X)) (l r : FreeMonoid X) : Prop :=
  l ∈ S ∧ r = 1

lemma specialMonoidRel_def {X : Type u} (S : Set (FreeMonoid X)) (l r : FreeMonoid X) :
    specialMonoidRel S l r = (l ∈ S ∧ r = 1) := by rfl

@[simp, grind =] lemma specialMonoidRel_iff {X : Type u} {S : Set (FreeMonoid X)}
    {l r : FreeMonoid X} :
    specialMonoidRel S l r ↔ l ∈ S ∧ r = 1 := by
  exact Iff.rfl

/-- The special monoid $\langle X \mid w = 1 \;(w \in S)\rangle$ presented by generators $X$ and
trivializing relations $w = 1$ for $w \in S \subseteq \langle X\rangle$. -/
@[expose] def SpecialMonoid (X : Type u) (S : Set (FreeMonoid X)) : Type u :=
  PresentedMonoid (specialMonoidRel S)

namespace SpecialMonoid

/-- Monoid structure on $\langle X \mid w = 1 \;(w \in S)\rangle$. -/
instance instMonoid (X : Type u) (S : Set (FreeMonoid X)) : Monoid (SpecialMonoid X S) :=
  inferInstanceAs (Monoid (PresentedMonoid (specialMonoidRel S)))

/-- Inhabited instance on $\langle X \mid w = 1 \;(w \in S)\rangle$ pointed at $1$. -/
instance instInhabited (X : Type u) (S : Set (FreeMonoid X)) : Inhabited (SpecialMonoid X S) :=
  ⟨1⟩

/-- Canonical quotient homomorphism $\langle X\rangle \to \langle X \mid w = 1 \;(w \in S)\rangle$.
-/
def mk {X : Type u} (S : Set (FreeMonoid X)) : FreeMonoid X →* SpecialMonoid X S :=
  PresentedMonoid.mk (specialMonoidRel S)

/-- `SpecialMonoid.mk S` is surjective. -/
theorem mk_surjective {X : Type u} (S : Set (FreeMonoid X)) : Function.Surjective (mk S) :=
  PresentedMonoid.surjective_mk

/-- Every word $w \in S$ maps to $1$ in $\langle X \mid w = 1 \;(w \in S)\rangle$. -/
theorem mk_eq_one_of_mem {X : Type u} {S : Set (FreeMonoid X)} {w : FreeMonoid X} (hw : w ∈ S) :
    mk S w = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (specialMonoidRel_iff.mpr ⟨hw, rfl⟩)

/-- Monoid homomorphisms out of `SpecialMonoid X S` are uniquely determined by their precomposition
with `SpecialMonoid.mk S`. -/
@[ext] theorem hom_ext {X : Type u} {N : Type v} [Monoid N] {S : Set (FreeMonoid X)}
    {f g : SpecialMonoid X S →* N} (h : f.comp (mk S) = g.comp (mk S)) : f = g :=
  PresentedMonoid.ext (specialMonoidRel S) fun x ↦ DFunLike.congr_fun h (FreeMonoid.of x)

/-- Universal property of $\langle X \mid w = 1 \;(w \in S)\rangle$: any monoid homomorphism
$\varphi : \langle X\rangle \to N$ sending all $w \in S$ to $1$ descends to `SpecialMonoid X S`. -/
def lift {X : Type u} {N : Type v} [Monoid N] (S : Set (FreeMonoid X)) (φ : FreeMonoid X →* N)
    (hφ : ∀ w ∈ S, φ w = 1) : SpecialMonoid X S →* N :=
  PresentedMonoid.lift (fun x ↦ φ (FreeMonoid.of x)) fun l r hlr ↦ by
    rcases specialMonoidRel_iff.mp hlr with ⟨hl, rfl⟩
    have hcomp : FreeMonoid.lift (fun x ↦ φ (FreeMonoid.of x)) = φ := FreeMonoid.hom_eq fun _ ↦ rfl
    rw [hcomp, hφ l hl, map_one]

@[simp, grind =] lemma lift_comp_mk {X : Type u} {N : Type v} [Monoid N]
    (S : Set (FreeMonoid X)) (φ : FreeMonoid X →* N) (hφ : ∀ w ∈ S, φ w = 1) :
    (lift S φ hφ).comp (mk S) = φ :=
  FreeMonoid.hom_eq fun _ ↦ rfl

@[simp, grind =] lemma lift_mk {X : Type u} {N : Type v} [Monoid N] (S : Set (FreeMonoid X))
    (φ : FreeMonoid X →* N) (hφ : ∀ w ∈ S, φ w = 1) (w : FreeMonoid X) :
    lift S φ hφ (mk S w) = φ w :=
  DFunLike.congr_fun (lift_comp_mk S φ hφ) w

end SpecialMonoid

/-- Identification of `OneRelSpecialMonoid w` with the general `SpecialMonoid` construction on
`Option X` with singleton relator $\{w z w\}$. -/
def oneRelSpecialMonoidMulEquivSpecialMonoid {X : Type u} (w : FreeMonoid X) :
    OneRelSpecialMonoid w ≃*
      SpecialMonoid (Option X)
        {FreeMonoid.map some w * FreeMonoid.of none * FreeMonoid.map some w} :=
  let R : Set (FreeMonoid (Option X)) :=
    {FreeMonoid.map some w * FreeMonoid.of none * FreeMonoid.map some w}
  let toFun : OneRelSpecialMonoid w →* SpecialMonoid (Option X) R :=
    PresentedMonoid.lift (fun o ↦ SpecialMonoid.mk R (FreeMonoid.of o)) fun l r hlr ↦ by
      rcases oneRelSpecialRel_iff.mp hlr with ⟨rfl, rfl⟩
      have hcomp : FreeMonoid.lift (fun o ↦ SpecialMonoid.mk R (FreeMonoid.of o)) =
          SpecialMonoid.mk R := FreeMonoid.hom_eq fun _ ↦ rfl
      rw [hcomp, map_one]
      exact SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton _)
  let invFun : SpecialMonoid (Option X) R →* OneRelSpecialMonoid w :=
    SpecialMonoid.lift R (OneRelSpecialMonoid.mk w) fun l hl ↦ by
      rw [Set.mem_singleton_iff.mp hl, map_mul, map_mul, OneRelSpecialMonoid.mk_map_some,
        OneRelSpecialMonoid.mk_of_none, OneRelSpecialMonoid.of_mul_z_mul_of]
  MonoidHom.toMulEquiv toFun invFun
    (PresentedMonoid.ext (oneRelSpecialRel w) fun _ ↦ rfl)
    (SpecialMonoid.hom_ext <| FreeMonoid.hom_eq fun _ ↦ rfl)

/-- Natural surjective monoid homomorphism
$\langle X : \mathbf{i}(S)\rangle \to \langle X \mid w = 1 \;(w \in S)\rangle$ sending each
generator $x \in X$ to itself and each formal inverse $\mathbf{i}(s)$ ($s \in S$) to $1$. -/
def toSpecialMonoidHom {X : Type u} (S : Set (FreeMonoid X)) :
    FreeAdjoinInv X S →* SpecialMonoid X S :=
  PresentedMonoid.lift
    (Sum.elim (fun x ↦ SpecialMonoid.mk S (FreeMonoid.of x)) fun _ ↦ 1)
    fun a b hab ↦ by
      rw [freeAdjoinInvRel_iff] at hab
      have hemb : ∀ u : FreeMonoid X,
          FreeMonoid.lift (Sum.elim (fun x ↦ SpecialMonoid.mk S (FreeMonoid.of x)) fun _ : S ↦ 1)
            (embedWord X S u) = SpecialMonoid.mk S u := fun u ↦
        DFunLike.congr_fun (FreeMonoid.hom_eq fun _ ↦ rfl :
          (FreeMonoid.lift _).comp (embedWord X S) = SpecialMonoid.mk S) u
      rcases hab with ⟨s, ha | ha, rfl⟩
      · rw [ha, map_mul, map_one, hemb, invGen_def, FreeMonoid.lift_eval_of, Sum.elim_inr, mul_one]
        exact SpecialMonoid.mk_eq_one_of_mem s.2
      · rw [ha, map_mul, map_one, hemb, invGen_def, FreeMonoid.lift_eval_of, Sum.elim_inr, one_mul]
        exact SpecialMonoid.mk_eq_one_of_mem s.2

@[simp, grind =] lemma toSpecialMonoidHom_comp_of {X : Type u} (S : Set (FreeMonoid X)) :
    (toSpecialMonoidHom S).comp (FreeAdjoinInv.of S) = SpecialMonoid.mk S :=
  FreeMonoid.hom_eq fun _ ↦ rfl

@[simp, grind =] lemma toSpecialMonoidHom_of {X : Type u} (S : Set (FreeMonoid X))
    (w : FreeMonoid X) :
    toSpecialMonoidHom S (FreeAdjoinInv.of S w) = SpecialMonoid.mk S w :=
  DFunLike.congr_fun (toSpecialMonoidHom_comp_of S) w

@[simp, grind =] lemma toSpecialMonoidHom_ofGen {X : Type u} (S : Set (FreeMonoid X)) (x : X) :
    toSpecialMonoidHom S (FreeAdjoinInv.ofGen S x) = SpecialMonoid.mk S (FreeMonoid.of x) := by
  rw [FreeAdjoinInv.ofGen_def, toSpecialMonoidHom_of]

@[simp, grind =] lemma toSpecialMonoidHom_inv {X : Type u} (S : Set (FreeMonoid X)) (s : S) :
    toSpecialMonoidHom S (FreeAdjoinInv.inv S s) = 1 := by
  rfl

/-- The natural comparison homomorphism $\langle X : \mathbf{i}(S)\rangle \to \langle X \mid w = 1
\;(w \in S)\rangle$ is surjective. -/
theorem toSpecialMonoidHom_surjective {X : Type u} (S : Set (FreeMonoid X)) :
    Function.Surjective (toSpecialMonoidHom S) := fun y ↦ by
  obtain ⟨w, rfl⟩ := SpecialMonoid.mk_surjective S y
  exact ⟨FreeAdjoinInv.of S w, toSpecialMonoidHom_of S w⟩

/-- The set of words in $\langle X\rangle$ that become invertible in $\langle X : \mathbf{i}(S)
\rangle$ is contained in the set of words that become invertible in the special monoid
$\langle X \mid w = 1 \;(w \in S)\rangle$. -/
theorem invertible_subset_specialMonoid_invertible {X : Type u} (S : Set (FreeMonoid X)) :
    {w : FreeMonoid X | IsUnit (FreeAdjoinInv.of S w)} ⊆
      {w : FreeMonoid X | IsUnit (SpecialMonoid.mk S w)} := fun w hw ↦ by
  simpa only [Set.mem_ofPred_eq, toSpecialMonoidHom_of] using hw.map (toSpecialMonoidHom S)

/-- Every word of $\langle X\rangle$ becomes invertible in $\langle X \mid w = 1 \;(w \in S)\rangle$
if and only if every element of `SpecialMonoid X S` is a unit (i.e., the special monoid is a
group), and if and only if every generator $x \in X$ becomes invertible. -/
theorem specialMonoid_forall_isUnit_mk_iff {X : Type u} (S : Set (FreeMonoid X)) :
    ((∀ w : FreeMonoid X, IsUnit (SpecialMonoid.mk S w)) ↔
      ∀ m : SpecialMonoid X S, IsUnit m) ∧
    ((∀ w : FreeMonoid X, IsUnit (SpecialMonoid.mk S w)) ↔
      ∀ x : X, IsUnit (SpecialMonoid.mk S (FreeMonoid.of x))) := by
  refine ⟨⟨fun h m ↦ ?_, fun h w ↦ h (SpecialMonoid.mk S w)⟩,
    ⟨fun h x ↦ h (FreeMonoid.of x), fun hx w ↦ ?_⟩⟩
  · obtain ⟨w, rfl⟩ := SpecialMonoid.mk_surjective S m
    exact h w
  · induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one]; exact isUnit_one
    | of_mul x u ih => rw [map_mul]; exact (hx x).mul ih

end SpecialMonoids

end Papers.arxiv_2510_07617
