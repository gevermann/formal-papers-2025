module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kariane Calta, Sarah Covey, Timothy E.
   Goldberg, Lauren L. Rose, Daniel Rose-Levine, "Affine Equivalence of Subsets of
   $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets", arXiv:2509.00556 (v1),
   https://arxiv.org/abs/2509.00556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality

/-!
# Affine Linear Algebra and Even Zero-Sum Subsets in $\mathbb{F}_2^n$

Affine bases, affine dimension, affine equivalence, zero-sum and even zero-sum subsets $E(S)$,
quads and quad caps (Sidon sets), the 13-point running example in $\mathbb{F}_2^9$, preservation of
even zero-sum subsets under injective affine maps, and characterization of affine equivalence in
$\mathbb{F}_2^n$ via bijections preserving even zero-sum subsets.

## Main declarations
- `IsAffineMap`, `IsAffineBasis`, `affineDim`, `AffinelyEquivalent`,
  `affinelyEquivalent_iff_exists_equiv_extend`, `IsZeroSumSet`, `IsEvenZeroSumSet`,
  `evenZeroSumSets`, `mem_affineSpan_zmod_two_iff`,
  `affineIndependent_iff_evenZeroSumSets_eq_singleton_empty`.
- `IsQuad`, `IsQuadCap`, `isQuadCap_iff_four_distinct_sum_ne_zero`,
  `AffinelyEquivalent.isQuadCap_iff`, `isQuadCap_iff_pair_sum_eq`, `runningExampleSet`.
- `exists_isAffineMap_not_image_evenZeroSumSets_subset`,
  `isAffineMap_of_image_evenZeroSumSets_subset`, `image_evenZeroSumSets_subset_iff`,
  `isAffineMap_iff_image_evenZeroSumSets_subset`,
  `affinelyEquivalent_iff_exists_bijOn_evenZeroSumSets`,
  `affinelyEquivalent_iff_exists_equiv_evenZeroSumSets`.

## Source correspondence
Section 2, Section 1 quad/cap definitions, and Lemma `\label{diff2-cap-lem}`
of `arXiv:2509.00556v1`: unlabelled affine definitions (`IsAffineBasis`, `affineDim`,
`AffinelyEquivalent`), Definition `\label{def:zero-sums}` (`IsZeroSumSet`,
`IsEvenZeroSumSet`, `evenZeroSumSets`), `\label{diff2-cap-lem}` (`IsQuad`,
`IsQuadCap`), Example `\label{running-example-1}` (`runningExampleSet`),
Proposition `\label{prop:preserves_even_zero-sums}`
(`isAffineMap_iff_image_evenZeroSumSets_subset`), and
Theorem `\label{thm:preserve-zero-sums}` (`affinelyEquivalent_iff_exists_bijOn_evenZeroSumSets`,
`affinelyEquivalent_iff_exists_equiv_evenZeroSumSets`).

## Formalization Notes
1. In Proposition `\label{prop:preserves_even_zero-sums}` of `arXiv:2509.00556v1`, the forward
   direction $f_*(E(\mathbb{F}_2^n)) \subseteq E(\mathbb{F}_2^m)$ requires $f$ to be injective when
   $n \ge 2$: projection $\mathbb{F}_2^2 \to \mathbb{F}_2^1$ maps $\mathbb{F}_2^2 \in E$ onto
   $\mathbb{F}_2^1 \notin E$ (`exists_isAffineMap_not_image_evenZeroSumSets_subset`). See
   `isAffineMap_of_image_evenZeroSumSets_subset`, `image_evenZeroSumSets_subset_iff`, and
   `isAffineMap_iff_image_evenZeroSumSets_subset`; later uses apply only to
   affine automorphisms and are unaffected.
2. On p. 3, line 271 of `arXiv:2509.00556v1`, a $d$-dimensional flat $F \subseteq \mathbb{F}_2^n$
   has $|F| = 2^d$ rather than $2^{d+1}$ (`ncard_coe_affineSpan_zmod_two`,
   `ncard_coe_affineSpan_zmod_two_ne_two_pow_add_one`).
-/

@[expose] public section

namespace Papers.arxiv_2509_00556

open scoped BigOperators Affine

section IsAffineMap
variable (k : Type*) [Ring k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
/-- A function `f : V → W` between `k`-modules is affine if it comes from some `V →ᵃ[k] W`. -/
def IsAffineMap (f : V → W) : Prop := ∃ A : V →ᵃ[k] W, ⇑A = f
/-- Definitional equality for `IsAffineMap`. -/
theorem isAffineMap_def (f : V → W) : IsAffineMap k f = (∃ A : V →ᵃ[k] W, ⇑A = f) := rfl
variable {k}
/-- Characterization of `IsAffineMap` via existence of a bundled `AffineMap`. -/
@[grind =] theorem isAffineMap_iff {f : V → W} : IsAffineMap k f ↔ ∃ A : V →ᵃ[k] W, ⇑A = f :=
  Iff.rfl
/-- Every bundled `AffineMap` satisfies `IsAffineMap`. -/
@[simp] theorem isAffineMap_affineMap (A : V →ᵃ[k] W) : IsAffineMap k (⇑A) := ⟨A, rfl⟩
/-- Every bundled `AffineEquiv` satisfies `IsAffineMap`. -/
@[simp] theorem isAffineMap_affineEquiv (e : V ≃ᵃ[k] W) : IsAffineMap k (⇑e) := ⟨e.toAffineMap, rfl⟩
end IsAffineMap

section AffineRing
variable (k : Type*) [Ring k] {V : Type*} [AddCommGroup V] [Module k V]
/-- `B` is an affine basis of `S ⊆ V` over `k` if `B ⊆ S`, `B` is affinely independent, and
`affineSpan k B = affineSpan k S`. -/
def IsAffineBasis (B S : Set V) : Prop :=
  B ⊆ S ∧ AffineIndependent k ((↑) : B → V) ∧ affineSpan k B = affineSpan k S
/-- Definitional equality for `IsAffineBasis`. -/
theorem isAffineBasis_def (B S : Set V) : IsAffineBasis k B S =
    (B ⊆ S ∧ AffineIndependent k ((↑) : B → V) ∧ affineSpan k B = affineSpan k S) := rfl
/-- The empty set is an affine basis of the empty set. -/
theorem isAffineBasis_empty : IsAffineBasis k (∅ : Set V) (∅ : Set V) :=
  ⟨Set.Subset.rfl, affineIndependent_of_subsingleton k _, rfl⟩
/-- The affine dimension `Module.finrank k (vectorSpan k S)` of `S ⊆ V`. -/
noncomputable def affineDim (S : Set V) : ℕ := Module.finrank k (vectorSpan k S)
/-- Definitional equality for `affineDim`. -/
theorem affineDim_def (S : Set V) : affineDim k S = Module.finrank k (vectorSpan k S) := rfl
/-- Subsets `S, T ⊆ V` are affinely equivalent if some `f : V ≃ᵃ[k] V` maps `S` onto `T`. -/
def AffinelyEquivalent (S T : Set V) : Prop := ∃ f : V ≃ᵃ[k] V, f '' S = T
/-- Definitional equality for `AffinelyEquivalent`. -/
theorem affinelyEquivalent_def (S T : Set V) :
    AffinelyEquivalent k S T = (∃ f : V ≃ᵃ[k] V, f '' S = T) := rfl
/-- Every subset `S` is affinely equivalent to itself. -/
@[refl] theorem AffinelyEquivalent.refl (S : Set V) : AffinelyEquivalent k S S :=
  ⟨AffineEquiv.refl k V, Set.image_id S⟩
variable (V) in
/-- `AffinelyEquivalent k` is an equivalence relation on `Set V`. -/
theorem equivalence_affinelyEquivalent : Equivalence (AffinelyEquivalent k (V := V)) :=
  ⟨AffinelyEquivalent.refl k,
    fun ⟨f, hf⟩ ↦ ⟨f.symm, hf ▸ by simp [Set.preimage_image_eq _ f.injective]⟩,
    fun ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ ↦ ⟨f₁.trans f₂, by rw [← h₂, ← h₁]; simp [Set.image_image]⟩⟩
variable {k}
/-- Unfolding equivalence for `IsAffineBasis`. -/
@[simp, grind =] theorem isAffineBasis_iff {B S : Set V} : IsAffineBasis k B S ↔
    B ⊆ S ∧ AffineIndependent k ((↑) : B → V) ∧ affineSpan k B = affineSpan k S := Iff.rfl
/-- An affine basis `B` of `S` is a subset of `S`. -/
theorem IsAffineBasis.subset {B S : Set V} (h : IsAffineBasis k B S) : B ⊆ S := h.1
/-- An affine basis `B` of `S` is affinely independent over `k`. -/
theorem IsAffineBasis.affineIndependent {B S : Set V} (h : IsAffineBasis k B S) :
    AffineIndependent k ((↑) : B → V) := h.2.1
/-- An affine basis `B` of `S` has the same `k`-affine span as `S`. -/
theorem IsAffineBasis.affineSpan_eq {B S : Set V} (h : IsAffineBasis k B S) :
    affineSpan k B = affineSpan k S := h.2.2
/-- Unfolding equivalence for `AffinelyEquivalent`. -/
@[grind =] theorem affinelyEquivalent_iff {S T : Set V} :
    AffinelyEquivalent k S T ↔ ∃ f : V ≃ᵃ[k] V, f '' S = T := Iff.rfl
/-- Affine equivalence of subsets is symmetric. -/
@[symm] theorem AffinelyEquivalent.symm {S T : Set V} (h : AffinelyEquivalent k S T) :
    AffinelyEquivalent k T S := (equivalence_affinelyEquivalent k V).symm h
/-- Affine equivalence of subsets is transitive. -/
@[trans] theorem AffinelyEquivalent.trans {S T U : Set V} (h₁ : AffinelyEquivalent k S T)
    (h₂ : AffinelyEquivalent k T U) : AffinelyEquivalent k S U :=
  (equivalence_affinelyEquivalent k V).trans h₁ h₂
/-- Affinely equivalent subsets have equal `Set.ncard`. -/
theorem AffinelyEquivalent.ncard_eq {S T : Set V} (h : AffinelyEquivalent k S T) :
    S.ncard = T.ncard := by
  rcases h with ⟨f, rfl⟩; exact (Set.ncard_image_of_injective S f.injective).symm
/-- Affinely equivalent subsets have equal `affineDim`. -/
theorem AffinelyEquivalent.affineDim_eq {S T : Set V} (h : AffinelyEquivalent k S T) :
    affineDim k S = affineDim k T := by
  rcases h with ⟨f, rfl⟩; have himg : (f : V → V) '' S = (f.toAffineMap : V → V) '' S := rfl
  rw [affineDim_def, affineDim_def, himg, ← AffineMap.map_vectorSpan,
    AffineEquiv.linear_toAffineMap, LinearEquiv.finrank_map_eq]
/-- `S` and `T` are affinely equivalent iff some `g : S ≃ T` extends to `f : V ≃ᵃ[k] V`. -/
theorem affinelyEquivalent_iff_exists_equiv_extend {S T : Set V} :
    AffinelyEquivalent k S T ↔ ∃ g : S ≃ T, ∃ f : V ≃ᵃ[k] V, ∀ x : S, f x = g x := by
  refine ⟨fun ⟨f, hST⟩ ↦ ⟨(Equiv.Set.image f S f.injective).trans (Set.equivOfEq hST), f,
    fun _ ↦ rfl⟩, fun ⟨g, f, hfg⟩ ↦ ⟨f, Set.Subset.antisymm ?_ fun y hy ↦ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [hfg ⟨x, hx⟩]; exact (g ⟨x, hx⟩).2
  · exact ⟨(g.symm ⟨y, hy⟩ : V), (g.symm ⟨y, hy⟩).2,
      (hfg (g.symm ⟨y, hy⟩)).trans (congr_arg Subtype.val (Equiv.apply_symm_apply g ⟨y, hy⟩))⟩
/-- `S` and `T` are affinely equivalent iff some `Set.BijOn g S T` extends to `f : V ≃ᵃ[k] V`. -/
theorem affinelyEquivalent_iff_exists_bijOn_extend {S T : Set V} :
    AffinelyEquivalent k S T ↔ ∃ g : V → V, Set.BijOn g S T ∧ ∃ f : V ≃ᵃ[k] V, Set.EqOn f g S :=
  ⟨fun ⟨f, h⟩ ↦ ⟨f, h ▸ f.injective.bijOn_image, f, Set.eqOn_refl f S⟩,
    fun ⟨_, hbij, f, heq⟩ ↦ ⟨f, heq.image_eq.trans hbij.image_eq⟩⟩
end AffineRing
section AffineDivisionRing
variable (k : Type*) [DivisionRing k] {V : Type*} [AddCommGroup V] [Module k V]
/-- Every subset `S` of a vector space over a division ring `k` admits an affine basis `B`. -/
theorem exists_isAffineBasis (S : Set V) : ∃ B : Set V, IsAffineBasis k B S := by
  obtain ⟨B, hBS, hspan, hind⟩ := exists_affineIndependent k V S; exact ⟨B, hBS, hind, hspan⟩
variable {k} in
/-- For finite nonempty `S` over a division ring `k`, any affine basis `B` of `S` satisfies
`B.ncard = affineDim k S + 1`. -/
theorem IsAffineBasis.ncard_eq_affineDim_add_one {B S : Set V} (hB : IsAffineBasis k B S)
    (hS_fin : S.Finite) (hS : S.Nonempty) : B.ncard = affineDim k S + 1 := by
  have hB_fin : B.Finite := hS_fin.subset hB.subset
  have hB_ne : B.Nonempty := by
    rwa [← affineSpan_nonempty (k := k) (V := V), hB.affineSpan_eq, affineSpan_nonempty]
  have hB_pos : 0 < B.ncard := (Set.ncard_pos hB_fin).mpr hB_ne
  have hfr := AffineIndepOn.finrank_vectorSpan hB_fin hB_ne hB.affineIndependent
  have hv : vectorSpan k B = vectorSpan k S := by
    rw [← direction_affineSpan, hB.affineSpan_eq, direction_affineSpan]
  rw [affineDim_def, ← hv, hfr]; omega
end AffineDivisionRing
section AffineZModTwoFin
/-- In `Fin n → ZMod 2`, any affine basis `B` of nonempty `S` has `B.ncard = affineDim + 1`. -/
theorem IsAffineBasis.ncard_eq_affineDim_zmod_two_add_one {n : ℕ} {B S : Set (Fin n → ZMod 2)}
    (hB : IsAffineBasis (ZMod 2) B S) (hS : S.Nonempty) :
    B.ncard = affineDim (ZMod 2) S + 1 := hB.ncard_eq_affineDim_add_one S.toFinite hS
/-- Every subset `S` of `Fin n → ZMod 2` has affine dimension at most `n`. -/
theorem affineDim_zmod_two_le {n : ℕ} (S : Set (Fin n → ZMod 2)) : affineDim (ZMod 2) S ≤ n :=
  (Submodule.finrank_le (vectorSpan (ZMod 2) S)).trans_eq (Module.finrank_fin_fun (ZMod 2))
/-- For nonempty `S ⊆ Fin n → ZMod 2`, `(affineSpan (ZMod 2) S).ncard = 2 ^ affineDim`. -/
theorem ncard_coe_affineSpan_zmod_two {n : ℕ} {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) :
    (affineSpan (ZMod 2) S : Set (Fin n → ZMod 2)).ncard = 2 ^ affineDim (ZMod 2) S := by
  have hs : (affineSpan (ZMod 2) S : Set (Fin n → ZMod 2)).Nonempty :=
    let ⟨p, hp⟩ := hS; ⟨p, mem_affineSpan (ZMod 2) hp⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card ↥(affineSpan (ZMod 2) S) = 2 ^ affineDim (ZMod 2) S
  rw [AffineSubspace.card_eq_pow_finrank_direction hs,
    ZMod.card, direction_affineSpan, affineDim_def]
/-- For every nonempty `S ⊆ Fin n → ZMod 2`, the flat `affineSpan (ZMod 2) S` has cardinality
strictly different from `2 ^ (affineDim (ZMod 2) S + 1)`. -/
theorem ncard_coe_affineSpan_zmod_two_ne_two_pow_add_one {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hS : S.Nonempty) :
    (affineSpan (ZMod 2) S : Set (Fin n → ZMod 2)).ncard ≠ 2 ^ (affineDim (ZMod 2) S + 1) := by
  rw [ncard_coe_affineSpan_zmod_two hS, pow_succ]
  have hpos : 0 < 2 ^ affineDim (ZMod 2) S := Nat.pos_of_ne_zero (by positivity)
  omega
end AffineZModTwoFin
section ZeroSumGeneral
variable {V : Type*} [AddCommGroup V]
/-- `X ⊆ V` is a zero-sum set if `X` is finite and `∑ᶠ x ∈ X, x = 0`. -/
def IsZeroSumSet (X : Set V) : Prop := X.Finite ∧ ∑ᶠ x ∈ X, x = 0
/-- Definitional equality for `IsZeroSumSet`. -/
theorem isZeroSumSet_def (X : Set V) : IsZeroSumSet X = (X.Finite ∧ ∑ᶠ x ∈ X, x = 0) := rfl
/-- Unfolding equivalence for `IsZeroSumSet`. -/
@[grind =] theorem isZeroSumSet_iff {X : Set V} : IsZeroSumSet X ↔ X.Finite ∧ ∑ᶠ x ∈ X, x = 0 :=
  Iff.rfl
/-- The empty set is a zero-sum set. -/
@[simp] theorem isZeroSumSet_empty : IsZeroSumSet (∅ : Set V) :=
  ⟨Set.finite_empty, finsum_mem_empty⟩
/-- In a finite ambient group `V`, `IsZeroSumSet X` holds iff `∑ᶠ x ∈ X, x = 0`. -/
@[simp] theorem isZeroSumSet_iff_of_finite [Finite V] {X : Set V} :
    IsZeroSumSet X ↔ ∑ᶠ x ∈ X, x = 0 := ⟨fun h ↦ h.2, fun h ↦ ⟨X.toFinite, h⟩⟩
/-- `X ⊆ V` is an even zero-sum set if `X` is finite, `Even X.ncard`, and `∑ᶠ x ∈ X, x = 0`. -/
def IsEvenZeroSumSet (X : Set V) : Prop := X.Finite ∧ Even X.ncard ∧ ∑ᶠ x ∈ X, x = 0
/-- Definitional equality for `IsEvenZeroSumSet`. -/
theorem isEvenZeroSumSet_def (X : Set V) :
    IsEvenZeroSumSet X = (X.Finite ∧ Even X.ncard ∧ ∑ᶠ x ∈ X, x = 0) := rfl
/-- Unfolding equivalence for `IsEvenZeroSumSet`. -/
@[grind =] theorem isEvenZeroSumSet_iff {X : Set V} :
    IsEvenZeroSumSet X ↔ X.Finite ∧ Even X.ncard ∧ ∑ᶠ x ∈ X, x = 0 := Iff.rfl
/-- The empty set is an even zero-sum set. -/
@[simp] theorem isEvenZeroSumSet_empty : IsEvenZeroSumSet (∅ : Set V) :=
  ⟨Set.finite_empty, by simp, finsum_mem_empty⟩
/-- In a finite ambient group `V`, `IsEvenZeroSumSet X` drops `X.Finite`. -/
@[simp] theorem isEvenZeroSumSet_iff_of_finite [Finite V] {X : Set V} :
    IsEvenZeroSumSet X ↔ Even X.ncard ∧ ∑ᶠ x ∈ X, x = 0 := ⟨fun h ↦ h.2, fun h ↦ ⟨X.toFinite, h⟩⟩
private lemma isEvenZeroSumSet_coe_finset_iff {T : Finset V} :
    IsEvenZeroSumSet (↑T : Set V) ↔ Even T.card ∧ ∑ x ∈ T, x = 0 := by
  rw [isEvenZeroSumSet_iff, Set.ncard_coe_finset, finsum_mem_coe_finset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨T.finite_toSet, h⟩⟩
/-- The collection $E(S)$ of even zero-sum subsets of `S ⊆ V`. -/
def evenZeroSumSets (S : Set V) : Set (Set V) := {X | X ⊆ S ∧ IsEvenZeroSumSet X}
/-- Definitional equality for `evenZeroSumSets`. -/
theorem evenZeroSumSets_def (S : Set V) : evenZeroSumSets S = {X | X ⊆ S ∧ IsEvenZeroSumSet X} :=
  rfl
/-- Membership characterization for `evenZeroSumSets`. -/
@[grind =] theorem mem_evenZeroSumSets_iff {S X : Set V} :
    X ∈ evenZeroSumSets S ↔ X ⊆ S ∧ IsEvenZeroSumSet X := Iff.rfl
/-- The empty set belongs to `evenZeroSumSets S` for every `S`. -/
@[simp] theorem empty_mem_evenZeroSumSets (S : Set V) : ∅ ∈ evenZeroSumSets S :=
  ⟨Set.empty_subset S, isEvenZeroSumSet_empty⟩
/-- In a finite ambient group `V`, membership in `evenZeroSumSets S` drops `X.Finite`. -/
@[simp] theorem mem_evenZeroSumSets_iff_of_finite [Finite V] {S X : Set V} :
    X ∈ evenZeroSumSets S ↔ X ⊆ S ∧ Even X.ncard ∧ ∑ᶠ x ∈ X, x = 0 := by
  rw [mem_evenZeroSumSets_iff, isEvenZeroSumSet_iff_of_finite]
/-- No even zero-sum set has cardinality `1`. -/
theorem ncard_ne_one_of_isEvenZeroSumSet {X : Set V} (hX : IsEvenZeroSumSet X) : X.ncard ≠ 1 :=
  fun h1 ↦ Nat.not_even_one (h1 ▸ hX.2.1)
/-- A subset `Q ⊆ V` is a quad if `Q` is a 4-element zero-sum set. -/
def IsQuad (Q : Set V) : Prop := Q.ncard = 4 ∧ IsZeroSumSet Q
/-- Definitional equality for `IsQuad`. -/
theorem isQuad_def (Q : Set V) : IsQuad Q = (Q.ncard = 4 ∧ IsZeroSumSet Q) := rfl
/-- Unfolding equivalence for `IsQuad`. -/
@[simp, grind =] theorem isQuad_iff {Q : Set V} : IsQuad Q ↔ Q.ncard = 4 ∧ IsZeroSumSet Q := Iff.rfl
/-- A subset `S ⊆ V` is a quad cap if no even zero-sum subset of `S` has cardinality `4`. -/
def IsQuadCap (S : Set V) : Prop := ∀ Q ⊆ S, IsEvenZeroSumSet Q → Q.ncard ≠ 4
/-- Definitional equality for `IsQuadCap`. -/
theorem isQuadCap_def (S : Set V) : IsQuadCap S = (∀ Q ⊆ S, IsEvenZeroSumSet Q → Q.ncard ≠ 4) :=
  rfl
/-- Unfolding equivalence for `IsQuadCap`. -/
@[simp, grind =] theorem isQuadCap_iff {S : Set V} :
    IsQuadCap S ↔ ∀ Q ⊆ S, IsEvenZeroSumSet Q → Q.ncard ≠ 4 := Iff.rfl
/-- `S` is a quad cap if and only if `S` contains no quad. -/
theorem isQuadCap_iff_forall_not_isQuad {S : Set V} : IsQuadCap S ↔ ∀ Q ⊆ S, ¬ IsQuad Q :=
  ⟨fun hS Q hQS ⟨hc, hf, hs⟩ ↦ hS Q hQS ⟨hf, hc ▸ by decide, hs⟩ hc,
    fun hS Q hQS ⟨hf, _, hs⟩ hc ↦ hS Q hQS ⟨hc, hf, hs⟩⟩
private lemma finsum_pair {a b : V} (hab : a ≠ b) : ∑ᶠ x ∈ ({a, b} : Set V), x = a + b := by
  rw [finsum_mem_insert _ (Set.notMem_singleton_iff.mpr hab) (Set.finite_singleton b),
    finsum_mem_singleton]
/-- `S` is a quad cap if and only if no four pairwise distinct elements of `S` sum to `0`. -/
theorem isQuadCap_iff_four_distinct_sum_ne_zero {S : Set V} :
    IsQuadCap S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b + c + d ≠ 0 := by
  classical
  rw [isQuadCap_iff_forall_not_isQuad]
  have hsum4 : ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∑ x ∈ ({a, b, c, d} : Finset V), x = a + b + c + d :=
    fun {a b c d} hab hac had hbc hbd hcd ↦ by
      have ha : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, had]
      have hb : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
      have hc : c ∉ ({d} : Finset V) := by simp [hcd]
      simp only [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
        Finset.sum_singleton, add_assoc]
  refine ⟨fun hS a ha b hb c hc d hd hab hac had hbc hbd hcd hsum ↦ ?_,
    fun h4 Q hQS ⟨hcard, hQfin, hQsum⟩ ↦ ?_⟩
  · let T : Finset V := {a, b, c, d}
    have hTc : T.card = 4 := Finset.card_eq_four.mpr ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    have hTS : (↑T : Set V) ⊆ S := by
      intro x hx; simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact hS (↑T) hTS ⟨by simpa [Set.ncard_coe_finset] using hTc, T.finite_toSet,
      by rw [finsum_mem_coe_finset, hsum4 hab hac had hbc hbd hcd, hsum]⟩
  · have hTc : hQfin.toFinset.card = 4 := by
      simpa [Set.ncard_eq_toFinset_card Q hQfin] using hcard
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hTeq⟩ := Finset.card_eq_four.mp hTc
    have hm : ∀ x ∈ ({a, b, c, d} : Finset V), x ∈ S := fun x hx ↦
      hQS ((hQfin.mem_toFinset).mp (hTeq ▸ hx))
    have hs : ∑ x ∈ ({a, b, c, d} : Finset V), x = 0 := by
      rw [← hTeq, ← finsum_mem_coe_finset, Set.Finite.coe_toFinset]; exact hQsum
    exact h4 a (hm a (by simp)) b (hm b (by simp)) c (hm c (by simp)) d (hm d (by simp))
      hab hac had hbc hbd hcd (hsum4 hab hac had hbc hbd hcd ▸ hs)
end ZeroSumGeneral

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with | 0 => Or.inl rfl | 1 => Or.inr rfl
private lemma zmod_two_natCast_eq_zero_iff (m : ℕ) : ((m : ZMod 2) = 0) ↔ Even m := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
private lemma zmod_two_natCast_eq_one_iff (m : ℕ) : ((m : ZMod 2) = 1) ↔ Odd m := by
  rw [← Nat.not_even_iff_odd, ← zmod_two_natCast_eq_zero_iff]
  rcases zmod_two_eq_zero_or_one (m : ZMod 2) with h | h <;> simp [h]
private lemma zmod_two_sum_weights_eq_card_filter {ι : Type*} (s : Finset ι) (w : ι → ZMod 2) :
    ∑ i ∈ s, w i = ((s.filter (fun i ↦ w i = 1)).card : ZMod 2) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (w i) with h | h <;> simp [h]
section ZModTwoGeometry
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
private lemma zmod_two_add_self (x : V) : x + x = 0 := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, h11, zero_smul]
private lemma zmod_two_add_eq_zero_iff {x y : V} : x + y = 0 ↔ x = y :=
  ⟨fun h ↦ by calc x = (x + y) + y := by rw [add_assoc, zmod_two_add_self, add_zero]
    _ = y := by rw [h, zero_add], fun h ↦ h ▸ zmod_two_add_self x⟩
private lemma zmod_two_sum_smul_eq_sum_filter {ι : Type*} (s : Finset ι) (w : ι → ZMod 2)
    (p : ι → V) : ∑ i ∈ s, w i • p i = ∑ i ∈ s with w i = 1, p i := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (w i) with h | h <;> simp [h]
/-- Over `ZMod 2`, no even zero-sum set has cardinality `2`. -/
theorem ncard_ne_two_of_isEvenZeroSumSet {X : Set V} (hX : IsEvenZeroSumSet X) : X.ncard ≠ 2 := by
  intro h2; obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp h2
  exact hab (zmod_two_add_eq_zero_iff.mp ((finsum_pair hab).symm.trans hX.2.2))
/-- Over `ZMod 2`, every nonempty even zero-sum set has cardinality at least `4`. -/
theorem four_le_ncard_of_nonempty_isEvenZeroSumSet {X : Set V} (hX : IsEvenZeroSumSet X)
    (hne : X.Nonempty) : 4 ≤ X.ncard := by
  have h1 := (Set.ncard_pos hX.1).mpr hne; have h2 := ncard_ne_two_of_isEvenZeroSumSet hX
  obtain ⟨m, hm⟩ := hX.2.1; omega

/-- Over `ZMod 2`, `affineSpan (ZMod 2) S` consists of sums of odd-cardinality subsets of `S`. -/
theorem mem_affineSpan_zmod_two_iff {S : Set V} {x : V} :
    x ∈ affineSpan (ZMod 2) S ↔ ∃ T : Finset V, (↑T : Set V) ⊆ S ∧ Odd T.card ∧ ∑ y ∈ T, y = x := by
  classical
  conv_lhs => rw [← Subtype.range_coe (s := S)]
  rw [mem_affineSpan_iff_eq_affineCombination]; refine ⟨?_, fun ⟨T, hTS, hodd, hx⟩ ↦ ?_⟩
  · rintro ⟨s, w, hw, rfl⟩; rw [s.affineCombination_eq_linear_combination Subtype.val w hw]
    let T : Finset V := (s.filter (fun i ↦ w i = 1)).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨T, fun y hy ↦ by rcases Finset.mem_map.mp hy with ⟨z, -, rfl⟩; exact z.2, ?_, ?_⟩
    · rw [← zmod_two_natCast_eq_one_iff, Finset.card_map]
      exact (zmod_two_sum_weights_eq_card_filter s w).symm.trans hw
    · simp only [T, Finset.sum_map, Function.Embedding.coeFn_mk]
      exact (zmod_two_sum_smul_eq_sum_filter s w Subtype.val).symm
  · subst hx; let s : Finset S := T.subtype (· ∈ S)
    have hw : ∑ _ ∈ s, (1 : ZMod 2) = 1 := by
      simp only [s, Finset.sum_const, Finset.card_subtype,
        Finset.filter_true_of_mem (fun y hy ↦ hTS hy), nsmul_eq_mul, mul_one]
      exact (zmod_two_natCast_eq_one_iff T.card).mpr hodd
    refine ⟨s, fun _ ↦ 1, hw, ?_⟩; rw [s.affineCombination_eq_linear_combination Subtype.val _ hw]
    simpa only [s, one_smul] using (Finset.sum_subtype_of_mem (fun x ↦ x) hTS).symm
/-- Over `ZMod 2`, `B ⊆ V` is affinely independent iff `evenZeroSumSets B = {∅}`. -/
theorem affineIndependent_iff_evenZeroSumSets_eq_singleton_empty {B : Set V} :
    AffineIndependent (ZMod 2) ((↑) : B → V) ↔ evenZeroSumSets B = {∅} := by
  classical
  refine ⟨fun hB ↦ Set.Subset.antisymm (fun X ⟨hXB, hXfin, hXeven, hXsum⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr (empty_mem_evenZeroSumSets B)), fun hE s w hw0 hwv i hi ↦ ?_⟩
  · rw [Set.mem_singleton_iff]; by_contra hne; obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let T := hXfin.toFinset; let s : Finset B := T.subtype (· ∈ B)
    have hTB : ∀ y ∈ T, y ∈ B := fun y hy ↦ hXB ((hXfin.mem_toFinset).mp hy)
    have hw0 : ∑ _ ∈ s, (1 : ZMod 2) = 0 := by
      simp only [s, Finset.sum_const, Finset.card_subtype, Finset.filter_true_of_mem hTB,
        nsmul_eq_mul, mul_one, zmod_two_natCast_eq_zero_iff]
      simpa [T, Set.ncard_eq_toFinset_card X hXfin] using hXeven
    have hwv : s.weightedVSub Subtype.val (fun _ ↦ (1 : ZMod 2)) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s _ Subtype.val hw0 0,
        Finset.weightedVSubOfPoint_apply]; simp only [s, one_smul, vsub_eq_sub, sub_zero]
      rwa [Finset.sum_subtype_of_mem (fun x ↦ x) hTB, ← finsum_mem_coe_finset,
        Set.Finite.coe_toFinset]
    exact one_ne_zero (hB s _ hw0 hwv ⟨x₀, hXB hx₀⟩
      (Finset.mem_subtype.mpr ((hXfin.mem_toFinset).mpr hx₀)))
  · let T : Finset V := (s.filter (fun j ↦ w j = 1)).map ⟨Subtype.val, Subtype.val_injective⟩
    have hTB : (↑T : Set V) ⊆ B := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨z, -, rfl⟩; exact z.2
    have hcard : Even T.card := by
      rw [← zmod_two_natCast_eq_zero_iff, Finset.card_map]
      exact (zmod_two_sum_weights_eq_card_filter s w).symm.trans hw0
    have hsum : ∑ y ∈ T, y = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s w Subtype.val hw0 0,
        Finset.weightedVSubOfPoint_apply] at hwv; simp only [vsub_eq_sub, sub_zero] at hwv
      rw [zmod_two_sum_smul_eq_sum_filter] at hwv; simpa [T] using hwv
    have hmem : (↑T : Set V) ∈ evenZeroSumSets B :=
      ⟨hTB, isEvenZeroSumSet_coe_finset_iff.mpr ⟨hcard, hsum⟩⟩
    rw [hE, Set.mem_singleton_iff, Finset.coe_eq_empty] at hmem
    rcases zmod_two_eq_zero_or_one (w i) with h | h
    · exact h
    · have hT : (i : V) ∈ T := Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩, rfl⟩
      rw [hmem] at hT; exact False.elim (Finset.notMem_empty _ hT)
/-- On an affinely independent set `B ⊆ V` over `ZMod 2`, odd subsets of `B` with equal sum
agree. -/
theorem affineIndependent_eq_of_odd_sum_eq {B : Set V}
    (hB : AffineIndependent (ZMod 2) ((↑) : B → V)) {T₁ T₂ : Finset V}
    (hT₁ : (↑T₁ : Set V) ⊆ B) (hT₂ : (↑T₂ : Set V) ⊆ B)
    (hodd₁ : Odd T₁.card) (hodd₂ : Odd T₂.card) (hsum : ∑ y ∈ T₁, y = ∑ y ∈ T₂, y) : T₁ = T₂ := by
  classical
  let s₁ : Finset B := T₁.subtype (· ∈ B); let s₂ : Finset B := T₂.subtype (· ∈ B)
  let w : B → ZMod 2 := fun _ ↦ 1
  have hw₁ : ∑ i ∈ s₁, w i = 1 := by
    simp only [s₁, w, Finset.sum_const, Finset.card_subtype,
      Finset.filter_true_of_mem (fun y hy ↦ hT₁ hy), nsmul_eq_mul, mul_one]
    exact (zmod_two_natCast_eq_one_iff T₁.card).mpr hodd₁
  have hw₂ : ∑ i ∈ s₂, w i = 1 := by
    simp only [s₂, w, Finset.sum_const, Finset.card_subtype,
      Finset.filter_true_of_mem (fun y hy ↦ hT₂ hy), nsmul_eq_mul, mul_one]
    exact (zmod_two_natCast_eq_one_iff T₂.card).mpr hodd₂
  have hcomb : s₁.affineCombination (ZMod 2) Subtype.val w =
      s₂.affineCombination (ZMod 2) Subtype.val w := by
    rw [s₁.affineCombination_eq_linear_combination Subtype.val w hw₁,
      s₂.affineCombination_eq_linear_combination Subtype.val w hw₂]
    simp only [s₁, s₂, w, one_smul, Finset.sum_subtype_of_mem (fun x ↦ x) hT₁,
      Finset.sum_subtype_of_mem (fun x ↦ x) hT₂, hsum]
  have hind := (affineIndependent_iff_indicator_eq_of_affineCombination_eq (ZMod 2)
    (Subtype.val : B → V)).mp hB s₁ s₂ w w hw₁ hw₂ hcomb
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hy2; have h := congr_fun hind ⟨y, hT₁ hy⟩; simp [s₁, s₂, w, hy, hy2] at h
  · by_contra hy1; have h := congr_fun hind ⟨y, hT₂ hy⟩; simp [s₁, s₂, w, hy, hy1] at h
/-- Every `x ∈ affineSpan (ZMod 2) B` for affinely independent `B` is the sum of a unique odd
`Finset` in `B`. -/
theorem affineIndependent_existsUnique_odd_sum_of_mem_affineSpan {B : Set V}
    (hB : AffineIndependent (ZMod 2) ((↑) : B → V)) {x : V} (hx : x ∈ affineSpan (ZMod 2) B) :
    ∃! T : Finset V, (↑T : Set V) ⊆ B ∧ Odd T.card ∧ ∑ y ∈ T, y = x := by
  obtain ⟨T, hT⟩ := mem_affineSpan_zmod_two_iff.mp hx
  exact ⟨T, hT, fun T' hT' ↦
    affineIndependent_eq_of_odd_sum_eq hB hT'.1 hT.1 hT'.2.1 hT.2.1 (hT'.2.2.trans hT.2.2.symm)⟩
private lemma affineMap_map_odd_sum_zmod_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (A : V →ᵃ[ZMod 2] W) {T : Finset V} (hodd : Odd T.card) :
    A (∑ x ∈ T, x) = ∑ x ∈ T, A x := by
  have hw : ∑ _ ∈ T, (1 : ZMod 2) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (zmod_two_natCast_eq_one_iff T.card).mpr hodd
  have h1 := T.affineCombination_eq_linear_combination id (fun _ ↦ (1 : ZMod 2)) hw
  have h2 := T.affineCombination_eq_linear_combination (⇑A ∘ id) (fun _ ↦ (1 : ZMod 2)) hw
  simp only [one_smul, id_eq, Function.comp_apply] at h1 h2
  rw [← h1, ← h2]; exact T.map_affineCombination id _ hw A

private lemma affineMap_isEvenZeroSumSet_image_iff_of_injective {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] {A : V →ᵃ[ZMod 2] W} (hA : Function.Injective A) {X : Set V} :
    IsEvenZeroSumSet (A '' X) ↔ IsEvenZeroSumSet X := by
  classical
  by_cases hfin : X.Finite
  · let T := hfin.toFinset
    have hX : (↑T : Set V) = X := Set.Finite.coe_toFinset hfin
    have hAX : (↑(T.image A) : Set W) = A '' X := by simp [T]
    rw [← hAX, ← hX, isEvenZeroSumSet_coe_finset_iff, isEvenZeroSumSet_coe_finset_iff,
      Finset.card_image_of_injective T hA, Finset.sum_image (fun _ _ _ _ hxy ↦ hA hxy)]
    refine and_congr_right fun heven ↦ ?_
    have hdecomp : ∑ x ∈ T, A x = ∑ x ∈ T, (A.linear x + A 0) := Finset.sum_congr rfl fun x _ ↦ by
      have hv := A.map_vadd 0 x; rwa [vadd_eq_add, add_zero, vadd_eq_add] at hv
    rw [hdecomp, Finset.sum_add_distrib, ← map_sum, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul (ZMod 2), (zmod_two_natCast_eq_zero_iff T.card).mpr heven,
      zero_smul, add_zero]
    exact ⟨fun h0 ↦ (A.linear_injective_iff.mpr hA) (h0.trans (map_zero A.linear).symm),
      fun h0 ↦ by rw [h0, map_zero]⟩
  · exact ⟨fun h ↦ False.elim (hfin ((Set.finite_image_iff hA.injOn).mp h.1)),
      fun h ↦ False.elim (hfin h.1)⟩

/-- Affine equivalence over `ZMod 2` preserves `IsQuadCap`. -/
theorem AffinelyEquivalent.isQuadCap_iff {S T : Set V} (h : AffinelyEquivalent (ZMod 2) S T) :
    IsQuadCap S ↔ IsQuadCap T := by
  rcases h with ⟨f, rfl⟩
  refine ⟨fun hS Q hQ hQe hc ↦ ?_, fun hT Q hQS hQe hc ↦ hT (f '' Q) (Set.image_mono hQS)
    ((affineMap_isEvenZeroSumSet_image_iff_of_injective (A := f.toAffineMap) f.injective).mpr hQe)
    ((Set.ncard_image_of_injective Q f.injective).trans hc)⟩
  have himg : f '' (f ⁻¹' Q) = Q := Set.image_preimage_eq Q f.surjective
  exact hS (f ⁻¹' Q) (fun x hx ↦ by rcases hQ hx with ⟨y, hyS, hy⟩; rwa [← f.injective hy])
    ((affineMap_isEvenZeroSumSet_image_iff_of_injective (A := f.toAffineMap) f.injective).mp
      (himg.symm ▸ hQe))
    (by rw [← Set.ncard_image_of_injective (f ⁻¹' Q) f.injective, himg, hc])

/-- Over `ZMod 2`, `S` is a quad cap iff distinct 2-element subsets `{a, b} ⊆ S` (`a ≠ b`) have
distinct sums `a + b` (Sidon property). -/
theorem isQuadCap_iff_pair_sum_eq {S : Set V} :
    IsQuadCap S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → c ≠ d → a + b = c + d → ({a, b} : Set V) = {c, d} := by
  rw [isQuadCap_iff_four_distinct_sum_ne_zero]
  refine ⟨fun h4 a ha b hb c hc d hd hab hcd hsum ↦ ?_,
    fun hSidon a ha b hb c hc d hd hab hac had hbc hbd hcd h0 ↦ ?_⟩
  · by_cases hac : a = c; · subst hac; rw [add_left_cancel hsum]
    by_cases had : a = d
    · subst had; rw [add_left_cancel (hsum.trans (add_comm c a)), Set.pair_comm]
    by_cases hbc : b = c
    · subst hbc; exact False.elim (had (add_right_cancel (hsum.trans (add_comm b d))))
    by_cases hbd : b = d; · subst hbd; exact False.elim (hac (add_right_cancel hsum))
    have h0 : a + b + c + d = 0 := by
      calc a + b + c + d = (a + b) + (c + d) := by abel
        _ = 0 := by rw [hsum, zmod_two_add_self]
    exact False.elim (h4 a ha b hb c hc d hd hab hac had hbc hbd hcd h0)
  · have hsum : a + b = c + d := by
      calc a + b = a + b + ((c + d) + (c + d)) := by rw [zmod_two_add_self, add_zero]
        _ = (a + b + c + d) + (c + d) := by abel
        _ = c + d := by rw [h0, zero_add]
    rcases Set.mem_insert_iff.mp
        (hSidon a ha b hb c hc d hd hab hcd hsum ▸ Set.mem_insert a {b}) with
      rfl | ha_d
    · exact hac rfl
    · exact had (Set.mem_singleton_iff.mp ha_d)

/-- Over `ZMod 2`, `S` is a quad cap iff `P ↦ ∑ᶠ x ∈ P, x` is injective on 2-subsets of `S`. -/
theorem isQuadCap_iff_injOn_two_sum {S : Set V} :
    IsQuadCap S ↔ Set.InjOn (fun P : Set V ↦ ∑ᶠ x ∈ P, x) {P | P ⊆ S ∧ P.ncard = 2} := by
  rw [isQuadCap_iff_pair_sum_eq]
  refine ⟨fun hSidon P₁ ⟨hP₁S, hP₁c⟩ P₂ ⟨hP₂S, hP₂c⟩ hsum ↦ ?_,
    fun hinj a ha b hb c hc d hd hab hcd hsum ↦
      hinj ⟨Set.insert_subset ha (Set.singleton_subset_iff.mpr hb), Set.ncard_pair hab⟩
        ⟨Set.insert_subset hc (Set.singleton_subset_iff.mpr hd), Set.ncard_pair hcd⟩
        (by dsimp only; rw [finsum_pair hab, finsum_pair hcd, hsum])⟩
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hP₁c
  obtain ⟨c, d, hcd, rfl⟩ := Set.ncard_eq_two.mp hP₂c
  dsimp only at hsum; rw [finsum_pair hab, finsum_pair hcd] at hsum
  exact hSidon a (hP₁S (by simp)) b (hP₁S (by simp)) c (hP₂S (by simp)) d (hP₂S (by simp))
    hab hcd hsum
end ZModTwoGeometry
section RunningExample
/-- The 10 vectors $a_1, \dots, a_{10} \in \mathbb{F}_2^9$ (standard basis for `0..8`, `0` at 9). -/
def runningExampleA (i : Fin 10) (j : Fin 9) : ZMod 2 := if (i : ℕ) = (j : ℕ) then 1 else 0
/-- Definitional evaluation of `runningExampleA`. -/
@[simp, grind =] theorem runningExampleA_apply (i : Fin 10) (j : Fin 9) :
    runningExampleA i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl
/-- At index `9` ($a_{10}$), `runningExampleA 9` is the zero vector in $\mathbb{F}_2^9$. -/
@[simp] theorem runningExampleA_nine : runningExampleA 9 = 0 := by ext j; simp [Nat.ne_of_gt j.isLt]
/-- Dependent vectors $w_1 = a_1+\dots+a_7$, $w_2 = a_4+\dots+a_{10}$, $w_3 = a_3+a_4+a_8$. -/
def runningExampleW : Fin 3 → (Fin 9 → ZMod 2)
  | 0 => ∑ i ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)), runningExampleA i
  | 1 => ∑ i ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)), runningExampleA i
  | 2 => runningExampleA 2 + runningExampleA 3 + runningExampleA 7
/-- The affine basis subset $B = \{a_1, \dots, a_{10}\} \subseteq \mathbb{F}_2^9$. -/
def runningExampleBasis : Set (Fin 9 → ZMod 2) := Set.range runningExampleA
/-- Definitional equality for `runningExampleBasis`. -/
theorem runningExampleBasis_def : runningExampleBasis = Set.range runningExampleA := rfl
/-- The dependent subset $D = \{w_1, w_2, w_3\} \subseteq \mathbb{F}_2^9$. -/
def runningExampleDep : Set (Fin 9 → ZMod 2) := Set.range runningExampleW
/-- Definitional equality for `runningExampleDep`. -/
theorem runningExampleDep_def : runningExampleDep = Set.range runningExampleW := rfl
/-- The 13-element subset $S = B \cup D \subseteq \mathbb{F}_2^9$. -/
def runningExampleSet : Set (Fin 9 → ZMod 2) := runningExampleBasis ∪ runningExampleDep
/-- Definitional equality for `runningExampleSet`. -/
theorem runningExampleSet_def : runningExampleSet = runningExampleBasis ∪ runningExampleDep := rfl
/-- First fundamental even zero-sum subset $X_1 = \{w_1, a_1, \dots, a_7\}$. -/
def runningExampleX1 : Set (Fin 9 → ZMod 2) :=
  insert (runningExampleW 0) (runningExampleA '' {0, 1, 2, 3, 4, 5, 6})
/-- Definitional equality for `runningExampleX1`. -/
theorem runningExampleX1_def : runningExampleX1 =
    insert (runningExampleW 0) (runningExampleA '' {0, 1, 2, 3, 4, 5, 6}) := rfl
/-- Second fundamental even zero-sum subset $X_2 = \{w_2, a_4, \dots, a_{10}\}$. -/
def runningExampleX2 : Set (Fin 9 → ZMod 2) :=
  insert (runningExampleW 1) (runningExampleA '' {3, 4, 5, 6, 7, 8, 9})
/-- Definitional equality for `runningExampleX2`. -/
theorem runningExampleX2_def : runningExampleX2 =
    insert (runningExampleW 1) (runningExampleA '' {3, 4, 5, 6, 7, 8, 9}) := rfl
/-- Third fundamental even zero-sum subset $X_3 = \{w_3, a_3, a_4, a_8\}$. -/
def runningExampleX3 : Set (Fin 9 → ZMod 2) :=
  insert (runningExampleW 2) (runningExampleA '' {2, 3, 7})
/-- Definitional equality for `runningExampleX3`. -/
theorem runningExampleX3_def :
    runningExampleX3 = insert (runningExampleW 2) (runningExampleA '' {2, 3, 7}) := rfl
private lemma injective_runningExampleA : Function.Injective runningExampleA := by
  intro i₁ i₂ h; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hj := congr_fun h ⟨i₁, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.isLt)⟩
    simp [Nat.ne_of_gt hlt] at hj
  · have hj := congr_fun h ⟨i₂, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₁.isLt)⟩
    simp [Nat.ne_of_gt hlt] at hj
private lemma injective_runningExampleW : Function.Injective runningExampleW := by
  intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl
    | (exfalso; have h0 := congr_fun h 0; revert h0; decide)
    | (exfalso; have h2 := congr_fun h 2; revert h2; decide)
/-- `runningExampleBasis` and `runningExampleDep` are disjoint subsets of $\mathbb{F}_2^9$. -/
theorem disjoint_runningExampleBasis_runningExampleDep :
    Disjoint runningExampleBasis runningExampleDep := by
  rw [Set.disjoint_iff]; rintro x ⟨⟨i, rfl⟩, ⟨k, hk⟩⟩
  have hone : ∀ j₁ j₂ : Fin 9, runningExampleA i j₁ = 1 → runningExampleA i j₂ = 1 → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂
    simp only [runningExampleA_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h₁ h₂
    exact Fin.ext (h₁.symm.trans h₂)
  fin_cases k
  · exact absurd (hone 0 1 (hk ▸ by decide) (hk ▸ by decide)) (by decide)
  · exact absurd (hone 3 4 (hk ▸ by decide) (hk ▸ by decide)) (by decide)
  · exact absurd (hone 2 3 (hk ▸ by decide) (hk ▸ by decide)) (by decide)
/-- `runningExampleBasis` is an affine basis of `runningExampleSet` over `ZMod 2`. -/
theorem isAffineBasis_runningExampleBasis :
    IsAffineBasis (ZMod 2) runningExampleBasis runningExampleSet := by
  have heq_single : ∀ j : Fin 9, runningExampleA j.castSucc = Pi.single j 1 := by
    intro j; ext r; simp [Pi.single_apply, Fin.ext_iff, eq_comm]
  have hindA : AffineIndependent (ZMod 2) runningExampleA := by
    rw [affineIndependent_iff_linearIndependent_vsub (ZMod 2) runningExampleA 9]
    let e : Fin 9 ≃ {x : Fin 10 // x ≠ 9} :=
      ⟨fun j ↦ ⟨j.castSucc, Fin.ext_iff.not.mpr (Nat.ne_of_lt j.isLt)⟩,
        fun x ↦ ⟨x.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.1.isLt) (fun h ↦ x.2 (Fin.ext h))⟩,
        fun _ ↦ rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
    rw [← linearIndependent_equiv e]
    have hcomp : ((fun i : {x : Fin 10 // x ≠ 9} ↦ runningExampleA i -ᵥ runningExampleA 9) ∘ e) =
        ⇑(Pi.basisFun (ZMod 2) (Fin 9)) := funext fun j ↦ by
      simp only [Function.comp_apply, runningExampleA_nine, vsub_eq_sub, sub_zero,
        Pi.basisFun_apply]; exact heq_single j
    rw [hcomp]; exact (Pi.basisFun (ZMod 2) (Fin 9)).linearIndependent
  have hvtop : vectorSpan (ZMod 2) runningExampleBasis = ⊤ :=
    hindA.vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  refine ⟨Set.subset_union_left, hindA.range, ?_⟩
  ext v; refine ⟨fun hv ↦ affineSpan_mono (ZMod 2) Set.subset_union_left hv, fun _ ↦ ?_⟩
  have h0 : (0 : Fin 9 → ZMod 2) ∈ affineSpan (ZMod 2) runningExampleBasis :=
    mem_affineSpan (ZMod 2) ⟨9, runningExampleA_nine⟩
  have hv : v ∈ (affineSpan (ZMod 2) runningExampleBasis).direction := by
    rw [direction_affineSpan, hvtop]; trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv h0
/-- `runningExampleSet` has cardinality `13`. -/
theorem ncard_runningExampleSet : runningExampleSet.ncard = 13 := by
  rw [runningExampleSet_def, Set.ncard_union_eq disjoint_runningExampleBasis_runningExampleDep,
    runningExampleBasis_def, Set.ncard_range_of_injective injective_runningExampleA,
    runningExampleDep_def, Set.ncard_range_of_injective injective_runningExampleW]; simp
/-- `runningExampleSet` has affine dimension `9` over `ZMod 2`. -/
theorem affineDim_runningExampleSet : affineDim (ZMod 2) runningExampleSet = 9 := by
  have hcard := isAffineBasis_runningExampleBasis.ncard_eq_affineDim_zmod_two_add_one
    ⟨runningExampleA 0, Set.mem_union_left _ ⟨0, rfl⟩⟩
  rw [runningExampleBasis_def, Set.ncard_range_of_injective injective_runningExampleA,
    Nat.card_fin] at hcard; omega
private lemma runningExample_enum_image_mem (I : Finset (Fin 10 ⊕ Fin 3)) (hev : Even I.card)
    (hsum : ∀ j : Fin 9, ∑ x ∈ I, Sum.elim runningExampleA runningExampleW x j = 0) :
    Sum.elim runningExampleA runningExampleW '' (↑I : Set _) ∈
      evenZeroSumSets runningExampleSet := by
  let enum := Sum.elim runningExampleA runningExampleW
  have hinj : Function.Injective enum :=
    injective_runningExampleA.sumElim injective_runningExampleW fun i k hik ↦
      Set.disjoint_left.mp disjoint_runningExampleBasis_runningExampleDep ⟨i, rfl⟩ ⟨k, hik.symm⟩
  rw [← Finset.coe_image]; refine ⟨fun _ hy ↦ ?_, isEvenZeroSumSet_coe_finset_iff.mpr
    ⟨(Finset.card_image_of_injective I hinj).symm ▸ hev, ?_⟩⟩
  · rcases Finset.mem_image.mp hy with ⟨x | x, _, rfl⟩
    · exact Set.mem_union_left _ ⟨x, rfl⟩
    · exact Set.mem_union_right _ ⟨x, rfl⟩
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]; ext j; simp [enum, hsum j]
/-- $X_1 = \{w_1, a_1, \dots, a_7\}$ belongs to `evenZeroSumSets runningExampleSet`. -/
theorem runningExampleX1_mem_evenZeroSumSets :
    runningExampleX1 ∈ evenZeroSumSets runningExampleSet := by
  simpa [runningExampleX1, Set.image_insert_eq] using runningExample_enum_image_mem
    {.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6}
    (by decide) (fun j ↦ by fin_cases j <;> decide)
/-- $X_2 = \{w_2, a_4, \dots, a_{10}\}$ belongs to `evenZeroSumSets runningExampleSet`. -/
theorem runningExampleX2_mem_evenZeroSumSets :
    runningExampleX2 ∈ evenZeroSumSets runningExampleSet := by
  simpa [runningExampleX2, Set.image_insert_eq] using runningExample_enum_image_mem
    {.inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9}
    (by decide) (fun j ↦ by fin_cases j <;> decide)
/-- $X_3 = \{w_3, a_3, a_4, a_8\}$ belongs to `evenZeroSumSets runningExampleSet`. -/
theorem runningExampleX3_mem_evenZeroSumSets :
    runningExampleX3 ∈ evenZeroSumSets runningExampleSet := by
  simpa [runningExampleX3, Set.image_insert_eq] using runningExample_enum_image_mem
    {.inr 2, .inl 2, .inl 3, .inl 7} (by decide) (fun j ↦ by fin_cases j <;> decide)
/-- $\{w_1, w_2, a_1, a_2, a_3, a_8, a_9, a_{10}\} \in E(S)$. -/
theorem runningExampleX12_mem_evenZeroSumSets :
    ({runningExampleW 0, runningExampleW 1, runningExampleA 0, runningExampleA 1,
      runningExampleA 2, runningExampleA 7, runningExampleA 8, runningExampleA 9} :
        Set (Fin 9 → ZMod 2)) ∈ evenZeroSumSets runningExampleSet := by
  simpa using runningExample_enum_image_mem
    {.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 7, .inl 8, .inl 9}
    (by decide) (fun j ↦ by fin_cases j <;> decide)
end RunningExample
section PreservesEvenZeroSums
/-- Counterexample: a non-injective affine map `(Fin 2 → ZMod 2) → (Fin 1 → ZMod 2)` need not map
`Set.univ.evenZeroSumSets` into `Set.univ.evenZeroSumSets`. -/
theorem exists_isAffineMap_not_image_evenZeroSumSets_subset :
    ∃ f : (Fin 2 → ZMod 2) → (Fin 1 → ZMod 2), IsAffineMap (ZMod 2) f ∧
      ¬ (Set.image f) '' evenZeroSumSets (Set.univ : Set (Fin 2 → ZMod 2)) ⊆
        evenZeroSumSets (Set.univ : Set (Fin 1 → ZMod 2)) := by
  let L : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2) := ⟨⟨fun x _ ↦ x 0, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩
  refine ⟨⇑L.toAffineMap, isAffineMap_affineMap L.toAffineMap, fun hsub ↦ ?_⟩
  have huniv2 : (Set.univ : Set (Fin 2 → ZMod 2)) ∈ evenZeroSumSets (Set.univ : Set _) := by
    rw [← Finset.coe_univ]; exact ⟨Set.Subset.rfl,
      isEvenZeroSumSet_coe_finset_iff.mpr ⟨by decide, by ext j; fin_cases j <;> decide⟩⟩
  have himg_mem := hsub ⟨Set.univ, huniv2, rfl⟩
  have hsurj : Function.Surjective L.toAffineMap := fun y ↦
    ⟨fun i ↦ if (i : ℕ) = 0 then y 0 else 0, by ext j; fin_cases j; rfl⟩
  rw [Set.image_univ_of_surjective hsurj] at himg_mem
  exact ncard_ne_two_of_isEvenZeroSumSet himg_mem.2
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide)
private lemma injOn_and_sum_four_of_image_evenZeroSumSets_subset {n m : ℕ}
    {f : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : (Set.image f) '' evenZeroSumSets (Set.univ : Set (Fin n → ZMod 2)) ⊆
      evenZeroSumSets (Set.univ : Set (Fin m → ZMod 2)))
    {a b c : Fin n → ZMod 2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a ≠ f b ∧ f a + (f b + (f c + f (a + b + c))) = 0 := by
  classical
  have ha_d : a ≠ a + b + c := fun heq ↦ hbc <| zmod_two_add_eq_zero_iff.mp <|
    add_left_cancel (a := a) (by rw [← add_assoc, ← heq, add_zero])
  have hb_d : b ≠ a + b + c := fun heq ↦ hac <| zmod_two_add_eq_zero_iff.mp <|
    add_left_cancel (a := b) (by calc b + (a + c) = a + b + c := by abel
      _ = b + 0 := by rw [← heq, add_zero])
  have hc_d : c ≠ a + b + c := fun heq ↦ hab <| zmod_two_add_eq_zero_iff.mp <|
    add_right_cancel (b := c) (by rw [zero_add, ← heq])
  let T : Finset (Fin n → ZMod 2) := {a, b, c, a + b + c}
  have haT : a ∉ ({b, c, a + b + c} : Finset _) := by simp [hab, hac, ha_d]
  have hbT : b ∉ ({c, a + b + c} : Finset _) := by simp [hbc, hb_d]
  have hcT : c ∉ ({a + b + c} : Finset _) := by simp [hc_d]
  have hTcard : T.card = 4 := by simp [T, Finset.card_insert_of_notMem, haT, hbT, hcT]
  have hTeven : Even T.card := by rw [hTcard]; decide
  have hTsum : ∑ z ∈ T, z = 0 := by
    simp only [T, Finset.sum_insert haT, Finset.sum_insert hbT, Finset.sum_insert hcT,
      Finset.sum_singleton]
    calc a + (b + (c + (a + b + c))) = (a + b + c) + (a + b + c) := by abel
      _ = 0 := zmod_two_add_self _
  have himg : IsEvenZeroSumSet (f '' (↑T : Set _)) :=
    (h ⟨↑T, ⟨Set.subset_univ _, isEvenZeroSumSet_coe_finset_iff.mpr ⟨hTeven, hTsum⟩⟩, rfl⟩).2
  have h4le := four_le_ncard_of_nonempty_isEvenZeroSumSet himg ⟨f a, ⟨a, by simp [T], rfl⟩⟩
  have hle4 : (f '' (↑T : Set _)).ncard ≤ 4 :=
    (Set.ncard_image_le T.finite_toSet).trans_eq (by simpa [Set.ncard_coe_finset] using hTcard)
  have hcard_img : (T.image f).card = 4 := by
    rw [← Set.ncard_coe_finset, Finset.coe_image]; exact le_antisymm hle4 h4le
  have hinjT : Set.InjOn f (↑T) := Finset.injOn_of_card_image_eq (hcard_img.trans hTcard.symm)
  have hsum_img : ∑ z ∈ T.image f, z = 0 := by
    have hs := himg.2.2; rwa [← Finset.coe_image, finsum_mem_coe_finset] at hs
  rw [Finset.sum_image hinjT] at hsum_img
  simp only [T, Finset.sum_insert haT, Finset.sum_insert hbT, Finset.sum_insert hcT,
    Finset.sum_singleton] at hsum_img
  exact ⟨fun hfab ↦ hab (hinjT (by simp [T]) (by simp [T]) hfab), hsum_img⟩
/-- Any `f : (Fin n → ZMod 2) → (Fin m → ZMod 2)` mapping `Set.univ.evenZeroSumSets` into
`Set.univ.evenZeroSumSets` is an affine map over `ZMod 2`. -/
theorem isAffineMap_of_image_evenZeroSumSets_subset {n m : ℕ}
    {f : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : (Set.image f) '' evenZeroSumSets (Set.univ : Set (Fin n → ZMod 2)) ⊆
      evenZeroSumSets (Set.univ : Set (Fin m → ZMod 2))) : IsAffineMap (ZMod 2) f := by
  have hquad : ∀ x y : Fin n → ZMod 2, f (x + y) + f 0 = (f x + f 0) + (f y + f 0) := by
    intro x y
    by_cases hx0 : x = 0; · subst hx0; rw [zero_add, zmod_two_add_self, zero_add]
    by_cases hy0 : y = 0; · subst hy0; rw [add_zero, zmod_two_add_self, add_zero]
    by_cases hxy : x = y
    · subst hxy; rw [zmod_two_add_self, zmod_two_add_self, zmod_two_add_self]
    have hsum := (injOn_and_sum_four_of_image_evenZeroSumSets_subset h
      (Ne.symm hx0) (Ne.symm hy0) hxy).2
    rw [zero_add] at hsum; refine zmod_two_add_eq_zero_iff.mp ?_
    calc (f (x + y) + f 0) + ((f x + f 0) + (f y + f 0))
        = (f 0 + (f x + (f y + f (x + y)))) + (f 0 + f 0) := by abel
      _ = 0 := by rw [hsum, zmod_two_add_self, add_zero]
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := ⟨⟨fun x ↦ f x + f 0, hquad⟩, fun c _ ↦ by
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp [zmod_two_add_self]⟩
  refine ⟨{ toFun := f, linear := L, map_vadd' := fun p v ↦ ?_ }, rfl⟩
  change f (v + p) = (f v + f 0) + f p
  calc f (v + p) = (f (v + p) + f 0) + f 0 := by rw [add_assoc, zmod_two_add_self, add_zero]
    _ = ((f v + f 0) + (f p + f 0)) + f 0 := by rw [hquad v p]
    _ = (f v + f 0) + f p + (f 0 + f 0) := by abel
    _ = (f v + f 0) + f p := by rw [zmod_two_add_self, add_zero]
/-- Complete characterization: `f : (Fin n → ZMod 2) → (Fin m → ZMod 2)` maps
`Set.univ.evenZeroSumSets` into `Set.univ.evenZeroSumSets` iff `n ≤ 1` or `f` is injective and
affine over `ZMod 2`. -/
theorem image_evenZeroSumSets_subset_iff {n m : ℕ} {f : (Fin n → ZMod 2) → (Fin m → ZMod 2)} :
    (Set.image f) '' evenZeroSumSets (Set.univ : Set (Fin n → ZMod 2)) ⊆
      evenZeroSumSets (Set.univ : Set (Fin m → ZMod 2)) ↔
      n ≤ 1 ∨ (Function.Injective f ∧ IsAffineMap (ZMod 2) f) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hn : n ≤ 1; · exact Or.inl hn
    refine Or.inr ⟨fun u v hfuv ↦ ?_, isAffineMap_of_image_evenZeroSumSets_subset h⟩
    by_contra huv
    have hcard_univ : 4 ≤ Fintype.card (Fin n → ZMod 2) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
    have hne_compl : (Finset.univ \ ({u, v} : Finset (Fin n → ZMod 2))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have h2 : ({u, v} : Finset (Fin n → ZMod 2)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ] at hle; omega
    obtain ⟨w, hw⟩ := hne_compl
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hw
    exact (injOn_and_sum_four_of_image_evenZeroSumSets_subset h huv (Ne.symm hw.1)
      (Ne.symm hw.2)).1 hfuv
  · rintro (hn | ⟨hinj, ⟨A, rfl⟩⟩) _ ⟨X, hX, rfl⟩
    · by_cases hXne : X.Nonempty
      · have h4 := four_le_ncard_of_nonempty_isEvenZeroSumSet hX.2 hXne
        have hle2 : X.ncard ≤ 2 := (Set.ncard_le_ncard (Set.subset_univ X) Set.finite_univ).trans
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
                Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hn)
        omega
      · rw [Set.not_nonempty_iff_eq_empty.mp hXne, Set.image_empty]
        exact empty_mem_evenZeroSumSets _
    · exact ⟨Set.subset_univ _,
        (affineMap_isEvenZeroSumSet_image_iff_of_injective hinj).mpr hX.2⟩
/-- An injective function `f : (Fin n → ZMod 2) → (Fin m → ZMod 2)` is affine over `ZMod 2` iff it
maps `Set.univ.evenZeroSumSets` into `Set.univ.evenZeroSumSets`. -/
theorem isAffineMap_iff_image_evenZeroSumSets_subset {n m : ℕ}
    {f : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hf : Function.Injective f) :
    IsAffineMap (ZMod 2) f ↔ (Set.image f) '' evenZeroSumSets (Set.univ : Set (Fin n → ZMod 2)) ⊆
      evenZeroSumSets (Set.univ : Set (Fin m → ZMod 2)) :=
  ⟨fun hA ↦ image_evenZeroSumSets_subset_iff.mpr (Or.inr ⟨hf, hA⟩),
    isAffineMap_of_image_evenZeroSumSets_subset⟩
end PreservesEvenZeroSums
section ExtendAffineEquiv
private lemma exists_affineEquiv_of_affineBasis {k ι V : Type*} [Ring k] [AddCommGroup V]
    [Module k V] (b₁ b₂ : AffineBasis ι k V) : ∃ f : V ≃ᵃ[k] V, ∀ i : ι, f (b₁ i) = b₂ i := by
  classical
  obtain ⟨i₀⟩ := b₁.nonempty
  let eL : V ≃ₗ[k] V := (b₁.basisOf i₀).equiv (b₂.basisOf i₀) (Equiv.refl _)
  refine ⟨⟨(Equiv.subRight (b₁ i₀)).trans (eL.toEquiv.trans (Equiv.addRight (b₂ i₀))), eL,
    fun p v ↦ by
      change eL (v + p - b₁ i₀) + b₂ i₀ = eL v + (eL (p - b₁ i₀) + b₂ i₀)
      rw [add_sub_assoc, map_add, add_assoc]⟩, fun i ↦ ?_⟩
  change eL (b₁ i - b₁ i₀) + b₂ i₀ = b₂ i
  by_cases hi : i = i₀; · subst hi; rw [sub_self, eL.map_zero, zero_add]
  have hbas : b₁ i - b₁ i₀ = b₁.basisOf i₀ ⟨i, hi⟩ := (b₁.basisOf_apply i₀ ⟨i, hi⟩).symm
  rw [hbas]
  change ((b₁.basisOf i₀).equiv (b₂.basisOf i₀) (Equiv.refl _)) (b₁.basisOf i₀ ⟨i, hi⟩) + b₂ i₀ =
    b₂ i
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, b₂.basisOf_apply, vsub_eq_sub, sub_add_cancel]
private lemma exists_affineEquiv_extend_of_affineIndependent {k V : Type*} [DivisionRing k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {B₁ B₂ : Set V}
    (hB₁ : AffineIndependent k ((↑) : B₁ → V)) (hB₂ : AffineIndependent k ((↑) : B₂ → V))
    (e₀ : B₁ ≃ B₂) : ∃ f : V ≃ᵃ[k] V, ∀ x : B₁, f x = e₀ x := by
  classical
  have htop_card : ∀ {C : Set V}, AffineIndependent k ((↑) : C → V) → affineSpan k C = ⊤ →
      C.Finite ∧ C.ncard = Module.finrank k V + 1 := fun {C} hind hspan ↦ by
    have hfin : C.Finite := (finiteDimensional_iff_setFinite k hind).mp inferInstance
    let b : AffineBasis C k V := ⟨(↑), hind, by rwa [Subtype.range_coe]⟩
    have hne : C.Nonempty := let ⟨x⟩ := b.nonempty; ⟨x.1, x.2⟩
    have hfr := AffineIndepOn.finrank_vectorSpan hfin hne hind
    have hpos := (Set.ncard_pos hfin).mpr hne
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top] at hfr
    exact ⟨hfin, by omega⟩
  obtain ⟨C₁, hsub₁, hind₁, hspan₁⟩ := exists_subset_affineIndependent_affineSpan_eq_top hB₁
  obtain ⟨C₂, hsub₂, hind₂, hspan₂⟩ := exists_subset_affineIndependent_affineSpan_eq_top hB₂
  obtain ⟨hC₁_fin, hcardC₁⟩ := htop_card hind₁ hspan₁
  obtain ⟨hC₂_fin, hcardC₂⟩ := htop_card hind₂ hspan₂
  have hcardB : B₁.ncard = B₂.ncard := Nat.card_congr e₀
  have hdiff₁ := Set.ncard_sdiff_add_ncard_of_subset hsub₁ hC₁_fin
  have hdiff₂ := Set.ncard_sdiff_add_ncard_of_subset hsub₂ hC₂_fin
  let _ : Fintype ↥(C₁ \ B₁) := (hC₁_fin.sdiff).fintype
  let _ : Fintype ↥(C₂ \ B₂) := (hC₂_fin.sdiff).fintype
  have hcard_diff : Fintype.card ↥(C₁ \ B₁) = Fintype.card ↥(C₂ \ B₂) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change (C₁ \ B₁).ncard = (C₂ \ B₂).ncard; omega
  let e₁ : ↥(C₁ \ B₁) ≃ ↥(C₂ \ B₂) := Fintype.equivOfCardEq hcard_diff
  let e : C₁ ≃ C₂ :=
    ⟨fun x ↦ if hx : x.1 ∈ B₁ then ⟨(e₀ ⟨x.1, hx⟩).1, hsub₂ (e₀ ⟨x.1, hx⟩).2⟩
      else ⟨(e₁ ⟨x.1, x.2, hx⟩).1, (e₁ ⟨x.1, x.2, hx⟩).2.1⟩,
     fun y ↦ if hy : y.1 ∈ B₂ then ⟨(e₀.symm ⟨y.1, hy⟩).1, hsub₁ (e₀.symm ⟨y.1, hy⟩).2⟩
      else ⟨(e₁.symm ⟨y.1, y.2, hy⟩).1, (e₁.symm ⟨y.1, y.2, hy⟩).2.1⟩,
     fun x ↦ by
       by_cases hx : x.1 ∈ B₁; · simp [hx]
       have hnot : (e₁ ⟨x.1, x.2, hx⟩).1 ∉ B₂ := (e₁ ⟨x.1, x.2, hx⟩).2.2; simp [hx, hnot],
     fun y ↦ by
       by_cases hy : y.1 ∈ B₂; · simp [hy]
       have hnot : (e₁.symm ⟨y.1, y.2, hy⟩).1 ∉ B₁ := (e₁.symm ⟨y.1, y.2, hy⟩).2.2
       simp [hy, hnot]⟩
  let b₁ : AffineBasis C₁ k V := ⟨(↑), hind₁, by rwa [Subtype.range_coe]⟩
  let b₂ : AffineBasis C₂ k V := ⟨(↑), hind₂, by rwa [Subtype.range_coe]⟩
  obtain ⟨f, hf⟩ := exists_affineEquiv_of_affineBasis b₁ (b₂.reindex e.symm)
  refine ⟨f, fun x ↦ ?_⟩
  have hb₁ : ∀ i : C₁, b₁ i = i.1 := fun _ ↦ rfl; have hb₂ : ∀ i : C₂, b₂ i = i.1 := fun _ ↦ rfl
  have hfx := hf ⟨x.1, hsub₁ x.2⟩
  rw [hb₁, AffineBasis.reindex_apply, Equiv.symm_symm, hb₂] at hfx
  exact hfx.trans (by simp [e, x.2])
end ExtendAffineEquiv

section PreserveZeroSumsTheorem
/-- Subsets `S, T ⊆ Fin n → ZMod 2` are affinely equivalent iff some `Set.BijOn g S T` induces a
bijection `Set.image g` from `evenZeroSumSets S` onto `evenZeroSumSets T`. -/
theorem affinelyEquivalent_iff_exists_bijOn_evenZeroSumSets {n : ℕ}
    {S T : Set (Fin n → ZMod 2)} : AffinelyEquivalent (ZMod 2) S T ↔
      ∃ g : (Fin n → ZMod 2) → (Fin n → ZMod 2),
        Set.BijOn g S T ∧ Set.BijOn (Set.image g) (evenZeroSumSets S) (evenZeroSumSets T) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩; refine ⟨f, f.injective.bijOn_image,
      fun X hX ↦ ⟨Set.image_mono hX.1,
        (affineMap_isEvenZeroSumSet_image_iff_of_injective (A := f.toAffineMap) f.injective).mpr
          hX.2⟩,
      fun _ _ _ _ heq ↦ Set.image_injective.mpr f.injective heq, fun Y hY ↦ ?_⟩
    have hpre : f.symm '' Y ⊆ S := by
      rintro _ ⟨y, hy, rfl⟩; rcases hY.1 hy with ⟨x, hxS, rfl⟩; simpa using hxS
    exact ⟨f.symm '' Y, ⟨hpre, (affineMap_isEvenZeroSumSet_image_iff_of_injective
      (A := f.symm.toAffineMap) f.symm.injective).mpr hY.2⟩, Equiv.image_symm_image f.toEquiv Y⟩
  · rintro ⟨g, hg, hgE⟩; obtain ⟨B, hB⟩ := exists_isAffineBasis (ZMod 2) S
    let B' : Set (Fin n → ZMod 2) := g '' B
    have hB'T : B' ⊆ T := (Set.image_mono hB.subset).trans hg.mapsTo.image_subset
    have hgB : Set.BijOn g B B' := hg.injOn.mono hB.subset |>.bijOn_image
    have hB'_ind : AffineIndependent (ZMod 2) ((↑) : B' → (Fin n → ZMod 2)) := by
      rw [affineIndependent_iff_evenZeroSumSets_eq_singleton_empty]
      refine Set.Subset.antisymm (fun Y hY ↦ ?_)
        (Set.singleton_subset_iff.mpr (empty_mem_evenZeroSumSets _))
      obtain ⟨X, hXS, hXY⟩ := hgE.surjOn ⟨hY.1.trans hB'T, hY.2⟩
      have hXB : X ⊆ B := fun x hx ↦ by
        rcases hY.1 (hXY ▸ Set.mem_image_of_mem g hx) with ⟨b, hbB, hgb⟩
        exact hg.injOn (hB.subset hbB) (hXS.1 hx) hgb ▸ hbB
      have hXmem : X ∈ evenZeroSumSets B := ⟨hXB, hXS.2⟩
      rw [affineIndependent_iff_evenZeroSumSets_eq_singleton_empty.mp hB.affineIndependent,
        Set.mem_singleton_iff] at hXmem
      rw [Set.mem_singleton_iff, ← hXY, hXmem, Set.image_empty]
    obtain ⟨f, hfB⟩ :=
      exists_affineEquiv_extend_of_affineIndependent hB.affineIndependent hB'_ind hgB.equiv
    refine affinelyEquivalent_iff_exists_bijOn_extend.mpr ⟨g, hg, f, fun x hxS ↦ ?_⟩
    by_cases hxB : x ∈ B; · exact hfB ⟨x, hxB⟩
    obtain ⟨U, hUB, hUodd, hUsum⟩ := mem_affineSpan_zmod_two_iff.mp
      (hB.affineSpan_eq.symm ▸ mem_affineSpan (ZMod 2) hxS)
    have hxU : x ∉ U := fun hmem ↦ hxB (hUB hmem)
    let X : Finset (Fin n → ZMod 2) := insert x U
    have hXS : (↑X : Set _) ⊆ S :=
      Finset.coe_insert x U ▸ Set.insert_subset hxS (hUB.trans hB.subset)
    have hXcard : Even X.card := Finset.card_insert_of_notMem hxU ▸ hUodd.add_odd odd_one
    have hXsum : ∑ z ∈ X, z = 0 := by rw [Finset.sum_insert hxU, hUsum, zmod_two_add_self]
    have hgX := hgE.mapsTo ⟨hXS, isEvenZeroSumSet_coe_finset_iff.mpr ⟨hXcard, hXsum⟩⟩
    have hgx_notMem : g x ∉ U.image g := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨u, huU, hgu⟩
      exact hxU (hg.injOn (hB.subset (hUB huU)) hxS hgu ▸ huU)
    have hgX_sum : ∑ w ∈ X.image g, w = 0 := by
      have hs := hgX.2.2.2; rwa [← Finset.coe_image, finsum_mem_coe_finset] at hs
    simp only [X, Finset.image_insert] at hgX_sum
    rw [Finset.sum_insert hgx_notMem, Finset.sum_image (fun a ha b hb hab ↦
      hg.injOn (hB.subset (hUB ha)) (hB.subset (hUB hb)) hab)] at hgX_sum
    have hfgU : ∑ u ∈ U, g u = ∑ u ∈ U, f.toAffineMap u :=
      Finset.sum_congr rfl fun u hu ↦ (hfB ⟨u, hUB hu⟩).symm
    rw [zmod_two_add_eq_zero_iff.mp hgX_sum, hfgU,
      ← affineMap_map_odd_sum_zmod_two f.toAffineMap hUodd, hUsum]; rfl
/-- Subtype-equivalence formulation of `affinelyEquivalent_iff_exists_bijOn_evenZeroSumSets`:
`S` and `T` are affinely equivalent iff some `g : S ≃ T` induces a bijection from
`evenZeroSumSets S` onto `evenZeroSumSets T`. -/
theorem affinelyEquivalent_iff_exists_equiv_evenZeroSumSets {n : ℕ}
    {S T : Set (Fin n → ZMod 2)} : AffinelyEquivalent (ZMod 2) S T ↔ ∃ g : S ≃ T,
      Set.BijOn (fun X : Set (Fin n → ZMod 2) ↦ Subtype.val '' (g '' (Subtype.val ⁻¹' X)))
        (evenZeroSumSets S) (evenZeroSumSets T) := by
  classical
  have himg_eq : ∀ (e : S ≃ T) (g : (Fin n → ZMod 2) → (Fin n → ZMod 2)),
      (∀ x : S, g x = e x) → ∀ {X}, X ⊆ S →
        Subtype.val '' (e '' (Subtype.val ⁻¹' X)) = g '' X := by
    intro e g hge X hXS; ext y; refine ⟨fun hy ↦ ?_, fun ⟨x, hxX, hgx⟩ ↦ ?_⟩
    · obtain ⟨y', ⟨x, hxX, rfl⟩, rfl⟩ := hy; exact ⟨x.1, hxX, hge x⟩
    · refine ⟨e ⟨x, hXS hxX⟩, ?_, (hge ⟨x, hXS hxX⟩).symm.trans hgx⟩
      exact ⟨⟨x, hXS hxX⟩, hxX, rfl⟩
  rw [affinelyEquivalent_iff_exists_bijOn_evenZeroSumSets]
  refine ⟨fun ⟨g, hg, hgE⟩ ↦ ⟨hg.equiv,
    hgE.congr fun X hX ↦ (himg_eq hg.equiv g (fun _ ↦ rfl) hX.1).symm⟩, fun ⟨e, heE⟩ ↦ ?_⟩
  let g : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
    fun x ↦ if hx : x ∈ S then (e ⟨x, hx⟩ : Fin n → ZMod 2) else 0
  have hge : ∀ x : S, g x = e x := fun x ↦ by simp [g, x.2]
  have hg : Set.BijOn g S T :=
    ⟨fun x hx ↦ hge ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2,
      fun x₁ hx₁ x₂ hx₂ heq ↦ congr_arg Subtype.val <| e.injective <| Subtype.ext <|
        (hge ⟨x₁, hx₁⟩).symm.trans (heq.trans (hge ⟨x₂, hx₂⟩)),
      fun y hy ↦ ⟨(e.symm ⟨y, hy⟩ : _), (e.symm ⟨y, hy⟩).2,
        (hge _).trans (congr_arg Subtype.val (Equiv.apply_symm_apply e ⟨y, hy⟩))⟩⟩
  exact ⟨g, hg, heE.congr fun X hX ↦ himg_eq e g hge hX.1⟩
end PreserveZeroSumsTheorem
end Papers.arxiv_2509_00556

end
