module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Christopher Jefferson,
   Struan McCartney, "Digraph-defined external difference families and new circular external
   difference families", arXiv:2504.20959, https://arxiv.org/abs/2504.20959v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2504_20959.Defs

import Mathlib.Algebra.Order.Ring.Abs

/-!
# Inequivalent Circular External Difference Families in Cyclic Groups

This module formalizes Section 5.1.2 of Huczynska, Jefferson, and McCartney (`arXiv:2504.20959`),
establishing the equivalence relation on circular external difference families (CEDFs), internal
difference multiplicity bounds for intervals and affine images in cyclic groups, and an explicit
infinite family of `(4l^2 + 1, 4, l, 1)`-CEDFs in `ZMod (4 * l ^ 2 + 1)` yielding non-equivalent
CEDFs with identical parameters whenever `l` is composite, under standard Lean axioms.

## Main declarations

- CEDF equivalence and multiplicity invariance: `AreEquivalentCEDF`, `AreEquivalentZModCEDF`,
  `areEquivalentCEDF_zmod_iff`, `equivalence_areEquivalentCEDF`, `AreEquivalentCEDF.isCEDF_iff`,
  `exists_count_addInternalDiffMultiset_map_affine_iff`,
  `forall_count_addInternalDiffMultiset_map_affine_le_iff`.
- Internal difference multiplicities in cyclic groups: `count_addDiffMultiset_zmodInterval_zero`,
  `count_addDiffMultiset_zmodInterval_le`, `count_addInternalDiffMultiset_zmodInterval_one`,
  `count_addInternalDiffMultiset_zmodInterval_neg_one`,
  `count_addInternalDiffMultiset_zmodInterval_le`, `addInternalDiffMultiset_image_add`,
  `addDiffMultiset_image_add_self`, `not_addInternalDiffMultiset_image_mul_zmod4`,
  `not_addDiffMultiset_image_mul_zmod4`, `addInternalDiffMultiset_image_mul_of_injOn`,
  `addDiffMultiset_image_mul_of_injOn`, `addInternalDiffMultiset_image_mul_of_isUnit`,
  `addDiffMultiset_image_mul_of_isUnit`, `forall_addDiffMultiset_image_mul_eq_iff_isUnit`,
  `addDiffMultiset_image_add_left`.
- Four-block `(4l^2 + 1, 4, l, 1)`-CEDF construction and inequivalence: `fourBlockCEDF`,
  `isCEDF_fourBlockCEDF`, `not_areEquivalentCEDF_fourBlockCEDF`,
  `not_areEquivalentZModCEDF_fourBlockCEDF`, `exists_nonEquivalent_fourBlockCEDF_of_composite`,
  `fourBlockCEDF_four_one_eq`, `fourBlockCEDF_four_two_eq`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex` (Section 5.1.2, lines 509–611):
  - Equivalence definition (lines 513–515): `AreEquivalentCEDF`, `AreEquivalentZModCEDF`,
    `areEquivalentCEDF_zmod_iff`.
  - `\label{lem:intdiffs}` (lines 521–533): interval multiplicity bounds and translation/scaling
    identities for `addDiffMultiset` and `addInternalDiffMultiset`.
  - `\label{thm:m=4}` (lines 536–605): `fourBlockCEDF`, `isCEDF_fourBlockCEDF`,
    `not_areEquivalentCEDF_fourBlockCEDF`, `exists_nonEquivalent_fourBlockCEDF_of_composite`.
  - `ZMod 65` example (lines 608–610): `fourBlockCEDF_four_one_eq`, `fourBlockCEDF_four_two_eq`,
    `not_areEquivalentCEDF_fourBlockCEDF_four`.

## Formalization Notes

- In `\label{lem:intdiffs}`(iii)(2) (line 529 of `arXiv:2504.20959`), the scaling identities
  `\Delta(\alpha A) = \alpha(\Delta(A))` and `\Delta(\alpha A, \alpha A) = \alpha(\Delta(A, A))`
  are stated for an arbitrary subset `A` of `\mathbb{Z}_n` and an arbitrary element
  `\alpha \in \mathbb{Z}_n`. Because `\alpha A = \{\alpha a : a \in A\}` is a subset (not a
  multiset), multiplication by a non-injective scalar collapses distinct elements of `A` and
  reduces the cardinality of `\Delta(\alpha A)` and `\Delta(\alpha A, \alpha A)`. For example, in
  `ZMod 4` with `A = {0, 2}` and `\alpha = 2`, `\alpha A = {0}` has empty internal difference
  multiset whereas `\alpha(\Delta(A)) = {0, 0}` (`not_addInternalDiffMultiset_image_mul_zmod4`,
  `not_addDiffMultiset_image_mul_zmod4`). The sharp repaired statements hold whenever
  `Set.InjOn (\alpha * ·) A` (`addInternalDiffMultiset_image_mul_of_injOn`,
  `addDiffMultiset_image_mul_of_injOn`), and hold universally over all `A ⊆ ZMod n` (`0 < n`) if
  and only if `IsUnit \alpha` (`forall_addDiffMultiset_image_mul_eq_iff_isUnit`). Notice that in the
  proof of `\label{thm:m=4}`(ii) (line 598), scalar multiplication is applied to `\alpha = l` on
  `[0, l/d]` inside `ZMod (4l^2 + 1)` where `l * ·` is injective on `[0, l/d]`, so the repaired
  injOn lemma directly covers that step.
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

/-! ### 1. Equivalence of Circular External Difference Families -/

section CEDFEquivalence

/-- Affine embedding `x ↦ σ x + β` associated to an additive automorphism `σ : G ≃+ G` and
translation `β : G`. -/
def affineAddEmbedding {G : Type*} [AddCommGroup G] (σ : G ≃+ G) (β : G) : G ↪ G :=
  σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩

@[simp] lemma affineAddEmbedding_apply {G : Type*} [AddCommGroup G] (σ : G ≃+ G) (β x : G) :
    affineAddEmbedding σ β x = σ x + β := rfl

/-- Two `m`-tuples of subsets `A, B : Fin m → Finset G` in an abelian group `G` are CEDF-equivalent
if there exist an additive automorphism `σ : G ≃+ G`, a translation `β : G`, and a cyclic index
shift `s : Fin m` such that `B (finShift s.val i) = {σ x + β | x ∈ A i}` for all `i : Fin m`. -/
def AreEquivalentCEDF {G : Type*} [AddCommGroup G] {m : ℕ} (A B : Fin m → Finset G) : Prop :=
  ∃ (σ : G ≃+ G) (β : G) (s : Fin m),
    ∀ i : Fin m, B (finShift s.val i) =
      (A i).map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩)

lemma areEquivalentCEDF_def {G : Type*} [AddCommGroup G] {m : ℕ} (A B : Fin m → Finset G) :
    AreEquivalentCEDF A B = (∃ (σ : G ≃+ G) (β : G) (s : Fin m),
      ∀ i : Fin m, B (finShift s.val i) =
        (A i).map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩)) := rfl

@[simp, grind =] lemma areEquivalentCEDF_iff {G : Type*} [AddCommGroup G] {m : ℕ}
    {A B : Fin m → Finset G} :
    AreEquivalentCEDF A B ↔ ∃ (σ : G ≃+ G) (β : G) (s : Fin m),
      ∀ i : Fin m, B (finShift s.val i) =
        (A i).map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩) := Iff.rfl

/-- Characterization of `AreEquivalentCEDF` via `Finset.image` when `G` has decidable equality. -/
theorem areEquivalentCEDF_iff_image {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    {A B : Fin m → Finset G} :
    AreEquivalentCEDF A B ↔ ∃ (σ : G ≃+ G) (β : G) (s : Fin m),
      ∀ i : Fin m, B (finShift s.val i) = (A i).image fun x ↦ σ x + β := by
  rw [areEquivalentCEDF_iff]
  refine exists_congr fun σ ↦ exists_congr fun β ↦ exists_congr fun s ↦ forall_congr' fun i ↦ ?_
  rw [Finset.map_eq_image]
  rfl

/-- Cyclic-group specialization of CEDF equivalence in `ZMod n`: `A` and `B` are equivalent if
there exist a unit `α : (ZMod n)ˣ`, an element `β : ZMod n`, and a cyclic shift `s : Fin m` such
that `B (finShift s.val i) = {α * x + β | x ∈ A i}` for all `i : Fin m`. -/
def AreEquivalentZModCEDF {n m : ℕ} (A B : Fin m → Finset (ZMod n)) : Prop :=
  ∃ (α : (ZMod n)ˣ) (β : ZMod n) (s : Fin m),
    ∀ i : Fin m, B (finShift s.val i) = (A i).image fun x ↦ (α : ZMod n) * x + β

lemma areEquivalentZModCEDF_def {n m : ℕ} (A B : Fin m → Finset (ZMod n)) :
    AreEquivalentZModCEDF A B = (∃ (α : (ZMod n)ˣ) (β : ZMod n) (s : Fin m),
      ∀ i : Fin m, B (finShift s.val i) = (A i).image fun x ↦ (α : ZMod n) * x + β) := rfl

@[simp, grind =] lemma areEquivalentZModCEDF_iff {n m : ℕ} {A B : Fin m → Finset (ZMod n)} :
    AreEquivalentZModCEDF A B ↔ ∃ (α : (ZMod n)ˣ) (β : ZMod n) (s : Fin m),
      ∀ i : Fin m, B (finShift s.val i) = (A i).image fun x ↦ (α : ZMod n) * x + β := Iff.rfl

private lemma zmod_intCast_surjective (n : ℕ) : Function.Surjective (Int.cast : ℤ → ZMod n) := by
  cases n with
  | zero => exact fun x ↦ ⟨x, rfl⟩
  | succ k => exact fun x ↦ ⟨x.val, by simp⟩

private lemma zmod_addEquiv_apply {n : ℕ} (σ : ZMod n ≃+ ZMod n) (x : ZMod n) :
    σ x = σ 1 * x := by
  rcases zmod_intCast_surjective n x with ⟨z, rfl⟩
  have hz : (z : ZMod n) = z • (1 : ZMod n) := by simp
  conv_lhs => rw [hz]
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

/-- Additive group automorphism of `ZMod n` given by left multiplication by a unit `α : (ZMod n)ˣ`.
-/
def zmodUnitMulAddEquiv {n : ℕ} (α : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun x := (α : ZMod n) * x
  invFun x := (↑α⁻¹ : ZMod n) * x
  left_inv x := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := mul_add (α : ZMod n) x y

@[simp] lemma zmodUnitMulAddEquiv_apply {n : ℕ} (α : (ZMod n)ˣ) (x : ZMod n) :
    zmodUnitMulAddEquiv α x = (α : ZMod n) * x := rfl

/-- In `ZMod n`, general abelian-group CEDF equivalence coincides with unit-scaling plus
translation equivalence `AreEquivalentZModCEDF`. -/
theorem areEquivalentCEDF_zmod_iff {n m : ℕ} {A B : Fin m → Finset (ZMod n)} :
    AreEquivalentCEDF A B ↔ AreEquivalentZModCEDF A B := by
  rw [areEquivalentCEDF_iff_image, areEquivalentZModCEDF_iff]
  constructor
  · rintro ⟨σ, β, s, hB⟩
    have hmul : σ.symm 1 * σ 1 = 1 := by
      calc
        σ.symm 1 * σ 1 = σ.symm (σ 1) := (zmod_addEquiv_apply σ.symm (σ 1)).symm
        _ = 1 := σ.symm_apply_apply 1
    let α : (ZMod n)ˣ := ⟨σ 1, σ.symm 1, mul_comm (σ.symm 1) (σ 1) ▸ hmul, hmul⟩
    refine ⟨α, β, s, fun i ↦ ?_⟩
    rw [hB i]
    exact Finset.image_congr fun x _ ↦ congrArg (· + β) (zmod_addEquiv_apply σ x)
  · rintro ⟨α, β, s, hB⟩
    exact ⟨zmodUnitMulAddEquiv α, β, s, hB⟩

/-- `AreEquivalentCEDF` is an equivalence relation on `Fin m → Finset G` whenever `0 < m`. -/
theorem equivalence_areEquivalentCEDF {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 0 < m) :
    Equivalence (@AreEquivalentCEDF G _ m) where
  refl A := ⟨AddEquiv.refl G, 0, ⟨0, hm⟩, fun i ↦ by rw [finShift_zero]; ext x; simp⟩
  symm := by
    rintro A B ⟨σ, β, s, hB⟩
    let s' : Fin m := ⟨(m - s.val) % m, Nat.mod_lt _ hm⟩
    have hs' : ∀ j : Fin m, finShift s.val (finShift s'.val j) = j := fun j ↦ by
      rw [finShift_add]
      have hmod : (s'.val + s.val) % m = 0 := by
        dsimp [s']; by_cases hs0 : s.val = 0
        · simp [hs0]
        · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero hs0)),
            Nat.sub_add_cancel (le_of_lt s.isLt), Nat.mod_self]
      rw [← finShift_mod, hmod, finShift_zero]
    refine ⟨σ.symm, -σ.symm β, s', fun j ↦ ?_⟩
    have hj := hB (finShift s'.val j); rw [hs' j] at hj; rw [hj, Finset.map_map]
    have hcomp : ((σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩).trans
        (σ.symm.toEmbedding.trans ⟨(· + -σ.symm β), add_left_injective (-σ.symm β)⟩)) =
        Function.Embedding.refl G := by
      ext y; change σ.symm (σ y + β) + -σ.symm β = y
      rw [map_add, σ.symm_apply_apply, add_neg_cancel_right]
    rw [hcomp, Finset.map_refl]
  trans := by
    rintro A B C ⟨σ₁, β₁, s₁, hAB⟩ ⟨σ₂, β₂, s₂, hBC⟩
    let s : Fin m := ⟨(s₁.val + s₂.val) % m, Nat.mod_lt _ hm⟩
    refine ⟨σ₁.trans σ₂, σ₂ β₁ + β₂, s, fun i ↦ ?_⟩
    have hs_eq : finShift s.val i = finShift s₂.val (finShift s₁.val i) := by
      dsimp [s]; rw [finShift_mod, finShift_add]
    rw [hs_eq, hBC (finShift s₁.val i), hAB i, Finset.map_map]
    congr 1; ext x; change σ₂ (σ₁ x + β₁) + β₂ = σ₂ (σ₁ x) + (σ₂ β₁ + β₂)
    rw [map_add, add_assoc]

/-- `AreEquivalentZModCEDF` is an equivalence relation on `Fin m → Finset (ZMod n)` for `0 < m`. -/
theorem equivalence_areEquivalentZModCEDF {n m : ℕ} (hm : 0 < m) :
    Equivalence (@AreEquivalentZModCEDF n m) where
  refl A := areEquivalentCEDF_zmod_iff.mp ((equivalence_areEquivalentCEDF hm).refl A)
  symm h := areEquivalentCEDF_zmod_iff.mp ((equivalence_areEquivalentCEDF hm).symm
    (areEquivalentCEDF_zmod_iff.mpr h))
  trans h₁ h₂ := areEquivalentCEDF_zmod_iff.mp ((equivalence_areEquivalentCEDF hm).trans
    (areEquivalentCEDF_zmod_iff.mpr h₁) (areEquivalentCEDF_zmod_iff.mpr h₂))

/-- Affine map `(x ↦ σ x + β)` transports `addDiffMultiset` via `σ` (cancelling the translation
`β`). -/
theorem addDiffMultiset_map_affine {G : Type*} [AddCommGroup G] (σ : G ≃+ G) (β : G)
    (A B : Finset G) :
    addDiffMultiset (A.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩))
      (B.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩)) =
      (addDiffMultiset A B).map σ := by
  classical
  have hmap : ∀ S : Finset G,
      S.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩) =
        (S.map σ.toEmbedding).image (· + β) := fun S ↦ by
    rw [← Finset.map_map, Finset.map_eq_image]; rfl
  rw [hmap A, hmap B, addDiffMultiset_image_add_right, addDiffMultiset_map_addEquiv]

/-- Affine map `(x ↦ σ x + β)` transports `addInternalDiffMultiset` via `σ`. -/
theorem addInternalDiffMultiset_map_affine {G : Type*} [AddCommGroup G] (σ : G ≃+ G) (β : G)
    (A : Finset G) :
    addInternalDiffMultiset (A.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩)) =
      (addInternalDiffMultiset A).map σ := by
  classical
  have hmap : A.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩) =
      (A.map σ.toEmbedding).image (· + β) := by rw [← Finset.map_map, Finset.map_eq_image]; rfl
  rw [hmap, addInternalDiffMultiset_image_add_right, addInternalDiffMultiset_map_addEquiv]

private lemma multiset_map_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma isCEDF_of_areEquivalentCEDF {G : Type*} [AddCommGroup G] [Fintype G]
    {n m l lam c : ℕ} {X Y : Fin m → Finset G} (heq : AreEquivalentCEDF X Y)
    (hX : IsCEDF n m l lam c X) : IsCEDF n m l lam c Y := by
  rcases heq with ⟨σ, β, s, hY⟩
  rw [isCEDF_iff] at hX ⊢
  rcases hX with ⟨hm, hc₁, hc₂, hn, hl, hdisj, hsum⟩
  refine ⟨hm, hc₁, hc₂, hn, ?_, ?_, ?_⟩
  · intro j; rcases (finShiftEquiv s.val).surjective j with ⟨i, rfl⟩
    rw [finShiftEquiv_apply, hY i, Finset.card_map, hl i]
  · intro j₁ j₂ hjne
    rcases (finShiftEquiv s.val).surjective j₁ with ⟨i₁, rfl⟩
    rcases (finShiftEquiv s.val).surjective j₂ with ⟨i₂, rfl⟩
    rw [finShiftEquiv_apply, finShiftEquiv_apply, hY i₁, hY i₂, Finset.disjoint_map]
    exact hdisj fun h ↦ hjne (congrArg _ h)
  · rw [← Equiv.sum_comp (finShiftEquiv s.val)
      (fun j : Fin m ↦ addDiffMultiset (Y (finShift c j)) (Y j))]
    have hterm : ∀ i : Fin m,
        addDiffMultiset (Y (finShift c (finShiftEquiv s.val i))) (Y (finShiftEquiv s.val i)) =
          (addDiffMultiset (X (finShift c i)) (X i)).map σ := fun i ↦ by
      have hcomm : finShift c (finShift s.val i) = finShift s.val (finShift c i) := by
        rw [finShift_add, finShift_add, Nat.add_comm]
      rw [finShiftEquiv_apply, hcomm, hY (finShift c i), hY i, addDiffMultiset_map_affine]
    simp_rw [hterm, ← multiset_map_sum]
    rw [hsum, Multiset.map_nsmul, nonZeroMultiset_map_addEquiv]

/-- CEDF equivalence preserves the `IsCEDF` property with identical parameters `(n, m, l, lam, c)`.
-/
theorem AreEquivalentCEDF.isCEDF_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {n m l lam c : ℕ} {A B : Fin m → Finset G} (heq : AreEquivalentCEDF A B) :
    IsCEDF n m l lam c A ↔ IsCEDF n m l lam c B := by
  refine ⟨isCEDF_of_areEquivalentCEDF heq, fun hB ↦ ?_⟩
  have hm_pos : 0 < m := by have := (Papers.arxiv_2504_20959.isCEDF_iff.mp hB).1; omega
  exact isCEDF_of_areEquivalentCEDF ((equivalence_areEquivalentCEDF hm_pos).symm heq) hB

/-- Multiplicity attainment in `addInternalDiffMultiset` is invariant under affine maps
`x ↦ σ x + β`. -/
theorem exists_count_addInternalDiffMultiset_map_affine_iff
    {G : Type*} [AddCommGroup G] [DecidableEq G] (σ : G ≃+ G) (β : G) (A : Finset G) (r : ℕ) :
    (∃ g : G, (addInternalDiffMultiset
        (A.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩))).count g = r) ↔
      (∃ g : G, (addInternalDiffMultiset A).count g = r) := by
  rw [addInternalDiffMultiset_map_affine]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨σ.symm g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨σ g, ?_⟩⟩
  · conv_lhs at hg => rw [← σ.apply_symm_apply g]
    rwa [Multiset.count_map_eq_count' σ _ σ.injective] at hg
  · rwa [Multiset.count_map_eq_count' σ _ σ.injective]

/-- Upper bounds on multiplicities in `addInternalDiffMultiset` are invariant under affine maps
`x ↦ σ x + β`. -/
theorem forall_count_addInternalDiffMultiset_map_affine_le_iff
    {G : Type*} [AddCommGroup G] [DecidableEq G] (σ : G ≃+ G) (β : G) (A : Finset G) (r : ℕ) :
    (∀ g : G, (addInternalDiffMultiset
        (A.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩))).count g ≤ r) ↔
      (∀ g : G, (addInternalDiffMultiset A).count g ≤ r) := by
  rw [addInternalDiffMultiset_map_affine]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · have hg := h (σ g); rwa [Multiset.count_map_eq_count' σ _ σ.injective] at hg
  · conv_lhs => rw [← σ.apply_symm_apply g]
    rw [Multiset.count_map_eq_count' σ _ σ.injective]; exact h (σ.symm g)

end CEDFEquivalence

/-! ### 2. Internal Difference Multiplicities in Cyclic Groups -/

section InternalDiffMultiplicity

/-- In `ZMod n` with `2 * k < n`, the self-difference multiset of `[0, k]` attains multiplicity
`k + 1` at `0`. -/
theorem count_addDiffMultiset_zmodInterval_zero {n k : ℕ} [NeZero n] (hk : 2 * k < n) :
    (addDiffMultiset (zmodInterval (0 : ZMod n) k) (zmodInterval (0 : ZMod n) k)).count 0 =
      k + 1 := by
  rw [count_addDiffMultiset, Finset.addDiffCount_self_zero, card_zmodInterval, sub_zero,
    ZMod.val_natCast_of_lt (by omega)]

/-- In `ZMod n` with `2 * k < n`, every element `g : ZMod n` has multiplicity at most `k + 1` in
`addDiffMultiset (zmodInterval 0 k) (zmodInterval 0 k)`. -/
theorem count_addDiffMultiset_zmodInterval_le {n k : ℕ} [NeZero n] (hk : 2 * k < n) (g : ZMod n) :
    (addDiffMultiset (zmodInterval (0 : ZMod n) k) (zmodInterval (0 : ZMod n) k)).count g ≤
      k + 1 := by
  rw [count_addDiffMultiset, Finset.addDiffCount_def]
  let I := zmodInterval (0 : ZMod n) k
  calc
    #((I ×ˢ I).filter fun p ↦ p.1 + -p.2 = g)
        ≤ #(I.image fun x ↦ (x, x - g)) := Finset.card_le_card fun ⟨x, y⟩ hp ↦ by
          rw [Finset.mem_filter, Finset.mem_product] at hp
          dsimp only at hp
          exact Finset.mem_image.mpr ⟨x, hp.1.1, Prod.ext rfl (by rw [← hp.2]; abel_nf)⟩
    _ ≤ #I := Finset.card_image_le
    _ = k + 1 := by rw [card_zmodInterval, sub_zero, ZMod.val_natCast_of_lt (by omega)]

private lemma addDiffCount_zmodInterval_natCast {n k d : ℕ} [NeZero n] (hk : 2 * k < n)
    (hd_pos : 1 ≤ d) (hd_le : d ≤ k) :
    Finset.addDiffCount (zmodInterval (0 : ZMod n) k) (zmodInterval (0 : ZMod n) k) (d : ZMod n) =
      k + 1 - d := by
  have hI : zmodInterval (0 : ZMod n) (k : ZMod n) = (Finset.Icc 0 k).image Nat.cast := by
    simpa using zmodInterval_natCast_eq_image_Icc (Nat.zero_le k) (by omega)
  rw [Finset.addDiffCount_def]
  have hbij : #(((zmodInterval (0 : ZMod n) k ×ˢ zmodInterval (0 : ZMod n) k).filter
      fun p ↦ p.1 + -p.2 = (d : ZMod n))) = #(Finset.Icc 0 (k - d)) := by
    refine Finset.card_bij (fun p _ ↦ p.2.val) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, hI, Finset.mem_image, Finset.mem_image] at hp
      rcases hp with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, heq⟩
      rw [Finset.mem_Icc] at ha hb
      have ha_eq : (a : ZMod n) = ((b + d : ℕ) : ZMod n) := by
        push_cast; linear_combination heq
      have hval := congrArg ZMod.val ha_eq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      rw [ZMod.val_natCast_of_lt (by omega), Finset.mem_Icc]; omega
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hval
      rw [Finset.mem_filter] at hp₁ hp₂
      have hy : y₁ = y₂ := by rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, hval]
      subst hy; exact Prod.ext (by linear_combination hp₁.2 - hp₂.2) rfl
    · intro b hb; rw [Finset.mem_Icc] at hb
      refine ⟨(((b + d : ℕ) : ZMod n), (b : ZMod n)), ?_, ZMod.val_natCast_of_lt (by omega)⟩
      rw [Finset.mem_filter, Finset.mem_product, hI]
      exact ⟨⟨Finset.mem_image.mpr ⟨b + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
        Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩, by push_cast; abel⟩
  rw [hbij, Nat.card_Icc]; omega

/-- In `ZMod n` with `2 * k < n`, the internal difference multiset of `[0, k]` attains multiplicity
`k` at `1`. -/
theorem count_addInternalDiffMultiset_zmodInterval_one {n k : ℕ} [NeZero n] (hk : 2 * k < n) :
    (addInternalDiffMultiset (zmodInterval (0 : ZMod n) k)).count 1 = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [zmodInterval_self, addInternalDiffMultiset_def]
  · rw [count_addInternalDiffMultiset]
    split_ifs with h10
    · have hv := congrArg ZMod.val h10
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
    · simpa using addDiffCount_zmodInterval_natCast hk (le_rfl : 1 ≤ 1) hk_pos

/-- In `ZMod n` with `2 * k < n`, the internal difference multiset of `[0, k]` attains multiplicity
`k` at `-1`. -/
theorem count_addInternalDiffMultiset_zmodInterval_neg_one {n k : ℕ} [NeZero n] (hk : 2 * k < n) :
    (addInternalDiffMultiset (zmodInterval (0 : ZMod n) k)).count (-1) = k := by
  conv_lhs => rw [← addInternalDiffMultiset_map_neg]
  rw [Multiset.count_map_eq_count' (- ·) _ neg_injective]
  exact count_addInternalDiffMultiset_zmodInterval_one hk

/-- In `ZMod n` with `2 * k < n`, every element `g : ZMod n` has multiplicity at most `k` in
`addInternalDiffMultiset (zmodInterval 0 k)`. -/
theorem count_addInternalDiffMultiset_zmodInterval_le {n k : ℕ} [NeZero n] (hk : 2 * k < n)
    (g : ZMod n) :
    (addInternalDiffMultiset (zmodInterval (0 : ZMod n) k)).count g ≤ k := by
  rw [count_addInternalDiffMultiset]
  split_ifs with hg
  · exact Nat.zero_le k
  · rw [Finset.addDiffCount_def]
    let I := zmodInterval (0 : ZMod n) k
    have hI : I = (Finset.Icc 0 k).image Nat.cast := by
      simpa using zmodInterval_natCast_eq_image_Icc (Nat.zero_le k) (by omega)
    by_cases hmem : ∃ p ∈ (I ×ˢ I).filter (fun p ↦ p.1 + -p.2 = g), True
    · rcases hmem with ⟨⟨x₀, y₀⟩, hp₀, _⟩
      rw [Finset.mem_filter, Finset.mem_product, hI, Finset.mem_image, Finset.mem_image] at hp₀
      rcases hp₀ with ⟨⟨⟨a₀, ha₀, rfl⟩, ⟨b₀, hb₀, rfl⟩⟩, hg_eq⟩
      rw [Finset.mem_Icc] at ha₀ hb₀
      rcases lt_trichotomy a₀ b₀ with hlt | rfl | hgt
      · have hg_neg : g = -(((b₀ - a₀ : ℕ) : ZMod n)) := by
          rw [← hg_eq, Nat.cast_sub (le_of_lt hlt)]; abel
        rw [← Finset.addDiffCount_def, hg_neg, Finset.addDiffCount_neg,
          addDiffCount_zmodInterval_natCast hk (by omega) (by omega)]; omega
      · exact absurd (by rw [← hg_eq]; abel) hg
      · have hg_pos : g = ((a₀ - b₀ : ℕ) : ZMod n) := by
          rw [← hg_eq, Nat.cast_sub (le_of_lt hgt), sub_eq_add_neg]
        rw [← Finset.addDiffCount_def, hg_pos,
          addDiffCount_zmodInterval_natCast hk (by omega) (by omega)]; omega
    · rw [Finset.filter_eq_empty_iff.mpr (fun p hp hp' ↦ hmem ⟨p, Finset.mem_filter.mpr ⟨hp, hp'⟩,
        trivial⟩), Finset.card_empty]
      exact Nat.zero_le k

/-- Translation invariance of `addInternalDiffMultiset` in an additive commutative group. -/
theorem addInternalDiffMultiset_image_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (α : G) :
    addInternalDiffMultiset (A.image (· + α)) = addInternalDiffMultiset A :=
  addInternalDiffMultiset_image_add_right A α

/-- Simultaneous translation invariance of `addDiffMultiset` in an additive commutative group. -/
theorem addDiffMultiset_image_add_self {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (α : G) :
    addDiffMultiset (A.image (· + α)) (A.image (· + α)) = addDiffMultiset A A :=
  addDiffMultiset_image_add_right A A α

/-- Counterexample in `ZMod 4` (`A = {0, 2}`, `α = 2`): scaling `A` as a subset by a non-injective
scalar `α` collapses `α A` to `{0}`, so `addInternalDiffMultiset (A.image (α * ·))` (`= 0`) does
not equal `(addInternalDiffMultiset A).map (α * ·)` (`= {0, 0}`). -/
theorem not_addInternalDiffMultiset_image_mul_zmod4 :
    let A : Finset (ZMod 4) := {0, 2}
    let α : ZMod 4 := 2
    addInternalDiffMultiset (A.image (α * ·)) ≠ (addInternalDiffMultiset A).map (α * ·) := by
  dsimp only; intro h
  have hc := congrArg (fun M : Multiset (ZMod 4) ↦ M.count 0) h
  have hlhs : (addInternalDiffMultiset (({0, 2} : Finset (ZMod 4)).image ((2 : ZMod 4) * ·))).count
      0 = 0 := by simp [count_addInternalDiffMultiset]
  have hrhs : ((addInternalDiffMultiset ({0, 2} : Finset (ZMod 4))).map
      ((2 : ZMod 4) * ·)).count 0 = 2 := by rw [addInternalDiffMultiset_def]; decide
  omega

/-- Counterexample in `ZMod 4` (`A = {0, 2}`, `α = 2`) for self-difference multisets:
`addDiffMultiset (A.image (α * ·)) (A.image (α * ·))` has cardinality `1` whereas
`(addDiffMultiset A A).map (α * ·)` has cardinality `4`. -/
theorem not_addDiffMultiset_image_mul_zmod4 :
    let A : Finset (ZMod 4) := {0, 2}
    let α : ZMod 4 := 2
    addDiffMultiset (A.image (α * ·)) (A.image (α * ·)) ≠
      (addDiffMultiset A A).map (α * ·) := by
  dsimp only; intro h
  have hc := congrArg Multiset.card h
  rw [card_addDiffMultiset, Multiset.card_map, card_addDiffMultiset] at hc
  have hcardA : #({0, 2} : Finset (ZMod 4)) = 2 := by decide
  have hcardIm : #(Finset.image ((2 : ZMod 4) * ·) ({0, 2} : Finset (ZMod 4))) = 1 := by decide
  rw [hcardA, hcardIm] at hc; omega

private lemma multiset_map_product {α₁ α₂ β₁ β₂ : Type*} (f : α₁ → β₁) (g : α₂ → β₂)
    (M : Multiset α₁) (N : Multiset α₂) :
    (M.map f) ×ˢ (N.map g) = (M ×ˢ N).map (Prod.map f g) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product, Multiset.map_add, ih,
      Multiset.map_map, Multiset.map_map]; rfl

/-- Sharp repaired scaling identity for `addDiffMultiset` on two subsets when `(α * ·)` is
injective on each subset. -/
theorem addDiffMultiset_image_mul_of_injOn_pair {R : Type*} [CommRing R] [DecidableEq R]
    {A B : Finset R} {α : R} (hA : Set.InjOn (α * ·) (A : Set R))
    (hB : Set.InjOn (α * ·) (B : Set R)) :
    addDiffMultiset (A.image (α * ·)) (B.image (α * ·)) =
      (addDiffMultiset A B).map (α * ·) := by
  rw [addDiffMultiset_def, addDiffMultiset_def, Finset.image_val_of_injOn hA,
    Finset.image_val_of_injOn hB, multiset_map_product, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  dsimp only [Function.comp_apply, Prod.map_apply]; ring

/-- Sharp repaired scaling identity for self-difference multisets in `ZMod n` under
`Set.InjOn (α * ·) A`. -/
theorem addDiffMultiset_image_mul_of_injOn {n : ℕ} {A : Finset (ZMod n)} {α : ZMod n}
    (hA : Set.InjOn (α * ·) (A : Set (ZMod n))) :
    addDiffMultiset (A.image (α * ·)) (A.image (α * ·)) =
      (addDiffMultiset A A).map (α * ·) :=
  addDiffMultiset_image_mul_of_injOn_pair hA hA

/-- Sharp repaired scaling identity for internal difference multisets in `ZMod n` under
`Set.InjOn (α * ·) A`. -/
theorem addInternalDiffMultiset_image_mul_of_injOn {n : ℕ} {A : Finset (ZMod n)} {α : ZMod n}
    (hA : Set.InjOn (α * ·) (A : Set (ZMod n))) :
    addInternalDiffMultiset (A.image (α * ·)) =
      (addInternalDiffMultiset A).map (α * ·) := by
  rw [addInternalDiffMultiset_def, addInternalDiffMultiset_def, Multiset.map_map]
  have hfilt : ((A.image (α * ·) ×ˢ A.image (α * ·)).filter fun p ↦ p.1 ≠ p.2) =
      ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2).image (Prod.map (α * ·) (α * ·)) := by
    ext ⟨x', y'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
      Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hne⟩
      exact ⟨x, y, ⟨⟨hx, hy⟩, fun hxy ↦ hne (congrArg (α * ·) hxy)⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hne⟩, rfl, rfl⟩
      exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, fun heq ↦ hne (hA hx hy heq)⟩
  have hinjP : Set.InjOn (Prod.map (α * ·) (α * ·))
      (((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 : Finset (ZMod n × ZMod n)) :
        Set (ZMod n × ZMod n)) := by
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Prod.ext (hA hp₁.1.1 hp₂.1.1 (Prod.mk.inj heq).1)
      (hA hp₁.1.2 hp₂.1.2 (Prod.mk.inj heq).2)
  rw [hfilt, Finset.image_val_of_injOn hinjP, Multiset.map_map]
  refine Multiset.map_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  dsimp only [Function.comp_apply, Prod.map_apply]; ring

/-- Unit-scaling identity for self-difference multisets in `ZMod n`. -/
theorem addDiffMultiset_image_mul_of_isUnit {n : ℕ} (A : Finset (ZMod n)) {α : ZMod n}
    (hα : IsUnit α) :
    addDiffMultiset (A.image (α * ·)) (A.image (α * ·)) =
      (addDiffMultiset A A).map (α * ·) :=
  addDiffMultiset_image_mul_of_injOn (fun _ _ _ _ h ↦ hα.mul_left_cancel h)

/-- Unit-scaling identity for internal difference multisets in `ZMod n`. -/
theorem addInternalDiffMultiset_image_mul_of_isUnit {n : ℕ} (A : Finset (ZMod n)) {α : ZMod n}
    (hα : IsUnit α) :
    addInternalDiffMultiset (A.image (α * ·)) =
      (addInternalDiffMultiset A).map (α * ·) :=
  addInternalDiffMultiset_image_mul_of_injOn (fun _ _ _ _ h ↦ hα.mul_left_cancel h)

/-- For `0 < n`, the scaling identity `addDiffMultiset (α A) (α A) = α (addDiffMultiset A A)` holds
for all subsets `A ⊆ ZMod n` if and only if `α` is a unit of `ZMod n`. -/
theorem forall_addDiffMultiset_image_mul_eq_iff_isUnit {n : ℕ} (hn : 0 < n) (α : ZMod n) :
    (∀ A : Finset (ZMod n),
      addDiffMultiset (A.image (α * ·)) (A.image (α * ·)) =
        (addDiffMultiset A A).map (α * ·)) ↔ IsUnit α := by
  refine ⟨fun h ↦ ?_, fun hα A ↦ addDiffMultiset_image_mul_of_isUnit A hα⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hinj : Function.Injective (α * · : ZMod n → ZMod n) := fun x y hxy ↦ by
    by_contra hne
    have hc := congrArg Multiset.card (h {x, y})
    rw [card_addDiffMultiset, Multiset.card_map, card_addDiffMultiset, Finset.card_pair hne] at hc
    have him : ({x, y} : Finset (ZMod n)).image (α * ·) = {α * x} := by ext z; simp [hxy]
    rw [him, Finset.card_singleton] at hc; omega
  rcases (Finite.injective_iff_bijective.mp hinj).2 1 with ⟨b, hb⟩
  exact isUnit_iff_exists_inv.mpr ⟨b, hb⟩

/-- Translating the first subset by `α` shifts `addDiffMultiset A A` by `α`. -/
theorem addDiffMultiset_image_add_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (α : G) :
    addDiffMultiset (A.image (· + α)) A = (addDiffMultiset A A).map (· + α) := by
  have h1 : A.image (· + α) = A.image (α + ·) := Finset.image_congr fun x _ ↦ add_comm x α
  have h2 : (· + α : G → G) = (α + ·) := funext fun x ↦ add_comm x α
  rw [h1, h2]
  exact addDiffMultiset_image_add_left_left A A α

end InternalDiffMultiplicity

/-! ### 3. Inequivalent `(4l^2 + 1, 4, l, 1)`-CEDFs in `ZMod (4 * l ^ 2 + 1)` -/

section FourBlockCEDF

/-- Four-block family `(A_0, A_1, A_2, A_3)` in `ZMod (4 * l ^ 2 + 1)` associated to `l` and a
divisor `d` of `l`. -/
def fourBlockCEDF (l d : ℕ) : Fin 4 → Finset (ZMod (4 * l ^ 2 + 1))
  | 0 => (Finset.range l).image fun i : ℕ ↦ (i : ZMod (4 * l ^ 2 + 1))
  | 1 => ((Finset.range d) ×ˢ (Finset.range (l / d))).image fun p : ℕ × ℕ ↦
      ((l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1))
  | 2 => (Finset.range l).image fun i : ℕ ↦ ((l ^ 2 / d + i : ℕ) : ZMod (4 * l ^ 2 + 1))
  | 3 => ((Finset.range d) ×ˢ (Finset.range (l / d))).image fun p : ℕ × ℕ ↦
      ((l ^ 2 * (2 * (p.1 + d) + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1))

@[simp] lemma fourBlockCEDF_zero (l d : ℕ) :
    fourBlockCEDF l d 0 = (Finset.range l).image fun i : ℕ ↦ (i : ZMod (4 * l ^ 2 + 1)) := rfl

@[simp] lemma fourBlockCEDF_one (l d : ℕ) :
    fourBlockCEDF l d 1 = ((Finset.range d) ×ˢ (Finset.range (l / d))).image fun p : ℕ × ℕ ↦
      ((l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1)) := rfl

@[simp] lemma fourBlockCEDF_two (l d : ℕ) :
    fourBlockCEDF l d 2 = (Finset.range l).image fun i : ℕ ↦
      ((l ^ 2 / d + i : ℕ) : ZMod (4 * l ^ 2 + 1)) := rfl

@[simp] lemma fourBlockCEDF_three (l d : ℕ) :
    fourBlockCEDF l d 3 = ((Finset.range d) ×ˢ (Finset.range (l / d))).image fun p : ℕ × ℕ ↦
      ((l ^ 2 * (2 * (p.1 + d) + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1)) := rfl

private lemma sq_mul_div_eq {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) (m : ℕ) :
    l ^ 2 * m / d = l * (l / d) * m := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hl
  have hsq : l ^ 2 * m = d * (l * (l / d) * m) := by
    calc
      l ^ 2 * m = (d * (l / d)) * l * m := by rw [Nat.mul_div_cancel' hd, sq]
      _ = d * (l * (l / d) * m) := by ring
  rw [hsq, Nat.mul_div_right _ hd_pos]

private lemma sq_div_eq {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) : l ^ 2 / d = l * (l / d) := by
  simpa using sq_mul_div_eq hl hd 1

private lemma fourBlockCEDF_two_eq_image_add (l d : ℕ) :
    fourBlockCEDF l d 2 =
      (fourBlockCEDF l d 0).image (· + ((l ^ 2 / d : ℕ) : ZMod (4 * l ^ 2 + 1))) := by
  simp only [fourBlockCEDF_zero, fourBlockCEDF_two, Finset.image_image]
  refine Finset.image_congr fun i _ ↦ ?_
  dsimp only [Function.comp_apply]; push_cast; ring

private lemma fourBlockCEDF_three_eq_image_add {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) :
    fourBlockCEDF l d 3 =
      (fourBlockCEDF l d 1).image (· + ((2 * l ^ 2 : ℕ) : ZMod (4 * l ^ 2 + 1))) := by
  simp only [fourBlockCEDF_one, fourBlockCEDF_three, Finset.image_image]
  refine Finset.image_congr fun ⟨k, i⟩ _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [sq_mul_div_eq hl hd, sq_mul_div_eq hl hd]
  have hl_eq : d * (l / d) = l := Nat.mul_div_cancel' hd
  have hnat : l * (l / d) * (2 * (k + d) + 1) + (i + 1) * l =
      l * (l / d) * (2 * k + 1) + (i + 1) * l + 2 * l ^ 2 := by
    calc
      l * (l / d) * (2 * (k + d) + 1) + (i + 1) * l
          = l * (l / d) * (2 * k + 1) + (i + 1) * l + 2 * l * (d * (l / d)) := by ring
      _ = l * (l / d) * (2 * k + 1) + (i + 1) * l + 2 * l ^ 2 := by rw [hl_eq]; ring
  rw [hnat, Nat.cast_add]

private lemma block_one_nat_bounds {l d k i : ℕ} (hd : d ∣ l) (hk : k < d) (hi : i < l / d) :
    l * (l / d) + l ≤ l * (l / d) * (2 * k + 1) + (i + 1) * l ∧
      l * (l / d) * (2 * k + 1) + (i + 1) * l ≤ 2 * l ^ 2 := by
  set q := l / d
  have hdl : d * q = l := Nat.mul_div_cancel' hd
  refine ⟨?_, ?_⟩
  · have h1 : l * q ≤ l * q * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : l ≤ (i + 1) * l := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · calc
      l * q * (2 * k + 1) + (i + 1) * l
          ≤ l * q * (2 * k + 1) + q * l := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_right l (by omega)) _
      _ = 2 * l * ((k + 1) * q) := by ring
      _ ≤ 2 * l * (d * q) := by
            exact Nat.mul_le_mul_left (2 * l) (Nat.mul_le_mul_right q (by omega))
      _ = 2 * l ^ 2 := by rw [hdl]; ring

private lemma injOn_fourBlockCEDF_one {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) :
    Set.InjOn (fun p : ℕ × ℕ ↦
        ((l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1)))
      ((Finset.range d ×ˢ Finset.range (l / d) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  have : NeZero (4 * l ^ 2 + 1) := ⟨by positivity⟩
  rintro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
  dsimp only at hp₁ hp₂ heq
  rw [sq_mul_div_eq hl hd, sq_mul_div_eq hl hd] at heq
  have hb₁ := (block_one_nat_bounds hd hp₁.1 hp₁.2).2
  have hb₂ := (block_one_nat_bounds hd hp₂.1 hp₂.2).2
  have hnat := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hnat
  set q := l / d
  have hq : q * (2 * k₁ + 1) + i₁ = q * (2 * k₂ + 1) + i₂ := by nlinarith
  have hk_eq : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
    · exfalso; nlinarith [hp₁.2, hp₂.2]
    · exact h
    · exfalso; nlinarith [hp₁.2, hp₂.2]
  subst hk_eq
  exact Prod.ext rfl (by omega)

private lemma card_fourBlockCEDF {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) (r : Fin 4) :
    #(fourBlockCEDF l d r) = l := by
  have : NeZero (4 * l ^ 2 + 1) := ⟨by positivity⟩
  have hdl : d * (l / d) = l := Nat.mul_div_cancel' hd
  have h0 : #(fourBlockCEDF l d 0) = l := by
    rw [fourBlockCEDF_zero, Finset.card_image_of_injOn, Finset.card_range]
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at hv
  have h1 : #(fourBlockCEDF l d 1) = l := by
    rw [fourBlockCEDF_one, Finset.card_image_of_injOn (injOn_fourBlockCEDF_one hl hd),
      Finset.card_product, Finset.card_range, Finset.card_range, hdl]
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact h0
  · exact h1
  · rw [fourBlockCEDF_two_eq_image_add, Finset.card_image_of_injective _ (add_left_injective _), h0]
  · rw [fourBlockCEDF_three_eq_image_add hl hd,
      Finset.card_image_of_injective _ (add_left_injective _), h1]

private lemma val_bounds_fourBlockCEDF {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) :
    (∀ x ∈ fourBlockCEDF l d 0, x.val < l) ∧
    (∀ x ∈ fourBlockCEDF l d 2, l * (l / d) ≤ x.val ∧ x.val < l * (l / d) + l) ∧
    (∀ x ∈ fourBlockCEDF l d 1, l * (l / d) + l ≤ x.val ∧ x.val ≤ 2 * l ^ 2) ∧
    (∀ x ∈ fourBlockCEDF l d 3, 2 * l ^ 2 + l * (l / d) + l ≤ x.val ∧ x.val ≤ 4 * l ^ 2) := by
  have : NeZero (4 * l ^ 2 + 1) := ⟨by positivity⟩
  have hdl : d * (l / d) = l := Nat.mul_div_cancel' hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [ZMod.val_natCast_of_lt (by nlinarith)]
    exact hi
  · intro x hx
    rw [fourBlockCEDF_two, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [sq_div_eq hl hd]
    have hl_sq : l ≤ l ^ 2 := Nat.le_self_pow two_ne_zero l
    have h1 : l * (l / d) ≤ l ^ 2 := by
      calc
        l * (l / d) ≤ l * (d * (l / d)) :=
          Nat.mul_le_mul_left l (Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos hd hl))
        _ = l ^ 2 := by rw [hdl, sq]
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro x hx
    rw [fourBlockCEDF_one, Finset.mem_image] at hx
    rcases hx with ⟨⟨k, i⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    dsimp only at hp ⊢
    rw [sq_mul_div_eq hl hd]
    have hb := block_one_nat_bounds hd hp.1 hp.2
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact hb
  · intro x hx
    rw [fourBlockCEDF_three_eq_image_add hl hd, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [fourBlockCEDF_one, Finset.mem_image] at hy
    rcases hy with ⟨⟨k, i⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    dsimp only at hp ⊢
    rw [sq_mul_div_eq hl hd, ← Nat.cast_add]
    have hb := block_one_nat_bounds hd hp.1 hp.2
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

private lemma pairwise_disjoint_fourBlockCEDF {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) :
    Pairwise fun r₁ r₂ : Fin 4 ↦ Disjoint (fourBlockCEDF l d r₁) (fourBlockCEDF l d r₂) := by
  have hb := val_bounds_fourBlockCEDF hl hd
  have hdl : d * (l / d) = l := Nat.mul_div_cancel' hd
  have hq_pos : 1 ≤ l / d := by nlinarith
  have hl_le : l ≤ l * (l / d) := Nat.le_mul_of_pos_right l hq_pos
  have hl_sq : l ≤ l ^ 2 := Nat.le_self_pow two_ne_zero l
  intro r₁ r₂ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hx₁ hx₂ hne ⊢
  all_goals
    (try have := hb.1 x hx₁); (try have := hb.1 x hx₂)
    (try have := hb.2.1 x hx₁); (try have := hb.2.1 x hx₂)
    (try have := hb.2.2.1 x hx₁); (try have := hb.2.2.1 x hx₂)
    (try have := hb.2.2.2 x hx₁); (try have := hb.2.2.2 x hx₂)
    omega

private lemma exists_nat_sub_odd_block {l d k rem : ℕ} (hl : 0 < l) (hd : d ∣ l) (hk : k < d)
    (hrem : rem < l * (l / d)) :
    ∃ p ∈ Finset.range d ×ˢ Finset.range (l / d), ∃ j ∈ Finset.range l,
      l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l =
        j + ((2 * k + 1) * (l * (l / d)) + rem + 1) := by
  let i := rem / l
  let r' := rem % l
  have hi : i < l / d := Nat.div_lt_of_lt_mul hrem
  have hr' : r' < l := Nat.mod_lt rem hl
  have hdiv : l * i + r' = rem := Nat.div_add_mod rem l
  refine ⟨(k, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hi⟩,
    l - 1 - r', Finset.mem_range.mpr (by omega), ?_⟩
  dsimp only
  rw [sq_mul_div_eq hl hd]
  have h1 : l * (l / d) * (2 * k + 1) = (2 * k + 1) * (l * (l / d)) := mul_comm _ _
  have h2 : (i + 1) * l = l * i + l := by ring
  omega

private lemma zmod_diff_of_eq_add {N a b v : ℕ} (h : a = b + v) :
    (a : ZMod N) + -(b : ZMod N) = (v : ZMod N) := by
  rw [h, Nat.cast_add]; abel

private lemma zmod_diff_of_add_mod_eq {N a b v : ℕ} (h : a + N = b + v) :
    (a : ZMod N) + -(b : ZMod N) = (v : ZMod N) := by
  have hc := congrArg (Nat.cast : ℕ → ZMod N) h
  rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_add] at hc
  rw [hc]; abel

private lemma mem_cyclic_diff_fourBlockCEDF {l d : ℕ} (hl : 0 < l) (hd : d ∣ l)
    {g : ZMod (4 * l ^ 2 + 1)} (hg : g ≠ 0) :
    g ∈ ∑ r : Fin 4, addDiffMultiset (fourBlockCEDF l d (finShift 1 r)) (fourBlockCEDF l d r) := by
  have : NeZero (4 * l ^ 2 + 1) := ⟨by positivity⟩
  set q := l / d with hq_def
  have hdl : d * q = l := Nat.mul_div_cancel' hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hl
  have hq_pos : 0 < q := by nlinarith
  have hlq_pos : 0 < l * q := Nat.mul_pos hl hq_pos
  have hsq : l ^ 2 = d * (l * q) := by
    calc
      l ^ 2 = (d * q) * l := by rw [hdl, sq]
      _ = d * (l * q) := by ring
  let v := g.val
  have hv_pos : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with hv0 | hpos
    · exact absurd ((ZMod.val_eq_zero g).mp hv0) hg
    · exact hpos
  have hv_le : v ≤ 4 * l ^ 2 := by have := ZMod.val_lt g; omega
  have hg_cast : (v : ZMod (4 * l ^ 2 + 1)) = g := ZMod.natCast_zmod_val g
  let u := (v - 1) / (l * q)
  let rem := (v - 1) % (l * q)
  have hu_lt : u < 4 * d := by
    refine Nat.div_lt_of_lt_mul ?_
    calc
      v - 1 < 4 * l ^ 2 := by omega
      _ = (l * q) * (4 * d) := by rw [hsq]; ring
  have hrem_lt : rem < l * q := Nat.mod_lt (v - 1) hlq_pos
  have hv_eq : v = u * (l * q) + rem + 1 := by
    have hdm := Nat.div_add_mod (v - 1) (l * q)
    have hcomm : (l * q) * u = u * (l * q) := mul_comm _ _
    dsimp only [u, rem] at hcomm ⊢
    omega
  have hsum_unfold :
      (∑ r : Fin 4, addDiffMultiset (fourBlockCEDF l d (finShift 1 r)) (fourBlockCEDF l d r)) =
        addDiffMultiset (fourBlockCEDF l d 1) (fourBlockCEDF l d 0) +
        addDiffMultiset (fourBlockCEDF l d 2) (fourBlockCEDF l d 1) +
        addDiffMultiset (fourBlockCEDF l d 3) (fourBlockCEDF l d 2) +
        addDiffMultiset (fourBlockCEDF l d 0) (fourBlockCEDF l d 3) := by
    rw [Fin.sum_univ_four]
    have hs : finShift 1 (0 : Fin 4) = 1 ∧ finShift 1 (1 : Fin 4) = 2 ∧
        finShift 1 (2 : Fin 4) = 3 ∧ finShift 1 (3 : Fin 4) = 0 := by decide
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, add_assoc, add_assoc]
  rw [hsum_unfold, ← hg_cast]
  by_cases hu2d : u < 2 * d
  · rcases Nat.mod_two_eq_zero_or_one u with hu_even | hu_odd
    · let k' := u / 2
      have hu_eq : u = 2 * k' := by omega
      let k := d - 1 - k'
      let rem' := l * q - 1 - rem
      rcases exists_nat_sub_odd_block hl hd (by omega : k < d)
          (by rw [← hq_def]; omega : rem' < l * (l / d)) with ⟨p, hp, j, hj, hpj⟩
      rw [← hq_def] at hp hpj
      apply Multiset.mem_add.mpr; right
      rw [mem_addDiffMultiset_iff]
      refine ⟨(j : ZMod (4 * l ^ 2 + 1)), Finset.mem_image_of_mem _ hj,
        ((l ^ 2 * (2 * (p.1 + d) + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1)),
        Finset.mem_image_of_mem _ hp, zmod_diff_of_add_mod_eq ?_⟩
      have ha3 : l ^ 2 * (2 * (p.1 + d) + 1) / d + (p.2 + 1) * l =
          (l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l) + 2 * l ^ 2 := by
        rw [sq_mul_div_eq hl hd, sq_mul_div_eq hl hd, ← hq_def, hsq]; ring
      have hk_mul : (2 * k + 1) * (l * q) + u * (l * q) + (l * q) = 2 * l ^ 2 := by
        calc
          (2 * k + 1) * (l * q) + u * (l * q) + (l * q)
              = (2 * k + 1 + u + 1) * (l * q) := by ring
          _ = (2 * d) * (l * q) := by congr 1; omega
          _ = 2 * l ^ 2 := by rw [hsq]; ring
      have hrem_sum : rem' + rem + 1 = l * q := by omega
      omega
    · let k := u / 2
      have hu_eq : u = 2 * k + 1 := by omega
      rcases exists_nat_sub_odd_block hl hd (by omega : k < d)
          (by rw [← hq_def]; exact hrem_lt) with ⟨p, hp, j, hj, hpj⟩
      rw [← hq_def] at hp hpj
      apply Multiset.mem_add.mpr; left
      apply Multiset.mem_add.mpr; left
      apply Multiset.mem_add.mpr; left
      rw [mem_addDiffMultiset_iff]
      refine ⟨((l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1)),
        Finset.mem_image_of_mem _ hp, (j : ZMod (4 * l ^ 2 + 1)),
        Finset.mem_image_of_mem _ hj, zmod_diff_of_eq_add ?_⟩
      rw [hpj, hv_eq, hu_eq]
  · rcases Nat.mod_two_eq_zero_or_one u with hu_even | hu_odd
    · let k' := (u - 2 * d) / 2
      have hu_eq : u = 2 * d + 2 * k' := by omega
      rcases exists_nat_sub_odd_block hl hd (by omega : k' < d)
          (by rw [← hq_def]; exact hrem_lt) with ⟨p, hp, j, hj, hpj⟩
      rw [← hq_def] at hp hpj
      apply Multiset.mem_add.mpr; left
      apply Multiset.mem_add.mpr; right
      rw [mem_addDiffMultiset_iff]
      refine ⟨((l ^ 2 * (2 * (p.1 + d) + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1)),
        Finset.mem_image_of_mem _ hp, ((l ^ 2 / d + j : ℕ) : ZMod (4 * l ^ 2 + 1)),
        Finset.mem_image_of_mem _ hj, zmod_diff_of_eq_add ?_⟩
      have ha3 : l ^ 2 * (2 * (p.1 + d) + 1) / d + (p.2 + 1) * l =
          (l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l) + 2 * d * (l * q) := by
        rw [sq_mul_div_eq hl hd, sq_mul_div_eq hl hd, ← hq_def]; ring
      have hd2 : l ^ 2 / d = l * q := by rw [sq_div_eq hl hd, ← hq_def]
      have huv : u * (l * q) + (l * q) = (2 * k' + 1) * (l * q) + 2 * d * (l * q) := by
        rw [hu_eq]; ring
      omega
    · let k' := (u - 2 * d) / 2
      have hu_eq : u = 2 * d + 2 * k' + 1 := by omega
      let k := d - 1 - k'
      let rem' := l * q - 1 - rem
      rcases exists_nat_sub_odd_block hl hd (by omega : k < d)
          (by rw [← hq_def]; omega : rem' < l * (l / d)) with ⟨p, hp, j, hj, hpj⟩
      rw [← hq_def] at hp hpj
      apply Multiset.mem_add.mpr; left
      apply Multiset.mem_add.mpr; left
      apply Multiset.mem_add.mpr; right
      rw [mem_addDiffMultiset_iff]
      refine ⟨((l ^ 2 / d + j : ℕ) : ZMod (4 * l ^ 2 + 1)), Finset.mem_image_of_mem _ hj,
        ((l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1)),
        Finset.mem_image_of_mem _ hp, zmod_diff_of_add_mod_eq ?_⟩
      have hd2 : l ^ 2 / d = l * q := by rw [sq_div_eq hl hd, ← hq_def]
      have hk_mul : (2 * k + 1) * (l * q) + u * (l * q) + (l * q) =
          4 * d * (l * q) + (l * q) := by
        calc
          (2 * k + 1) * (l * q) + u * (l * q) + (l * q)
              = (2 * k + 1 + u + 1) * (l * q) := by ring
          _ = (4 * d + 1) * (l * q) := by congr 1; omega
          _ = 4 * d * (l * q) + (l * q) := by ring
      have hrem_sum : rem' + rem + 1 = l * q := by omega
      have h4 : 4 * l ^ 2 = 4 * d * (l * q) := by rw [hsq]; ring
      omega

/-- For every `l > 0` and divisor `d ∣ l`, `fourBlockCEDF l d` is a `(4l^2 + 1, 4, l, 1)`-`1`-CEDF
in `ZMod (4 * l ^ 2 + 1)`. -/
theorem isCEDF_fourBlockCEDF {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) :
    IsCEDF (4 * l ^ 2 + 1) 4 l 1 1 (fourBlockCEDF l d) := by
  have : NeZero (4 * l ^ 2 + 1) := ⟨by positivity⟩
  rw [isCEDF_iff]
  refine ⟨by decide, le_rfl, by decide, ZMod.card _, card_fourBlockCEDF hl hd,
    pairwise_disjoint_fourBlockCEDF hl hd, ?_⟩
  let M := ∑ r : Fin 4, addDiffMultiset (fourBlockCEDF l d (finShift 1 r)) (fourBlockCEDF l d r)
  change M = 1 • nonZeroMultiset (ZMod (4 * l ^ 2 + 1))
  rw [one_smul]
  have hle : nonZeroMultiset (ZMod (4 * l ^ 2 + 1)) ≤ M := by
    rw [Multiset.le_iff_count]
    intro g
    rw [count_nonZeroMultiset]
    split_ifs with hg
    · exact Nat.zero_le _
    · exact Multiset.count_pos.mpr (mem_cyclic_diff_fourBlockCEDF hl hd hg)
  rcases Multiset.le_iff_exists_add.mp hle with ⟨K, hMK⟩
  have hcardM : Multiset.card M = 4 * l ^ 2 := by
    dsimp only [M]
    rw [Fin.sum_univ_four]
    simp only [Multiset.card_add, card_addDiffMultiset, card_fourBlockCEDF hl hd]
    ring
  have hcardNZ : Multiset.card (nonZeroMultiset (ZMod (4 * l ^ 2 + 1))) = 4 * l ^ 2 := by
    rw [card_nonZeroMultiset, ZMod.card]; omega
  have hcardK : Multiset.card K = 0 := by
    have hc := congrArg Multiset.card hMK
    rw [hcardM, Multiset.card_add, hcardNZ] at hc; omega
  rw [hMK, Multiset.card_eq_zero.mp hcardK, add_zero]

/-! #### Internal Difference Multiplicities and Inequivalence -/

private lemma fourBlockCEDF_zero_eq_zmodInterval {l : ℕ} (hl : 0 < l) (d : ℕ) :
    fourBlockCEDF l d 0 =
      zmodInterval (0 : ZMod (4 * l ^ 2 + 1)) ((l - 1 : ℕ) : ZMod (4 * l ^ 2 + 1)) := by
  have hl_sq : l ≤ l ^ 2 := Nat.le_self_pow two_ne_zero l
  have hI : zmodInterval (0 : ZMod (4 * l ^ 2 + 1)) ((l - 1 : ℕ) : ZMod (4 * l ^ 2 + 1)) =
      (Finset.Icc 0 (l - 1)).image Nat.cast := by
    simpa using zmodInterval_natCast_eq_image_Icc (Nat.zero_le (l - 1)) (by omega)
  rw [hI, fourBlockCEDF_zero]
  congr 1; ext i; simp only [Finset.mem_range, Finset.mem_Icc]; omega

/-- Block `0` of `fourBlockCEDF l d` has internal difference multiplicities bounded by `l - 1`. -/
theorem count_addInternalDiffMultiset_fourBlockCEDF_zero_le {l d : ℕ} (hl : 0 < l)
    (g : ZMod (4 * l ^ 2 + 1)) :
    (addInternalDiffMultiset (fourBlockCEDF l d 0)).count g ≤ l - 1 := by
  have : NeZero (4 * l ^ 2 + 1) := ⟨by positivity⟩
  have hl_sq : l ≤ l ^ 2 := Nat.le_self_pow two_ne_zero l
  rw [fourBlockCEDF_zero_eq_zmodInterval hl d]
  exact count_addInternalDiffMultiset_zmodInterval_le (by omega) g

/-- Block `0` of `fourBlockCEDF l d` attains internal difference multiplicity `l - 1` (at `1`). -/
theorem exists_count_addInternalDiffMultiset_fourBlockCEDF_zero {l d : ℕ} (hl : 0 < l) :
    ∃ g : ZMod (4 * l ^ 2 + 1),
      (addInternalDiffMultiset (fourBlockCEDF l d 0)).count g = l - 1 := by
  have : NeZero (4 * l ^ 2 + 1) := ⟨by positivity⟩
  have hl_sq : l ≤ l ^ 2 := Nat.le_self_pow two_ne_zero l
  refine ⟨1, ?_⟩
  rw [fourBlockCEDF_zero_eq_zmodInterval hl d]
  exact count_addInternalDiffMultiset_zmodInterval_one (by omega)

/-- Block `2` of `fourBlockCEDF l d` has internal difference multiplicities bounded by `l - 1`. -/
theorem count_addInternalDiffMultiset_fourBlockCEDF_two_le {l d : ℕ} (hl : 0 < l)
    (g : ZMod (4 * l ^ 2 + 1)) :
    (addInternalDiffMultiset (fourBlockCEDF l d 2)).count g ≤ l - 1 := by
  rw [fourBlockCEDF_two_eq_image_add, addInternalDiffMultiset_image_add]
  exact count_addInternalDiffMultiset_fourBlockCEDF_zero_le hl g

/-- Block `2` of `fourBlockCEDF l d` attains internal difference multiplicity `l - 1`. -/
theorem exists_count_addInternalDiffMultiset_fourBlockCEDF_two {l d : ℕ} (hl : 0 < l) :
    ∃ g : ZMod (4 * l ^ 2 + 1),
      (addInternalDiffMultiset (fourBlockCEDF l d 2)).count g = l - 1 := by
  rw [fourBlockCEDF_two_eq_image_add, addInternalDiffMultiset_image_add]
  exact exists_count_addInternalDiffMultiset_fourBlockCEDF_zero hl

private def rangeDiffCard (m : ℕ) (s : ℤ) : ℕ :=
  #(((Finset.range m ×ˢ Finset.range m).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = s))

private lemma rangeDiffCard_zero (m : ℕ) : rangeDiffCard m 0 = m := by
  rw [rangeDiffCard]
  refine (Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_).trans (Finset.card_range m)
  · rintro ⟨a, b⟩ hp; dsimp only; rw [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    dsimp only at h; rw [Finset.mem_filter] at hp₁ hp₂; dsimp only at hp₁ hp₂
    exact Prod.ext h (by omega)
  · intro a ha; refine ⟨(a, a), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, ha⟩, sub_self _⟩

private lemma rangeDiffCard_one (m : ℕ) : rangeDiffCard m 1 = m - 1 := by
  conv_rhs => rw [← Finset.card_range (m - 1)]
  rw [rangeDiffCard]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    dsimp only
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    dsimp only at hp
    rw [Finset.mem_range]; omega
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    dsimp only at h
    rw [Finset.mem_filter] at hp₁ hp₂
    dsimp only at hp₁ hp₂
    exact Prod.ext (by omega) h
  · intro b hb; rw [Finset.mem_range] at hb
    refine ⟨(b + 1, b), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by dsimp only; push_cast; ring⟩

private lemma rangeDiffCard_le (m : ℕ) (s : ℤ) : rangeDiffCard m s ≤ m := by
  conv_rhs => rw [← Finset.card_range m]
  rw [rangeDiffCard]
  have hinj : Set.InjOn Prod.snd
      (((Finset.range m ×ˢ Finset.range m).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = s :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    dsimp only at h
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    dsimp only at hp₁ hp₂; exact Prod.ext (by omega) h
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun b hb ↦ ?_
  rcases Finset.mem_image.mp hb with ⟨⟨a, b⟩, hp, rfl⟩
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2

private lemma rangeDiffCard_le_pred_of_ne_zero (m : ℕ) {s : ℤ} (hs : s ≠ 0) :
    rangeDiffCard m s ≤ m - 1 := by
  conv_rhs => rw [← Finset.card_range (m - 1)]
  rw [rangeDiffCard]
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hinj : Set.InjOn Prod.fst
        (((Finset.range m ×ˢ Finset.range m).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = s :
          Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      dsimp only at hp₁ hp₂; exact Prod.ext h (by omega)
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun a ha ↦ ?_
    rcases Finset.mem_image.mp ha with ⟨⟨a, b⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    dsimp only at hp ⊢; rw [Finset.mem_range]; omega
  · exact absurd rfl hs
  · have hinj : Set.InjOn Prod.snd
        (((Finset.range m ×ˢ Finset.range m).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = s :
          Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      dsimp only at hp₁ hp₂; exact Prod.ext (by omega) h
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun b hb ↦ ?_
    rcases Finset.mem_image.mp hb with ⟨⟨a, b⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    dsimp only at hp ⊢; rw [Finset.mem_range]; omega

private lemma int_diff_pair_inj_zmod {l d : ℕ} (hl : 0 < l) (hd : d ∣ l)
    {t₁ r₁ t₂ r₂ : ℤ} (ht₁ : -(d : ℤ) < t₁ ∧ t₁ < d)
    (hr₁ : -((l / d : ℕ) : ℤ) < r₁ ∧ r₁ < ((l / d : ℕ) : ℤ))
    (ht₂ : -(d : ℤ) < t₂ ∧ t₂ < d)
    (hr₂ : -((l / d : ℕ) : ℤ) < r₂ ∧ r₂ < ((l / d : ℕ) : ℤ))
    (heq : (((l : ℤ) * (2 * (l / d : ℕ) * t₁ + r₁) : ℤ) : ZMod (4 * l ^ 2 + 1)) =
      (((l : ℤ) * (2 * (l / d : ℕ) * t₂ + r₂) : ℤ) : ZMod (4 * l ^ 2 + 1))) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  set q := l / d
  have hdl : (d : ℤ) * (q : ℤ) = (l : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hd
  have hl_pos : (0 : ℤ) < l := by exact_mod_cast hl
  have hq_pos : (0 : ℤ) < q := by nlinarith
  let Δ : ℤ := (l : ℤ) * (2 * (q : ℤ) * (t₁ - t₂) + (r₁ - r₂))
  have hΔ_zero : (Δ : ZMod (4 * l ^ 2 + 1)) = 0 := by
    have hsub := sub_eq_zero.mpr heq
    have hΔ_eq : (l : ℤ) * (2 * (q : ℤ) * t₁ + r₁) - (l : ℤ) * (2 * (q : ℤ) * t₂ + r₂) = Δ := by
      dsimp only [Δ]; ring
    rw [← hΔ_eq, Int.cast_sub]; exact hsub
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd Δ (4 * l ^ 2 + 1)).mp hΔ_zero with ⟨c, hc⟩
  have hinner_ub : 2 * (q : ℤ) * (t₁ - t₂) + (r₁ - r₂) < 4 * (l : ℤ) := by
    have ht_diff : t₁ - t₂ ≤ 2 * (d : ℤ) - 2 := by omega
    have hr_diff : r₁ - r₂ ≤ 2 * (q : ℤ) - 2 := by omega
    nlinarith
  have hinner_lb : -(4 * (l : ℤ)) < 2 * (q : ℤ) * (t₁ - t₂) + (r₁ - r₂) := by
    have ht_diff : -(2 * (d : ℤ) - 2) ≤ t₁ - t₂ := by omega
    have hr_diff : -(2 * (q : ℤ) - 2) ≤ r₁ - r₂ := by omega
    nlinarith
  have hΔ_ub : Δ < 4 * (l : ℤ) ^ 2 + 1 := by dsimp only [Δ]; nlinarith
  have hΔ_lb : -(4 * (l : ℤ) ^ 2 + 1) < Δ := by dsimp only [Δ]; nlinarith
  have hc_cast : ((4 * l ^ 2 + 1 : ℕ) : ℤ) = 4 * (l : ℤ) ^ 2 + 1 := by push_cast; ring
  rw [hc_cast] at hc
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with hneg | h0 | hpos
    · exfalso
      have hc_le : c ≤ -1 := by omega
      nlinarith
    · exact h0
    · exfalso
      have hc_ge : 1 ≤ c := by omega
      nlinarith
  rw [hc0, mul_zero] at hc
  have hinner0 : 2 * (q : ℤ) * (t₁ - t₂) + (r₁ - r₂) = 0 := by dsimp only [Δ] at hc; nlinarith
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | h0 | hgt
    · exfalso
      have : t₁ - t₂ ≤ -1 := by omega
      nlinarith
    · exact h0
    · exfalso
      have : 1 ≤ t₁ - t₂ := by omega
      nlinarith
  exact ⟨ht_eq, by subst ht_eq; omega⟩

private lemma count_block_one_int_diff {l d : ℕ} (hl : 0 < l) (hd : d ∣ l) {t r : ℤ}
    (ht : -(d : ℤ) < t ∧ t < d) (hr : -((l / d : ℕ) : ℤ) < r ∧ r < ((l / d : ℕ) : ℤ))
    (htr : t ≠ 0 ∨ r ≠ 0) :
    (addInternalDiffMultiset (fourBlockCEDF l d 1)).count
      (((l : ℤ) * (2 * (l / d : ℕ) * t + r) : ℤ) : ZMod (4 * l ^ 2 + 1)) =
      rangeDiffCard d t * rangeDiffCard (l / d) r := by
  set q := l / d with hq_def
  let g : ZMod (4 * l ^ 2 + 1) := ((l : ℤ) * (2 * (q : ℤ) * t + r) : ℤ)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hl
  have hq_pos : 0 < q := by have := Nat.mul_div_cancel' hd; nlinarith
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h0 : g = (((l : ℤ) * (2 * (q : ℤ) * 0 + 0) : ℤ) : ZMod (4 * l ^ 2 + 1)) := by
      simpa using hg0
    have htr0 := int_diff_pair_inj_zmod hl hd ht hr ⟨by omega, by omega⟩
      ⟨by rw [← hq_def]; omega, by rw [← hq_def]; omega⟩ h0
    rcases htr with ht0 | hr0
    · exact ht0 htr0.1
    · exact hr0 htr0.2
  rw [count_addInternalDiffMultiset]
  split_ifs with h0
  · exact absurd h0 hg_ne
  · let P := Finset.range d ×ˢ Finset.range q
    let φ : ℕ × ℕ → ZMod (4 * l ^ 2 + 1) := fun p ↦
      ((l ^ 2 * (2 * p.1 + 1) / d + (p.2 + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1))
    have hinj := injOn_fourBlockCEDF_one hl hd
    rw [fourBlockCEDF_one, ← hq_def, Finset.addDiffCount_def]
    have hbij₁ : #(((P.image φ ×ˢ P.image φ).filter fun y ↦ y.1 + -y.2 = g)) =
        #(((P ×ˢ P).filter fun x ↦ φ x.1 + -φ x.2 = g)) := by
      refine (Finset.card_bij (fun x _ ↦ (φ x.1, φ x.2)) ?_ ?_ ?_).symm
      · rintro ⟨p₂, p₁⟩ hx
        rw [Finset.mem_filter, Finset.mem_product] at hx ⊢
        exact ⟨⟨Finset.mem_image_of_mem _ hx.1.1, Finset.mem_image_of_mem _ hx.1.2⟩, hx.2⟩
      · rintro ⟨p₂, p₁⟩ hx ⟨p₂', p₁'⟩ hx' heq
        rw [Finset.mem_filter, Finset.mem_product] at hx hx'
        exact Prod.ext (hinj hx.1.1 hx'.1.1 (Prod.mk.inj heq).1)
          (hinj hx.1.2 hx'.1.2 (Prod.mk.inj heq).2)
      · rintro ⟨y₂, y₁⟩ hy
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_image] at hy
        rcases hy with ⟨⟨⟨p₂, hp₂, rfl⟩, ⟨p₁, hp₁, rfl⟩⟩, heq⟩
        exact ⟨(p₂, p₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₂, hp₁⟩, heq⟩, rfl⟩
    rw [hbij₁]
    let Sd := (Finset.range d ×ˢ Finset.range d).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = t
    let Sq := (Finset.range q ×ˢ Finset.range q).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = r
    rw [rangeDiffCard, rangeDiffCard, ← Finset.card_product]
    refine Finset.card_bij (fun x _ ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) ?_ ?_ ?_
    · rintro ⟨⟨k₂, i₂⟩, ⟨k₁, i₁⟩⟩ hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
        Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range] at hx
      dsimp only [φ] at hx
      have hφ_diff : (((l ^ 2 * (2 * k₂ + 1) / d + (i₂ + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1))) +
          -(((l ^ 2 * (2 * k₁ + 1) / d + (i₁ + 1) * l : ℕ) : ZMod (4 * l ^ 2 + 1))) =
          (((l : ℤ) * (2 * (q : ℤ) * ((k₂ : ℤ) - k₁) + ((i₂ : ℤ) - i₁)) : ℤ) :
            ZMod (4 * l ^ 2 + 1)) := by
        rw [sq_mul_div_eq hl hd, sq_mul_div_eq hl hd, ← hq_def]
        push_cast; ring
      rw [hφ_diff] at hx
      have hinj_eq := int_diff_pair_inj_zmod hl hd
        ⟨by omega, by omega⟩ ⟨by rw [← hq_def]; omega, by rw [← hq_def]; omega⟩ ht hr hx.2
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range,
        Finset.mem_range]
      exact ⟨⟨⟨hx.1.1.1, hx.1.2.1⟩, hinj_eq.1⟩, ⟨⟨hx.1.1.2, hx.1.2.2⟩, hinj_eq.2⟩⟩
    · rintro ⟨⟨k₂, i₂⟩, ⟨k₁, i₁⟩⟩ _ ⟨⟨k₂', i₂'⟩, ⟨k₁', i₁'⟩⟩ _ heq
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨hk, hi⟩
      exact Prod.ext (Prod.ext (Prod.mk.inj hk).1 (Prod.mk.inj hi).1)
        (Prod.ext (Prod.mk.inj hk).2 (Prod.mk.inj hi).2)
    · rintro ⟨⟨k₂, k₁⟩, ⟨i₂, i₁⟩⟩ hy
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range,
        Finset.mem_range] at hy
      dsimp only at hy
      refine ⟨((k₂, i₂), (k₁, i₁)), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
        Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨⟨hy.1.1.1, hy.2.1.1⟩, ⟨hy.1.1.2, hy.2.1.2⟩⟩, ?_⟩
      dsimp only [φ, g]
      rw [sq_mul_div_eq hl hd, sq_mul_div_eq hl hd, ← hq_def, ← hy.1.2, ← hy.2.2]
      push_cast; ring

/-- For a proper divisor `d` of `l`, block `1` of `fourBlockCEDF l d` has internal difference
multiplicities bounded by `max (l - d) (l - l / d)`. -/
theorem count_addInternalDiffMultiset_fourBlockCEDF_one_le {l d : ℕ} (hd : d ∈ l.properDivisors)
    (g : ZMod (4 * l ^ 2 + 1)) :
    (addInternalDiffMultiset (fourBlockCEDF l d 1)).count g ≤ max (l - d) (l - l / d) := by
  rcases Nat.mem_properDivisors.mp hd with ⟨hd_dvd, hd_lt⟩
  have hl : 0 < l := by omega
  set q := l / d with hq_def
  have hdl : d * q = l := Nat.mul_div_cancel' hd_dvd
  by_cases hpos : 0 < (addInternalDiffMultiset (fourBlockCEDF l d 1)).count g
  · rw [Multiset.count_pos, mem_addInternalDiffMultiset_iff] at hpos
    rcases hpos with ⟨x, hx, y, hy, hxy_ne, hxy_eq⟩
    rw [fourBlockCEDF_one, Finset.mem_image] at hx hy
    rcases hx with ⟨⟨k₂, i₂⟩, hp₂, rfl⟩
    rcases hy with ⟨⟨k₁, i₁⟩, hp₁, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, ← hq_def] at hp₂ hp₁
    dsimp only at hp₂ hp₁ hxy_ne hxy_eq
    let t : ℤ := (k₂ : ℤ) - k₁
    let r : ℤ := (i₂ : ℤ) - i₁
    have htr : t ≠ 0 ∨ r ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hk : k₂ = k₁ := by dsimp only [t] at hboth; omega
      have hi : i₂ = i₁ := by dsimp only [r] at hboth; omega
      subst hk hi; exact hxy_ne rfl
    have hg_eq : g = (((l : ℤ) * (2 * (q : ℤ) * t + r) : ℤ) : ZMod (4 * l ^ 2 + 1)) := by
      rw [← hxy_eq, sq_mul_div_eq hl hd_dvd, sq_mul_div_eq hl hd_dvd, ← hq_def]
      dsimp only [t, r]; push_cast; ring
    rw [hg_eq, hq_def,
      count_block_one_int_diff hl hd_dvd
        ⟨by dsimp only [t]; omega, by dsimp only [t]; omega⟩
        ⟨by rw [← hq_def]; dsimp only [r]; omega, by rw [← hq_def]; dsimp only [r]; omega⟩
        htr, ← hq_def]
    by_cases ht0 : t = 0
    · have hr0 : r ≠ 0 := htr.resolve_left (not_not.mpr ht0)
      calc
        rangeDiffCard d t * rangeDiffCard q r
            ≤ d * (q - 1) := Nat.mul_le_mul (rangeDiffCard_le d t)
              (rangeDiffCard_le_pred_of_ne_zero q hr0)
        _ = d * q - d := by rw [Nat.mul_sub_left_distrib, mul_one]
        _ = l - d := by rw [hdl]
        _ ≤ max (l - d) (l - q) := le_max_left _ _
    · calc
        rangeDiffCard d t * rangeDiffCard q r
            ≤ (d - 1) * q := Nat.mul_le_mul (rangeDiffCard_le_pred_of_ne_zero d ht0)
              (rangeDiffCard_le q r)
        _ = d * q - q := by rw [Nat.sub_mul, one_mul]
        _ = l - q := by rw [hdl]
        _ ≤ max (l - d) (l - q) := le_max_right _ _
  · omega

/-- For a proper divisor `d` of `l`, block `1` of `fourBlockCEDF l d` attains internal difference
multiplicity `max (l - d) (l - l / d)`. -/
theorem exists_count_addInternalDiffMultiset_fourBlockCEDF_one {l d : ℕ}
    (hd : d ∈ l.properDivisors) :
    ∃ g : ZMod (4 * l ^ 2 + 1),
      (addInternalDiffMultiset (fourBlockCEDF l d 1)).count g = max (l - d) (l - l / d) := by
  rcases Nat.mem_properDivisors.mp hd with ⟨hd_dvd, hd_lt⟩
  have hl : 0 < l := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hl
  set q := l / d with hq_def
  have hdl : d * q = l := Nat.mul_div_cancel' hd_dvd
  have hq2 : 2 ≤ q := by nlinarith
  have hg₁ : ∃ g : ZMod (4 * l ^ 2 + 1),
      (addInternalDiffMultiset (fourBlockCEDF l d 1)).count g = l - d := by
    refine ⟨(((l : ℤ) * (2 * (q : ℤ) * 0 + 1) : ℤ) : ZMod (4 * l ^ 2 + 1)), ?_⟩
    rw [hq_def, count_block_one_int_diff hl hd_dvd ⟨by omega, by omega⟩
      ⟨by rw [← hq_def]; omega, by rw [← hq_def]; omega⟩ (Or.inr one_ne_zero),
      ← hq_def, rangeDiffCard_zero, rangeDiffCard_one, Nat.mul_sub_left_distrib, mul_one, hdl]
  rcases le_total (l - q) (l - d) with hle | hlt
  · rwa [max_eq_left hle]
  · rw [max_eq_right hlt]
    by_cases hd1 : d = 1
    · subst hd1
      have hq_eq : q = l := by simpa using hdl
      rw [hq_eq, Nat.sub_self] at hlt
      exact hg₁.imp fun _ hg ↦ by omega
    · have hd2 : 2 ≤ d := by omega
      refine ⟨(((l : ℤ) * (2 * (q : ℤ) * 1 + 0) : ℤ) : ZMod (4 * l ^ 2 + 1)), ?_⟩
      rw [hq_def, count_block_one_int_diff hl hd_dvd ⟨by omega, by omega⟩
        ⟨by rw [← hq_def]; omega, by rw [← hq_def]; omega⟩ (Or.inl one_ne_zero),
        ← hq_def, rangeDiffCard_one, rangeDiffCard_zero, Nat.sub_mul, one_mul, hdl]

/-- For a proper divisor `d` of `l`, block `3` of `fourBlockCEDF l d` has internal difference
multiplicities bounded by `max (l - d) (l - l / d)`. -/
theorem count_addInternalDiffMultiset_fourBlockCEDF_three_le {l d : ℕ} (hd : d ∈ l.properDivisors)
    (g : ZMod (4 * l ^ 2 + 1)) :
    (addInternalDiffMultiset (fourBlockCEDF l d 3)).count g ≤ max (l - d) (l - l / d) := by
  rcases Nat.mem_properDivisors.mp hd with ⟨hd_dvd, hd_lt⟩
  rw [fourBlockCEDF_three_eq_image_add (by omega) hd_dvd, addInternalDiffMultiset_image_add]
  exact count_addInternalDiffMultiset_fourBlockCEDF_one_le hd g

/-- For a proper divisor `d` of `l`, block `3` of `fourBlockCEDF l d` attains internal difference
multiplicity `max (l - d) (l - l / d)`. -/
theorem exists_count_addInternalDiffMultiset_fourBlockCEDF_three {l d : ℕ}
    (hd : d ∈ l.properDivisors) :
    ∃ g : ZMod (4 * l ^ 2 + 1),
      (addInternalDiffMultiset (fourBlockCEDF l d 3)).count g = max (l - d) (l - l / d) := by
  rcases Nat.mem_properDivisors.mp hd with ⟨hd_dvd, hd_lt⟩
  rw [fourBlockCEDF_three_eq_image_add (by omega) hd_dvd, addInternalDiffMultiset_image_add]
  exact exists_count_addInternalDiffMultiset_fourBlockCEDF_one hd

private def HasMaxInternalDiffMult {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (r : ℕ) : Prop :=
  (∀ g : G, (addInternalDiffMultiset B).count g ≤ r) ∧
    (∃ g : G, (addInternalDiffMultiset B).count g = r)

private lemma hasMaxInternalDiffMult_unique {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {r₁ r₂ : ℕ} (h₁ : HasMaxInternalDiffMult B r₁)
    (h₂ : HasMaxInternalDiffMult B r₂) : r₁ = r₂ := by
  rcases h₁.2 with ⟨g₁, hg₁⟩
  rcases h₂.2 with ⟨g₂, hg₂⟩
  have hle₁ := h₂.1 g₁
  have hle₂ := h₁.1 g₂
  omega

private lemma hasMaxInternalDiffMult_map_affine_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (σ : G ≃+ G) (β : G) (B : Finset G) (r : ℕ) :
    HasMaxInternalDiffMult (B.map (σ.toEmbedding.trans ⟨(· + β), add_left_injective β⟩)) r ↔
      HasMaxInternalDiffMult B r :=
  and_congr (forall_count_addInternalDiffMultiset_map_affine_le_iff σ β B r)
    (exists_count_addInternalDiffMultiset_map_affine_iff σ β B r)

private lemma hasMaxInternalDiffMult_fourBlockCEDF_mem {l d : ℕ} (hd : d ∈ l.properDivisors)
    (i : Fin 4) {r : ℕ} (hr : HasMaxInternalDiffMult (fourBlockCEDF l d i) r) :
    r = l - 1 ∨ r = max (l - d) (l - l / d) := by
  have hl : 0 < l := by have := (Nat.mem_properDivisors.mp hd).2; omega
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hr
  · exact Or.inl (hasMaxInternalDiffMult_unique hr
      ⟨count_addInternalDiffMultiset_fourBlockCEDF_zero_le hl,
       exists_count_addInternalDiffMultiset_fourBlockCEDF_zero hl⟩)
  · exact Or.inr (hasMaxInternalDiffMult_unique hr
      ⟨count_addInternalDiffMultiset_fourBlockCEDF_one_le hd,
       exists_count_addInternalDiffMultiset_fourBlockCEDF_one hd⟩)
  · exact Or.inl (hasMaxInternalDiffMult_unique hr
      ⟨count_addInternalDiffMultiset_fourBlockCEDF_two_le hl,
       exists_count_addInternalDiffMultiset_fourBlockCEDF_two hl⟩)
  · exact Or.inr (hasMaxInternalDiffMult_unique hr
      ⟨count_addInternalDiffMultiset_fourBlockCEDF_three_le hd,
       exists_count_addInternalDiffMultiset_fourBlockCEDF_three hd⟩)

private lemma max_sub_ne_of_properDivisors {l d₁ d₂ : ℕ} (hd₁ : d₁ ∈ l.properDivisors)
    (hd₂ : d₂ ∈ l.properDivisors) (hne : d₁ ≠ d₂) (hprod : l ≠ d₁ * d₂) :
    max (l - d₁) (l - l / d₁) ≠ max (l - d₂) (l - l / d₂) := by
  rcases Nat.mem_properDivisors.mp hd₁ with ⟨hd₁_dvd, hd₁_lt⟩
  rcases Nat.mem_properDivisors.mp hd₂ with ⟨hd₂_dvd, hd₂_lt⟩
  have hl : 0 < l := by omega
  have hdl₁ : d₁ * (l / d₁) = l := Nat.mul_div_cancel' hd₁_dvd
  have hdl₂ : d₂ * (l / d₂) = l := Nat.mul_div_cancel' hd₂_dvd
  have hq₁_le : l / d₁ ≤ l := Nat.div_le_self l d₁
  have hq₂_le : l / d₂ ≤ l := Nat.div_le_self l d₂
  have hq₁_pos : 0 < l / d₁ := by nlinarith
  intro heq
  have hmin : min d₁ (l / d₁) = min d₂ (l / d₂) := by omega
  have hc₁ : min d₁ (l / d₁) = d₁ ∨ min d₁ (l / d₁) = l / d₁ := min_choice d₁ (l / d₁)
  have hc₂ : min d₂ (l / d₂) = d₂ ∨ min d₂ (l / d₂) = l / d₂ := min_choice d₂ (l / d₂)
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · exact hne (by omega)
  · have hq : d₁ = l / d₂ := by omega
    exact hprod (by rw [← hdl₂, ← hq, mul_comm])
  · have hq : l / d₁ = d₂ := by omega
    exact hprod (by rw [← hdl₁, hq])
  · have hq : l / d₁ = l / d₂ := by omega
    exact hne (by nlinarith)

/-- For any two distinct proper divisors `d₁, d₂` of `l` with `l ≠ d₁ * d₂`, the
`(4l^2 + 1, 4, l, 1)`-CEDFs `fourBlockCEDF l d₁` and `fourBlockCEDF l d₂` are non-equivalent. -/
theorem not_areEquivalentCEDF_fourBlockCEDF {l d₁ d₂ : ℕ} (hd₁ : d₁ ∈ l.properDivisors)
    (hd₂ : d₂ ∈ l.properDivisors) (hne : d₁ ≠ d₂) (hprod : l ≠ d₁ * d₂) :
    ¬ AreEquivalentCEDF (fourBlockCEDF l d₁) (fourBlockCEDF l d₂) := by
  intro heq
  have hμ_ne := max_sub_ne_of_properDivisors hd₁ hd₂ hne hprod
  have hsym := (equivalence_areEquivalentCEDF (by decide : 0 < 4)).symm heq
  rcases heq with ⟨σ₁, β₁, s₁, hB₁⟩
  rcases hsym with ⟨σ₂, β₂, s₂, hB₂⟩
  have h₁ : HasMaxInternalDiffMult (fourBlockCEDF l d₂ (finShift s₁.val 1))
      (max (l - d₁) (l - l / d₁)) := by
    rw [hB₁ 1, hasMaxInternalDiffMult_map_affine_iff]
    exact ⟨count_addInternalDiffMultiset_fourBlockCEDF_one_le hd₁,
      exists_count_addInternalDiffMultiset_fourBlockCEDF_one hd₁⟩
  have h₂ : HasMaxInternalDiffMult (fourBlockCEDF l d₁ (finShift s₂.val 1))
      (max (l - d₂) (l - l / d₂)) := by
    rw [hB₂ 1, hasMaxInternalDiffMult_map_affine_iff]
    exact ⟨count_addInternalDiffMultiset_fourBlockCEDF_one_le hd₂,
      exists_count_addInternalDiffMultiset_fourBlockCEDF_one hd₂⟩
  have hm₁ := hasMaxInternalDiffMult_fourBlockCEDF_mem hd₂ (finShift s₁.val 1) h₁
  have hm₂ := hasMaxInternalDiffMult_fourBlockCEDF_mem hd₁ (finShift s₂.val 1) h₂
  omega

/-- `AreEquivalentZModCEDF` version of `not_areEquivalentCEDF_fourBlockCEDF`. -/
theorem not_areEquivalentZModCEDF_fourBlockCEDF {l d₁ d₂ : ℕ} (hd₁ : d₁ ∈ l.properDivisors)
    (hd₂ : d₂ ∈ l.properDivisors) (hne : d₁ ≠ d₂) (hprod : l ≠ d₁ * d₂) :
    ¬ AreEquivalentZModCEDF (fourBlockCEDF l d₁) (fourBlockCEDF l d₂) := by
  rw [← areEquivalentCEDF_zmod_iff]
  exact not_areEquivalentCEDF_fourBlockCEDF hd₁ hd₂ hne hprod

/-- For every composite `l > 1`, there exist at least two non-equivalent `(4l^2 + 1, 4, l, 1)`-`1`
CEDFs in `ZMod (4 * l ^ 2 + 1)`. -/
theorem exists_nonEquivalent_fourBlockCEDF_of_composite {l : ℕ} (hl : 1 < l) (hcomp : ¬ l.Prime) :
    ∃ A B : Fin 4 → Finset (ZMod (4 * l ^ 2 + 1)),
      IsCEDF (4 * l ^ 2 + 1) 4 l 1 1 A ∧
      IsCEDF (4 * l ^ 2 + 1) 4 l 1 1 B ∧
      ¬ AreEquivalentCEDF A B := by
  have hp_min : l.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd_min : l.minFac ∣ l := Nat.minFac_dvd l
  have hlt_min : l.minFac < l := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (fun heq ↦ hcomp (heq ▸ hp_min))
  have hd₁ : 1 ∈ l.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd l, hl⟩
  have hd₂ : l.minFac ∈ l.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd_min, hlt_min⟩
  refine ⟨fourBlockCEDF l 1, fourBlockCEDF l l.minFac,
    isCEDF_fourBlockCEDF (by omega) (one_dvd l),
    isCEDF_fourBlockCEDF (by omega) hdvd_min,
    not_areEquivalentCEDF_fourBlockCEDF hd₁ hd₂ hp_min.ne_one.symm (by omega)⟩

/-! #### Concrete `ZMod 65` Example (`m = 4, l = 4, d ∈ {1, 2}`) -/

/-- For `l = 4` and `d = 1` in `ZMod 65`, `fourBlockCEDF 4 1` equals
`![{0, 1, 2, 3}, {20, 24, 28, 32}, {16, 17, 18, 19}, {52, 56, 60, 64}]`. -/
theorem fourBlockCEDF_four_one_eq :
    fourBlockCEDF 4 1 =
      ![({0, 1, 2, 3} : Finset (ZMod 65)), {20, 24, 28, 32},
        {16, 17, 18, 19}, {52, 56, 60, 64}] := by
  funext i
  fin_cases i <;> decide

/-- For `l = 4` and `d = 2` in `ZMod 65`, `fourBlockCEDF 4 2` equals
`![{0, 1, 2, 3}, {12, 16, 28, 32}, {8, 9, 10, 11}, {44, 48, 60, 64}]`. -/
theorem fourBlockCEDF_four_two_eq :
    fourBlockCEDF 4 2 =
      ![({0, 1, 2, 3} : Finset (ZMod 65)), {12, 16, 28, 32},
        {8, 9, 10, 11}, {44, 48, 60, 64}] := by
  funext i
  fin_cases i <;> decide

/-- `fourBlockCEDF 4 1` is a `(65, 4, 4, 1)`-`1`-CEDF in `ZMod 65`. -/
theorem isCEDF_fourBlockCEDF_four_one : IsCEDF 65 4 4 1 1 (fourBlockCEDF 4 1) :=
  isCEDF_fourBlockCEDF (by decide) (by decide)

/-- `fourBlockCEDF 4 2` is a `(65, 4, 4, 1)`-`1`-CEDF in `ZMod 65`. -/
theorem isCEDF_fourBlockCEDF_four_two : IsCEDF 65 4 4 1 1 (fourBlockCEDF 4 2) :=
  isCEDF_fourBlockCEDF (by decide) (by decide)

/-- The two `(65, 4, 4, 1)`-`1`-CEDFs `fourBlockCEDF 4 1` and `fourBlockCEDF 4 2` in `ZMod 65` are
non-equivalent. -/
theorem not_areEquivalentCEDF_fourBlockCEDF_four :
    ¬ AreEquivalentCEDF (fourBlockCEDF 4 1) (fourBlockCEDF 4 2) :=
  not_areEquivalentCEDF_fourBlockCEDF (by decide) (by decide) (by decide) (by decide)

/-- `AreEquivalentZModCEDF` version of `not_areEquivalentCEDF_fourBlockCEDF_four` in `ZMod 65`. -/
theorem not_areEquivalentZModCEDF_fourBlockCEDF_four :
    ¬ AreEquivalentZModCEDF (fourBlockCEDF 4 1) (fourBlockCEDF 4 2) :=
  not_areEquivalentZModCEDF_fourBlockCEDF (by decide) (by decide) (by decide) (by decide)

end FourBlockCEDF

end Papers.arxiv_2504_20959
