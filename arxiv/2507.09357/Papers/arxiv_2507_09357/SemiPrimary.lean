module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2507_09357.IdealDefs

/-!
# Approximate Semi-Primary Ideals

This module formalizes the theory of approximate semi-primary ideals from Section 2.2 of Maram
Almahariq, *"On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces"* (`arXiv:2507.09357v1`).

An approximate ideal `O` of `R` under a probe map `Φ : X → Y` is approximate semi-primary
(`Papers.arxiv_2507_09357.IsApproxSemiPrimaryIdeal`) when its approximate radical
`approxRadical R O` is an approximate prime ideal of `R`. We study rings satisfying the property
`Papers.arxiv_2507_09357.EveryApproxSemiPrimaryIsPrimary` that every approximate semi-primary
ideal is approximate primary, establishing:

1. Pullback preservation of approximate ideals, approximate radicals, approximate prime ideals, and
   approximate semi-primary ideals along `Ideal.Quotient.mk J` with respect to
   `quotientProbe J Φ hΦ`, together with descent of `EveryApproxSemiPrimaryIsPrimary` to quotient
   rings (including quotients by `upperApproxIdeal Φ hO hR_univ`).
2. Radical invariance `approxRadical R W = approxRadical R Q` for any subset `W` sandwiched between
   `Q` and `approxRadical R Q`, and preservation of approximate `approxRadical R Q`-primarity for
   intermediate approximate ideals `Q ⊆ W ⊆ approxRadical R Q` under
   `EveryApproxSemiPrimaryIsPrimary Φ R`.

## Main declarations

* `Papers.arxiv_2507_09357.IsApproxPrimaryIdeal.isApproxSemiPrimaryIdeal_of_isApproxPPrimaryIdeal`
  — every approximate `P`-primary ideal is an approximate semi-primary ideal.
* `Papers.arxiv_2507_09357.IsApproxSemiPrimaryIdeal.isApproxPPrimaryIdeal`,
  `Papers.arxiv_2507_09357.EveryApproxSemiPrimaryIsPrimary.isApproxPPrimaryIdeal`: promoting an
  approximate semi-primary ideal to an approximate `approxRadical R O`-primary ideal.
* `Papers.arxiv_2507_09357.mem_upperApprox_quotientProbe_preimage_iff`,
  `Papers.arxiv_2507_09357.isApproxIdeal_preimage_quotient`,
  `Papers.arxiv_2507_09357.preimage_approxRadical_quotient`,
  `Papers.arxiv_2507_09357.approxRadical_quotient_eq_image`,
  `Papers.arxiv_2507_09357.isApproxPrimeIdeal_preimage_quotient`,
  `Papers.arxiv_2507_09357.isApproxSemiPrimaryIdeal_preimage_quotient`: pullback and image
  identities for approximate ideals and radicals along `Ideal.Quotient.mk J`.
* `Papers.arxiv_2507_09357.EveryApproxSemiPrimaryIsPrimary.quotient`,
  `Papers.arxiv_2507_09357.EveryApproxSemiPrimaryIsPrimary.quotient_univ`,
  `Papers.arxiv_2507_09357.EveryApproxSemiPrimaryIsPrimary.quotient_upperApproxIdeal`,
  `Papers.arxiv_2507_09357.EveryApproxSemiPrimaryIsPrimary.quotient_upperApproxIdeal_of_proper`:
  descent of the property that every approximate semi-primary ideal is approximate primary to
  quotient rings.
* `Papers.arxiv_2507_09357.approxRadical_eq_of_subset_approxRadical`: radical equality
  `approxRadical R W = approxRadical R Q` whenever `Q ⊆ W ⊆ approxRadical R Q`.
* `Papers.arxiv_2507_09357.IsApproxPPrimaryIdeal.of_subset`,
  `Papers.arxiv_2507_09357.isApproxPPrimaryIdeal_of_subset_approxRadical`: intermediate
  approximate ideals `Q ⊆ W ⊆ approxRadical R Q` inherit approximate `approxRadical R Q`-primarity
  when every approximate semi-primary ideal of `R` is approximate primary.

## Source correspondence

* Section 2.2, Definition 9: `IsApproxSemiPrimaryIdeal` (defined in
  `Papers.arxiv_2507_09357.IdealDefs`),
  `IsApproxPrimaryIdeal.isApproxSemiPrimaryIdeal_of_isApproxPPrimaryIdeal`,
  `IsApproxSemiPrimaryIdeal.isApproxPPrimaryIdeal`.
* Section 2.2, Proposition 3, Part 1: `isApproxIdeal_preimage_quotient`,
  `preimage_approxRadical_quotient`, `approxRadical_quotient_eq_image`,
  `isApproxPrimeIdeal_preimage_quotient`, `isApproxSemiPrimaryIdeal_preimage_quotient`,
  `EveryApproxSemiPrimaryIsPrimary.quotient`, `EveryApproxSemiPrimaryIsPrimary.quotient_univ`,
  `EveryApproxSemiPrimaryIsPrimary.quotient_upperApproxIdeal`,
  `EveryApproxSemiPrimaryIsPrimary.quotient_upperApproxIdeal_of_proper`.
* Section 2.2, Proposition 3, Part 2: `approxRadical_eq_of_subset_approxRadical`,
  `IsApproxPPrimaryIdeal.of_subset`, `isApproxPPrimaryIdeal_of_subset_approxRadical`.

## Formalization Notes

* In Proposition 3, Part 1 (`arXiv:2507.09357v1`, `main.tex` line 398), forming the quotient
  approximate ring `R / O` and pulling approximate semi-primary ideals back from the quotient
  require an ambient ideal `J : Ideal X` (such as `upperApproxIdeal Φ hO hR_univ`), coset invariance
  `∀ ⦃x y⦄, x - y ∈ J → Φ x = Φ y` of the probe map `Φ`, negation closure of `R`, and
  multiplicative closure `∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R`; see
  `Papers/arxiv_2507_09357/README.md` (Formalization Notes) and
  `Papers.arxiv_2507_09357.Counterexamples`.
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity
open scoped Papers.arxiv_2507_09357

section SemiPrimaryBasic

/-- Every approximate `P`-primary ideal is an approximate semi-primary ideal. -/
theorem IsApproxPrimaryIdeal.isApproxSemiPrimaryIdeal_of_isApproxPPrimaryIdeal
    {X Y : Type*} [Add X] [Neg X] [Mul X] {Φ : X → Y} {R P Q : Set X}
    (hQ : IsApproxPPrimaryIdeal Φ R P Q) :
    IsApproxSemiPrimaryIdeal Φ R Q := by
  rw [isApproxSemiPrimaryIdeal_iff, hQ.approxRadical_eq]
  exact ⟨hQ.isApproxPrimaryIdeal.isApproxIdeal, hQ.isApproxPrimeIdeal⟩

/-- An approximate semi-primary ideal that is also an approximate primary ideal is an approximate
`approxRadical R Q`-primary ideal. -/
theorem IsApproxSemiPrimaryIdeal.isApproxPPrimaryIdeal
    {X Y : Type*} [Add X] [Neg X] [Mul X] {Φ : X → Y} {R Q : Set X}
    (hQ_sp : IsApproxSemiPrimaryIdeal Φ R Q) (hQ_prim : IsApproxPrimaryIdeal Φ R Q) :
    IsApproxPPrimaryIdeal Φ R (approxRadical R Q) Q :=
  isApproxPPrimaryIdeal_iff.mpr ⟨hQ_prim, hQ_sp.approxRadical_isApproxPrimeIdeal, rfl⟩

/-- When every approximate semi-primary ideal of `R` is approximate primary, any approximate
semi-primary ideal `O` of `R` is an approximate `approxRadical R O`-primary ideal. -/
theorem EveryApproxSemiPrimaryIsPrimary.isApproxPPrimaryIdeal
    {X Y : Type*} [Add X] [Neg X] [Mul X] {Φ : X → Y} {R O : Set X}
    (hSP : EveryApproxSemiPrimaryIsPrimary Φ R) (hO : IsApproxSemiPrimaryIdeal Φ R O) :
    IsApproxPPrimaryIdeal Φ R (approxRadical R O) O :=
  hO.isApproxPPrimaryIdeal (everyApproxSemiPrimaryIsPrimary_iff.mp hSP hO)

/-- In a semigroup, any subset `W` satisfying `Q ⊆ W` and `W ⊆ approxRadical R Q` has the same
approximate radical inside `R` as `Q`. -/
theorem approxRadical_eq_of_subset_approxRadical {X : Type*} [Semigroup X]
    {R Q W : Set X} (hQW : Q ⊆ W) (hWrQ : W ⊆ approxRadical R Q) :
    approxRadical R W = approxRadical R Q := by
  refine Set.Subset.antisymm ?_ (approxRadical_mono_right R hQW)
  intro s hs
  rcases mem_approxRadical_iff.mp hs with ⟨hsR, n, hsnW⟩
  rcases mem_approxRadical_iff.mp (hWrQ hsnW) with ⟨-, m, hsnmQ⟩
  exact mem_approxRadical_iff.mpr ⟨hsR, n * m, by rwa [posPow_mul]⟩

/-- When every approximate semi-primary ideal of `R` is approximate primary, if `Q` is an
approximate `P`-primary ideal of `R` and `W` is an approximate ideal of `R` satisfying `Q ⊆ W` and
`W ⊆ P`, then `W` is also an approximate `P`-primary ideal of `R`. -/
theorem IsApproxPPrimaryIdeal.of_subset {X Y : Type*} [Add X] [Neg X] [Semigroup X]
    {Φ : X → Y} {R P Q W : Set X}
    (hQ : IsApproxPPrimaryIdeal Φ R P Q)
    (hSP : EveryApproxSemiPrimaryIsPrimary Φ R)
    (hW : IsApproxIdeal Φ R W)
    (hQW : Q ⊆ W)
    (hWP : W ⊆ P) :
    IsApproxPPrimaryIdeal Φ R P W := by
  have hWrQ : W ⊆ approxRadical R Q := hQ.approxRadical_eq.symm ▸ hWP
  have hrad : approxRadical R W = P :=
    (approxRadical_eq_of_subset_approxRadical hQW hWrQ).trans hQ.approxRadical_eq
  have hW_sp : IsApproxSemiPrimaryIdeal Φ R W :=
    isApproxSemiPrimaryIdeal_iff.mpr ⟨hW, hrad.symm ▸ hQ.isApproxPrimeIdeal⟩
  exact isApproxPPrimaryIdeal_iff.mpr
    ⟨everyApproxSemiPrimaryIsPrimary_iff.mp hSP hW_sp, hQ.isApproxPrimeIdeal, hrad⟩

/-- When every approximate semi-primary ideal of `R` is approximate primary, any approximate ideal
`W` of `R` satisfying `Q ⊆ W ⊆ approxRadical R Q` for an approximate `approxRadical R Q`-primary
ideal `Q` is itself an approximate `approxRadical R Q`-primary ideal of `R`. -/
theorem isApproxPPrimaryIdeal_of_subset_approxRadical
    {X Y : Type*} [Add X] [Neg X] [Semigroup X] {Φ : X → Y} {R Q W : Set X}
    (hSP : EveryApproxSemiPrimaryIsPrimary Φ R)
    (hQ : IsApproxPPrimaryIdeal Φ R (approxRadical R Q) Q)
    (hW : IsApproxIdeal Φ R W)
    (hQW : Q ⊆ W)
    (hWrQ : W ⊆ approxRadical R Q) :
    IsApproxPPrimaryIdeal Φ R (approxRadical R Q) W :=
  hQ.of_subset hSP hW hQW hWrQ

end SemiPrimaryBasic

section QuotientSemiPrimary

private lemma image_inter_preimage_eq {α β : Type*} {f : α → β} {S : Set α} {T : Set β}
    (hT : T ⊆ f '' S) : f '' (S ∩ f ⁻¹' T) = T := by
  refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, ⟨-, hxT⟩, rfl⟩
    exact hxT
  · rcases hT hy with ⟨x, hxS, rfl⟩
    exact ⟨x, ⟨hxS, hy⟩, rfl⟩

section GeneralQuotient

variable {X Y : Type*} [CommRing X]

/-- For any subset `IQ ⊆ Ideal.Quotient.mk J '' R`, a coset `Ideal.Quotient.mk J x` belongs to
`(ofFeature (quotientProbe J Φ hΦ)).closure IQ` if and only if `x` belongs to
`(ofFeature Φ).closure (R ∩ Ideal.Quotient.mk J ⁻¹' IQ)`. -/
theorem mem_upperApprox_quotientProbe_preimage_iff (J : Ideal X) {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ J → Φ x = Φ y) {R : Set X} {IQ : Set (X ⧸ J)}
    (hIQ : IQ ⊆ Ideal.Quotient.mk J '' R) {x : X} :
    Ideal.Quotient.mk J x ∈ (ofFeature (quotientProbe J Φ hΦ)).closure IQ ↔
      x ∈ (ofFeature Φ).closure (R ∩ Ideal.Quotient.mk J ⁻¹' IQ) := by
  conv_lhs => rw [← image_inter_preimage_eq hIQ]
  exact mem_upperApprox_quotientProbe_mk_iff J Φ hΦ

/-- Pulling back an approximate ideal `IQ` of `Ideal.Quotient.mk J '' R` under
`quotientProbe J Φ hΦ` to `R` yields an approximate ideal `R ∩ Ideal.Quotient.mk J ⁻¹' IQ` of `R`,
provided `R` is closed under negation. -/
theorem isApproxIdeal_preimage_quotient (J : Ideal X) {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ J → Φ x = Φ y) {R : Set X}
    (hR_neg : ∀ ⦃a⦄, a ∈ R → -a ∈ R) {IQ : Set (X ⧸ J)}
    (hIQ : IsApproxIdeal (quotientProbe J Φ hΦ) (Ideal.Quotient.mk J '' R) IQ) :
    IsApproxIdeal Φ R (R ∩ Ideal.Quotient.mk J ⁻¹' IQ) := by
  refine isApproxIdeal_iff.mpr ⟨Set.inter_subset_left, ?_, ?_, ?_, ?_⟩
  · rcases hIQ.nonempty with ⟨q, hq⟩
    rcases hIQ.subset hq with ⟨x, hxR, rfl⟩
    exact ⟨x, hxR, hq⟩
  · intro a b ha hb
    rw [← mem_upperApprox_quotientProbe_preimage_iff J hΦ hIQ.subset, map_add]
    exact hIQ.add_mem_upperApprox ha.2 hb.2
  · intro a ha
    refine ⟨hR_neg ha.1, ?_⟩
    change Ideal.Quotient.mk J (-a) ∈ IQ
    rw [map_neg]
    exact hIQ.neg_mem ha.2
  · intro r a hr ha
    rw [← mem_upperApprox_quotientProbe_preimage_iff J hΦ hIQ.subset, map_mul]
    exact hIQ.mul_mem_upperApprox ⟨r, hr, rfl⟩ ha.2

/-- For a multiplicatively closed subset `R`, intersecting `R` with the preimage along
`Ideal.Quotient.mk J` commutes with taking the approximate radical. -/
theorem preimage_approxRadical_quotient (J : Ideal X) {R : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) (IQ : Set (X ⧸ J)) :
    R ∩ Ideal.Quotient.mk J ⁻¹' approxRadical (Ideal.Quotient.mk J '' R) IQ =
      approxRadical R (R ∩ Ideal.Quotient.mk J ⁻¹' IQ) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_approxRadical_iff]
  constructor
  · rintro ⟨hxR, -, n, hn⟩
    rw [← map_posPow] at hn
    exact ⟨hxR, n, posPow_mem_of_mul_closed hR_mul hxR n, hn⟩
  · rintro ⟨hxR, n, -, hn⟩
    rw [map_posPow] at hn
    exact ⟨hxR, ⟨x, hxR, rfl⟩, n, hn⟩

/-- For a multiplicatively closed subset `R`, the approximate radical of `IQ` inside
`Ideal.Quotient.mk J '' R` equals the image along `Ideal.Quotient.mk J` of the approximate radical
of `R ∩ Ideal.Quotient.mk J ⁻¹' IQ` inside `R`. -/
theorem approxRadical_quotient_eq_image (J : Ideal X) {R : Set X}
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) (IQ : Set (X ⧸ J)) :
    approxRadical (Ideal.Quotient.mk J '' R) IQ =
      Ideal.Quotient.mk J '' approxRadical R (R ∩ Ideal.Quotient.mk J ⁻¹' IQ) := by
  ext q
  simp only [mem_approxRadical_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨⟨x, hxR, rfl⟩, n, hn⟩
    rw [← map_posPow] at hn
    exact ⟨x, ⟨hxR, n, posPow_mem_of_mul_closed hR_mul hxR n, hn⟩, rfl⟩
  · rintro ⟨x, ⟨hxR, n, -, hn⟩, rfl⟩
    rw [map_posPow] at hn
    exact ⟨⟨x, hxR, rfl⟩, n, hn⟩

/-- Pulling back an approximate prime ideal `PQ` of `Ideal.Quotient.mk J '' R` under
`quotientProbe J Φ hΦ` to `R` yields an approximate prime ideal
`R ∩ Ideal.Quotient.mk J ⁻¹' PQ` of `R`, provided `R` is closed under negation. -/
theorem isApproxPrimeIdeal_preimage_quotient (J : Ideal X) {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ J → Φ x = Φ y) {R : Set X}
    (hR_neg : ∀ ⦃a⦄, a ∈ R → -a ∈ R) {PQ : Set (X ⧸ J)}
    (hPQ : IsApproxPrimeIdeal (quotientProbe J Φ hΦ) (Ideal.Quotient.mk J '' R) PQ) :
    IsApproxPrimeIdeal Φ R (R ∩ Ideal.Quotient.mk J ⁻¹' PQ) := by
  refine isApproxPrimeIdeal_iff.mpr
    ⟨isApproxIdeal_preimage_quotient J hΦ hR_neg hPQ.isApproxIdeal, ?_⟩
  intro a b ha hb hab
  rw [← mem_upperApprox_quotientProbe_preimage_iff J hΦ hPQ.isApproxIdeal.subset, map_mul] at hab
  rcases hPQ.mem_or_mem ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab with haPQ | hbPQ
  · exact Or.inl ⟨ha, haPQ⟩
  · exact Or.inr ⟨hb, hbPQ⟩

/-- Pulling back an approximate semi-primary ideal `IQ` of `Ideal.Quotient.mk J '' R` under
`quotientProbe J Φ hΦ` to `R` yields an approximate semi-primary ideal
`R ∩ Ideal.Quotient.mk J ⁻¹' IQ` of `R`, provided `R` is closed under negation and
multiplication. -/
theorem isApproxSemiPrimaryIdeal_preimage_quotient (J : Ideal X) {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ J → Φ x = Φ y) {R : Set X}
    (hR_neg : ∀ ⦃a⦄, a ∈ R → -a ∈ R)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) {IQ : Set (X ⧸ J)}
    (hIQ : IsApproxSemiPrimaryIdeal (quotientProbe J Φ hΦ) (Ideal.Quotient.mk J '' R) IQ) :
    IsApproxSemiPrimaryIdeal Φ R (R ∩ Ideal.Quotient.mk J ⁻¹' IQ) := by
  refine isApproxSemiPrimaryIdeal_iff.mpr
    ⟨isApproxIdeal_preimage_quotient J hΦ hR_neg hIQ.isApproxIdeal, ?_⟩
  rw [← preimage_approxRadical_quotient J hR_mul IQ]
  exact isApproxPrimeIdeal_preimage_quotient J hΦ hR_neg hIQ.approxRadical_isApproxPrimeIdeal

/-- If every approximate semi-primary ideal of `R` is approximate primary, and `R` is closed under
negation and multiplication, then the quotient `Ideal.Quotient.mk J '' R` under
`quotientProbe J Φ hΦ` also has the property that every approximate semi-primary ideal is
approximate primary. -/
theorem EveryApproxSemiPrimaryIsPrimary.quotient (J : Ideal X) {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ J → Φ x = Φ y) {R : Set X}
    (hR_neg : ∀ ⦃a⦄, a ∈ R → -a ∈ R)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hSP : EveryApproxSemiPrimaryIsPrimary Φ R) :
    EveryApproxSemiPrimaryIsPrimary (quotientProbe J Φ hΦ) (Ideal.Quotient.mk J '' R) := by
  refine everyApproxSemiPrimaryIsPrimary_iff.mpr fun IQ hIQ ↦ ?_
  have hI_prim : IsApproxPrimaryIdeal Φ R (R ∩ Ideal.Quotient.mk J ⁻¹' IQ) :=
    everyApproxSemiPrimaryIsPrimary_iff.mp hSP
      (isApproxSemiPrimaryIdeal_preimage_quotient J hΦ hR_neg hR_mul hIQ)
  refine isApproxPrimaryIdeal_iff.mpr ⟨hIQ.isApproxIdeal, ?_⟩
  rintro _ _ ⟨x, hxR, rfl⟩ ⟨y, hyR, rfl⟩ hxy
  rw [← map_mul, mem_upperApprox_quotientProbe_preimage_iff J hΦ hIQ.isApproxIdeal.subset] at hxy
  rcases hI_prim.mem_or_exists_posPow_mem hxR hyR hxy with ⟨-, hxIQ⟩ | ⟨n, -, hynIQ⟩
  · exact Or.inl hxIQ
  · exact Or.inr ⟨n, by rw [← map_posPow]; exact hynIQ⟩

/-- On the full ambient commutative ring `Set.univ`, `EveryApproxSemiPrimaryIsPrimary` descends to
any quotient `X ⧸ J` whenever `Φ` is constant on cosets of `J`. -/
theorem EveryApproxSemiPrimaryIsPrimary.quotient_univ (J : Ideal X) {Φ : X → Y}
    (hΦ : ∀ ⦃x y⦄, x - y ∈ J → Φ x = Φ y)
    (hSP : EveryApproxSemiPrimaryIsPrimary Φ (Set.univ : Set X)) :
    EveryApproxSemiPrimaryIsPrimary (quotientProbe J Φ hΦ) (Set.univ : Set (X ⧸ J)) := by
  have hmk : Ideal.Quotient.mk J '' (Set.univ : Set X) = Set.univ :=
    Set.image_univ_of_surjective Ideal.Quotient.mk_surjective
  rw [← hmk]
  exact hSP.quotient J hΦ (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)

end GeneralQuotient

section UpperApproxQuotient

variable {X Y : Type*} [CommRing X] [Ring Y]

/-- For a multiplicatively closed approximate commutative ring `R` under a ring homomorphism
`Φ : X →+* Y` with `(ofFeature Φ).closure R = Set.univ` and an approximate ideal `O` of `R` such
that `Φ` is constant on cosets of `(ofFeature Φ).closure O`, `EveryApproxSemiPrimaryIsPrimary`
descends from `R` to the quotient modulo `upperApproxIdeal Φ hO hR_univ`. -/
theorem EveryApproxSemiPrimaryIsPrimary.quotient_upperApproxIdeal (Φ : X →+* Y) {R O : Set X}
    (hR : IsApproxCommRing Φ R)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hR_univ : (ofFeature Φ).closure R = Set.univ)
    (hO : IsApproxIdeal Φ R O)
    (hΦ_ker : ∀ ⦃x y⦄, x - y ∈ (ofFeature Φ).closure O → Φ x = Φ y)
    (hSP : EveryApproxSemiPrimaryIsPrimary Φ R) :
    EveryApproxSemiPrimaryIsPrimary
      (quotientProbe (upperApproxIdeal Φ hO hR_univ) Φ
        (fun _ _ hxy ↦ hΦ_ker ((mem_upperApproxIdeal_iff Φ hO hR_univ).mp hxy)))
      (Ideal.Quotient.mk (upperApproxIdeal Φ hO hR_univ) '' R) :=
  hSP.quotient (upperApproxIdeal Φ hO hR_univ)
    (fun _ _ hxy ↦ hΦ_ker ((mem_upperApproxIdeal_iff Φ hO hR_univ).mp hxy))
    (fun _ ha ↦ hR.isApproxRing.neg_mem ha) hR_mul

/-- Specialization of `EveryApproxSemiPrimaryIsPrimary.quotient_upperApproxIdeal` to an
approximate proper ideal `O` of `R`. -/
theorem EveryApproxSemiPrimaryIsPrimary.quotient_upperApproxIdeal_of_proper (Φ : X →+* Y)
    {R O : Set X} (hR : IsApproxCommRing Φ R)
    (hR_mul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R)
    (hR_univ : (ofFeature Φ).closure R = Set.univ)
    (hO : IsApproxProperIdeal Φ R O)
    (hΦ_ker : ∀ ⦃x y⦄, x - y ∈ (ofFeature Φ).closure O → Φ x = Φ y)
    (hSP : EveryApproxSemiPrimaryIsPrimary Φ R) :
    EveryApproxSemiPrimaryIsPrimary
      (quotientProbe (upperApproxIdeal Φ hO.isApproxIdeal hR_univ) Φ
        (fun _ _ hxy ↦ hΦ_ker ((mem_upperApproxIdeal_iff Φ hO.isApproxIdeal hR_univ).mp hxy)))
      (Ideal.Quotient.mk (upperApproxIdeal Φ hO.isApproxIdeal hR_univ) '' R) :=
  hSP.quotient_upperApproxIdeal Φ hR hR_mul hR_univ hO.isApproxIdeal hΦ_ker

end UpperApproxQuotient

end QuotientSemiPrimary

end Papers.arxiv_2507_09357
