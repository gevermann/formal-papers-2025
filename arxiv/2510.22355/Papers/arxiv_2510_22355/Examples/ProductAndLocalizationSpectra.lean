module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.RingTheory.KrullDimension.Product
public import Mathlib.RingTheory.Localization.Ideal
public import Papers.arxiv_2510_22355.PosetForests

/-!
# Prime Spectra of Finite Products and Localizations, and Forest Separation Bridges

This module formalizes the finite-product and localization prime-spectrum homeomorphisms, binary
product order-component decompositions, and prime-spectrum forest separation bridges from Section 3
of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`,
under standard Lean axioms:

1. **Prime spectra of finite products and localizations**:
   `piPrimeSpectrumHomeomorph` (`PrimeSpectrum (∀ i, R i) ≃ₜ Σ i, PrimeSpectrum (R i)`) and
   `localizationPrimeSpectrumHomeomorph`
   (`PrimeSpectrum S ≃ₜ {p : PrimeSpectrum R // Disjoint (M : Set R) p.asIdeal}`).
2. **Binary product order-component decompositions and forest separation bridges**:
   the disjoint order-component decomposition `prodSpectrumLeft R₁ R₂ ∪ prodSpectrumRight R₁ R₂` of
   `PrimeSpectrum (R₁ × R₂)`, tree/dual-tree preservation across product summands, and the
   `PrimeSpectrum` separation transfer theorems from `PosetForests`.

## Main declarations

- `Papers.«arxiv-2510.22355».piPrimeSpectrumHomeomorph`,
  `Papers.«arxiv-2510.22355».localizationPrimeSpectrumHomeomorph`.
- `Papers.«arxiv-2510.22355».prodSpectrumLeft`,
  `Papers.«arxiv-2510.22355».prodSpectrumRight`,
  `Papers.«arxiv-2510.22355».prodSpectrumLeft_union_right`,
  `Papers.«arxiv-2510.22355».disjoint_prodSpectrumLeft_right`,
  `Papers.«arxiv-2510.22355».isOrderComponent_prodSpectrumLeft`,
  `Papers.«arxiv-2510.22355».isOrderComponent_prodSpectrumRight`,
  `Papers.«arxiv-2510.22355».natCard_primeSpectrum_prod`.
- `Papers.«arxiv-2510.22355».tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_treeForest`,
  `Papers.«arxiv-2510.22355».tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_dualTree`
  (and single-component corollaries
  `tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_isTreePoset`,
  `tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_isDualTreePoset`).

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 2154--2171):
  - Lemma 3.20 (`\label{localization-AM}`, lines 2154--2171): `piPrimeSpectrumHomeomorph`,
    `localizationPrimeSpectrumHomeomorph`, `prodSpectrumLeft`, `prodSpectrumRight`,
    `tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_treeForest`,
    `tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_dualTree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal
open Topology TopologicalSpace

section ProductAndLocalizationSpectra

private lemma evalRingHom_surjective {ι : Type*} (R : ι → Type*)
    [∀ i, CommSemiring (R i)] (i : ι) : Function.Surjective (Pi.evalRingHom R i) := by
  classical
  exact fun r ↦ ⟨Function.update 0 i r, by simp⟩

private lemma comap_map_evalRingHom_of_mem {ι : Type*} [DecidableEq ι] (R : ι → Type*)
    [∀ i, CommSemiring (R i)] (p : PrimeSpectrum (∀ j, R j)) (i : ι)
    (hei : Function.update (1 : ∀ j, R j) i 0 ∈ p.asIdeal) :
    (p.asIdeal.map (Pi.evalRingHom R i)).comap (Pi.evalRingHom R i) = p.asIdeal ∧
      (p.asIdeal.map (Pi.evalRingHom R i)).IsPrime := by
  let π := Pi.evalRingHom R i
  have hπ : Function.Surjective π := evalRingHom_surjective R i
  have hcomap : (p.asIdeal.map π).comap π = p.asIdeal := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective π hπ]
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨a, ha, hxa⟩
    have hpi : x * Pi.single i (1 : R i) = a * Pi.single i (1 : R i) := by
      ext j
      by_cases h : i = j
      · subst h; simp [show x i = a i from hxa.symm]
      · simp [Pi.single_eq_of_ne (Ne.symm h)]
    have hpart : Pi.single i (1 : R i) + Function.update (1 : ∀ j, R j) i 0 = 1 := by
      ext j
      by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne (Ne.symm h), Function.update_of_ne (Ne.symm h)]
    have hsum : x = a * Pi.single i (1 : R i) + x * Function.update (1 : ∀ j, R j) i 0 := by
      calc x = x * (Pi.single i (1 : R i) + Function.update (1 : ∀ j, R j) i 0) := by
              rw [hpart, mul_one]
        _ = x * Pi.single i (1 : R i) + x * Function.update (1 : ∀ j, R j) i 0 := mul_add _ _ _
        _ = a * Pi.single i (1 : R i) + x * Function.update (1 : ∀ j, R j) i 0 := by rw [hpi]
    exact hsum ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_right _ ha) (p.asIdeal.mul_mem_left _ hei)
  refine ⟨hcomap, fun htop ↦ p.isPrime.ne_top ?_, fun {u v} huv ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one, ← hcomap, Ideal.mem_comap, map_one, htop]
    exact Submodule.mem_top
  · obtain ⟨a, rfl⟩ := hπ u
    obtain ⟨b, rfl⟩ := hπ v
    rw [← map_mul] at huv
    exact (p.isPrime.mem_or_mem (hcomap ▸ huv)).imp
      (fun ha ↦ Ideal.mem_map_of_mem π ha) (fun hb ↦ Ideal.mem_map_of_mem π hb)

private theorem sigmaToPi_bijective_commSemiring {ι : Type*} [Finite ι] (R : ι → Type*)
    [∀ i, CommSemiring (R i)] : Function.Bijective (PrimeSpectrum.sigmaToPi R) := by
  classical
  cases nonempty_fintype ι
  refine ⟨PrimeSpectrum.sigmaToPi_injective R, fun p ↦ ?_⟩
  let e (i : ι) : ∀ j, R j := Function.update 1 i 0
  have hprod : ∏ i : ι, e i = 0 := by
    ext j
    rw [Finset.prod_apply, Pi.zero_apply, Finset.prod_eq_zero (Finset.mem_univ j)]
    simp [e]
  obtain ⟨i, hei⟩ : ∃ i, e i ∈ p.asIdeal := by
    simpa [← hprod, Ideal.IsPrime.prod_mem_iff] using p.asIdeal.zero_mem
  obtain ⟨hcomap, hq_prime⟩ := comap_map_evalRingHom_of_mem R p i hei
  exact ⟨⟨i, ⟨p.asIdeal.map (Pi.evalRingHom R i), hq_prime⟩⟩, PrimeSpectrum.ext hcomap⟩

private lemma comap_evalRingHom_basicOpen_commSemiring {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, CommSemiring (R i)] (i : ι) (f : R i) :
    PrimeSpectrum.comap (Pi.evalRingHom R i) ''
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (R i))) =
      (PrimeSpectrum.basicOpen (Pi.single i f) : Set (PrimeSpectrum (∀ j, R j))) := by
  ext p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    simpa [PrimeSpectrum.mem_basicOpen] using hq
  · let e : ∀ j, R j := Function.update 1 i 0
    have hmul0 : Pi.single i f * e = 0 := by
      ext j
      by_cases h : i = j
      · subst h; simp [e]
      · simp [Pi.single_eq_of_ne (Ne.symm h)]
    have hei : e ∈ p.asIdeal :=
      (p.isPrime.mem_or_mem_of_mul_eq_zero hmul0).resolve_left
        (by simpa [PrimeSpectrum.mem_basicOpen] using hp)
    obtain ⟨hcomap, hq_prime⟩ := comap_map_evalRingHom_of_mem R p i hei
    refine ⟨⟨p.asIdeal.map (Pi.evalRingHom R i), hq_prime⟩, ?_, PrimeSpectrum.ext hcomap⟩
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro hf
    apply hp
    rw [← hcomap, Ideal.mem_comap]
    simpa using hf

private theorem isOpenEmbedding_sigmaToPi_commSemiring {ι : Type*} (R : ι → Type*)
    [∀ i, CommSemiring (R i)] : IsOpenEmbedding (PrimeSpectrum.sigmaToPi R) := by
  classical
  refine .of_continuous_injective_isOpenMap ?_ (PrimeSpectrum.sigmaToPi_injective R) ?_
  · rw [continuous_sigma_iff]
    exact fun i ↦ PrimeSpectrum.continuous_comap (Pi.evalRingHom R i)
  · rw [isOpenMap_sigma]
    intro i
    simp only [PrimeSpectrum.sigmaToPi_apply,
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpenMap_iff]
    rintro - ⟨f, rfl⟩
    rw [comap_evalRingHom_basicOpen_commSemiring R i f]
    exact PrimeSpectrum.isOpen_basicOpen

/-- For any finite family `R : ι → Type*` of commutative semirings, `PrimeSpectrum (∀ i, R i)` is
homeomorphic to the disjoint union `Σ i, PrimeSpectrum (R i)`. -/
noncomputable def piPrimeSpectrumHomeomorph {ι : Type*} [Finite ι] (R : ι → Type*)
    [∀ i, CommSemiring (R i)] : PrimeSpectrum (∀ i, R i) ≃ₜ Σ i, PrimeSpectrum (R i) :=
  ((isOpenEmbedding_sigmaToPi_commSemiring R).toHomeomorphOfSurjective
    (sigmaToPi_bijective_commSemiring R).surjective).symm

/-- Applying `(piPrimeSpectrumHomeomorph R).symm` to `⟨i, p⟩` yields
`PrimeSpectrum.comap (Pi.evalRingHom R i) p`. -/
@[simp]
theorem piPrimeSpectrumHomeomorph_symm_apply {ι : Type*} [Finite ι] (R : ι → Type*)
    [∀ i, CommSemiring (R i)] (x : Σ i, PrimeSpectrum (R i)) :
    (piPrimeSpectrumHomeomorph R).symm x = PrimeSpectrum.comap (Pi.evalRingHom R x.1) x.2 := by
  rfl

/-- For any localization `S` of a commutative semiring `R` at a submonoid `M`, `PrimeSpectrum S`
is homeomorphic to `{p : PrimeSpectrum R // Disjoint (M : Set R) p.asIdeal}` via `comap`. -/
noncomputable def localizationPrimeSpectrumHomeomorph {R : Type*} [CommSemiring R]
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] :
    PrimeSpectrum S ≃ₜ {p : PrimeSpectrum R // Disjoint (M : Set R) p.asIdeal} :=
  (PrimeSpectrum.localization_comap_isEmbedding S M).toHomeomorph.trans
    (Homeomorph.setCongr (PrimeSpectrum.localization_comap_range S M))

/-- The underlying point of `localizationPrimeSpectrumHomeomorph M S p` is
`PrimeSpectrum.comap (algebraMap R S) p`. -/
@[simp]
theorem localizationPrimeSpectrumHomeomorph_apply {R : Type*} [CommSemiring R] (M : Submonoid R)
    (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] (p : PrimeSpectrum S) :
    (localizationPrimeSpectrumHomeomorph M S p : PrimeSpectrum R) =
      PrimeSpectrum.comap (algebraMap R S) p := by
  rfl

private lemma isTreePoset_range_orderEmbedding {Q P : Type*} [PartialOrder Q] [PartialOrder P]
    (f : Q ↪o P) {n : ℕ} :
    IsTreePoset n (Set.range f) ↔ IsTreePoset n (Set.univ : Set Q) := by
  rw [isTreePoset_iff, isTreePoset_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨m, rfl⟩, hle, hcard, hincomp⟩
    let g : {x : Q // x ∈ (Set.univ : Set Q) ∧ x ≠ m} →
        {y : P // y ∈ Set.range f ∧ y ≠ f m} :=
      fun x ↦ ⟨f x.1, ⟨x.1, rfl⟩, fun h ↦ x.2.2 (f.injective h)⟩
    have hbij : Function.Bijective g :=
      ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
        fun ⟨_, ⟨x, rfl⟩, hne⟩ ↦ ⟨⟨x, trivial, fun h ↦ hne (congrArg f h)⟩, rfl⟩⟩
    exact ⟨m, trivial, fun x _ ↦ f.le_iff_le.mp (hle (f x) ⟨x, rfl⟩),
      (Nat.card_congr (Equiv.ofBijective g hbij)).trans hcard,
      fun a _ ham b _ hbm hab ↦ f.injective
        (hincomp (f a) ⟨a, rfl⟩ (fun h ↦ ham (f.injective h))
          (f b) ⟨b, rfl⟩ (fun h ↦ hbm (f.injective h)) (f.le_iff_le.mpr hab))⟩
  · rintro ⟨m, _, hle, hcard, hincomp⟩
    let g : {x : Q // x ∈ (Set.univ : Set Q) ∧ x ≠ m} →
        {y : P // y ∈ Set.range f ∧ y ≠ f m} :=
      fun x ↦ ⟨f x.1, ⟨x.1, rfl⟩, fun h ↦ x.2.2 (f.injective h)⟩
    have hbij : Function.Bijective g :=
      ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
        fun ⟨_, ⟨x, rfl⟩, hne⟩ ↦ ⟨⟨x, trivial, fun h ↦ hne (congrArg f h)⟩, rfl⟩⟩
    refine ⟨f m, ⟨m, rfl⟩, ?_, (Nat.card_congr (Equiv.ofBijective g hbij).symm).trans hcard, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact f.le_iff_le.mpr (hle x trivial)
    · rintro _ ⟨a, rfl⟩ ha _ ⟨b, rfl⟩ hb hab
      exact congrArg f (hincomp a trivial (fun h ↦ ha (congrArg f h))
        b trivial (fun h ↦ hb (congrArg f h)) (f.le_iff_le.mp hab))

private lemma isDualTreePoset_range_orderEmbedding {Q P : Type*} [PartialOrder Q] [PartialOrder P]
    (f : Q ↪o P) {n : ℕ} :
    IsDualTreePoset n (Set.range f) ↔ IsDualTreePoset n (Set.univ : Set Q) := by
  rw [isDualTreePoset_iff_isTreePoset_dual, isDualTreePoset_iff_isTreePoset_dual]
  have hrng : OrderDual.ofDual ⁻¹' Set.range f = Set.range f.dual := by
    ext y
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨OrderDual.toDual a, OrderDual.ofDual_inj.mp ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨OrderDual.ofDual a, congrArg OrderDual.ofDual ha⟩⟩
  have huniv : OrderDual.ofDual ⁻¹' (Set.univ : Set Q) = Set.univ := rfl
  rw [hrng, huniv, isTreePoset_range_orderEmbedding f.dual]

private noncomputable def prodLeftOrderEmb (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    PrimeSpectrum R₁ ↪o PrimeSpectrum (R₁ × R₂) :=
  (OrderEmbedding.ofMapLEIff (Sum.inl : PrimeSpectrum R₁ → PrimeSpectrum R₁ ⊕ PrimeSpectrum R₂)
    fun _ _ ↦ Sum.inl_le_inl_iff).trans
    (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm.toOrderEmbedding

private noncomputable def prodRightOrderEmb (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    PrimeSpectrum R₂ ↪o PrimeSpectrum (R₁ × R₂) :=
  (OrderEmbedding.ofMapLEIff (Sum.inr : PrimeSpectrum R₂ → PrimeSpectrum R₁ ⊕ PrimeSpectrum R₂)
    fun _ _ ↦ Sum.inr_le_inr_iff).trans
    (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm.toOrderEmbedding

/-- Left summand subset of `PrimeSpectrum (R₁ × R₂)` under `PrimeSpectrum.primeSpectrumProd`. -/
noncomputable def prodSpectrumLeft (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    Set (PrimeSpectrum (R₁ × R₂)) :=
  (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm '' Set.range Sum.inl

/-- Right summand subset of `PrimeSpectrum (R₁ × R₂)` under `PrimeSpectrum.primeSpectrumProd`. -/
noncomputable def prodSpectrumRight (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    Set (PrimeSpectrum (R₁ × R₂)) :=
  (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm '' Set.range Sum.inr

/-- Explicit unfolding of `prodSpectrumLeft`. -/
theorem prodSpectrumLeft_def (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    prodSpectrumLeft R₁ R₂ =
      (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm '' Set.range Sum.inl := by rfl

/-- Explicit unfolding of `prodSpectrumRight`. -/
theorem prodSpectrumRight_def (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    prodSpectrumRight R₁ R₂ =
      (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm '' Set.range Sum.inr := by rfl

private lemma prodSpectrumLeft_eq_range (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    prodSpectrumLeft R₁ R₂ = Set.range (prodLeftOrderEmb R₁ R₂) := by
  ext z; simp [prodSpectrumLeft_def, prodLeftOrderEmb]

private lemma prodSpectrumRight_eq_range (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    prodSpectrumRight R₁ R₂ = Set.range (prodRightOrderEmb R₁ R₂) := by
  ext z; simp [prodSpectrumRight_def, prodRightOrderEmb]

/-- `prodSpectrumLeft R₁ R₂` and `prodSpectrumRight R₁ R₂` cover `PrimeSpectrum (R₁ × R₂)`. -/
theorem prodSpectrumLeft_union_right (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    prodSpectrumLeft R₁ R₂ ∪ prodSpectrumRight R₁ R₂ = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true, prodSpectrumLeft_def, prodSpectrumRight_def,
    Set.mem_image, Set.mem_range]
  rcases h : PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂ p with q | q
  · exact Or.inl ⟨Sum.inl q, ⟨q, rfl⟩,
      by rw [← h, OrderIso.symm_apply_apply]⟩
  · exact Or.inr ⟨Sum.inr q, ⟨q, rfl⟩,
      by rw [← h, OrderIso.symm_apply_apply]⟩

/-- `prodSpectrumLeft R₁ R₂` and `prodSpectrumRight R₁ R₂` are disjoint. -/
theorem disjoint_prodSpectrumLeft_right (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    Disjoint (prodSpectrumLeft R₁ R₂) (prodSpectrumRight R₁ R₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨_, ⟨q, rfl⟩, h⟩
  exact Sum.inl_ne_inr ((PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm.injective h.symm)

private lemma isOrderComponent_range_inl {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂] :
    IsOrderComponent (Set.range (Sum.inl : P₁ → P₁ ⊕ P₂)) := by
  rw [isOrderComponent_iff]
  rintro _ ⟨a, rfl⟩ y hy hrel
  rcases y with b | b
  · exact hy ⟨b, rfl⟩
  · exact hrel.elim Sum.not_inl_le_inr Sum.not_inr_le_inl

private lemma isOrderComponent_range_inr {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂] :
    IsOrderComponent (Set.range (Sum.inr : P₂ → P₁ ⊕ P₂)) := by
  rw [isOrderComponent_iff]
  rintro _ ⟨b, rfl⟩ y hy hrel
  rcases y with a | a
  · exact hrel.elim Sum.not_inr_le_inl Sum.not_inl_le_inr
  · exact hy ⟨a, rfl⟩

/-- `prodSpectrumLeft R₁ R₂` is an order component of `PrimeSpectrum (R₁ × R₂)`. -/
theorem isOrderComponent_prodSpectrumLeft (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    IsOrderComponent (prodSpectrumLeft R₁ R₂) :=
  isOrderComponent_range_inl.map_orderIso (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm

/-- `prodSpectrumRight R₁ R₂` is an order component of `PrimeSpectrum (R₁ × R₂)`. -/
theorem isOrderComponent_prodSpectrumRight (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂] :
    IsOrderComponent (prodSpectrumRight R₁ R₂) :=
  isOrderComponent_range_inr.map_orderIso (PrimeSpectrum.primeSpectrumProdOrderIso R₁ R₂).symm

/-- `prodSpectrumLeft R₁ R₂` is a tree poset $\mathcal{T}_n$ iff `PrimeSpectrum R₁` is. -/
theorem isTreePoset_prodSpectrumLeft_iff {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {n : ℕ} : IsTreePoset n (prodSpectrumLeft R₁ R₂) ↔
      IsTreePoset n (Set.univ : Set (PrimeSpectrum R₁)) := by
  rw [prodSpectrumLeft_eq_range, isTreePoset_range_orderEmbedding]

/-- `prodSpectrumRight R₁ R₂` is a tree poset $\mathcal{T}_n$ iff `PrimeSpectrum R₂` is. -/
theorem isTreePoset_prodSpectrumRight_iff {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {n : ℕ} : IsTreePoset n (prodSpectrumRight R₁ R₂) ↔
      IsTreePoset n (Set.univ : Set (PrimeSpectrum R₂)) := by
  rw [prodSpectrumRight_eq_range, isTreePoset_range_orderEmbedding]

/-- `prodSpectrumLeft R₁ R₂` is a dual-tree poset $\mathcal{V}_n$ iff `PrimeSpectrum R₁` is. -/
theorem isDualTreePoset_prodSpectrumLeft_iff {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {n : ℕ} : IsDualTreePoset n (prodSpectrumLeft R₁ R₂) ↔
      IsDualTreePoset n (Set.univ : Set (PrimeSpectrum R₁)) := by
  rw [prodSpectrumLeft_eq_range, isDualTreePoset_range_orderEmbedding]

/-- `prodSpectrumRight R₁ R₂` is a dual-tree poset $\mathcal{V}_n$ iff `PrimeSpectrum R₂` is. -/
theorem isDualTreePoset_prodSpectrumRight_iff {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {n : ℕ} : IsDualTreePoset n (prodSpectrumRight R₁ R₂) ↔
      IsDualTreePoset n (Set.univ : Set (PrimeSpectrum R₂)) := by
  rw [prodSpectrumRight_eq_range, isDualTreePoset_range_orderEmbedding]

/-- Cardinality of `PrimeSpectrum (R₁ × R₂)` when both factor spectra are finite. -/
theorem natCard_primeSpectrum_prod (R₁ R₂ : Type*) [CommSemiring R₁] [CommSemiring R₂]
    [Finite (PrimeSpectrum R₁)] [Finite (PrimeSpectrum R₂)] :
    Nat.card (PrimeSpectrum (R₁ × R₂)) =
      Nat.card (PrimeSpectrum R₁) + Nat.card (PrimeSpectrum R₂) := by
  rw [Nat.card_congr (PrimeSpectrum.primeSpectrumProd R₁ R₂)]
  have := Fintype.ofFinite (PrimeSpectrum R₁)
  have := Fintype.ofFinite (PrimeSpectrum R₂)
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum]

/-- **Prime-spectrum tree-forest separation theorem**: if `PrimeSpectrum R` decomposes into a
finite nonempty forest of poset trees $\mathcal{T}_{n_i}$ with `2 ≤ n_i`, then `PrimeSpectrum R` is
$T_{\frac{3}{4}}$, has Krull dimension `1`, and is not $T_1$. -/
theorem tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_treeForest {R : Type*} [CommSemiring R]
    (hforest : IsOrderComponentForest
      (fun S : Set (PrimeSpectrum R) ↦ ∃ n ≥ 2, IsTreePoset n S)) :
    TThreeQuarterSpace (PrimeSpectrum R) ∧ ringKrullDim R = 1 ∧ ¬ T1Space (PrimeSpectrum R) := by
  obtain ⟨k, S, hcov, hdisj, hcomp⟩ := isOrderComponentForest_iff.mp hforest
  let e := PrimeSpectrum.orderIsoXTop R
  have hforest' : IsOrderComponentForest
      (fun T : Set (Order.XTop (Ideal.primeSet R)) ↦ ∃ n ≥ 2, IsTreePoset n T) := by
    rw [isOrderComponentForest_iff]
    refine ⟨k, fun i ↦ e '' S i, ?_,
      fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ ↦
        Set.disjoint_left.mp (hdisj hij) ha (e.injective (ha'.trans hb'.symm) ▸ hb),
      fun i ↦ ⟨(hcomp i).1.map_orderIso e, ?_⟩⟩
    · rw [← Set.image_iUnion, hcov, Set.image_univ_of_surjective e.surjective]
    · obtain ⟨n, hn, ht⟩ := (hcomp i).2
      exact ⟨n, hn, (isTreePoset_orderIso e).mpr ht⟩
  obtain ⟨ht34, hdim, hnot1⟩ :=
    tThreeQuarterSpace_and_not_t1Space_of_treeForest (Ideal.primeSet R) hforest'
  let h := PrimeSpectrum.homeomorphXTop R
  refine ⟨h.tThreeQuarterSpace_iff.mpr ht34, (ringKrullDim_eq_krullDim_xTop R).trans hdim, ?_⟩
  intro ht1
  have : T1Space (PrimeSpectrum R) := ht1
  exact hnot1 h.t1Space

/-- If `PrimeSpectrum R` is a single tree poset $\mathcal{T}_n$ with `2 ≤ n`, then
`PrimeSpectrum R` is $T_{\frac{3}{4}}$, `ringKrullDim R = 1`, and `PrimeSpectrum R` is not $T_1$. -/
theorem tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_isTreePoset {R : Type*} [CommSemiring R]
    {n : ℕ} (hn : 2 ≤ n) (htree : IsTreePoset n (Set.univ : Set (PrimeSpectrum R))) :
    TThreeQuarterSpace (PrimeSpectrum R) ∧ ringKrullDim R = 1 ∧ ¬ T1Space (PrimeSpectrum R) :=
  tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_treeForest
    (isOrderComponentForest_of_univ ⟨n, hn, htree⟩)

/-- **Prime-spectrum $(\mathcal{T}, \mathcal{V})$-forest with a dual-tree component**: if
`PrimeSpectrum R` is a finite nonempty forest of trees and dual trees containing at least one
dual-tree component $\mathcal{V}_{n_0}$, then `ringKrullDim R = 1` and `PrimeSpectrum R` is
$T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_dualTree {R : Type*} [CommSemiring R]
    (hforest : IsOrderComponentForest
      (fun S : Set (PrimeSpectrum R) ↦ (∃ n, IsTreePoset n S) ∨ (∃ k, IsDualTreePoset k S)))
    (hdual : ∃ (n : ℕ) (S : Set (PrimeSpectrum R)), IsOrderComponent S ∧ IsDualTreePoset n S) :
    ringKrullDim R = 1 ∧ THalfSpace (PrimeSpectrum R) ∧ ¬ TThreeQuarterSpace (PrimeSpectrum R) := by
  obtain ⟨k, S, hcov, hdisj, hcomp⟩ := isOrderComponentForest_iff.mp hforest
  let e := PrimeSpectrum.orderIsoXTop R
  have hforest' : IsOrderComponentForest
      (fun T : Set (Order.XTop (Ideal.primeSet R)) ↦
        (∃ n, IsTreePoset n T) ∨ (∃ m, IsDualTreePoset m T)) := by
    rw [isOrderComponentForest_iff]
    refine ⟨k, fun i ↦ e '' S i, ?_,
      fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ ↦
        Set.disjoint_left.mp (hdisj hij) ha (e.injective (ha'.trans hb'.symm) ▸ hb),
      fun i ↦ ⟨(hcomp i).1.map_orderIso e, ?_⟩⟩
    · rw [← Set.image_iUnion, hcov, Set.image_univ_of_surjective e.surjective]
    · exact (hcomp i).2.imp
        (fun ⟨n, ht⟩ ↦ ⟨n, (isTreePoset_orderIso e).mpr ht⟩)
        (fun ⟨m, hv⟩ ↦ ⟨m, (isDualTreePoset_orderIso e).mpr hv⟩)
  obtain ⟨hfin, hdim, hhalf, _⟩ := tHalfSpace_of_treeDualTreeForest (Ideal.primeSet R) hforest'
  let h := PrimeSpectrum.homeomorphXTop R
  refine ⟨(ringKrullDim_eq_krullDim_xTop R).trans hdim, h.tHalfSpace_iff.mpr hhalf, fun ht34 ↦ ?_⟩
  obtain ⟨n₀, S₀, hcomp₀, hdual₀⟩ := hdual
  exact (krullDim_not_dualTree_of_tThreeQuarterSpace hfin (h.tThreeQuarterSpace_iff.mp ht34)).2
    ⟨n₀, e '' S₀, hcomp₀.map_orderIso e, (isDualTreePoset_orderIso e).mpr hdual₀⟩

/-- If `PrimeSpectrum R` is a single dual-tree poset $\mathcal{V}_n$, then `ringKrullDim R = 1`
and `PrimeSpectrum R` is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_isDualTreePoset
    {R : Type*} [CommSemiring R] {n : ℕ}
    (hdual : IsDualTreePoset n (Set.univ : Set (PrimeSpectrum R))) :
    ringKrullDim R = 1 ∧ THalfSpace (PrimeSpectrum R) ∧ ¬ TThreeQuarterSpace (PrimeSpectrum R) :=
  tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_dualTree
    (isOrderComponentForest_of_univ (Or.inr ⟨n, hdual⟩))
    ⟨n, Set.univ, isOrderComponent_univ, hdual⟩

end ProductAndLocalizationSpectra

end Papers.arxiv_2510_22355
