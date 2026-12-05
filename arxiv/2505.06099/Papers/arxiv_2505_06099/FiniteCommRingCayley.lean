module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Hamed-Labbafian, Mostafa Tavakoli,
   Mojgan Afkhami, Sandi Klavžar, "Packing chromatic number of unitary Cayley graphs of $\Bbb Z_n$
   and algorithmic approaches to it", arXiv:2505.06099 (v1), https://arxiv.org/abs/2505.06099v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TensorPower
public import PaperLib.Combinatorics.SimpleGraph.UnitaryCayley
public import PaperLib.Data.ZMod.LocalStructure
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Localization
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Artinian.Ring

/-!
# Structure and Diameter of Unitary Cayley Graphs over Finite Commutative Rings

This module formalizes the ring-theoretic local-product structure, complete-multipartite and
direct-product decompositions, and five-branch extended-diameter and diameter classification for
unitary Cayley graphs over finite commutative rings, together with their arithmetic specialization
to $\mathbb{Z}_n$, under standard Lean axioms.

## Main declarations

* **Local-product decomposition of finite commutative rings**:
  `Papers.arxiv_2505_06099.localFactorPiRingEquiv`,
  `Papers.arxiv_2505_06099.card_local_eq_mul_card_maximalIdeal`,
  `Papers.arxiv_2505_06099.two_le_card_residueField`,
  `Papers.arxiv_2505_06099.exists_sorted_local_prod_equiv`,
  `Papers.arxiv_2505_06099.exists_equiv_of_local_prod_equiv`.
* **Regularity, local complete-multipartite coset structure, and direct-product decomposition**:
  `Papers.arxiv_2505_06099.unitaryCayley_degree`,
  `Papers.arxiv_2505_06099.unitaryCayley_isRegularOfDegree`,
  `Papers.arxiv_2505_06099.unitaryCayley_adj_iff_residue_ne`,
  `Papers.arxiv_2505_06099.unitaryCayley_isCompleteMultipartite_of_isLocalRing`,
  `Papers.arxiv_2505_06099.unitaryCayleyLocalCosetIso`,
  `Papers.arxiv_2505_06099.unitaryCayleyLocalEquipartiteIso`,
  `Papers.arxiv_2505_06099.unitaryCayley_eq_top_iff_isField`,
  `Papers.arxiv_2505_06099.unitaryCayleyProdIsoPiTensorProd`,
  `Papers.arxiv_2505_06099.unitaryCayleyProdIsoPiCompleteMultipartite`.
* **Diameter classification over finite commutative rings**:
  `Papers.arxiv_2505_06099.ediam_unitaryCayley_of_isField`,
  `Papers.arxiv_2505_06099.diam_unitaryCayley_of_isField`,
  `Papers.arxiv_2505_06099.ediam_unitaryCayley_of_localProd_one_not_isField`,
  `Papers.arxiv_2505_06099.diam_unitaryCayley_of_localProd_one_not_isField`,
  `Papers.arxiv_2505_06099.ediam_unitaryCayley_of_localProd_three_le_first`,
  `Papers.arxiv_2505_06099.diam_unitaryCayley_of_localProd_three_le_first`,
  `Papers.arxiv_2505_06099.ediam_unitaryCayley_of_localProd_first_two_three_le_second`,
  `Papers.arxiv_2505_06099.diam_unitaryCayley_of_localProd_first_two_three_le_second`,
  `Papers.arxiv_2505_06099.not_connected_unitaryCayley_of_localProd_first_two_second_two`,
  `Papers.arxiv_2505_06099.ediam_unitaryCayley_of_localProd_first_two_second_two`,
  `Papers.arxiv_2505_06099.ediam_unitaryCayley_of_localProd`.
* **Prime-power equipartite factorization and diameter of $G_{\mathbb{Z}_n}$**:
  `Papers.arxiv_2505_06099.unitaryCayleyGraphPrimePowIso`,
  `Papers.arxiv_2505_06099.unitaryCayleyGraphFactorizationIso`,
  `Papers.arxiv_2505_06099.unitaryCayleyGraph_connected`,
  `Papers.arxiv_2505_06099.ediam_unitaryCayleyGraph_of_factorization`,
  `Papers.arxiv_2505_06099.diam_unitaryCayleyGraph_of_factorization`.

## Source correspondence

Corresponds to Section 2 (lines 115–167) of `arXiv:2505.06099v1`
(`pc-Cayley-algorithms-submit.tex`):

* Local-product decomposition and residue-field counts (line 119):
  `localFactorPiRingEquiv`, `card_local_eq_mul_card_maximalIdeal`, `two_le_card_residueField`,
  `exists_sorted_local_prod_equiv`, `exists_equiv_of_local_prod_equiv`.
* Proposition 2.1 (`\label{basic}`, lines 123–131):
  * (a) `unitaryCayley_degree`, `unitaryCayley_isRegularOfDegree`;
  * (b) `unitaryCayley_adj_iff_residue_ne`, `unitaryCayley_isCompleteMultipartite_of_isLocalRing`,
    `unitaryCayleyLocalCosetIso`, `unitaryCayleyLocalEquipartiteIso`,
    `unitaryCayley_eq_top_iff_isField`;
  * (c) `unitaryCayleyProdIsoPiTensorProd`, `unitaryCayleyProdIsoPiCompleteMultipartite`.
* Proposition 2.2 (`\label{Akhtar}`, lines 133–145):
  `ediam_unitaryCayley_of_isField`, `diam_unitaryCayley_of_isField`,
  `ediam_unitaryCayley_of_localProd_one_not_isField`,
  `diam_unitaryCayley_of_localProd_one_not_isField`,
  `ediam_unitaryCayley_of_localProd_three_le_first`,
  `diam_unitaryCayley_of_localProd_three_le_first`,
  `ediam_unitaryCayley_of_localProd_first_two_three_le_second`,
  `diam_unitaryCayley_of_localProd_first_two_three_le_second`,
  `not_connected_unitaryCayley_of_localProd_first_two_second_two`,
  `ediam_unitaryCayley_of_localProd_first_two_second_two`,
  `ediam_unitaryCayley_of_localProd`.
* Prime-power residue preparation and Remark 2.3 (`\label{struc}`, lines 147–152):
  `zmod_prime_pow_maximalIdeal_eq_span`, `natCard_maximalIdeal_zmod_prime_pow`,
  `natCard_residueField_zmod_prime_pow`, `card_maximalIdeal_zmod_prime_pow`,
  `card_residueField_zmod_prime_pow`, `unitaryCayleyGraphPrimePowIso`,
  `unitaryCayleyGraphFactorizationIso`.
* Corollary 2.4 (`\label{diam}`, lines 156–166):
  `unitaryCayleyGraph_connected`, `unitaryCayleyGraph_connected_of_factorization`,
  `ediam_unitaryCayleyGraph_of_factorization_one_one`,
  `diam_unitaryCayleyGraph_of_factorization_one_one`,
  `ediam_unitaryCayleyGraph_of_factorization_one_gt_one`,
  `diam_unitaryCayleyGraph_of_factorization_one_gt_one`,
  `ediam_unitaryCayleyGraph_of_factorization_two_le_three_le`,
  `diam_unitaryCayleyGraph_of_factorization_two_le_three_le`,
  `ediam_unitaryCayleyGraph_of_factorization_two_le_eq_two`,
  `diam_unitaryCayleyGraph_of_factorization_two_le_eq_two`,
  `ediam_unitaryCayleyGraph_of_factorization`,
  `diam_unitaryCayleyGraph_of_factorization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_06099

universe u

/-! ### 0. Scoped Finiteness and Decidability Instances for Abstract Finite Rings -/

section ScopedInstances

/-- Low-priority `Fintype` instance on `Mˣ` for any `Fintype` monoid `M`. -/
noncomputable scoped instance (priority := low) instFintypeUnitsOfFintype (M : Type*)
    [Monoid M] [Fintype M] : Fintype Mˣ := by
  have : Finite M := Finite.of_fintype M
  exact Fintype.ofFinite Mˣ

/-- Low-priority local finiteness instance for `SimpleGraph.unitaryCayley S` on a `Fintype` carrier
`S`. -/
noncomputable scoped instance (priority := low) instLocallyFiniteUnitaryCayleyOfFintype
    (S : Type*) [Add S] [Monoid S] [Fintype S] : (SimpleGraph.unitaryCayley S).LocallyFinite := by
  intro v
  have : Finite S := Finite.of_fintype S
  exact Fintype.ofFinite ((SimpleGraph.unitaryCayley S).neighborSet v)

/-- Low-priority `Fintype` instance on `IsLocalRing.ResidueField R` for a finite local commutative
ring `R`. -/
noncomputable scoped instance (priority := low) instFintypeResidueFieldOfFintype (R : Type*)
    [CommRing R] [Fintype R] [IsLocalRing R] : Fintype (IsLocalRing.ResidueField R) := by
  have : Finite R := Finite.of_fintype R
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  exact Fintype.ofFinite (IsLocalRing.ResidueField R)

/-- Low-priority `Fintype` instance on `IsLocalRing.maximalIdeal R` for a finite local commutative
ring `R`. -/
noncomputable scoped instance (priority := low) instFintypeMaximalIdealOfFintype (R : Type*)
    [CommRing R] [Fintype R] [IsLocalRing R] : Fintype (IsLocalRing.maximalIdeal R) := by
  have : Finite R := Finite.of_fintype R
  exact Fintype.ofFinite (IsLocalRing.maximalIdeal R)

/-- Low-priority classical decidability instance on `IsField R` so piecewise diameter formulas can
branch cleanly on `IsField R`. -/
noncomputable scoped instance (priority := low) instDecidableIsField (R : Type*) [Semiring R] :
    Decidable (IsField R) :=
  Classical.propDecidable (IsField R)

end ScopedInstances

/-! ### 1. Finite Commutative Ring Local-Product Decomposition -/

section LocalProductDecomposition

private lemma isArtinianRing_of_finite (R : Type*) [CommRing R] [Finite R] : IsArtinianRing R := by
  have : Finite (Ideal R) := Finite.of_injective (SetLike.coe : Ideal R → Set R)
    SetLike.coe_injective
  infer_instance

/-- Every finite commutative ring has finitely many maximal ideals. -/
theorem finite_maximalSpectrum (R : Type*) [CommRing R] [Finite R] :
    Finite (MaximalSpectrum R) := by
  let _ : IsArtinianRing R := isArtinianRing_of_finite R
  infer_instance

/-- For any finite commutative ring `R` and maximal ideal `m : MaximalSpectrum R`, the canonical
localization map `algebraMap R (Localization.AtPrime m.asIdeal)` is surjective. -/
theorem localizationAtMaximal_surjective {R : Type*} [CommRing R] [Finite R]
    (m : MaximalSpectrum R) :
    Function.Surjective (algebraMap R (Localization.AtPrime m.asIdeal)) := by
  let _ : IsArtinianRing R := isArtinianRing_of_finite R
  exact IsArtinianRing.localization_surjective m.asIdeal.primeCompl (Localization.AtPrime m.asIdeal)

private lemma finite_localizationAtMaximal {R : Type*} [CommRing R] [Finite R]
    (m : MaximalSpectrum R) :
    Finite (Localization.AtPrime m.asIdeal) :=
  Finite.of_surjective _ (localizationAtMaximal_surjective m)

private lemma eq_of_ker_localizationAtMaximal_le {R : Type*} [CommRing R] [Finite R]
    (m : MaximalSpectrum R) {n : Ideal R} (hn : n.IsMaximal)
    (hle : RingHom.ker (algebraMap R (Localization.AtPrime m.asIdeal)) ≤ n) :
    n = m.asIdeal := by
  have hn_le : n ≤ m.asIdeal := by
    intro s hs
    by_contra hsm
    obtain ⟨u, hu⟩ :=
      IsLocalization.map_units (Localization.AtPrime m.asIdeal) (⟨s, hsm⟩ : m.asIdeal.primeCompl)
    obtain ⟨t, ht⟩ := localizationAtMaximal_surjective m (↑u⁻¹)
    have hker : 1 - s * t ∈ RingHom.ker (algebraMap R (Localization.AtPrime m.asIdeal)) := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul]
      have hs_eq : algebraMap R (Localization.AtPrime m.asIdeal) s = u := hu.symm
      rw [hs_eq, ht, Units.mul_inv, sub_self]
    have h1 : (1 : R) ∈ n := by
      rw [show (1 : R) = (1 - s * t) + s * t by ring]
      exact n.add_mem (hle hker) (n.mul_mem_right t hs)
    exact hn.ne_top (n.eq_top_of_isUnit_mem h1 isUnit_one)
  exact hn.eq_of_le m.isMaximal.ne_top hn_le

/-- Distinct maximal ideals of a finite commutative ring have pairwise coprime localization
kernels. -/
theorem pairwise_isCoprime_ker_localizationAtMaximal (R : Type*) [CommRing R] [Finite R] :
    Pairwise fun m m' : MaximalSpectrum R ↦
      IsCoprime (RingHom.ker (algebraMap R (Localization.AtPrime m.asIdeal)))
        (RingHom.ker (algebraMap R (Localization.AtPrime m'.asIdeal))) := by
  intro m m' hne
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hlt
  obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ hlt
  have hm : n = m.asIdeal := eq_of_ker_localizationAtMaximal_le m hn (le_sup_left.trans hle)
  have hm' : n = m'.asIdeal := eq_of_ker_localizationAtMaximal_le m' hn (le_sup_right.trans hle)
  exact hne (MaximalSpectrum.ext (hm.symm.trans hm'))

/-- The intersection of the localization kernels over all maximal ideals of a commutative ring is
the zero ideal `⊥`. -/
theorem iInf_ker_localizationAtMaximal_eq_bot (R : Type*) [CommRing R] :
    (⨅ m : MaximalSpectrum R,
      RingHom.ker (algebraMap R (Localization.AtPrime m.asIdeal))) = ⊥ := by
  refine le_antisymm (fun r hr ↦ ?_) bot_le
  rw [Ideal.mem_bot]
  refine MaximalSpectrum.toPiLocalization_injective R ?_
  ext m
  rw [Ideal.mem_iInf] at hr
  simpa [MaximalSpectrum.toPiLocalization_apply_apply] using RingHom.mem_ker.mp (hr m)

/-- Canonical ring isomorphism between a finite commutative ring `R` and the product of its local
rings `Localization.AtPrime m.asIdeal` over `m : MaximalSpectrum R`. -/
noncomputable def localFactorPiRingEquiv (R : Type*) [CommRing R] [Fintype R] :
    R ≃+* ∀ m : MaximalSpectrum R, Localization.AtPrime m.asIdeal :=
  let _ : Finite (MaximalSpectrum R) := finite_maximalSpectrum R
  ({ toFun := Ideal.Quotient.mk (⊥ : Ideal R)
     invFun := Ideal.Quotient.lift (⊥ : Ideal R) (RingHom.id R) (by simp)
     left_inv := fun _ ↦ rfl
     right_inv := fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl
     map_mul' := map_mul _
     map_add' := map_add _ } : R ≃+* R ⧸ (⊥ : Ideal R)).trans <|
    (Ideal.quotEquivOfEq (iInf_ker_localizationAtMaximal_eq_bot R).symm).trans <|
      (Ideal.quotientInfRingEquivPiQuotient _
        (pairwise_isCoprime_ker_localizationAtMaximal R)).trans <|
        RingEquiv.piCongrRight fun m ↦
          RingHom.quotientKerEquivOfSurjective (localizationAtMaximal_surjective m)

@[simp, grind =]
theorem localFactorPiRingEquiv_apply (R : Type*) [CommRing R] [Fintype R] (r : R)
    (m : MaximalSpectrum R) :
    localFactorPiRingEquiv R r m = algebraMap R (Localization.AtPrime m.asIdeal) r := by
  let _ : Finite (MaximalSpectrum R) := finite_maximalSpectrum R
  change RingHom.quotientKerEquivOfSurjective (localizationAtMaximal_surjective m)
    (Ideal.quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_ker_localizationAtMaximal R)
      (Ideal.quotEquivOfEq (iInf_ker_localizationAtMaximal_eq_bot R).symm
        (Ideal.Quotient.mk (⊥ : Ideal R) r)) m) =
    algebraMap R (Localization.AtPrime m.asIdeal) r
  simp

/-- Explicit bijection between the maximal ideal of a local commutative ring `R` and any residue
coset `{x : R // IsLocalRing.residue R x = c}`. -/
noncomputable def maximalIdealEquivResidueCoset {R : Type*} [CommRing R] [IsLocalRing R]
    (c : IsLocalRing.ResidueField R) :
    IsLocalRing.maximalIdeal R ≃ {x : R // IsLocalRing.residue R x = c} :=
  let x₀ : R := Classical.choose (IsLocalRing.residue_surjective c)
  have hx₀ : IsLocalRing.residue R x₀ = c :=
    Classical.choose_spec (IsLocalRing.residue_surjective c)
  { toFun := fun m ↦ ⟨x₀ + m.1, by
      rw [map_add, hx₀, (IsLocalRing.residue_eq_zero_iff m.1).mpr m.2, add_zero]⟩
    invFun := fun x ↦ ⟨x.1 - x₀, by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, x.2, hx₀, sub_self]⟩
    left_inv := fun m ↦ Subtype.ext (add_sub_cancel_left x₀ m.1)
    right_inv := fun x ↦ Subtype.ext (add_sub_cancel x₀ x.1) }

/-- In a finite local commutative ring `R`, `|R| = |R / m| * |m|`. -/
theorem card_local_eq_mul_card_maximalIdeal (R : Type*) [CommRing R] [Fintype R] [IsLocalRing R] :
    Fintype.card R =
      Fintype.card (IsLocalRing.ResidueField R) * Fintype.card (IsLocalRing.maximalIdeal R) := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (IsLocalRing.residue R)), Fintype.card_sigma]
  have hfiber : ∀ c : IsLocalRing.ResidueField R,
      Fintype.card {x : R // IsLocalRing.residue R x = c} =
        Fintype.card (IsLocalRing.maximalIdeal R) :=
    fun c ↦ (Fintype.card_congr (maximalIdealEquivResidueCoset c)).symm
  simp [hfiber]

/-- The residue field of any finite local commutative ring has cardinality at least `2`. -/
theorem two_le_card_residueField (R : Type*) [CommRing R] [Fintype R] [IsLocalRing R] :
    2 ≤ Fintype.card (IsLocalRing.ResidueField R) :=
  Fintype.one_lt_card

/-- Every nontrivial finite commutative ring `R : Type u` is ring-isomorphic to a nonempty finite
product `∀ i : Fin t, RLoc i` (`0 < t`) of finite local commutative rings ordered with nondecreasing
residue-field cardinalities `f₁ ≤ ⋯ ≤ fₜ`. -/
theorem exists_sorted_local_prod_equiv (R : Type u) [CommRing R] [Finite R] [Nontrivial R] :
    ∃ (t : ℕ) (_ : 0 < t) (RLoc : Fin t → Type u) (_ : ∀ i, CommRing (RLoc i))
      (_ : ∀ i, Fintype (RLoc i)) (_ : ∀ i, IsLocalRing (RLoc i)),
      Monotone (fun i ↦ Fintype.card (IsLocalRing.ResidueField (RLoc i))) ∧
        Nonempty (R ≃+* ∀ i, RLoc i) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Finite (MaximalSpectrum R) := finite_maximalSpectrum R
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  obtain ⟨m₀, hm₀, -⟩ := (⊥ : Ideal R).exists_le_maximal bot_ne_top
  have _ : Nonempty (MaximalSpectrum R) := ⟨⟨m₀, hm₀⟩⟩
  let t : ℕ := Fintype.card (MaximalSpectrum R)
  have ht : 0 < t := Fintype.card_pos
  let eIdx : Fin t ≃ MaximalSpectrum R := (Fintype.equivFin (MaximalSpectrum R)).symm
  let R₀ : Fin t → Type u := fun i ↦ Localization.AtPrime (eIdx i).asIdeal
  let instFin₀ : ∀ i, Fintype (R₀ i) := fun i ↦
    @Fintype.ofFinite (R₀ i) (finite_localizationAtMaximal (eIdx i))
  let σ : Equiv.Perm (Fin t) :=
    Tuple.sort (fun i : Fin t ↦ Nat.card (IsLocalRing.ResidueField (R₀ i)))
  let RLoc : Fin t → Type u := fun i ↦ R₀ (σ i)
  let instCR : ∀ i, CommRing (RLoc i) := fun i ↦ inferInstanceAs (CommRing (R₀ (σ i)))
  let instFT : ∀ i, Fintype (RLoc i) := fun i ↦ instFin₀ (σ i)
  let instLoc : ∀ i, IsLocalRing (RLoc i) := fun i ↦ inferInstanceAs (IsLocalRing (R₀ (σ i)))
  refine ⟨t, ht, RLoc, instCR, instFT, instLoc, ?_, ?_⟩
  · intro i j hij
    have hsort := Tuple.monotone_sort
      (fun k : Fin t ↦ Nat.card (IsLocalRing.ResidueField (R₀ k))) hij
    simpa only [Function.comp_apply, Fintype.card_eq_nat_card, RLoc] using hsort
  · refine ⟨(localFactorPiRingEquiv R).trans ?_⟩
    exact (RingEquiv.piCongrLeft' (fun m ↦ Localization.AtPrime m.asIdeal) eIdx.symm).trans
      (RingEquiv.piCongrLeft' R₀ σ.symm)

/-! #### Uniqueness of the Local-Product Decomposition up to Permutation -/

private lemma isMaximal_comap_eval_maximalIdeal {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)] (i : ι) :
    (Ideal.comap (Pi.evalRingHom A i) (IsLocalRing.maximalIdeal (A i))).IsMaximal := by
  classical
  exact Ideal.comap_isMaximal_of_surjective (Pi.evalRingHom A i) fun a ↦
    ⟨Pi.single i a, Pi.single_eq_same i a⟩

private noncomputable def piLocalMaximalSpectrumEquiv {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)] :
    ι ≃ MaximalSpectrum (∀ i, A i) := by
  classical
  refine Equiv.ofBijective
    (fun i ↦ ⟨Ideal.comap (Pi.evalRingHom A i) (IsLocalRing.maximalIdeal (A i)),
      isMaximal_comap_eval_maximalIdeal i⟩)
    ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hIdeal_eq : Ideal.comap (Pi.evalRingHom A i) (IsLocalRing.maximalIdeal (A i)) =
        Ideal.comap (Pi.evalRingHom A j) (IsLocalRing.maximalIdeal (A j)) :=
      congrArg MaximalSpectrum.asIdeal hij
    have hmem : Pi.single i (1 : A i) ∈
        Ideal.comap (Pi.evalRingHom A j) (IsLocalRing.maximalIdeal (A j)) := by
      rw [Ideal.mem_comap, Pi.evalRingHom_apply, Pi.single_eq_of_ne' hne]
      exact (IsLocalRing.maximalIdeal (A j)).zero_mem
    rw [← hIdeal_eq, Ideal.mem_comap, Pi.evalRingHom_apply, Pi.single_eq_same] at hmem
    exact (IsLocalRing.maximalIdeal.isMaximal (A i)).ne_top
      ((IsLocalRing.maximalIdeal (A i)).eq_top_of_isUnit_mem hmem isUnit_one)
  · intro M
    have hsum : (∑ i : ι, Pi.single i (1 : A i)) = (1 : ∀ i, A i) := by ext j; simp
    have hex : ∃ i : ι, Pi.single i (1 : A i) ∉ M.asIdeal := by
      by_contra! hall
      have h1 : (1 : ∀ i, A i) ∈ M.asIdeal := hsum ▸ M.asIdeal.sum_mem fun i _ ↦ hall i
      exact M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)
    obtain ⟨i, hi_not⟩ := hex
    refine ⟨i, MaximalSpectrum.ext ?_⟩
    let J : Ideal (A i) := Ideal.map (Pi.evalRingHom A i) M.asIdeal
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have hsurj : Function.Surjective (Pi.evalRingHom A i) := fun a ↦
        ⟨Pi.single i a, Pi.single_eq_same i a⟩
      have h1J : (1 : A i) ∈ J := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at h1J
      obtain ⟨y, hyM, hy1⟩ := h1J
      have hy_eq : y * Pi.single i (1 : A i) = Pi.single i (1 : A i) := by
        ext j
        by_cases hij : j = i
        · subst hij; simp [Pi.evalRingHom_apply] at hy1; simp [hy1]
        · simp [Pi.single_eq_of_ne hij]
      exact hi_not (hy_eq ▸ M.asIdeal.mul_mem_right _ hyM)
    have hJ_le : J ≤ IsLocalRing.maximalIdeal (A i) := IsLocalRing.le_maximalIdeal hJ_ne_top
    have hM_le : M.asIdeal ≤
        Ideal.comap (Pi.evalRingHom A i) (IsLocalRing.maximalIdeal (A i)) :=
      fun x hx ↦ hJ_le (Ideal.mem_map_of_mem (Pi.evalRingHom A i) hx)
    exact (M.isMaximal.eq_of_le (isMaximal_comap_eval_maximalIdeal i).ne_top hM_le).symm

private noncomputable def localRingEquivLocalizationAtMaximal (S : Type*) [CommRing S]
    [IsLocalRing S] :
    S ≃+* Localization.AtPrime (IsLocalRing.maximalIdeal S) :=
  RingEquiv.ofBijective (algebraMap S (Localization.AtPrime (IsLocalRing.maximalIdeal S))) <| by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨u, hu⟩ :=
        (IsLocalization.eq_iff_exists (IsLocalRing.maximalIdeal S).primeCompl _).mp hxy
      exact (IsLocalRing.notMem_maximalIdeal.mp u.2).mul_left_cancel hu
    · obtain ⟨x, u, rfl⟩ :=
        IsLocalization.exists_mk'_eq (IsLocalRing.maximalIdeal S).primeCompl z
      obtain ⟨v, hv⟩ := IsLocalRing.notMem_maximalIdeal.mp u.2
      refine ⟨x * ↑v⁻¹, ?_⟩
      symm
      rw [IsLocalization.mk'_eq_iff_eq_mul, map_mul, mul_assoc, ← map_mul]
      have hv_mul : (↑v⁻¹ : S) * (u : S) = 1 := by rw [← hv]; exact v.inv_val
      rw [hv_mul, map_one, mul_one]

private noncomputable def localizationAtEvalMaximalEquiv {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)] (i : ι) :
    Localization.AtPrime
      (Ideal.comap (Pi.evalRingHom A i) (IsLocalRing.maximalIdeal (A i))) ≃+* A i :=
  (RingEquiv.ofBijective
    (Localization.AtPrime.mapPiEvalRingHom (IsLocalRing.maximalIdeal (A i)))
    (Localization.AtPrime.mapPiEvalRingHom_bijective _)).trans
    (localRingEquivLocalizationAtMaximal (A i)).symm

private def maximalSpectrumCongr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    MaximalSpectrum B ≃ MaximalSpectrum A where
  toFun m := ⟨Ideal.comap e.toRingHom m.asIdeal,
    Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective⟩
  invFun m := ⟨Ideal.comap e.symm.toRingHom m.asIdeal,
    Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective⟩
  left_inv m := MaximalSpectrum.ext <| by
    ext x
    change e (e.symm x) ∈ m.asIdeal ↔ x ∈ m.asIdeal
    rw [e.apply_symm_apply]
  right_inv m := MaximalSpectrum.ext <| by
    ext x
    change e.symm (e x) ∈ m.asIdeal ↔ x ∈ m.asIdeal
    rw [e.symm_apply_apply]

/-- Uniqueness of finite local-product decompositions up to permutation: if a commutative ring `R`
admits ring isomorphisms `e₁ : R ≃+* ∀ i : Fin t₁, R₁ i` and `e₂ : R ≃+* ∀ j : Fin t₂, R₂ j` onto
finite products of local commutative rings, then there exist a bijection `σ : Fin t₁ ≃ Fin t₂` and
factorwise ring isomorphisms `R₁ i ≃+* R₂ (σ i)` for every `i`. -/
theorem exists_equiv_of_local_prod_equiv {R : Type*} [CommRing R] {t₁ t₂ : ℕ}
    {R₁ : Fin t₁ → Type*} {R₂ : Fin t₂ → Type*}
    [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (e₁ : R ≃+* ∀ i, R₁ i) (e₂ : R ≃+* ∀ j, R₂ j) :
    ∃ σ : Fin t₁ ≃ Fin t₂, ∀ i, Nonempty (R₁ i ≃+* R₂ (σ i)) := by
  let e : (∀ i, R₁ i) ≃+* (∀ j, R₂ j) := e₁.symm.trans e₂
  let eqMax : MaximalSpectrum (∀ i, R₁ i) ≃ MaximalSpectrum (∀ j, R₂ j) :=
    (maximalSpectrumCongr e).symm
  let eq₁ : Fin t₁ ≃ MaximalSpectrum (∀ i, R₁ i) := piLocalMaximalSpectrumEquiv
  let eq₂ : Fin t₂ ≃ MaximalSpectrum (∀ j, R₂ j) := piLocalMaximalSpectrumEquiv
  let σ : Fin t₁ ≃ Fin t₂ := eq₁.trans (eqMax.trans eq₂.symm)
  refine ⟨σ, fun i ↦ ⟨?_⟩⟩
  have hIdeal : (eq₁ i).asIdeal = Ideal.comap e.toRingHom (eq₂ (σ i)).asIdeal := by
    dsimp only [σ, Equiv.trans_apply]
    rw [eq₂.apply_symm_apply (eqMax (eq₁ i))]
    ext x
    change x ∈ (eq₁ i).asIdeal ↔ e.symm (e x) ∈ (eq₁ i).asIdeal
    rw [e.symm_apply_apply]
  exact (localizationAtEvalMaximalEquiv i).symm.trans <|
    (Localization.localRingEquiv (eq₁ i).asIdeal (eq₂ (σ i)).asIdeal e hIdeal).trans
      (localizationAtEvalMaximalEquiv (σ i))

end LocalProductDecomposition

/-! ### 2. Regularity, Local Complete-Multipartite Coset Structure, and Direct Products -/

section BasicStructure

/-- Every vertex of the unitary Cayley graph of a nontrivial finite commutative ring `R` has degree
`|Rˣ|`. -/
theorem unitaryCayley_degree {R : Type*} [CommRing R] [Fintype R] [Nontrivial R] (x : R) :
    (SimpleGraph.unitaryCayley R).degree x = Fintype.card Rˣ := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun y ↦
        (SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial.mp
          (((SimpleGraph.unitaryCayley R).mem_neighborSet x y.1).mp y.2)).unit
      invFun := fun u ↦ ⟨x - u, by
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial,
          sub_sub_cancel]
        exact u.isUnit⟩
      left_inv := fun y ↦ Subtype.ext <| by dsimp only; rw [IsUnit.unit_spec, sub_sub_cancel]
      right_inv := fun u ↦ Units.ext <| by dsimp only; rw [IsUnit.unit_spec, sub_sub_cancel] }

/-- The unitary Cayley graph of a nontrivial finite commutative ring `R` is `|Rˣ|`-regular. -/
theorem unitaryCayley_isRegularOfDegree {R : Type*} [CommRing R] [Fintype R] [Nontrivial R] :
    (SimpleGraph.unitaryCayley R).IsRegularOfDegree (Fintype.card Rˣ) :=
  unitaryCayley_degree

/-- Over a local commutative ring `R`, two elements `x` and `y` are adjacent in
`SimpleGraph.unitaryCayley R` if and only if they have distinct images in the residue field. -/
@[grind =]
theorem unitaryCayley_adj_iff_residue_ne {R : Type*} [CommRing R] [IsLocalRing R] {x y : R} :
    (SimpleGraph.unitaryCayley R).Adj x y ↔
      IsLocalRing.residue R x ≠ IsLocalRing.residue R y := by
  rw [SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial,
    ← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]

/-- For every local commutative ring `R`, `SimpleGraph.unitaryCayley R` is complete multipartite. -/
theorem unitaryCayley_isCompleteMultipartite_of_isLocalRing {R : Type*} [CommRing R]
    [IsLocalRing R] :
    (SimpleGraph.unitaryCayley R).IsCompleteMultipartite := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  rw [unitaryCayley_adj_iff_residue_ne, not_not] at hxy hyz ⊢
  exact hxy.trans hyz

/-- Explicit graph isomorphism from `SimpleGraph.unitaryCayley R` for a local commutative ring `R`
to the complete multipartite graph whose parts are the cosets
`{x : R // IsLocalRing.residue R x = c}` of `IsLocalRing.maximalIdeal R`. -/
def unitaryCayleyLocalCosetIso (R : Type*) [CommRing R] [IsLocalRing R] :
    SimpleGraph.unitaryCayley R ≃g
      SimpleGraph.completeMultipartiteGraph
        (fun c : IsLocalRing.ResidueField R ↦ {x : R // IsLocalRing.residue R x = c}) where
  toFun x := ⟨IsLocalRing.residue R x, ⟨x, rfl⟩⟩
  invFun s := s.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ Sigma.subtype_ext hx rfl
  map_rel_iff' := fun {_ _} ↦ by simpa using unitaryCayley_adj_iff_residue_ne.symm

@[simp, grind =]
theorem unitaryCayleyLocalCosetIso_apply (R : Type*) [CommRing R] [IsLocalRing R] (x : R) :
    unitaryCayleyLocalCosetIso R x = ⟨IsLocalRing.residue R x, ⟨x, rfl⟩⟩ :=
  rfl

@[simp, grind =]
theorem unitaryCayleyLocalCosetIso_symm_apply (R : Type*) [CommRing R] [IsLocalRing R]
    (s : Σ c : IsLocalRing.ResidueField R, {x : R // IsLocalRing.residue R x = c}) :
    (unitaryCayleyLocalCosetIso R).symm s = s.2.1 :=
  rfl

/-- Graph isomorphism from `SimpleGraph.unitaryCayley R` for a finite local commutative ring `R` to
the complete equipartite graph with `|ResidueField R|` parts each of cardinality
`|maximalIdeal R|`. -/
noncomputable def unitaryCayleyLocalEquipartiteIso (R : Type*) [CommRing R] [Fintype R]
    [IsLocalRing R] :
    SimpleGraph.unitaryCayley R ≃g
      SimpleGraph.completeEquipartiteGraph
        (Fintype.card (IsLocalRing.ResidueField R))
        (Fintype.card (IsLocalRing.maximalIdeal R)) :=
  let eRes : IsLocalRing.ResidueField R ≃ Fin (Fintype.card (IsLocalRing.ResidueField R)) :=
    Fintype.equivFin (IsLocalRing.ResidueField R)
  let eCoset : ∀ c : IsLocalRing.ResidueField R,
      {x : R // IsLocalRing.residue R x = c} ≃
        Fin (Fintype.card (IsLocalRing.maximalIdeal R)) :=
    fun c ↦ (maximalIdealEquivResidueCoset c).symm.trans
      (Fintype.equivFin (IsLocalRing.maximalIdeal R))
  (unitaryCayleyLocalCosetIso R).trans
    { toEquiv := (Equiv.sigmaCongr eRes eCoset).trans (Equiv.sigmaEquivProd _ _)
      map_rel_iff' := by
        rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
        change eRes c₁ ≠ eRes c₂ ↔ c₁ ≠ c₂
        exact eRes.injective.ne_iff }

/-- Over a nontrivial commutative ring `R`, `SimpleGraph.unitaryCayley R` is the complete graph `⊤`
if and only if `R` is a field. -/
theorem unitaryCayley_eq_top_iff_isField {R : Type*} [CommRing R] [Nontrivial R] :
    SimpleGraph.unitaryCayley R = ⊤ ↔ IsField R := by
  constructor
  · intro htop
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    have hadj : (SimpleGraph.unitaryCayley R).Adj a 0 := htop ▸ ha
    obtain ⟨u, rfl⟩ :=
      (by simpa using SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial.mp hadj : IsUnit a)
    exact ⟨↑u⁻¹, u.val_inv⟩
  · intro hF
    let _ : Field R := hF.toField
    ext x y
    rw [SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial, SimpleGraph.top_adj,
      isUnit_iff_ne_zero, sub_ne_zero]

/-- Congruence isomorphism for `SimpleGraph.piTensorProd` induced by factorwise graph isomorphisms.
-/
def piTensorProdCongr {ι : Type*} {U V : ι → Type*}
    {G : ∀ i, SimpleGraph (U i)} {H : ∀ i, SimpleGraph (V i)}
    (f : ∀ i, G i ≃g H i) :
    SimpleGraph.piTensorProd G ≃g SimpleGraph.piTensorProd H where
  toEquiv := Equiv.piCongrRight fun i ↦ (f i).toEquiv
  map_rel_iff' := fun {_ _} ↦ by
    simp only [Equiv.piCongrRight_apply, SimpleGraph.piTensorProd_adj]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ (f i).map_rel_iff

@[simp, grind =]
theorem piTensorProdCongr_apply {ι : Type*} {U V : ι → Type*}
    {G : ∀ i, SimpleGraph (U i)} {H : ∀ i, SimpleGraph (V i)}
    (f : ∀ i, G i ≃g H i) (x : ∀ i, U i) (i : ι) :
    piTensorProdCongr f x i = f i (x i) :=
  rfl

private lemma pi_isUnit_iff {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] {f : ∀ i, M i} :
    IsUnit f ↔ ∀ i, IsUnit (f i) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ ⟨Units.map (Pi.evalMonoidHom M i) u, congrFun hu i⟩, fun h ↦ ?_⟩
  classical
  choose u hu using h
  refine ⟨⟨f, fun i ↦ ↑(u i)⁻¹, ?_, ?_⟩, rfl⟩ <;> ext i
  · change f i * ↑(u i)⁻¹ = 1; rw [← hu i]; exact (u i).val_inv
  · change ↑(u i)⁻¹ * f i = 1; rw [← hu i]; exact (u i).inv_val

/-- Given a ring isomorphism `e : R ≃+* ∀ i : ι, RLoc i` onto a nonempty product of nontrivial
commutative rings, `SimpleGraph.unitaryCayley R` is isomorphic to the indexed direct product
`SimpleGraph.piTensorProd (fun i ↦ SimpleGraph.unitaryCayley (RLoc i))`. -/
def unitaryCayleyProdIsoPiTensorProd {R : Type*} [CommRing R] {ι : Type*} [Nonempty ι]
    {RLoc : ι → Type*} [∀ i, CommRing (RLoc i)] [∀ i, Nontrivial (RLoc i)]
    (e : R ≃+* ∀ i, RLoc i) :
    SimpleGraph.unitaryCayley R ≃g
      SimpleGraph.piTensorProd (fun i ↦ SimpleGraph.unitaryCayley (RLoc i)) where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    have : Nontrivial R :=
      ⟨e.symm 0, e.symm 1, fun h ↦
        zero_ne_one (congrFun (e.symm.injective h) (Classical.arbitrary ι))⟩
    change (SimpleGraph.piTensorProd (fun i ↦ SimpleGraph.unitaryCayley (RLoc i))).Adj
        (e x) (e y) ↔
      (SimpleGraph.unitaryCayley R).Adj x y
    rw [SimpleGraph.piTensorProd_adj_of_nonempty,
      SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial]
    simp_rw [SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial]
    have hsub : ∀ i, e x i - e y i = e (x - y) i := fun i ↦ by rw [map_sub]; rfl
    simp_rw [hsub, ← pi_isUnit_iff]
    exact ⟨fun hu ↦ by simpa using hu.map e.symm, fun hu ↦ hu.map e⟩

@[simp, grind =]
theorem unitaryCayleyProdIsoPiTensorProd_apply {R : Type*} [CommRing R] {ι : Type*} [Nonempty ι]
    {RLoc : ι → Type*} [∀ i, CommRing (RLoc i)] [∀ i, Nontrivial (RLoc i)]
    (e : R ≃+* ∀ i, RLoc i) (x : R) :
    unitaryCayleyProdIsoPiTensorProd e x = e x :=
  rfl

@[simp, grind =]
theorem unitaryCayleyProdIsoPiTensorProd_symm_apply {R : Type*} [CommRing R] {ι : Type*}
    [Nonempty ι] {RLoc : ι → Type*} [∀ i, CommRing (RLoc i)] [∀ i, Nontrivial (RLoc i)]
    (e : R ≃+* ∀ i, RLoc i) (y : ∀ i, RLoc i) :
    (unitaryCayleyProdIsoPiTensorProd e).symm y = e.symm y :=
  rfl

/-- Given a ring isomorphism `e : R ≃+* ∀ i : ι, RLoc i` onto a nonempty product of local
commutative rings, `SimpleGraph.unitaryCayley R` is isomorphic to the indexed direct product of the
coset complete multipartite graphs of the factors `RLoc i`. -/
def unitaryCayleyProdIsoPiCompleteMultipartite {R : Type*} [CommRing R] {ι : Type*} [Nonempty ι]
    {RLoc : ι → Type*} [∀ i, CommRing (RLoc i)] [∀ i, IsLocalRing (RLoc i)]
    (e : R ≃+* ∀ i, RLoc i) :
    SimpleGraph.unitaryCayley R ≃g
      SimpleGraph.piTensorProd (fun i ↦
        SimpleGraph.completeMultipartiteGraph
          (fun c : IsLocalRing.ResidueField (RLoc i) ↦
            {x : RLoc i // IsLocalRing.residue (RLoc i) x = c})) :=
  (unitaryCayleyProdIsoPiTensorProd e).trans
    (piTensorProdCongr fun i ↦ unitaryCayleyLocalCosetIso (RLoc i))

end BasicStructure

/-! ### 3. Five-Branch Diameter Classification over Finite Commutative Rings -/

section DiameterClassification

private lemma iso_ediam_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H) :
    G.ediam = H.ediam :=
  le_antisymm
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ f.edist_eq u v ▸ SimpleGraph.edist_le_ediam)
    (SimpleGraph.ediam_le_of_edist_le fun u v ↦ f.symm.edist_eq u v ▸ SimpleGraph.edist_le_ediam)

/-- Every ring isomorphism from a nontrivial commutative ring onto a `Fin t`-indexed product forces
`0 < t`. -/
theorem pos_of_ringEquiv_pi_fin {R : Type*} [CommRing R] [Nontrivial R] {t : ℕ}
    {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i) :
    0 < t := by
  by_contra h0
  obtain rfl : t = 0 := by omega
  exact not_subsingleton R e.toEquiv.subsingleton

private lemma pi_unitaryCayley_adj_iff {t : ℕ} (ht : 0 < t) {RLoc : Fin t → Type*}
    [∀ i, CommRing (RLoc i)] [∀ i, IsLocalRing (RLoc i)] {x y : ∀ i, RLoc i} :
    (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj x y ↔
      ∀ i, IsLocalRing.residue (RLoc i) (x i) ≠ IsLocalRing.residue (RLoc i) (y i) := by
  have : Nontrivial (∀ i, RLoc i) := ⟨0, 1, fun h ↦ zero_ne_one (congrFun h ⟨0, ht⟩)⟩
  rw [SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial]
  have hsub : x - y = fun i ↦ x i - y i := rfl
  rw [hsub, pi_isUnit_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← SimpleGraph.unitaryCayley_adj_of_ring_of_nontrivial, unitaryCayley_adj_iff_residue_ne]

private lemma exists_residue_ne (S : Type*) [CommRing S] [IsLocalRing S] (a : S) :
    ∃ z : S, IsLocalRing.residue S z ≠ IsLocalRing.residue S a := by
  obtain ⟨c, hc⟩ := exists_ne (IsLocalRing.residue S a)
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨z, hc⟩

private lemma exists_residue_ne_and_ne {S : Type*} [CommRing S] [Fintype S] [IsLocalRing S]
    (h3 : 3 ≤ Fintype.card (IsLocalRing.ResidueField S)) (a b : S) :
    ∃ z : S, IsLocalRing.residue S z ≠ IsLocalRing.residue S a ∧
      IsLocalRing.residue S z ≠ IsLocalRing.residue S b := by
  classical
  let s : Finset (IsLocalRing.ResidueField S) :=
    {IsLocalRing.residue S a, IsLocalRing.residue S b}
  have hs_le : s.card ≤ 2 := Finset.card_le_two
  have hpos : 0 < (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff] at hc
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective c
  simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨z, hc.2⟩

private lemma eq_or_eq_of_card_eq_two {α : Type*} [Fintype α] (h2 : Fintype.card α = 2)
    {a b : α} (hab : a ≠ b) (c : α) : c = a ∨ c = b := by
  classical
  have huniv : ({a, b} : Finset α) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [Finset.card_pair hab, h2])
  simpa using (huniv ▸ Finset.mem_univ c : c ∈ ({a, b} : Finset α))

/-- Branch 1 of the diameter classification (`ediam`): if `R` is a field, then
`(SimpleGraph.unitaryCayley R).ediam = 1`. -/
theorem ediam_unitaryCayley_of_isField {R : Type*} [CommRing R] (hF : IsField R) :
    (SimpleGraph.unitaryCayley R).ediam = 1 := by
  have : Nontrivial R := ⟨hF.exists_pair_ne⟩
  rw [unitaryCayley_eq_top_iff_isField.mpr hF, SimpleGraph.ediam_top]

/-- Branch 1 of the diameter classification (`diam`): if `R` is a field, then
`(SimpleGraph.unitaryCayley R).diam = 1`. -/
theorem diam_unitaryCayley_of_isField {R : Type*} [CommRing R] (hF : IsField R) :
    (SimpleGraph.unitaryCayley R).diam = 1 := by
  rw [SimpleGraph.diam, ediam_unitaryCayley_of_isField hF, ENat.toNat_one]

/-- Branch 2 of the diameter classification (`ediam`): if `R` is isomorphic to a `1`-factor product
of a local commutative ring (`t = 1`) and `R` is not a field, then
`(SimpleGraph.unitaryCayley R).ediam = 2`. -/
theorem ediam_unitaryCayley_of_localProd_one_not_isField {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)] [∀ i, IsLocalRing (RLoc i)]
    (e : R ≃+* ∀ i, RLoc i) (ht : t = 1) (hnF : ¬ IsField R) :
    (SimpleGraph.unitaryCayley R).ediam = 2 := by
  subst ht
  let e₀ : R ≃+* RLoc 0 := e.trans (RingEquiv.piUnique RLoc)
  rw [iso_ediam_eq (SimpleGraph.unitaryCayleyIsoOfRingEquiv e₀)]
  have hnF₀ : ¬ IsField (RLoc 0) := fun hF₀ ↦ hnF (e₀.toMulEquiv.isField hF₀)
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_) ?_
  · by_cases hres : IsLocalRing.residue (RLoc 0) x = IsLocalRing.residue (RLoc 0) y
    · obtain ⟨z, hz⟩ := exists_residue_ne (RLoc 0) x
      have hxz : (SimpleGraph.unitaryCayley (RLoc 0)).Adj x z :=
        unitaryCayley_adj_iff_residue_ne.mpr hz.symm
      have hzy : (SimpleGraph.unitaryCayley (RLoc 0)).Adj z y :=
        unitaryCayley_adj_iff_residue_ne.mpr (hres ▸ hz)
      calc (SimpleGraph.unitaryCayley (RLoc 0)).edist x y
          ≤ (SimpleGraph.unitaryCayley (RLoc 0)).edist x z +
              (SimpleGraph.unitaryCayley (RLoc 0)).edist z y := SimpleGraph.edist_triangle
        _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy]
        _ = 2 := rfl
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (unitaryCayley_adj_iff_residue_ne.mpr hres)]
      exact one_le_two
  · have hex_nonunit : ∃ m : RLoc 0, m ≠ 0 ∧ ¬ IsUnit m := by
      by_contra! hall
      refine hnF₀ ⟨exists_pair_ne (RLoc 0), mul_comm, fun {a} ha ↦ ?_⟩
      obtain ⟨u, rfl⟩ := hall a ha
      exact ⟨↑u⁻¹, u.val_inv⟩
    obtain ⟨m, hm_ne, hm_nu⟩ := hex_nonunit
    have hm_res : IsLocalRing.residue (RLoc 0) m = 0 := by
      by_contra hne
      exact hm_nu ((IsLocalRing.residue_ne_zero_iff_isUnit m).mp hne)
    have hnot_adj : ¬ (SimpleGraph.unitaryCayley (RLoc 0)).Adj 0 m := by
      rw [unitaryCayley_adj_iff_residue_ne, map_zero, hm_res, not_not]
    have h1 : (SimpleGraph.unitaryCayley (RLoc 0)).Adj 0 1 := by
      rw [unitaryCayley_adj_iff_residue_ne, map_zero, map_one]; exact zero_ne_one
    have h2 : (SimpleGraph.unitaryCayley (RLoc 0)).Adj 1 m := by
      rw [unitaryCayley_adj_iff_residue_ne, map_one, hm_res]; exact one_ne_zero
    have hedist : (SimpleGraph.unitaryCayley (RLoc 0)).edist 0 m = 2 :=
      SimpleGraph.edist_eq_two_iff.mpr ⟨hm_ne.symm, hnot_adj, ⟨1, h1, h2.symm⟩⟩
    exact hedist ▸ SimpleGraph.edist_le_ediam

/-- Branch 2 of the diameter classification (`diam`): if `R` is isomorphic to a `1`-factor product
of a local commutative ring (`t = 1`) and `R` is not a field, then
`(SimpleGraph.unitaryCayley R).diam = 2`. -/
theorem diam_unitaryCayley_of_localProd_one_not_isField {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)] [∀ i, IsLocalRing (RLoc i)]
    (e : R ≃+* ∀ i, RLoc i) (ht : t = 1) (hnF : ¬ IsField R) :
    (SimpleGraph.unitaryCayley R).diam = 2 := by
  rw [SimpleGraph.diam, ediam_unitaryCayley_of_localProd_one_not_isField e ht hnF]; rfl

/-- Branch 3 of the diameter classification (`ediam`): if `2 ≤ t` and the smallest residue field
has cardinality `3 ≤ f₁`, then `(SimpleGraph.unitaryCayley R).ediam = 2`. -/
theorem ediam_unitaryCayley_of_localProd_three_le_first {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)] [∀ i, Fintype (RLoc i)]
    [∀ i, IsLocalRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i)
    (hf : Monotone fun i : Fin t ↦ Fintype.card (IsLocalRing.ResidueField (RLoc i)))
    (ht : 2 ≤ t)
    (hf0 : 3 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩))) :
    (SimpleGraph.unitaryCayley R).ediam = 2 := by
  classical
  have ht_pos : 0 < t := by omega
  have : NeZero t := ⟨by omega⟩
  rw [iso_ediam_eq (SimpleGraph.unitaryCayleyIsoOfRingEquiv e)]
  have h3_all : ∀ i : Fin t, 3 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc i)) :=
    fun i ↦ hf0.trans (hf (Fin.zero_le i))
  have hub : ∀ x y : ∀ i, RLoc i,
      (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x y ≤ 2 := by
    intro x y
    choose z hzx hzy using fun i ↦ exists_residue_ne_and_ne (h3_all i) (x i) (y i)
    have hxz : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj x z :=
      (pi_unitaryCayley_adj_iff ht_pos).mpr fun i ↦ (hzx i).symm
    have hzy' : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj z y :=
      (pi_unitaryCayley_adj_iff ht_pos).mpr hzy
    calc (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x y
        ≤ (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x z +
            (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist z y := SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy']
      _ = 2 := rfl
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le hub) ?_
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let u : ∀ i, RLoc i := 0
  let v : ∀ i, RLoc i := Function.update 0 i₀ 1
  have huv_ne : u ≠ v := fun h ↦ by
    have h0 : u i₀ = v i₀ := congrFun h i₀
    dsimp only [u, v] at h0
    rw [Pi.zero_apply, Function.update_self] at h0
    exact zero_ne_one h0
  have hnot_adj : ¬ (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj u v := by
    rw [pi_unitaryCayley_adj_iff ht_pos]
    intro hall
    exact hall i₁ (by simp [u, v, Function.update_of_ne hi₁₀])
  have hedist_le : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v ≤ 2 := hub u v
  have hedist_ne0 : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v ≠ 0 :=
    SimpleGraph.edist_eq_zero_iff.not.mpr huv_ne
  have hedist_ne1 : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v ≠ 1 :=
    SimpleGraph.edist_eq_one_iff_adj.not.mpr hnot_adj
  have hedist_eq : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v = 2 := by
    rcases ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hedist_le (ENat.natCast_lt_top 2)).ne with
      ⟨k, hk⟩
    rw [← hk] at hedist_le hedist_ne0 hedist_ne1 ⊢
    have hk2 : k ≤ 2 := Nat.cast_le.mp hedist_le
    have hk0 : k ≠ 0 := fun h ↦ hedist_ne0 (by simp [h])
    have hk1 : k ≠ 1 := fun h ↦ hedist_ne1 (by simp [h])
    exact congrArg Nat.cast (by omega : k = 2)
  rw [← hedist_eq]
  exact SimpleGraph.edist_le_ediam

/-- Branch 3 of the diameter classification (`diam`): if `2 ≤ t` and `3 ≤ f₁`, then
`(SimpleGraph.unitaryCayley R).diam = 2`. -/
theorem diam_unitaryCayley_of_localProd_three_le_first {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)] [∀ i, Fintype (RLoc i)]
    [∀ i, IsLocalRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i)
    (hf : Monotone fun i : Fin t ↦ Fintype.card (IsLocalRing.ResidueField (RLoc i)))
    (ht : 2 ≤ t)
    (hf0 : 3 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩))) :
    (SimpleGraph.unitaryCayley R).diam = 2 := by
  rw [SimpleGraph.diam, ediam_unitaryCayley_of_localProd_three_le_first e hf ht hf0]; rfl

/-- Branch 4 of the diameter classification (`ediam`): if `2 ≤ t`, `f₁ = 2`, and `3 ≤ f₂`, then
`(SimpleGraph.unitaryCayley R).ediam = 3`. -/
theorem ediam_unitaryCayley_of_localProd_first_two_three_le_second {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)]
    [∀ i, Fintype (RLoc i)] [∀ i, IsLocalRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i)
    (hf : Monotone fun i : Fin t ↦ Fintype.card (IsLocalRing.ResidueField (RLoc i)))
    (ht : 2 ≤ t)
    (hf0 : Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩)) = 2)
    (hf1 : 3 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc ⟨1, by omega⟩))) :
    (SimpleGraph.unitaryCayley R).ediam = 3 := by
  classical
  have ht_pos : 0 < t := by omega
  rw [iso_ediam_eq (SimpleGraph.unitaryCayleyIsoOfRingEquiv e)]
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have h3_gt0 : ∀ i : Fin t, i ≠ i₀ →
      3 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc i)) := by
    intro i hi
    have hi_le : i₁ ≤ i := by
      rw [Fin.le_iff_val_le_val]
      have hne : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      change 1 ≤ i.val; omega
    exact hf1.trans (hf hi_le)
  have hsame0 : ∀ x y : ∀ i, RLoc i,
      IsLocalRing.residue (RLoc i₀) (x i₀) = IsLocalRing.residue (RLoc i₀) (y i₀) →
        (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x y ≤ 2 := by
    intro x y hxy0
    obtain ⟨z₀, hz₀⟩ := exists_residue_ne (RLoc i₀) (x i₀)
    have hex : ∀ i : Fin t, ∃ z : RLoc i,
        IsLocalRing.residue (RLoc i) z ≠ IsLocalRing.residue (RLoc i) (x i) ∧
          IsLocalRing.residue (RLoc i) z ≠ IsLocalRing.residue (RLoc i) (y i) := fun i ↦
      if hi : i = i₀ then hi ▸ ⟨z₀, hz₀, hxy0 ▸ hz₀⟩
      else exists_residue_ne_and_ne (h3_gt0 i hi) (x i) (y i)
    choose z hzx hzy using hex
    have hxz : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj x z :=
      (pi_unitaryCayley_adj_iff ht_pos).mpr fun i ↦ (hzx i).symm
    have hzy' : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj z y :=
      (pi_unitaryCayley_adj_iff ht_pos).mpr hzy
    calc (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x y
        ≤ (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x z +
            (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist z y := SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy']
      _ = 2 := rfl
  have hub : ∀ x y : ∀ i, RLoc i,
      (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x y ≤ 3 := by
    intro x y
    by_cases hxy0 : IsLocalRing.residue (RLoc i₀) (x i₀) = IsLocalRing.residue (RLoc i₀) (y i₀)
    · exact (hsame0 x y hxy0).trans (by decide)
    · have hexw : ∀ i : Fin t, ∃ w : RLoc i,
          IsLocalRing.residue (RLoc i) w ≠ IsLocalRing.residue (RLoc i) (x i) ∧
            (i = i₀ → w = y i) := by
        intro i
        by_cases hi : i = i₀
        · subst hi; exact ⟨y i₀, Ne.symm hxy0, fun _ ↦ rfl⟩
        · obtain ⟨w, hw⟩ := exists_residue_ne (RLoc i) (x i)
          exact ⟨w, hw, fun h ↦ absurd h hi⟩
      choose w hwx hwy using hexw
      have hxw : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj x w :=
        (pi_unitaryCayley_adj_iff ht_pos).mpr fun i ↦ (hwx i).symm
      have hw0 : IsLocalRing.residue (RLoc i₀) (w i₀) = IsLocalRing.residue (RLoc i₀) (y i₀) :=
        congrArg (IsLocalRing.residue (RLoc i₀)) (hwy i₀ rfl)
      calc (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x y
          ≤ (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist x w +
              (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist w y := SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hxw).le (hsame0 w y hw0)
        _ = 3 := rfl
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le hub) ?_
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let u : ∀ i, RLoc i := 0
  let v : ∀ i, RLoc i := Function.update 0 i₀ 1
  have huv_ne : u ≠ v := fun h ↦ by
    have h0 : u i₀ = v i₀ := congrFun h i₀
    dsimp only [u, v] at h0
    rw [Pi.zero_apply, Function.update_self] at h0
    exact zero_ne_one h0
  have hnot_adj : ¬ (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj u v := by
    rw [pi_unitaryCayley_adj_iff ht_pos]
    intro hall
    exact hall i₁ (by simp [u, v, Function.update_of_ne hi₁₀])
  have hnot_two : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v ≠ 2 := by
    intro h2
    obtain ⟨_, _, z, huz, hzv⟩ := SimpleGraph.edist_eq_two_iff.mp h2
    have hz0 : IsLocalRing.residue (RLoc i₀) (z i₀) ≠ 0 := by
      simpa [u] using ((pi_unitaryCayley_adj_iff ht_pos).mp huz i₀).symm
    have hz1 : IsLocalRing.residue (RLoc i₀) (z i₀) ≠ 1 := by
      have h := ((pi_unitaryCayley_adj_iff ht_pos).mp hzv i₀).symm
      dsimp only [v] at h
      rwa [Function.update_self, map_one] at h
    rcases eq_or_eq_of_card_eq_two hf0 zero_ne_one (IsLocalRing.residue (RLoc i₀) (z i₀)) with
      h0 | h1
    · exact hz0 h0
    · exact hz1 h1
  have hedist_le : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v ≤ 3 := hub u v
  have hedist_ne0 : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v ≠ 0 :=
    SimpleGraph.edist_eq_zero_iff.not.mpr huv_ne
  have hedist_ne1 : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v ≠ 1 :=
    SimpleGraph.edist_eq_one_iff_adj.not.mpr hnot_adj
  have hedist_eq : (SimpleGraph.unitaryCayley (∀ i, RLoc i)).edist u v = 3 := by
    rcases ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hedist_le (ENat.natCast_lt_top 3)).ne with
      ⟨k, hk⟩
    rw [← hk] at hedist_le hedist_ne0 hedist_ne1 hnot_two ⊢
    have hk3 : k ≤ 3 := Nat.cast_le.mp hedist_le
    have hk0 : k ≠ 0 := fun h ↦ hedist_ne0 (by simp [h])
    have hk1 : k ≠ 1 := fun h ↦ hedist_ne1 (by simp [h])
    have hk2 : k ≠ 2 := fun h ↦ hnot_two (by simp [h])
    exact congrArg Nat.cast (by omega : k = 3)
  rw [← hedist_eq]
  exact SimpleGraph.edist_le_ediam

/-- Branch 4 of the diameter classification (`diam`): if `2 ≤ t`, `f₁ = 2`, and `3 ≤ f₂`, then
`(SimpleGraph.unitaryCayley R).diam = 3`. -/
theorem diam_unitaryCayley_of_localProd_first_two_three_le_second {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)]
    [∀ i, Fintype (RLoc i)] [∀ i, IsLocalRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i)
    (hf : Monotone fun i : Fin t ↦ Fintype.card (IsLocalRing.ResidueField (RLoc i)))
    (ht : 2 ≤ t)
    (hf0 : Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩)) = 2)
    (hf1 : 3 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc ⟨1, by omega⟩))) :
    (SimpleGraph.unitaryCayley R).diam = 3 := by
  rw [SimpleGraph.diam, ediam_unitaryCayley_of_localProd_first_two_three_le_second e hf ht hf0 hf1]
  rfl

private lemma eq_zero_iff_ne_zero_of_card_eq_two {K : Type*} [Field K] [Fintype K]
    (h2 : Fintype.card K = 2) {a b : K} (hne : a ≠ b) :
    a = 0 ↔ b ≠ 0 :=
  ⟨by rintro rfl; exact hne.symm, fun hb0 ↦
    have hb1 : b = 1 := (eq_or_eq_of_card_eq_two h2 zero_ne_one b).resolve_left hb0
    (eq_or_eq_of_card_eq_two h2 zero_ne_one a).resolve_right (hb1 ▸ hne)⟩

/-- Branch 5 of the diameter classification (disconnectedness): if `2 ≤ t` and both `f₁ = 2` and
`f₂ = 2`, then `SimpleGraph.unitaryCayley R` is disconnected. -/
theorem not_connected_unitaryCayley_of_localProd_first_two_second_two {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)]
    [∀ i, Fintype (RLoc i)] [∀ i, IsLocalRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i)
    (ht : 2 ≤ t)
    (hf0 : Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩)) = 2)
    (hf1 : Fintype.card (IsLocalRing.ResidueField (RLoc ⟨1, by omega⟩)) = 2) :
    ¬ (SimpleGraph.unitaryCayley R).Connected := by
  classical
  have ht_pos : 0 < t := by omega
  rw [(SimpleGraph.unitaryCayleyIsoOfRingEquiv e).connected_iff]
  intro hconn
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let P : (∀ i, RLoc i) → Prop := fun x ↦
    IsLocalRing.residue (RLoc i₀) (x i₀) = 0 ↔ IsLocalRing.residue (RLoc i₁) (x i₁) = 0
  have hstep : ∀ {x y : ∀ i, RLoc i},
      (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Adj x y → (P x ↔ P y) := by
    intro x y hadj
    have h0 := (pi_unitaryCayley_adj_iff ht_pos).mp hadj i₀
    have h1 := (pi_unitaryCayley_adj_iff ht_pos).mp hadj i₁
    dsimp only [P]
    rw [eq_zero_iff_ne_zero_of_card_eq_two hf0 h0,
      eq_zero_iff_ne_zero_of_card_eq_two hf1 h1, not_iff_not]
  have hwalk : ∀ {x y : ∀ i, RLoc i},
      (SimpleGraph.unitaryCayley (∀ i, RLoc i)).Walk x y → (P x ↔ P y) := by
    intro x y w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  let u : ∀ i, RLoc i := 0
  let v : ∀ i, RLoc i := Function.update 0 i₀ 1
  obtain ⟨w⟩ := hconn u v
  have hPu : P u := by simp [P, u]
  have hPv : ¬ P v := by
    dsimp only [P, v]
    rw [Function.update_self, Function.update_of_ne hi₁₀, Pi.zero_apply, map_one, map_zero]
    simp
  exact hPv ((hwalk w).mp hPu)

/-- Branch 5 of the diameter classification (`ediam`): if `2 ≤ t` and `f₁ = f₂ = 2`, then
`(SimpleGraph.unitaryCayley R).ediam = ⊤`. -/
theorem ediam_unitaryCayley_of_localProd_first_two_second_two {R : Type*} [CommRing R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)]
    [∀ i, Fintype (RLoc i)] [∀ i, IsLocalRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i)
    (ht : 2 ≤ t)
    (hf0 : Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩)) = 2)
    (hf1 : Fintype.card (IsLocalRing.ResidueField (RLoc ⟨1, by omega⟩)) = 2) :
    (SimpleGraph.unitaryCayley R).ediam = ⊤ :=
  SimpleGraph.ediam_eq_top_of_not_connected
    (not_connected_unitaryCayley_of_localProd_first_two_second_two e ht hf0 hf1)

/-- Unified five-branch extended-diameter formula for `SimpleGraph.unitaryCayley R` over a
nontrivial finite commutative ring `R ≃+* ∀ i : Fin t, RLoc i` decomposed into finite local rings
ordered with nondecreasing residue-field cardinalities `f₁ ≤ ⋯ ≤ fₜ`. -/
theorem ediam_unitaryCayley_of_localProd {R : Type*} [CommRing R] [Nontrivial R]
    {t : ℕ} {RLoc : Fin t → Type*} [∀ i, CommRing (RLoc i)] [∀ i, Fintype (RLoc i)]
    [∀ i, IsLocalRing (RLoc i)] (e : R ≃+* ∀ i, RLoc i)
    (hf : Monotone fun i : Fin t ↦ Fintype.card (IsLocalRing.ResidueField (RLoc i))) :
    (SimpleGraph.unitaryCayley R).ediam =
      if ht1 : t = 1 then
        if IsField R then 1 else 2
      else if 3 ≤ Fintype.card
          (IsLocalRing.ResidueField (RLoc ⟨0, pos_of_ringEquiv_pi_fin e⟩)) then 2
      else if 3 ≤ Fintype.card
          (IsLocalRing.ResidueField
            (RLoc ⟨1, by have := pos_of_ringEquiv_pi_fin e; omega⟩)) then 3
      else ⊤ := by
  split_ifs with ht1 hF hf0 hf1
  · exact ediam_unitaryCayley_of_isField hF
  · exact ediam_unitaryCayley_of_localProd_one_not_isField e ht1 hF
  · have ht2 : 2 ≤ t := by have := pos_of_ringEquiv_pi_fin e; omega
    exact ediam_unitaryCayley_of_localProd_three_le_first e hf ht2 hf0
  · have ht2 : 2 ≤ t := by have := pos_of_ringEquiv_pi_fin e; omega
    have hge0 : 2 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩)) :=
      two_le_card_residueField _
    exact ediam_unitaryCayley_of_localProd_first_two_three_le_second e hf ht2 (by omega) hf1
  · have ht2 : 2 ≤ t := by have := pos_of_ringEquiv_pi_fin e; omega
    have hge0 : 2 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc ⟨0, by omega⟩)) :=
      two_le_card_residueField _
    have hge1 : 2 ≤ Fintype.card (IsLocalRing.ResidueField (RLoc ⟨1, by omega⟩)) :=
      two_le_card_residueField _
    exact ediam_unitaryCayley_of_localProd_first_two_second_two e ht2 (by omega) (by omega)

end DiameterClassification

/-! ### 4. Prime-Power Factorization Structure and Diameter of `unitaryCayleyGraph n` -/

section ZModSpecialization

/-- For prime `p` and `0 < r`, the unique maximal ideal of `ZMod (p ^ r)` is generated by `p`. -/
theorem zmod_prime_pow_maximalIdeal_eq_span {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    let _ : IsLocalRing (ZMod (p ^ r)) := ZMod.isLocalRing_prime_pow hp hr
    IsLocalRing.maximalIdeal (ZMod (p ^ r)) =
      Ideal.span ({(p : ZMod (p ^ r))} : Set (ZMod (p ^ r))) := by
  let _ : IsLocalRing (ZMod (p ^ r)) := ZMod.isLocalRing_prime_pow hp hr
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  exact (IsLocalRing.eq_maximalIdeal
    (ZMod.isMaximal_span_of_prime hp (dvd_pow_self p hr.ne'))).symm

/-- For prime `p` and `0 < r`, the maximal ideal of `ZMod (p ^ r)` has `Nat.card` equal to
`p ^ (r - 1)`. -/
theorem natCard_maximalIdeal_zmod_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    let _ : IsLocalRing (ZMod (p ^ r)) := ZMod.isLocalRing_prime_pow hp hr
    Nat.card (IsLocalRing.maximalIdeal (ZMod (p ^ r))) = p ^ (r - 1) := by
  let _ : IsLocalRing (ZMod (p ^ r)) := ZMod.isLocalRing_prime_pow hp hr
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [← ZMod.card_notMem_nonZeroDivisors_prime_pow hp hr]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [Ring.notMem_nonZeroDivisors_iff_not_isUnit_of_finite,
    ← IsLocalRing.residue_eq_zero_iff, ← not_iff_not, not_not]
  exact IsLocalRing.residue_ne_zero_iff_isUnit x

/-- For prime `p` and `0 < r`, the residue field of `ZMod (p ^ r)` has `Nat.card` equal to `p`. -/
theorem natCard_residueField_zmod_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    let _ : IsLocalRing (ZMod (p ^ r)) := ZMod.isLocalRing_prime_pow hp hr
    Nat.card (IsLocalRing.ResidueField (ZMod (p ^ r))) = p := by
  let _ : IsLocalRing (ZMod (p ^ r)) := ZMod.isLocalRing_prime_pow hp hr
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hmul := card_local_eq_mul_card_maximalIdeal (ZMod (p ^ r))
  rw [ZMod.card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    natCard_maximalIdeal_zmod_prime_pow hp hr] at hmul
  have hpow : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  exact Nat.mul_right_cancel (pow_pos hp.pos (r - 1)) (hmul.symm.trans hpow)

/-- `Fintype.card` form of `natCard_maximalIdeal_zmod_prime_pow`. -/
theorem card_maximalIdeal_zmod_prime_pow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    Fintype.card (IsLocalRing.maximalIdeal (ZMod (p ^ r))) = p ^ (r - 1) := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_maximalIdeal_zmod_prime_pow Fact.out (NeZero.pos r)

/-- `Fintype.card` form of `natCard_residueField_zmod_prime_pow`. -/
theorem card_residueField_zmod_prime_pow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    Fintype.card (IsLocalRing.ResidueField (ZMod (p ^ r))) = p := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_residueField_zmod_prime_pow Fact.out (NeZero.pos r)

/-- Congruence isomorphism for `SimpleGraph.completeEquipartiteGraph` across index equalities. -/
def completeEquipartiteGraphCongr {r₁ r₂ t₁ t₂ : ℕ} (hr : r₁ = r₂) (ht : t₁ = t₂) :
    SimpleGraph.completeEquipartiteGraph r₁ t₁ ≃g SimpleGraph.completeEquipartiteGraph r₂ t₂ where
  toEquiv := (finCongr hr).prodCongr (finCongr ht)
  map_rel_iff' := by subst hr; subst ht; intro _ _; rfl

/-- For prime `p` and `0 < r`, `SimpleGraph.unitaryCayleyGraph (p ^ r)` is isomorphic to the
complete equipartite graph with `p` parts each of size `p ^ (r - 1)`. -/
noncomputable def unitaryCayleyGraphPrimePowIso {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    SimpleGraph.unitaryCayleyGraph (p ^ r) ≃g
      SimpleGraph.completeEquipartiteGraph p (p ^ (r - 1)) :=
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  ({ toEquiv := Equiv.refl (ZMod (p ^ r))
     map_rel_iff' := fun {_ _} ↦ by
       rw [SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]; exact Iff.rfl } :
    SimpleGraph.unitaryCayleyGraph (p ^ r) ≃g
      SimpleGraph.unitaryCayley (ZMod (p ^ r))).trans <|
    (unitaryCayleyLocalEquipartiteIso (ZMod (p ^ r))).trans <|
      completeEquipartiteGraphCongr
        (card_residueField_zmod_prime_pow p r)
        (card_maximalIdeal_zmod_prime_pow p r)

/-- Chinese Remainder ring isomorphism `ZMod n ≃+* ∀ i : Fin t, ZMod (p i ^ r i)` for a prime-power
factorization `n = ∏ i, p i ^ r i` with strictly increasing primes `p`. -/
noncomputable def zmodFactorizationRingEquiv {t n : ℕ} {p r : Fin t → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hn : n = ∏ i, p i ^ r i) :
    ZMod n ≃+* ∀ i : Fin t, ZMod (p i ^ r i) :=
  have hcop : Pairwise fun i j : Fin t ↦ (p i ^ r i).Coprime (p j ^ r j) := fun i j hij ↦
    (((Nat.coprime_primes (hp i) (hp j)).mpr (hmono.injective.ne hij)).pow_left
      (r i)).pow_right (r j)
  (ZMod.ringEquivCongr hn).trans (ZMod.prodEquivPi (fun i ↦ p i ^ r i) hcop)

/-- For a prime factorization `n = ∏ i : Fin t, p i ^ r i` (`0 < t`, `p₁ < ⋯ < pₜ`, `0 < rᵢ`),
`SimpleGraph.unitaryCayleyGraph n` is isomorphic to the indexed direct product of the complete
equipartite graphs `completeEquipartiteGraph (p i) (p i ^ (r i - 1))`. -/
noncomputable def unitaryCayleyGraphFactorizationIso {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    SimpleGraph.unitaryCayleyGraph n ≃g
      SimpleGraph.piTensorProd
        (fun i : Fin t ↦ SimpleGraph.completeEquipartiteGraph (p i) (p i ^ (r i - 1))) :=
  let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let _ : ∀ i, IsLocalRing (ZMod (p i ^ r i)) := fun i ↦ ZMod.isLocalRing_prime_pow (hp i) (hr i)
  let eEq : SimpleGraph.unitaryCayleyGraph n ≃g SimpleGraph.unitaryCayley (ZMod n) :=
    { toEquiv := Equiv.refl (ZMod n)
      map_rel_iff' := fun {_ _} ↦ by
        rw [SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]; exact Iff.rfl }
  let eFactor : ∀ i : Fin t,
      SimpleGraph.unitaryCayley (ZMod (p i ^ r i)) ≃g
        SimpleGraph.completeEquipartiteGraph (p i) (p i ^ (r i - 1)) := fun i ↦
    ({ toEquiv := Equiv.refl (ZMod (p i ^ r i))
       map_rel_iff' := fun {_ _} ↦ by
         rw [SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]; exact Iff.rfl } :
      SimpleGraph.unitaryCayley (ZMod (p i ^ r i)) ≃g
        SimpleGraph.unitaryCayleyGraph (p i ^ r i)).trans
      (unitaryCayleyGraphPrimePowIso (hp i) (hr i))
  eEq.trans <|
    (unitaryCayleyProdIsoPiTensorProd (zmodFactorizationRingEquiv hp hmono hn)).trans
      (piTensorProdCongr eFactor)

/-- For every natural number `n : ℕ`, `SimpleGraph.unitaryCayleyGraph n` is connected. -/
theorem unitaryCayleyGraph_connected (n : ℕ) : (SimpleGraph.unitaryCayleyGraph n).Connected := by
  rw [← SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]
  have hstep : ∀ x : ZMod n, (SimpleGraph.unitaryCayley (ZMod n)).Reachable x (x + 1) := fun x ↦
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (lt_of_le_of_lt (SimpleGraph.edist_unitaryCayley_add_unit_le x (1 : (ZMod n)ˣ))
        (ENat.natCast_lt_top 1)).ne
  have hnat : ∀ k : ℕ, (SimpleGraph.unitaryCayley (ZMod n)).Reachable 0 (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_add, Nat.cast_one]; exact ih.trans (hstep k)
  rcases eq_or_ne n 0 with rfl | hn0
  · have hint : ∀ x : ZMod 0, (SimpleGraph.unitaryCayley (ZMod 0)).Reachable 0 x := by
      intro x
      change (SimpleGraph.unitaryCayley ℤ).Reachable 0 x
      rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
      · exact hnat k
      · induction k with
        | zero => simp
        | succ k ih =>
          have hstep' : (SimpleGraph.unitaryCayley ℤ).Reachable
              (-((k + 1 : ℕ) : ℤ)) (-((k + 1 : ℕ) : ℤ) + 1) := hstep _
          rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at hstep'
          exact ih.trans hstep'.symm
    exact ⟨fun x y ↦ (hint x).symm.trans (hint y)⟩
  · have : NeZero n := ⟨hn0⟩
    have hall : ∀ x : ZMod n, (SimpleGraph.unitaryCayley (ZMod n)).Reachable 0 x :=
      fun x ↦ by simpa [ZMod.natCast_zmod_val] using hnat x.val
    exact ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩

private lemma two_le_of_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hr : ∀ i, 0 < r i) (hn : n = ∏ i, p i ^ r i) :
    2 ≤ n := by
  subst hn
  let i₀ : Fin t := ⟨0, ht⟩
  exact ((hp i₀).two_le.trans (Nat.le_self_pow (hr i₀).ne' (p i₀))).trans
    (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (r i))
      (Finset.dvd_prod_of_mem (fun i ↦ p i ^ r i) (Finset.mem_univ i₀)))

/-- Branch 1 of the diameter formula for `unitaryCayleyGraph n` (`ediam`): when `t = 1` and
`r₁ = 1` (so `n = p₁` is prime), `(SimpleGraph.unitaryCayleyGraph n).ediam = 1`. -/
theorem ediam_unitaryCayleyGraph_of_factorization_one_one {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht1 : t = 1) (hr1 : r ⟨0, ht⟩ = 1) :
    (SimpleGraph.unitaryCayleyGraph n).ediam = 1 := by
  have hn_eq : n = p ⟨0, ht⟩ := by
    subst ht1
    rw [hn, Fin.prod_univ_one]
    change p ⟨0, ht⟩ ^ r ⟨0, ht⟩ = p ⟨0, ht⟩
    rw [hr1, pow_one]
  rw [← SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]
  exact ediam_unitaryCayley_of_isField (ZMod.isField_iff_prime.mpr (hn_eq ▸ hp ⟨0, ht⟩))

/-- Branch 1 of the diameter formula for `unitaryCayleyGraph n` (`diam`): when `t = 1` and
`r₁ = 1`, `(SimpleGraph.unitaryCayleyGraph n).diam = 1`. -/
theorem diam_unitaryCayleyGraph_of_factorization_one_one {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht1 : t = 1) (hr1 : r ⟨0, ht⟩ = 1) :
    (SimpleGraph.unitaryCayleyGraph n).diam = 1 := by
  rw [SimpleGraph.diam, ediam_unitaryCayleyGraph_of_factorization_one_one ht hp hr hn ht1 hr1,
    ENat.toNat_one]

/-- Branch 2 of the diameter formula for `unitaryCayleyGraph n` (`ediam`): when `t = 1` and
`1 < r₁` (so `n = p₁ ^ r₁` is a proper prime power),
`(SimpleGraph.unitaryCayleyGraph n).ediam = 2`. -/
theorem ediam_unitaryCayleyGraph_of_factorization_one_gt_one {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht1 : t = 1) (hr1 : 1 < r ⟨0, ht⟩) :
    (SimpleGraph.unitaryCayleyGraph n).ediam = 2 := by
  let _ : ∀ i, IsLocalRing (ZMod (p i ^ r i)) := fun i ↦ ZMod.isLocalRing_prime_pow (hp i) (hr i)
  have hn_eq : n = p ⟨0, ht⟩ ^ r ⟨0, ht⟩ := by subst ht1; rw [hn, Fin.prod_univ_one]; rfl
  have hn_not_prime : ¬ n.Prime := by
    rw [hn_eq]
    intro hpr
    have hp0 := hp ⟨0, ht⟩
    rcases (Nat.dvd_prime hpr).mp (dvd_pow_self (p ⟨0, ht⟩) (by omega)) with h1 | heq
    · exact hp0.ne_one h1
    · have hlt := Nat.pow_lt_pow_right hp0.one_lt hr1
      rw [pow_one] at hlt
      exact hlt.ne heq
  rw [← SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]
  exact ediam_unitaryCayley_of_localProd_one_not_isField
    (zmodFactorizationRingEquiv hp hmono hn) ht1 (mt ZMod.isField_iff_prime.mp hn_not_prime)

/-- Branch 2 of the diameter formula for `unitaryCayleyGraph n` (`diam`): when `t = 1` and
`1 < r₁`, `(SimpleGraph.unitaryCayleyGraph n).diam = 2`. -/
theorem diam_unitaryCayleyGraph_of_factorization_one_gt_one {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht1 : t = 1) (hr1 : 1 < r ⟨0, ht⟩) :
    (SimpleGraph.unitaryCayleyGraph n).diam = 2 := by
  rw [SimpleGraph.diam,
    ediam_unitaryCayleyGraph_of_factorization_one_gt_one ht hp hmono hr hn ht1 hr1]; rfl

/-- Branch 3 of the diameter formula for `unitaryCayleyGraph n` (`ediam`): when `2 ≤ t` and
`3 ≤ p₁`, `(SimpleGraph.unitaryCayleyGraph n).ediam = 2`. -/
theorem ediam_unitaryCayleyGraph_of_factorization_two_le_three_le {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht2 : 2 ≤ t) (hp0 : 3 ≤ p ⟨0, ht⟩) :
    (SimpleGraph.unitaryCayleyGraph n).ediam = 2 := by
  let _ : ∀ i, Fact (p i).Prime := fun i ↦ ⟨hp i⟩
  let _ : ∀ i, NeZero (r i) := fun i ↦ ⟨(hr i).ne'⟩
  have hf : Monotone fun i : Fin t ↦
      Fintype.card (IsLocalRing.ResidueField (ZMod (p i ^ r i))) := by
    intro i j hij; dsimp only
    rw [card_residueField_zmod_prime_pow (p i) (r i),
      card_residueField_zmod_prime_pow (p j) (r j)]
    exact hmono.monotone hij
  have hf0 : 3 ≤ Fintype.card
      (IsLocalRing.ResidueField (ZMod (p ⟨0, by omega⟩ ^ r ⟨0, by omega⟩))) := by
    rw [card_residueField_zmod_prime_pow]; exact hp0
  rw [← SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]
  exact ediam_unitaryCayley_of_localProd_three_le_first
    (zmodFactorizationRingEquiv hp hmono hn) hf ht2 hf0

/-- Branch 3 of the diameter formula for `unitaryCayleyGraph n` (`diam`): when `2 ≤ t` and
`3 ≤ p₁`, `(SimpleGraph.unitaryCayleyGraph n).diam = 2`. -/
theorem diam_unitaryCayleyGraph_of_factorization_two_le_three_le {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht2 : 2 ≤ t) (hp0 : 3 ≤ p ⟨0, ht⟩) :
    (SimpleGraph.unitaryCayleyGraph n).diam = 2 := by
  rw [SimpleGraph.diam,
    ediam_unitaryCayleyGraph_of_factorization_two_le_three_le ht hp hmono hr hn ht2 hp0]; rfl

/-- Branch 4 of the diameter formula for `unitaryCayleyGraph n` (`ediam`): when `2 ≤ t` and
`p₁ = 2` (forcing `3 ≤ p₂` since `p₁ < p₂`), `(SimpleGraph.unitaryCayleyGraph n).ediam = 3`. -/
theorem ediam_unitaryCayleyGraph_of_factorization_two_le_eq_two {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht2 : 2 ≤ t) (hp0 : p ⟨0, ht⟩ = 2) :
    (SimpleGraph.unitaryCayleyGraph n).ediam = 3 := by
  let _ : ∀ i, Fact (p i).Prime := fun i ↦ ⟨hp i⟩
  let _ : ∀ i, NeZero (r i) := fun i ↦ ⟨(hr i).ne'⟩
  have hf : Monotone fun i : Fin t ↦
      Fintype.card (IsLocalRing.ResidueField (ZMod (p i ^ r i))) := by
    intro i j hij; dsimp only
    rw [card_residueField_zmod_prime_pow (p i) (r i),
      card_residueField_zmod_prime_pow (p j) (r j)]
    exact hmono.monotone hij
  have hf0 : Fintype.card
      (IsLocalRing.ResidueField (ZMod (p ⟨0, by omega⟩ ^ r ⟨0, by omega⟩))) = 2 := by
    rw [card_residueField_zmod_prime_pow]; exact hp0
  have hp01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ :=
    hmono (by change (0 : ℕ) < 1; omega : (⟨0, by omega⟩ : Fin t) < ⟨1, by omega⟩)
  have hf1 : 3 ≤ Fintype.card
      (IsLocalRing.ResidueField (ZMod (p ⟨1, by omega⟩ ^ r ⟨1, by omega⟩))) := by
    rw [card_residueField_zmod_prime_pow]
    have hp0' : p ⟨0, by omega⟩ = 2 := hp0; omega
  rw [← SimpleGraph.unitaryCayley_zmod_eq_unitaryCayleyGraph]
  exact ediam_unitaryCayley_of_localProd_first_two_three_le_second
    (zmodFactorizationRingEquiv hp hmono hn) hf ht2 hf0 hf1

/-- Branch 4 of the diameter formula for `unitaryCayleyGraph n` (`diam`): when `2 ≤ t` and
`p₁ = 2`, `(SimpleGraph.unitaryCayleyGraph n).diam = 3`. -/
theorem diam_unitaryCayleyGraph_of_factorization_two_le_eq_two {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) (ht2 : 2 ≤ t) (hp0 : p ⟨0, ht⟩ = 2) :
    (SimpleGraph.unitaryCayleyGraph n).diam = 3 := by
  rw [SimpleGraph.diam,
    ediam_unitaryCayleyGraph_of_factorization_two_le_eq_two ht hp hmono hr hn ht2 hp0]; rfl

/-- Combined four-branch extended-diameter formula for `SimpleGraph.unitaryCayleyGraph n` from the
prime factorization `n = ∏ i : Fin t, p i ^ r i` (`0 < t`, `p₁ < ⋯ < pₜ`, `0 < rᵢ`). -/
theorem ediam_unitaryCayleyGraph_of_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    (SimpleGraph.unitaryCayleyGraph n).ediam =
      if t = 1 then
        if r ⟨0, ht⟩ = 1 then 1 else 2
      else if 3 ≤ p ⟨0, ht⟩ then 2
      else 3 := by
  split_ifs with ht1 hr1 hp0
  · exact ediam_unitaryCayleyGraph_of_factorization_one_one ht hp hr hn ht1 hr1
  · have hr_pos : 0 < r ⟨0, ht⟩ := hr ⟨0, ht⟩
    exact ediam_unitaryCayleyGraph_of_factorization_one_gt_one ht hp hmono hr hn ht1 (by omega)
  · exact ediam_unitaryCayleyGraph_of_factorization_two_le_three_le ht hp hmono hr hn (by omega) hp0
  · have hp2 : 2 ≤ p ⟨0, ht⟩ := (hp ⟨0, ht⟩).two_le
    exact ediam_unitaryCayleyGraph_of_factorization_two_le_eq_two ht hp hmono hr hn
      (by omega) (by omega)

/-- Combined four-branch diameter formula for `SimpleGraph.unitaryCayleyGraph n` from the prime
factorization `n = ∏ i : Fin t, p i ^ r i` (`0 < t`, `p₁ < ⋯ < pₜ`, `0 < rᵢ`). -/
theorem diam_unitaryCayleyGraph_of_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    (SimpleGraph.unitaryCayleyGraph n).diam =
      if t = 1 then
        if r ⟨0, ht⟩ = 1 then 1 else 2
      else if 3 ≤ p ⟨0, ht⟩ then 2
      else 3 := by
  rw [SimpleGraph.diam, ediam_unitaryCayleyGraph_of_factorization ht hp hmono hr hn]
  split_ifs <;> rfl

/-- Connectedness of `SimpleGraph.unitaryCayleyGraph n` deduced directly from the finite
extended-diameter bound on `n = ∏ i : Fin t, p i ^ r i`. -/
theorem unitaryCayleyGraph_connected_of_factorization {t n : ℕ} {p r : Fin t → ℕ}
    (ht : 0 < t) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (hr : ∀ i, 0 < r i)
    (hn : n = ∏ i, p i ^ r i) :
    (SimpleGraph.unitaryCayleyGraph n).Connected := by
  have : NeZero n := ⟨by have := two_le_of_factorization ht hp hr hn; omega⟩
  refine SimpleGraph.connected_of_ediam_ne_top ?_
  rw [ediam_unitaryCayleyGraph_of_factorization ht hp hmono hr hn]
  split_ifs <;> intro h <;> exact ENat.natCast_ne_top _ h

end ZModSpecialization

/-! ### 5. Concrete Non-Vacuity Witnesses Across All Five Diameter Regimes -/

section ConcreteWitnesses

/-- Concrete witness for the prime-field branch (`n = 5`): `unitaryCayleyGraph 5` has diameter `1`.
-/
theorem diam_unitaryCayleyGraph_five : (SimpleGraph.unitaryCayleyGraph 5).diam = 1 :=
  diam_unitaryCayleyGraph_of_factorization (t := 1) (n := 5) (p := ![5]) (r := ![1])
    Nat.one_pos (by intro i; fin_cases i; exact Nat.prime_five)
    (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)
    (by intro i; fin_cases i; decide) (by decide)

/-- Concrete witness for the proper prime-power branch (`n = 9 = 3 ^ 2`):
`unitaryCayleyGraph 9` has diameter `2`. -/
theorem diam_unitaryCayleyGraph_nine : (SimpleGraph.unitaryCayleyGraph 9).diam = 2 :=
  diam_unitaryCayleyGraph_of_factorization (t := 1) (n := 9) (p := ![3]) (r := ![2])
    Nat.one_pos (by intro i; fin_cases i; exact Nat.prime_three)
    (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)
    (by intro i; fin_cases i; decide) (by decide)

/-- Concrete witness for the odd composite branch (`n = 15 = 3 * 5`):
`unitaryCayleyGraph 15` has diameter `2`. -/
theorem diam_unitaryCayleyGraph_fifteen : (SimpleGraph.unitaryCayleyGraph 15).diam = 2 := by
  rw [diam_unitaryCayleyGraph_of_factorization (t := 2) (n := 15) (p := ![3, 5]) (r := ![1, 1])
    (by decide) (by intro i; fin_cases i <;> decide)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (by intro i; fin_cases i <;> decide) (by decide)]
  decide

/-- Concrete witness for the even composite branch (`n = 6 = 2 * 3`):
`unitaryCayleyGraph 6` has diameter `3`. -/
theorem diam_unitaryCayleyGraph_six : (SimpleGraph.unitaryCayleyGraph 6).diam = 3 := by
  rw [diam_unitaryCayleyGraph_of_factorization (t := 2) (n := 6) (p := ![2, 3]) (r := ![1, 1])
    (by decide) (by intro i; fin_cases i <;> decide)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (by intro i; fin_cases i <;> decide) (by decide)]
  decide

/-- Concrete witness for the disconnected non-cyclic local-product branch (`R = ZMod 2 × ZMod 2`,
`t = 2`, `f₁ = f₂ = 2`): `unitaryCayley (ZMod 2 × ZMod 2)` is disconnected and has extended diameter
`⊤`. -/
theorem not_connected_and_ediam_top_zmod_two_prod :
    ¬ (SimpleGraph.unitaryCayley (ZMod 2 × ZMod 2)).Connected ∧
      (SimpleGraph.unitaryCayley (ZMod 2 × ZMod 2)).ediam = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : ZMod 2 × ZMod 2 ≃+* (Fin 2 → ZMod (2 ^ 1)) :=
    (RingEquiv.piFinTwo fun _ : Fin 2 ↦ ZMod 2).symm.trans
      (RingEquiv.piCongrRight fun _ ↦ ZMod.ringEquivCongr (pow_one 2).symm)
  have hf : Fintype.card (IsLocalRing.ResidueField (ZMod (2 ^ 1))) = 2 :=
    card_residueField_zmod_prime_pow 2 1
  exact ⟨not_connected_unitaryCayley_of_localProd_first_two_second_two e (by decide) hf hf,
    ediam_unitaryCayley_of_localProd_first_two_second_two e (by decide) hf hf⟩

end ConcreteWitnesses

end Papers.arxiv_2505_06099
