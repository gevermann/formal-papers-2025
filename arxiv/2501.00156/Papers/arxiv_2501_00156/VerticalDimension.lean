module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00156.VerticalIncidence

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Dominance and Generic Dimension of Vertically Parametrised Ideals

Formalization of dominance over parameter space and the generic Krull dimension theorem for
vertically parametrised Laurent polynomial ideals from Section 2.2 of Oliver Daisey, Yue Ren, and
Yuvraj Singh, *Embedding polynomial systems into vertically parametrised families: A case study on
ODEbase* (`arXiv:2501.00156v1`).

Building on the row-rank theorem and incidence coordinate ring isomorphism in
`Papers.«arxiv-2501.00156».VerticalIncidence`:

1. **Dominance over parameter space**: whenever `r ≤ n`, `c : Matrix (Fin r) (Fin m) K` has
   `K`-linearly independent rows, and some closed specialisation `P : Fin m → K` has proper
   specialised ideal of Krull dimension at most `n - r`, the canonical `K`-algebra homomorphism
   `MvPolynomial (Fin m) K →+* (ParamLaurent m n K ⧸ verticalIdeal S c)` is injective. In
   particular, this holds at `P = (1, ..., 1)` for any complete intersection `⟨F⟩` of codimension
   `r` expanding along `(S, c)`.
2. **Generic Krull dimension**: localizing away from nonzero polynomials in `K[a₁, ..., aₘ]` yields
   `genericDim (verticalIdeal S c) = n - r` and `genericDim (minimalVerticalIdeal F) = n - r`,
   independently of the choice of generating set `F` of a complete intersection `I`.

All proofs use standard Lean axioms only.

## Main declarations

- **Dominance over parameter space**:
  `algebraMap_mvPolynomial_quotient_verticalIdeal_injective_of_specializeAt`,
  `algebraMap_mvPolynomial_quotient_verticalIdeal_injective`,
  `injective_mvPolynomial_quotient_verticalIdeal`.
- **Generic Krull dimension**:
  `idealGenericSpecialize_verticalIdeal_ne_top`,
  `genericDim_verticalIdeal_eq`.
- **Specialisations to minimal vertical ideals**:
  `isDomain_quotient_minimalVerticalIdeal`,
  `ringKrullDim_quotient_minimalVerticalIdeal`,
  `idealGenericSpecialize_minimalVerticalIdeal_ne_top`,
  `genericDim_minimalVerticalIdeal_eq`,
  `genericDim_minimalVerticalIdeal_eq_of_isCompleteIntersection`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 2.2, Lemma 2.7 (`\label{lem:dimension}`):
  `algebraMap_mvPolynomial_quotient_verticalIdeal_injective_of_specializeAt`,
  `algebraMap_mvPolynomial_quotient_verticalIdeal_injective`,
  `genericDim_verticalIdeal_eq`,
  `genericDim_minimalVerticalIdeal_eq`,
  `genericDim_minimalVerticalIdeal_eq_of_isCompleteIntersection`.
-/

public section

namespace Papers.arxiv_2501_00156

open AddMonoidAlgebra Finset
open scoped nonZeroDivisors

/-! ### Dominance over parameter space -/

section Dominance

private lemma specializeAt_surjective {m n : ℕ} {K : Type*} [CommSemiring K] (P : Fin m → K) :
    Function.Surjective
      ((specializeAt (n := n) P).toRingHom : ParamLaurent m n K →+* MvLaurent n K) := by
  intro g
  refine ⟨AddMonoidAlgebra.mapAlgHom (Fin n → ℤ) (Algebra.ofId K (MvPolynomial (Fin m) K)) g, ?_⟩
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp_all
  | single α a => simp

private lemma ker_specializeAt {m n : ℕ} {K : Type*} [CommRing K] (P : Fin m → K) :
    RingHom.ker ((specializeAt (n := n) P).toRingHom : ParamLaurent m n K →+* MvLaurent n K) =
      (RingHom.ker (MvPolynomial.eval P)).map
        (algebraMap (MvPolynomial (Fin m) K) (ParamLaurent m n K)) := by
  classical
  let mP : Ideal (MvPolynomial (Fin m) K) := RingHom.ker (MvPolynomial.eval P)
  apply le_antisymm
  · intro p hp
    have hp_sum : p = ∑ α ∈ p.coeff.support, AddMonoidAlgebra.single α (p.coeff α) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun β ↦ ?_)
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      by_cases hβ : β ∈ p.coeff.support
      · rw [Finset.sum_eq_single β]
        · simp
        · intro α _ hαβ; simp [AddMonoidAlgebra.coeff_single, hαβ]
        · intro h; exact (h hβ).elim
      · rw [Finsupp.notMem_support_iff.mp hβ, Finset.sum_eq_zero]
        intro α hα
        have hαβ : α ≠ β := fun heq ↦ hβ (heq ▸ hα)
        simp [AddMonoidAlgebra.coeff_single, hαβ]
    rw [hp_sum]
    refine sum_mem fun α _ ↦ ?_
    have hcoeff : p.coeff α ∈ mP := by
      change MvPolynomial.eval P (p.coeff α) = 0
      have h0 : specializeAt (n := n) P p = 0 := hp
      have hc := congr_arg (fun q : MvLaurent n K ↦ q.coeff α) h0
      rwa [coeff_specializeAt, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hsingle : AddMonoidAlgebra.single α (p.coeff α) =
        AddMonoidAlgebra.single α (1 : MvPolynomial (Fin m) K) *
          algebraMap (MvPolynomial (Fin m) K) (ParamLaurent m n K) (p.coeff α) := by
      rw [MvLaurent.algebraMap_eq_monomial_zero, MvLaurent.monomial_def,
        AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [hsingle]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hcoeff)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have ha0 : MvPolynomial.eval P a = 0 := ha
    change specializeAt (n := n) P (AddMonoidAlgebra.single 0 a) = 0
    simp [ha0]

private noncomputable def closedFiberRingEquiv {r m n : ℕ} {K : Type*} [CommRing K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin r) (Fin m) K) (P : Fin m → K) :
    ((ParamLaurent m n K ⧸ verticalIdeal S c) ⧸
      (RingHom.ker (MvPolynomial.eval P)).map
        (algebraMap (MvPolynomial (Fin m) K) (ParamLaurent m n K ⧸ verticalIdeal S c))) ≃+*
      (MvLaurent n K ⧸ idealSpecializeAt (verticalIdeal S c) P) := by
  let A := MvPolynomial (Fin m) K
  let PL := ParamLaurent m n K
  let J := verticalIdeal S c
  let B := PL ⧸ J
  let I := idealSpecializeAt J P
  let mP : Ideal A := RingHom.ker (MvPolynomial.eval P)
  let evP : PL →+* MvLaurent n K := (specializeAt (n := n) P).toRingHom
  have hevP_surj : Function.Surjective evP := specializeAt_surjective P
  have hJ_map : J.map evP = I := (idealSpecializeAt_def J P).symm
  let π₁ : PL →+* B ⧸ mP.map (algebraMap A B) :=
    (Ideal.Quotient.mk (mP.map (algebraMap A B))).comp (Ideal.Quotient.mk J)
  let π₂ : PL →+* MvLaurent n K ⧸ I := (Ideal.Quotient.mk I).comp evP
  have hπ₁_surj : Function.Surjective π₁ :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hπ₂_surj : Function.Surjective π₂ := Ideal.Quotient.mk_surjective.comp hevP_surj
  have hker₁ : RingHom.ker π₁ = J ⊔ mP.map (algebraMap A PL) := by
    have halg : algebraMap A B = (Ideal.Quotient.mk J).comp (algebraMap A PL) := rfl
    rw [← RingHom.comap_ker, Ideal.mk_ker, halg, ← Ideal.map_map,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  have hker₂ : RingHom.ker π₂ = J ⊔ mP.map (algebraMap A PL) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← hJ_map, Ideal.comap_map_of_surjective evP hevP_surj]
    change J ⊔ RingHom.ker evP = J ⊔ mP.map (algebraMap A PL)
    rw [ker_specializeAt P]
  exact (RingHom.quotientKerEquivOfSurjective hπ₁_surj).symm.trans
    ((Ideal.quotEquivOfEq (hker₁.trans hker₂.symm)).trans
      (RingHom.quotientKerEquivOfSurjective hπ₂_surj))

/-- **Dominance over parameter space from a closed fibre bound.** If `r ≤ n`, the coefficient
matrix `c : Matrix (Fin r) (Fin m) K` has `K`-linearly independent rows, and the specialisation of
`verticalIdeal S c` at some parameter point `P : Fin m → K` is a proper ideal of Krull dimension
at most `n - r`, then the canonical algebra map
`MvPolynomial (Fin m) K →+* (ParamLaurent m n K ⧸ verticalIdeal S c)` is injective. -/
theorem algebraMap_mvPolynomial_quotient_verticalIdeal_injective_of_specializeAt
    {r m n : ℕ} {K : Type*} [Field K] {S : Fin m → Fin n → ℤ} {c : Matrix (Fin r) (Fin m) K}
    (hrn : r ≤ n) (hc : LinearIndependent K c) (P : Fin m → K)
    (hne : idealSpecializeAt (verticalIdeal S c) P ≠ ⊤)
    (hdim : ringKrullDim (MvLaurent n K ⧸ idealSpecializeAt (verticalIdeal S c) P) ≤
      ((n - r : ℕ) : WithBot ℕ∞)) :
    Function.Injective
      (algebraMap (MvPolynomial (Fin m) K) (ParamLaurent m n K ⧸ verticalIdeal S c)) := by
  let A := MvPolynomial (Fin m) K
  let B := ParamLaurent m n K ⧸ verticalIdeal S c
  let φ : A →+* B := algebraMap A B
  let I := idealSpecializeAt (verticalIdeal S c) P
  have _ : IsDomain B := isDomain_quotient_verticalIdeal_of_linearIndependent hc
  have _ : Algebra.FiniteType K B := finiteType_quotient_verticalIdeal S c
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hB_dim : ringKrullDim B = ((m + n - r : ℕ) : WithBot ℕ∞) :=
    ringKrullDim_quotient_verticalIdeal_of_linearIndependent hc
  let mP : Ideal A := RingHom.ker (MvPolynomial.eval P)
  have hmP_max : mP.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun k ↦ ⟨MvPolynomial.C k, MvPolynomial.eval_C k⟩
  let eFib := closedFiberRingEquiv S c P
  have _ : Nontrivial (MvLaurent n K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hmPB_ne_top : mP.map φ ≠ ⊤ :=
    Ideal.Quotient.nontrivial_iff.mp (eFib.nontrivial_congr.mpr inferInstance)
  obtain ⟨M, hM_max, hmPM⟩ := Ideal.exists_le_maximal (mP.map φ) hmPB_ne_top
  have _ : M.IsPrime := hM_max.isPrime
  let q : Ideal A := RingHom.ker φ
  have _ : q.IsPrime := RingHom.ker_isPrime φ
  let D := A ⧸ q
  have _ : IsDomain D := (Ideal.Quotient.isDomain_iff_prime q).mpr inferInstance
  let ψ : D →+* B := RingHom.kerLift φ
  have hψ_comp : ψ.comp (Ideal.Quotient.mk q) = φ := RingHom.ext fun _ ↦ rfl
  let _ : Algebra D B := ψ.toAlgebra
  let mD : Ideal D := M.under D
  have _ : mD.IsPrime := Ideal.IsPrime.under D M
  have hM_comap : M.comap φ = mP := by
    have hle : mP ≤ M.comap φ := Ideal.le_comap_map.trans (Ideal.comap_mono hmPM)
    have hprime : (M.comap φ).IsPrime := Ideal.IsPrime.comap φ
    exact (hmP_max.eq_of_le hprime.ne_top hle).symm
  have hqmP : q ≤ mP := hM_comap ▸ Ideal.comap_mono bot_le
  have hmD_eq : mD = mP.map (Ideal.Quotient.mk q) := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk q a ∈ mD ↔ a ∈ mP := by
      change ψ (Ideal.Quotient.mk q a) ∈ M ↔ a ∈ mP
      rw [← RingHom.comp_apply, hψ_comp, ← Ideal.mem_comap, hM_comap]
    have h2 : Ideal.Quotient.mk q a ∈ mP.map (Ideal.Quotient.mk q) ↔ a ∈ mP := by
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      refine ⟨fun ⟨a', ha', heq⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
      simpa using add_mem (hqmP (Ideal.Quotient.eq.mp heq.symm)) ha'
    exact h1.trans h2.symm
  have hmDB_map : mD.map (algebraMap D B) = mP.map φ := by
    change mD.map ψ = mP.map φ; rw [hmD_eq, Ideal.map_map, hψ_comp]
  have hht := Ideal.height_le_height_add_of_liesOver mD M
  rw [hmDB_map] at hht
  have hM_ht : (M.height : WithBot ℕ∞) = ((m + n - r : ℕ) : WithBot ℕ∞) := by
    rw [TauCeti.height_eq_ringKrullDim_of_isMaximal K M, hB_dim]
  have hmD_ht : (mD.height : WithBot ℕ∞) ≤ ringKrullDim D :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  have _ : (M.map (Ideal.Quotient.mk (mP.map φ))).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hmPM
  have hfib_ht : ((M.map (Ideal.Quotient.mk (mP.map φ))).height : WithBot ℕ∞) ≤
      ((n - r : ℕ) : WithBot ℕ∞) :=
    (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top').trans
      (by rw [ringKrullDim_eq_of_ringEquiv eFib]; exact hdim)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim D = (d : WithBot ℕ∞) :=
    ⟨(Algebra.trdeg K D).toNat, TauCeti.ringKrullDim_eq_toNat_trdeg K D⟩
  have hineq : ((m + n - r : ℕ) : WithBot ℕ∞) ≤ ((d + (n - r) : ℕ) : WithBot ℕ∞) := by
    calc ((m + n - r : ℕ) : WithBot ℕ∞)
        = (M.height : WithBot ℕ∞) := hM_ht.symm
      _ ≤ (mD.height : WithBot ℕ∞) +
            ((M.map (Ideal.Quotient.mk (mP.map φ))).height : WithBot ℕ∞) := by exact_mod_cast hht
      _ ≤ ringKrullDim D + ((n - r : ℕ) : WithBot ℕ∞) := add_le_add hmD_ht hfib_ht
      _ = ((d + (n - r) : ℕ) : WithBot ℕ∞) := by rw [hd]; norm_cast
  have hnat : m + n - r ≤ d + (n - r) := by exact_mod_cast hineq
  have hcard : (Nat.card (Fin m) : WithBot ℕ∞) ≤ ringKrullDim D := by
    rw [hd, Nat.card_eq_fintype_card, Fintype.card_fin]; exact_mod_cast (by omega : m ≤ d)
  have hinj_mk : Function.Injective (Ideal.Quotient.mk q) :=
    RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial
      (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective hcard
  change Function.Injective φ; rw [← hψ_comp]
  exact (RingHom.kerLift_injective φ).comp hinj_mk

/-- **Dominance over parameter space.** If `F : Fin r → MvLaurent n K` generates a complete
intersection ideal of codimension `r` over a field `K` and expands with respect to `(S, c)`, then
the canonical algebra map `MvPolynomial (Fin m) K →+* (ParamLaurent m n K ⧸ verticalIdeal S c)`
is injective. -/
theorem algebraMap_mvPolynomial_quotient_verticalIdeal_injective {r m n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} {S : Fin m → Fin n → ℤ} {c : Matrix (Fin r) (Fin m) K}
    (hF : ∀ i, F i = ∑ j, MvLaurent.monomial (S j) (c i j))
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    Function.Injective
      (algebraMap (MvPolynomial (Fin m) K) (ParamLaurent m n K ⧸ verticalIdeal S c)) := by
  obtain ⟨hrn, hI_ne_top, hI_dim, _⟩ := (isCompleteIntersection_iff r _).mp hCI
  have hc : LinearIndependent K c :=
    matrix_rows_linearIndependent_of_isCompleteIntersection hF hCI
  have hspec : idealSpecializeAt (verticalIdeal S c) (fun _ ↦ 1) = Ideal.span (Set.range F) := by
    rw [verticalIdeal_def, idealSpecializeAt_span_range, specializeAt_one_verticalSystem]
    congr 1; congr 1; funext i
    rw [hF i]
    simp_rw [MvLaurent.monomial_def]
  exact algebraMap_mvPolynomial_quotient_verticalIdeal_injective_of_specializeAt hrn hc
    (fun _ ↦ 1) (hspec ▸ hI_ne_top) (by rw [hspec, hI_dim])

/-- Injectivity of the parameter-ring inclusion into `ParamLaurent m n K ⧸ verticalIdeal S c`
phrased on the composite
`(Ideal.Quotient.mk (verticalIdeal S c)).comp AddMonoidAlgebra.singleZeroRingHom`. -/
theorem injective_mvPolynomial_quotient_verticalIdeal {r m n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} {S : Fin m → Fin n → ℤ} {c : Matrix (Fin r) (Fin m) K}
    (hF : ∀ i, F i = ∑ j, MvLaurent.monomial (S j) (c i j))
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    Function.Injective
      ((Ideal.Quotient.mk (verticalIdeal S c)).comp
        (AddMonoidAlgebra.singleZeroRingHom : MvPolynomial (Fin m) K →+* ParamLaurent m n K)) :=
  algebraMap_mvPolynomial_quotient_verticalIdeal_injective hF hCI

end Dominance

/-! ### Localization to generic parameters and generic Krull dimension -/

section GenericDimension

private lemma isLocalization_genericLaurent (m n : ℕ) (K : Type*) [Field K] :
    @IsLocalization (ParamLaurent m n K) _
      (Algebra.algebraMapSubmonoid (ParamLaurent m n K) (MvPolynomial (Fin m) K)⁰)
      (GenericLaurent m n K) _ genericSpecialize.toRingHom.toAlgebra := by
  let A := MvPolynomial (Fin m) K
  let Ka := FractionRing A
  let P := ParamLaurent m n K
  let G := GenericLaurent m n K
  let _ : Algebra P G := genericSpecialize.toRingHom.toAlgebra
  have halg : ∀ p : P, algebraMap P G p = genericSpecialize p := fun _ ↦ rfl
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, a, ha, rfl⟩
    rw [halg]
    change IsUnit (genericSpecialize (AddMonoidAlgebra.single 0 a))
    rw [genericSpecialize_single]
    exact (IsLocalization.map_units Ka ⟨a, ha⟩).map (algebraMap Ka G)
  · intro g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨⟨0, 1⟩, by simp⟩
    | add g₁ g₂ hg₁ hg₂ =>
      rcases hg₁ with ⟨⟨p₁, s₁⟩, h₁⟩; rcases hg₂ with ⟨⟨p₂, s₂⟩, h₂⟩
      refine ⟨⟨p₁ * s₂.1 + p₂ * s₁.1, s₁ * s₂⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at h₁ h₂ ⊢
      calc (g₁ + g₂) * (algebraMap P G s₁.1 * algebraMap P G s₂.1)
          = (g₁ * algebraMap P G s₁.1) * algebraMap P G s₂.1 +
              (g₂ * algebraMap P G s₂.1) * algebraMap P G s₁.1 := by ring
        _ = _ := by rw [h₁, h₂]
    | single α x =>
      rcases IsLocalization.surj A⁰ x with ⟨⟨a, s⟩, hx⟩
      refine ⟨⟨AddMonoidAlgebra.single α a, ⟨algebraMap A P s.1, s.1, s.2, rfl⟩⟩, ?_⟩
      rw [halg, halg]
      change AddMonoidAlgebra.single α x * genericSpecialize (AddMonoidAlgebra.single 0 s.1) =
        genericSpecialize (AddMonoidAlgebra.single α a)
      rw [genericSpecialize_single, genericSpecialize_single, AddMonoidAlgebra.single_mul_single,
        add_zero, hx]
  · intro p₁ p₂ heq
    refine ⟨1, ?_⟩
    rw [Submonoid.coe_one, one_mul, one_mul]; rw [halg, halg] at heq
    refine AddMonoidAlgebra.ext (Finsupp.ext fun α ↦ ?_)
    have hc := congr_arg (fun q : G ↦ q.coeff α) heq
    rw [coeff_genericSpecialize, coeff_genericSpecialize] at hc
    exact IsFractionRing.injective A Ka hc

private lemma isFractionRing_of_intermediate_localization {B B₀ L : Type*}
    [CommRing B] [IsDomain B] [CommRing B₀] [Field L]
    [Algebra B B₀] [Algebra B L] [Algebra B₀ L] [IsScalarTower B B₀ L]
    (M : Submonoid B) (hM : M ≤ B⁰) [IsLocalization M B₀] [IsFractionRing B L] :
    IsFractionRing B₀ L := by
  have _ : IsDomain B₀ := IsLocalization.isDomain_of_le_nonZeroDivisors B₀ hM
  have hinj_BB₀ : Function.Injective (algebraMap B B₀) := IsLocalization.injective B₀ hM
  have hinj_B₀L : Function.Injective (algebraMap B₀ L) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    rcases IsLocalization.surj M x with ⟨⟨b, m⟩, hbm⟩
    have hL : algebraMap B L b = 0 := by
      rw [IsScalarTower.algebraMap_apply B B₀ L, ← hbm, map_mul, hx, zero_mul]
    have hb0 : b = 0 := IsFractionRing.injective B L (by simpa using hL)
    exact (IsLocalization.map_units B₀ m).mul_left_eq_zero.mp (by simpa [hb0] using hbm)
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨y, hy⟩
    exact IsUnit.mk0 (algebraMap B₀ L y) fun h ↦
      mem_nonZeroDivisors_iff_ne_zero.mp hy (hinj_B₀L (by simpa using h))
  · intro z
    rcases IsLocalization.surj B⁰ z with ⟨⟨b, s⟩, hz⟩
    have hs0 : algebraMap B B₀ s.1 ≠ 0 :=
      fun h ↦ mem_nonZeroDivisors_iff_ne_zero.mp s.2 (hinj_BB₀ (by simpa using h))
    refine ⟨⟨algebraMap B B₀ b, ⟨algebraMap B B₀ s.1, mem_nonZeroDivisors_of_ne_zero hs0⟩⟩, ?_⟩
    simpa [← IsScalarTower.algebraMap_apply B B₀ L] using hz
  · intro x₁ x₂ heq
    exact ⟨1, by rw [Submonoid.coe_one, one_mul, one_mul]; exact hinj_B₀L heq⟩

private lemma trdeg_eq_of_isFractionRing.{u} (k A L : Type u) [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra A L] [Algebra k L] [IsScalarTower k A L] [IsFractionRing A L] :
    Algebra.trdeg k L = Algebra.trdeg k A := by
  have _ : IsDomain A := (IsFractionRing.injective A L).isDomain (algebraMap A L)
  have _ : FaithfulSMul A L :=
    (faithfulSMul_iff_algebraMap_injective A L).mpr (IsFractionRing.injective A L)
  have _ : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L A⁰
  have h := trdeg_add_eq k A (A := L)
  rw [trdeg_eq_zero (R := A) (A := L), add_zero] at h
  exact h.symm

/-- If `F : Fin r → MvLaurent n K` generates a complete intersection ideal of codimension `r` over
a field `K` and expands with respect to `(S, c)`, then the generic specialisation
`idealGenericSpecialize (verticalIdeal S c)` is a proper ideal of `GenericLaurent m n K`. -/
theorem idealGenericSpecialize_verticalIdeal_ne_top {r m n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} {S : Fin m → Fin n → ℤ} {c : Matrix (Fin r) (Fin m) K}
    (hF : ∀ i, F i = ∑ j, MvLaurent.monomial (S j) (c i j))
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    idealGenericSpecialize (verticalIdeal S c) ≠ ⊤ := by
  let A := MvPolynomial (Fin m) K
  let P := ParamLaurent m n K
  let G := GenericLaurent m n K
  let J := verticalIdeal S c
  let B := P ⧸ J
  let _ : Algebra P G := genericSpecialize.toRingHom.toAlgebra
  have _ : IsLocalization (Algebra.algebraMapSubmonoid P A⁰) G :=
    isLocalization_genericLaurent m n K
  let MB : Submonoid B := Algebra.algebraMapSubmonoid B (Algebra.algebraMapSubmonoid P A⁰)
  let B₀ := G ⧸ J.map (algebraMap P G)
  have _ : IsDomain B := isDomain_quotient_verticalIdeal hF hCI
  have hinj_AB : Function.Injective (algebraMap A B) :=
    algebraMap_mvPolynomial_quotient_verticalIdeal_injective hF hCI
  have hM_le : MB ≤ B⁰ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have heq : algebraMap P B (algebraMap A P a) = algebraMap A B a := rfl
    rw [heq]
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp ha (hinj_AB (by simpa using h0))
  have _ : IsDomain B₀ := IsLocalization.isDomain_of_le_nonZeroDivisors B₀ hM_le
  rw [idealGenericSpecialize_def]
  exact Ideal.Quotient.nontrivial_iff.mp (inferInstance : Nontrivial B₀)

/-- **Generic Krull dimension of a vertical ideal.** If `F : Fin r → MvLaurent n K` generates a
complete intersection ideal of codimension `r` over a field `K` and expands with respect to
`S : Fin m → Fin n → ℤ` and `c : Matrix (Fin r) (Fin m) K`, then
`genericDim (verticalIdeal S c) = n - r`. -/
theorem genericDim_verticalIdeal_eq {r m n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} {S : Fin m → Fin n → ℤ} {c : Matrix (Fin r) (Fin m) K}
    (hF : ∀ i, F i = ∑ j, MvLaurent.monomial (S j) (c i j))
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    genericDim (verticalIdeal S c) = ((n - r : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hrn, _, _, _⟩ := (isCompleteIntersection_iff r _).mp hCI
  let A := MvPolynomial (Fin m) K
  let Ka := FractionRing A
  let P := ParamLaurent m n K
  let G := GenericLaurent m n K
  let J := verticalIdeal S c
  let B := P ⧸ J
  let L := FractionRing B
  have _ : IsDomain B := isDomain_quotient_verticalIdeal hF hCI
  have _ : Algebra.FiniteType K B := finiteType_quotient_verticalIdeal S c
  have hB_dim : ringKrullDim B = ((m + n - r : ℕ) : WithBot ℕ∞) :=
    ringKrullDim_quotient_verticalIdeal hF hCI
  have hinj_AB : Function.Injective (algebraMap A B) :=
    algebraMap_mvPolynomial_quotient_verticalIdeal_injective hF hCI
  let _ : Algebra P G := genericSpecialize.toRingHom.toAlgebra
  have _ : IsLocalization (Algebra.algebraMapSubmonoid P A⁰) G :=
    isLocalization_genericLaurent m n K
  let MB : Submonoid B := Algebra.algebraMapSubmonoid B (Algebra.algebraMapSubmonoid P A⁰)
  let B₀ := G ⧸ J.map (algebraMap P G)
  have hM_le : MB ≤ B⁰ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have heq : algebraMap P B (algebraMap A P a) = algebraMap A B a := rfl
    rw [heq]
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp ha (hinj_AB (by simpa using h0))
  let _ : Algebra B₀ L := IsLocalization.localizationAlgebraOfSubmonoidLe B₀ L MB B⁰ hM_le
  have _ : IsScalarTower B B₀ L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B₀ L MB B⁰ hM_le
  have _ : IsFractionRing B₀ L := isFractionRing_of_intermediate_localization MB hM_le
  let _ : Algebra Ka L := ((algebraMap B₀ L).comp (algebraMap Ka B₀)).toAlgebra
  have _ : IsScalarTower Ka B₀ L := IsScalarTower.of_algebraMap_eq' rfl
  have hAKa_BB₀ : ∀ a : A, algebraMap Ka B₀ (algebraMap A Ka a) =
      algebraMap B B₀ (algebraMap A B a) := fun a ↦ by
    have h1 : algebraMap A B a = Ideal.Quotient.mk J (AddMonoidAlgebra.single 0 a) := rfl
    rw [h1, Ideal.Quotient.algebraMap_quotient_map_quotient]
    change Ideal.Quotient.mk (J.map (algebraMap P G))
        (AddMonoidAlgebra.single 0 (algebraMap A Ka a)) =
      Ideal.Quotient.mk (J.map (algebraMap P G)) (genericSpecialize (AddMonoidAlgebra.single 0 a))
    rw [genericSpecialize_single]
  have _ : IsScalarTower K Ka L := by
    refine IsScalarTower.of_algebraMap_eq fun k ↦ ?_
    calc algebraMap K L k
        = algebraMap B L (algebraMap K B k) := IsScalarTower.algebraMap_apply K B L k
      _ = algebraMap B₀ L (algebraMap B B₀ (algebraMap K B k)) := by
          rw [IsScalarTower.algebraMap_apply B B₀ L]
      _ = algebraMap B₀ L (algebraMap B B₀ (algebraMap A B (algebraMap K A k))) := by
          rw [← IsScalarTower.algebraMap_apply K A B]
      _ = algebraMap B₀ L (algebraMap Ka B₀ (algebraMap A Ka (algebraMap K A k))) := by
          rw [← hAKa_BB₀]
      _ = algebraMap Ka L (algebraMap K Ka k) := by
          change _ = algebraMap B₀ L (algebraMap Ka B₀ (algebraMap K Ka k))
          rw [← IsScalarTower.algebraMap_apply K A Ka]
  have _ : Algebra.FiniteType Ka G := MvLaurent.finiteType Ka n
  have _ : Algebra.FiniteType Ka B₀ := inferInstance
  have _ : IsDomain B₀ := IsLocalization.isDomain_of_le_nonZeroDivisors B₀ hM_le
  have _ : FaithfulSMul K Ka :=
    (faithfulSMul_iff_algebraMap_injective K Ka).mpr (RingHom.injective _)
  have _ : FaithfulSMul Ka L :=
    (faithfulSMul_iff_algebraMap_injective Ka L).mpr (RingHom.injective _)
  have htr_AKa : Algebra.trdeg K Ka = (m : Cardinal) := by
    rw [trdeg_eq_of_isFractionRing K A Ka, MvPolynomial.trdeg_of_isDomain,
      Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
  have htr_BL : Algebra.trdeg K L = ((m + n - r : ℕ) : Cardinal) := by
    have hfin : Algebra.trdeg K B < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType (R := K)
    have hnat : (Algebra.trdeg K B).toNat = m + n - r := by
      exact_mod_cast (TauCeti.ringKrullDim_eq_toNat_trdeg K B).symm.trans hB_dim
    rw [trdeg_eq_of_isFractionRing K B L, ← Cardinal.cast_toNat_of_lt_aleph0 hfin, hnat]
  have htr_KaL_fin : Algebra.trdeg Ka L < Cardinal.aleph0 := by
    rw [trdeg_eq_of_isFractionRing Ka B₀ L]
    exact trdeg_lt_aleph0_of_finiteType (R := Ka) (S := B₀)
  have htr_sum := trdeg_add_eq K Ka (A := L)
  rw [htr_AKa, htr_BL, ← Cardinal.cast_toNat_of_lt_aleph0 htr_KaL_fin, ← Nat.cast_add] at htr_sum
  have hnat_eq : m + (Algebra.trdeg Ka L).toNat = m + n - r := Nat.cast_inj.mp htr_sum
  have htoNat : (Algebra.trdeg Ka L).toNat = n - r := by omega
  rw [genericDim_def, idealGenericSpecialize_def]
  change ringKrullDim B₀ = ((n - r : ℕ) : WithBot ℕ∞)
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing Ka B₀ L, htoNat]

end GenericDimension

/-! ### Specialisations to the minimal vertical ideal -/

section MinimalVertical

/-- For any generating set `F : Fin r → MvLaurent n K` of a complete intersection of codimension
`r`, the minimal vertical incidence quotient is an integral domain. -/
theorem isDomain_quotient_minimalVerticalIdeal {r n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    IsDomain (ParamLaurent (systemSupport F).card n K ⧸ minimalVerticalIdeal F) := by
  rw [minimalVerticalIdeal_eq_verticalIdeal]
  exact isDomain_quotient_verticalIdeal (minimalSupport_expansion F) hCI

/-- For any generating set `F : Fin r → MvLaurent n K` of a complete intersection of codimension
`r`, the minimal vertical incidence quotient has Krull dimension
`(systemSupport F).card + n - r`. -/
theorem ringKrullDim_quotient_minimalVerticalIdeal {r n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    ringKrullDim (ParamLaurent (systemSupport F).card n K ⧸ minimalVerticalIdeal F) =
      (((systemSupport F).card + n - r : ℕ) : WithBot ℕ∞) := by
  rw [minimalVerticalIdeal_eq_verticalIdeal]
  exact ringKrullDim_quotient_verticalIdeal (minimalSupport_expansion F) hCI

/-- For any generating set `F : Fin r → MvLaurent n K` of a complete intersection of codimension
`r`, the generic specialisation of `minimalVerticalIdeal F` is a proper ideal. -/
theorem idealGenericSpecialize_minimalVerticalIdeal_ne_top {r n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    idealGenericSpecialize (minimalVerticalIdeal F) ≠ ⊤ := by
  rw [minimalVerticalIdeal_eq_verticalIdeal]
  exact idealGenericSpecialize_verticalIdeal_ne_top (minimalSupport_expansion F) hCI

/-- **Generic Krull dimension of the minimal vertical ideal.** For any generating set
`F : Fin r → MvLaurent n K` of a complete intersection ideal of codimension `r` over a field `K`,
the generic dimension `genericDim (minimalVerticalIdeal F)` equals `n - r`, independently of the
choice of generating set `F`. -/
theorem genericDim_minimalVerticalIdeal_eq {r n : ℕ} {K : Type*} [Field K]
    {F : Fin r → MvLaurent n K} (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    genericDim (minimalVerticalIdeal F) = ((n - r : ℕ) : WithBot ℕ∞) := by
  rw [minimalVerticalIdeal_eq_verticalIdeal]
  exact genericDim_verticalIdeal_eq (minimalSupport_expansion F) hCI

/-- For any complete intersection ideal `I ⊆ K[x₁±, ..., xₙ±]` of codimension `r` over a field
`K` and any generating set `F : Fin r → MvLaurent n K` of `I`, the generic Krull dimension of the
minimal vertical ideal `minimalVerticalIdeal F` equals `n - r`. -/
theorem genericDim_minimalVerticalIdeal_eq_of_isCompleteIntersection {r n : ℕ} {K : Type*}
    [Field K] (I : Ideal (MvLaurent n K)) (hCI : IsCompleteIntersection r I)
    (F : Fin r → MvLaurent n K) (hF : Ideal.span (Set.range F) = I) :
    genericDim (minimalVerticalIdeal F) = ((n - r : ℕ) : WithBot ℕ∞) :=
  genericDim_minimalVerticalIdeal_eq (hF ▸ hCI)

end MinimalVertical

end Papers.arxiv_2501_00156
