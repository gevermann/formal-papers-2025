module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Kontogeorgis, Orestis Lygdas, "On
   the de Rham cohomology of cyclic covers", arXiv:2511.19696, https://arxiv.org/abs/2511.19696.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19696.ArtinSchreierDifferentials
public import Papers.arxiv_2511_19696.SerreDuality

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# Cohomology Bases and Erratum #3 Refutations for Artin–Schreier Covers

This module establishes the explicit `k`-vector space bases of `H⁰(X, Ω_X)`, `H¹(X, 𝒪_X)`, and
`H¹_dR(X/k)` for normalized Artin–Schreier curves `y^p - y = f(x) / ∏ (x - ρ_i)^{l_i}` over an
algebraically closed field `k` of characteristic `p ≥ 3`
(`DeRhamCohomologyCyclicCovers-Part1.tex` §3.2–3.3 L688–858), under standard Lean axioms.

It proves Serre duality between the corrected basis differentials
`ω_{μ,ν} = x^{ν-1} (y^μ / g_μ(x)) dx` (`0 ≤ μ ≤ p - 2`) and Čech classes
`h_{μ,ν} = [g_{p-μ}(x) y^{μ-1} / x^ν]` (`2 ≤ μ ≤ p`), computes `dy` and `d(tildeH μ ν)`, proves
regularity of the Čech cocycle components `(ω₀, -ω_∞, tildeH μ ν)` across `2 ≤ μ ≤ p`
(including `(varphiPoly A A.p ν).coeff ν = 0` at `μ = p`), deduces the repaired basis theorem
`artinSchreier_bases`, and proves both Erratum #3 refutations on concrete curves over
`AlgebraicClosure (ZMod 3)` and `AlgebraicClosure (ZMod 5)`.

## Main declarations

* `Papers.«arxiv-2511.19696».ArtinSchreierOmegaIndex`,
  `Papers.«arxiv-2511.19696».ArtinSchreierH1OIndex`,
  `Papers.«arxiv-2511.19696».artinSchreierEquiv`: corrected parameter sets and bijection.
* `Papers.«arxiv-2511.19696».serreResiduePairing_artinSchreierOmegaDiff_artinSchreierH1O`:
  §3.2 Serre duality proposition (`c = 1`).
* `Papers.«arxiv-2511.19696».ArtinSchreierCover.kaehlerD_y`,
  `Papers.«arxiv-2511.19696».ArtinSchreierCover.kaehlerD_tildeH`,
  `Papers.«arxiv-2511.19696».ArtinSchreierCover.coeff_varphiPoly_p`: §3.3 differential formulas.
* `Papers.«arxiv-2511.19696».artinSchreier_bases`: simultaneous `k`-bases of `H⁰(X, Ω_X)`,
  `H¹(X, 𝒪_X)`, and `H¹_dR(X/k)`.
* `Papers.«arxiv-2511.19696».artinSchreier_literal_index_empty` and
  `Papers.«arxiv-2511.19696».artinSchreier_literal_cocycle_false`: Erratum #3 refutations.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§3.2 L688–765, §3.3 L769–858).

## Formalization notes

* L707, L711, L796, L800, L806, L811 restrict `μ` to `1 ≤ μ ≤ p - 1`, omitting `μ = 0` from
  `H⁰(X, Ω_X)` and `μ = p` from `H¹(X, 𝒪_X)`/`H¹_dR(X/k)`; `artinSchreier_literal_index_empty`
  shows both literal sets are empty on the genus-`1` curve `y^3 - y = (x^2 + 1)/(x - 1)^2`.
* L804–805 write `+ω_∞` instead of `-ω_∞` in `a_{μ,ν}`; `artinSchreier_literal_cocycle_false`
  refutes the literal cocycle equation on `y^5 - y = (x^2 + 1)/(x - 1)^2` at `μ = 4, ν = 1`.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.twoChartModel
open scoped IntermediateField

namespace Papers.arxiv_2511_19696

section IndexSets

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (A : ArtinSchreierCover k F)

/-- Index set for the basis `(ω_{μ,ν})` of `H⁰(X, Ω_X)`: `0 ≤ μ < p - 1`, `t^(μ) ≥ 2`,
`1 ≤ ν < t^(μ)`. -/
abbrev ArtinSchreierOmegaIndex : Type :=
  { q : ℕ × ℕ // q.1 < A.p - 1 ∧ 2 ≤ A.tCoeff q.1 ∧ 1 ≤ q.2 ∧ q.2 < A.tCoeff q.1 }

/-- Index set for the basis `(h_{μ,ν})` of `H¹(X, 𝒪_X)` and lifts `(a_{μ,ν})`: `2 ≤ μ ≤ p`,
`t^(p - μ) ≥ 2`, `1 ≤ ν < t^(p - μ)`. -/
abbrev ArtinSchreierH1OIndex : Type :=
  { q : ℕ × ℕ //
    2 ≤ q.1 ∧ q.1 ≤ A.p ∧ 2 ≤ A.tCoeff (A.p - q.1) ∧ 1 ≤ q.2 ∧ q.2 < A.tCoeff (A.p - q.1) }

private def omegaIndexFinset : Finset (ℕ × ℕ) :=
  ((Finset.range (A.p - 1)).filter (2 ≤ A.tCoeff ·)).biUnion fun μ ↦
    (Finset.Ico 1 (A.tCoeff μ)).map
      ⟨fun ν ↦ (μ, ν), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

private lemma mem_omegaIndexFinset_iff (q : ℕ × ℕ) :
    q ∈ omegaIndexFinset A ↔
      q.1 < A.p - 1 ∧ 2 ≤ A.tCoeff q.1 ∧ 1 ≤ q.2 ∧ q.2 < A.tCoeff q.1 := by
  simp only [omegaIndexFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨μ, ⟨hμ1, hμ2⟩, ν, ⟨hν1, hν2⟩, rfl⟩
    exact ⟨hμ1, hμ2, hν1, hν2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨q.1, ⟨h1, h2⟩, q.2, ⟨h3, h4⟩, Prod.ext rfl rfl⟩

instance instFiniteArtinSchreierOmegaIndex : Finite (ArtinSchreierOmegaIndex A) :=
  Finite.of_equiv { q : ℕ × ℕ // q ∈ omegaIndexFinset A }
    (Equiv.subtypeEquivRight fun q ↦ mem_omegaIndexFinset_iff A q)

noncomputable instance instFintypeArtinSchreierOmegaIndex :
    Fintype (ArtinSchreierOmegaIndex A) :=
  Fintype.ofFinite _

/-- Card of `ArtinSchreierOmegaIndex A` equals `genus k F`. -/
theorem card_artinSchreierOmegaIndex :
    Fintype.card (ArtinSchreierOmegaIndex A) = genus k F := by
  classical
  rw [Fintype.card_congr
    (Equiv.subtypeEquivRight fun q ↦ mem_omegaIndexFinset_iff A q).symm,
    Fintype.card_coe, omegaIndexFinset]
  rw [Finset.card_biUnion]
  · simp_rw [Finset.card_map, Nat.card_Ico]
    exact A.genus_eq_sum_filter_range.symm
  · intro μ₁ _ μ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨ν₁, _, rfl⟩ := Finset.mem_map.mp hq1
    obtain ⟨ν₂, _, heq⟩ := Finset.mem_map.mp hq2
    exact hne (Prod.ext_iff.mp heq).1.symm

/-- Canonical duality bijection `(μ, ν) ↦ (p - μ, ν)` between `ArtinSchreierOmegaIndex A`
and `ArtinSchreierH1OIndex A`. -/
@[expose] def artinSchreierEquiv : ArtinSchreierOmegaIndex A ≃ ArtinSchreierH1OIndex A where
  toFun q :=
    ⟨(A.p - q.1.1, q.1.2), by
      rcases q with ⟨⟨μ, ν⟩, hμ, ht, hν1, hν2⟩
      have hp3 := A.hp3
      have hsub : A.p - (A.p - μ) = μ := by omega
      dsimp only
      rw [hsub]
      exact ⟨by omega, by omega, ht, hν1, hν2⟩⟩
  invFun q :=
    ⟨(A.p - q.1.1, q.1.2), by
      rcases q with ⟨⟨μ, ν⟩, hμ1, hμp, ht, hν1, hν2⟩
      dsimp only
      exact ⟨by omega, ht, hν1, hν2⟩⟩
  left_inv q := by
    rcases q with ⟨⟨μ, ν⟩, hμ, _, _, _⟩
    have hp3 := A.hp3
    refine Subtype.ext (Prod.ext ?_ rfl)
    dsimp only
    omega
  right_inv q := by
    rcases q with ⟨⟨μ, ν⟩, hμ1, hμp, _, _, _⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    dsimp only
    omega

noncomputable instance instFintypeArtinSchreierH1OIndex :
    Fintype (ArtinSchreierH1OIndex A) :=
  Fintype.ofEquiv (ArtinSchreierOmegaIndex A) (artinSchreierEquiv A)

end IndexSets

section DifferentialsAndPairing

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (A : ArtinSchreierCover k F)

namespace ArtinSchreierCover

/-- The basis Kähler differential `ω_{μ,ν} = x^{ν-1} (y^μ / g_μ(x)) dx`. -/
noncomputable def asOmegaDiff (μ ν : ℕ) : Ω[F⁄k] :=
  (A.x ^ (ν - 1) * (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))) • KaehlerDifferential.D k F A.x

theorem asOmegaDiff_def (μ ν : ℕ) :
    A.asOmegaDiff μ ν =
      (A.x ^ (ν - 1) * (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))) •
        KaehlerDifferential.D k F A.x :=
  (rfl)

@[simp]
theorem asOmegaDiff_one (μ : ℕ) :
    A.asOmegaDiff μ 1 =
      (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ)) • KaehlerDifferential.D k F A.x := by
  rw [asOmegaDiff_def, Nat.sub_self, pow_zero, one_mul]

/-- The Čech cocycle rational function `g_{p-μ}(x) y^{μ-1} / x^ν`. -/
noncomputable def asH1OFun (μ ν : ℕ) : F :=
  Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1) / A.x ^ ν

theorem asH1OFun_def (μ ν : ℕ) :
    A.asH1OFun μ ν = Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1) / A.x ^ ν :=
  (rfl)

theorem asOmegaDiff_mem_range_kaehlerOfDiffSection_top [PerfectField k]
    {μ ν : ℕ} (hμ : μ ≤ A.p - 1) (hν1 : 1 ≤ ν) (hν2 : ν < A.tCoeff μ) :
    have _ := nonempty_top_twoChartModel A.isFunctionField A.x_ne_zero
    A.asOmegaDiff μ ν ∈ Set.range
      (kaehlerOfDiffSection A.transcendental_x
        (⊤ : (twoChartModel A.isFunctionField A.x_ne_zero).Opens)) := by
  have _ := nonempty_top_twoChartModel A.isFunctionField A.x_ne_zero
  rw [mem_range_kaehlerOfDiffSection_top_iff]
  intro Q
  exact A.mem_range_map_x_pow_mul_y_pow_div_gPoly_dx hμ hν1 (Nat.le_sub_one_of_lt hν2) Q

theorem asH1OFun_mem_range_functionOfSection_overlap {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p)
    (ν : ℕ) :
    A.asH1OFun μ ν ∈ Set.range
      (functionOfSection A.transcendental_x (chartOverlap A.isFunctionField A.x_ne_zero)) := by
  rw [mem_range_functionOfSection_chartOverlap_iff]
  intro Q hQ0 hQinf
  exact A.gPoly_mul_y_pow_div_x_pow_mem_integers_overlap hμ2 hμp ν hQ0 hQinf

end ArtinSchreierCover

/-- Global differential section `ω_{μ,ν} ∈ H⁰(X, Ω_X)` indexed by `ArtinSchreierOmegaIndex A`. -/
noncomputable def artinSchreierOmegaDiff [IsAlgClosed k] (i : ArtinSchreierOmegaIndex A) :
    Γ((twoChartModel A.isFunctionField A.x_ne_zero).relativeDifferentials k, ⊤) :=
  have _ := nonempty_top_twoChartModel A.isFunctionField A.x_ne_zero
  diffSectionOfKaehler A.transcendental_x ⊤ (A.asOmegaDiff i.1.1 i.1.2)
    (A.asOmegaDiff_mem_range_kaehlerOfDiffSection_top i.2.1.le i.2.2.2.1 i.2.2.2.2)

/-- Čech 1-cohomology class `h_{μ,ν} ∈ H¹(X, 𝒪_X)` indexed by `ArtinSchreierH1OIndex A`. -/
noncomputable def artinSchreierH1O (j : ArtinSchreierH1OIndex A) :
    CechH1O A.isFunctionField A.x_ne_zero :=
  cechH1OOfFunction A.isFunctionField A.x_ne_zero A.transcendental_x
    (A.asH1OFun j.1.1 j.1.2)
    (A.asH1OFun_mem_range_functionOfSection_overlap j.2.1 j.2.2.1 j.1.2)

/-- **§3.2 Serre duality proposition** (`DeRhamCohomologyCyclicCovers-Part1.tex` L723–765):
the pairing `⟨ω_{μ₁,ν₁}, h_{μ₂,ν₂}⟩` with `c = 1` equals `1` when `(p - μ₁, ν₁) = (μ₂, ν₂)` and
`0` otherwise. -/
theorem serreResiduePairing_artinSchreierOmegaDiff_artinSchreierH1O [IsAlgClosed k]
    (i : ArtinSchreierOmegaIndex A) (j : ArtinSchreierH1OIndex A) :
    serreResiduePairing A.isFunctionField A.x_ne_zero A.transcendental_x 1
        (artinSchreierOmegaDiff A i) (artinSchreierH1O A j) =
      if artinSchreierEquiv A i = j then 1 else 0 := by
  classical
  let _ := nonempty_top_twoChartModel A.isFunctionField A.x_ne_zero
  have _ := A.hp
  have _ := A.charP_ratFunc
  have _ := A.charP_F
  have _ := A.finiteDimensional
  have _ := A.isIntegral
  have _ := A.isSeparable
  have _ : Algebra.IsSeparable k⟮(RatFunc.X : RatFunc k)⟯ (RatFunc k) := by
    have hid : algebraMap (RatFunc k) (RatFunc k) RatFunc.X = RatFunc.X := rfl
    rw [← hid]
    exact TauCeti.isSeparable_adjoin_algebraMap_X_iff.mpr inferInstance
  rcases i with ⟨⟨μ₁, ν₁⟩, hμ₁, ht₁, hν₁1, hν₁2⟩
  rcases j with ⟨⟨μ₂, ν₂⟩, hμ₂2, hμ₂p, ht₂, hν₂1, hν₂2⟩
  rw [artinSchreierOmegaDiff, artinSchreierH1O, serreResiduePairing_apply, one_mul]
  let ratCoeff : RatFunc k :=
    (algebraMap k[X] (RatFunc k) (A.gPoly (A.p - μ₂)) /
      algebraMap k[X] (RatFunc k) (A.gPoly μ₁)) *
      (RatFunc.X : RatFunc k) ^ ((ν₁ : ℤ) - 1 - (ν₂ : ℤ))
  have hprod :
      A.asH1OFun μ₂ ν₂ • A.asOmegaDiff μ₁ ν₁ =
        (algebraMap (RatFunc k) F ratCoeff * A.y ^ (μ₁ + μ₂ - 1)) •
          KaehlerDifferential.D k F (algebraMap (RatFunc k) F RatFunc.X) := by
    rw [ArtinSchreierCover.asH1OFun_def, ArtinSchreierCover.asOmegaDiff_def, smul_smul, ← A.x_def]
    congr 1
    simp only [ratCoeff, map_mul, map_div₀, map_zpow₀, ← A.x_def, ← A.aeval_x_eq_algebraMap]
    have hxp : A.x ^ (ν₁ - 1) / A.x ^ ν₂ = A.x ^ ((ν₁ : ℤ) - 1 - (ν₂ : ℤ)) := by
      rw [← zpow_natCast A.x (ν₁ - 1), ← zpow_natCast A.x ν₂, Nat.cast_sub hν₁1,
        Nat.cast_one, ← zpow_sub₀ A.x_ne_zero]
    have hyp : A.y ^ (μ₂ - 1) * A.y ^ μ₁ = A.y ^ (μ₁ + μ₂ - 1) := by
      rw [← pow_add, show μ₂ - 1 + μ₁ = μ₁ + μ₂ - 1 by omega]
    calc
      (Polynomial.aeval A.x (A.gPoly (A.p - μ₂)) * A.y ^ (μ₂ - 1) / A.x ^ ν₂) *
          (A.x ^ (ν₁ - 1) * (A.y ^ μ₁ / Polynomial.aeval A.x (A.gPoly μ₁)))
        = (Polynomial.aeval A.x (A.gPoly (A.p - μ₂)) / Polynomial.aeval A.x (A.gPoly μ₁)) *
            (A.x ^ (ν₁ - 1) / A.x ^ ν₂) * (A.y ^ (μ₂ - 1) * A.y ^ μ₁) := by ring
      _ = _ := by rw [hxp, hyp]
  have hfin :
      (∑ᶠ (P : Place k F) (_ : A.x ∉ P.integers),
          P.kaehlerResidueOfPerfectField
            (P.degree_eq_one_of_isAlgClosed_of_isFunctionField A.isFunctionField)
            A.isFunctionField (A.asH1OFun μ₂ ν₂ • A.asOmegaDiff μ₁ ν₁)) =
        (Place.infty k).kaehlerResidueOfPerfectField (Place.degree_infty k)
          (IsFunctionField.ratFunc k)
          (kaehlerTrace (k := k) (E := RatFunc k) (F := F) RatFunc.transcendental_X
            (A.asH1OFun μ₂ ν₂ • A.asOmegaDiff μ₁ ν₁)) := by
    have hpred : ∀ P : Place k F, (A.x ∉ P.integers) ↔ P.restrict k (RatFunc k) = Place.infty k :=
      fun P ↦ by rw [A.x_mem_integers_iff, not_not]
    simp_rw [hpred]
    exact finsum_kaehlerResidueOfPerfectField_eq_kaehlerTrace (IsFunctionField.ratFunc k)
      A.isFunctionField RatFunc.transcendental_X (Place.infty k) _
  rw [hfin, hprod, kaehlerTrace_smul_D RatFunc.transcendental_X]
  have htr_mul :
      Algebra.trace (RatFunc k) F (algebraMap (RatFunc k) F ratCoeff * A.y ^ (μ₁ + μ₂ - 1)) =
        ratCoeff * Algebra.trace (RatFunc k) F (A.y ^ (μ₁ + μ₂ - 1)) := by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have htr_pow :
      Algebra.trace (RatFunc k) F (A.y ^ (μ₁ + μ₂ - 1)) =
        if μ₁ + μ₂ - 1 = A.p - 1 then -1 else 0 :=
    trace_pow_eq_of_artinSchreier A.p A.hgen A.y_pow_sub_self A.rhs_ne_pow_sub_self
      (by omega) (by have := A.hp3; omega)
  rw [htr_mul, htr_pow]
  by_cases hsum : μ₁ + μ₂ - 1 = A.p - 1
  · have hμ_eq : A.p - μ₁ = μ₂ := by omega
    have hcomp : A.p - μ₂ = μ₁ := by omega
    have hcoeff : ratCoeff = (RatFunc.X : RatFunc k) ^ ((ν₁ : ℤ) - 1 - (ν₂ : ℤ)) := by
      simp [ratCoeff, hcomp]
    simp only [hsum, ↓reduceIte]
    rw [hcoeff, mul_neg, mul_one, neg_smul, map_neg, kaehlerResidue_infty_zpow_mul_D_X]
    by_cases hν : ν₁ = ν₂
    · have heq : artinSchreierEquiv A ⟨(μ₁, ν₁), hμ₁, ht₁, hν₁1, hν₁2⟩ =
          ⟨(μ₂, ν₂), hμ₂2, hμ₂p, ht₂, hν₂1, hν₂2⟩ :=
        Subtype.ext (Prod.ext (by dsimp [artinSchreierEquiv]; omega)
          (by dsimp [artinSchreierEquiv]; exact hν))
      have hz : (ν₁ : ℤ) - 1 - (ν₂ : ℤ) = -1 := by omega
      simp [hz, heq]
    · have hne : artinSchreierEquiv A ⟨(μ₁, ν₁), hμ₁, ht₁, hν₁1, hν₁2⟩ ≠
          ⟨(μ₂, ν₂), hμ₂2, hμ₂p, ht₂, hν₂1, hν₂2⟩ := by
        intro h
        exact hν (congrArg (fun q : ArtinSchreierH1OIndex A ↦ q.1.2) h)
      have hz : (ν₁ : ℤ) - 1 - (ν₂ : ℤ) ≠ -1 := by omega
      simp [hz, hne]
  · have hμ_ne : A.p - μ₁ ≠ μ₂ := by omega
    have hne : artinSchreierEquiv A ⟨(μ₁, ν₁), hμ₁, ht₁, hν₁1, hν₁2⟩ ≠
        ⟨(μ₂, ν₂), hμ₂2, hμ₂p, ht₂, hν₂1, hν₂2⟩ := by
      intro h
      exact hμ_ne (congrArg (fun q : ArtinSchreierH1OIndex A ↦ q.1.1) h)
    simp [hsum, hne]

end DifferentialsAndPairing

section DeRhamBasis

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (A : ArtinSchreierCover k F)

private lemma ord_natCast_eq_zero {k₀ F₀ : Type*} [Field k₀] [Field F₀] [Algebra k₀ F₀]
    (Q : Place k₀ F₀) (n : ℕ) : Q.ord (n : F₀) = 0 := by
  rw [← map_natCast (algebraMap k₀ F₀) n, Place.ord_algebraMap]

namespace ArtinSchreierCover

/-- Polynomial `ψ(X)` in `dy = (ψ(x) / ∏ (x - ρ_i)^{l_i+1}) dx` (§3.3 L797). -/
noncomputable def psiASPoly : k[X] :=
  A.f * (∑ i : Fin A.r, C (A.l i : k) * ∏ j ∈ Finset.univ.erase i, (X - C (A.ρ j))) -
    Polynomial.derivative A.f * ∏ i : Fin A.r, (X - C (A.ρ i))

/-- Polynomial `φ_{μ,ν}(X) = X g_{p-μ}'(X) g_{μ-1}(X) - ν g_{p-μ}(X) g_{μ-1}(X)` (§3.3 L795). -/
noncomputable def varphiPoly (μ ν : ℕ) : k[X] :=
  X * Polynomial.derivative (A.gPoly (A.p - μ)) * A.gPoly (μ - 1) -
    C (ν : k) * A.gPoly (A.p - μ) * A.gPoly (μ - 1)

/-- Differential `ω_μ = ((μ - 1) g_{p-μ}(x) y^{μ-2} / ∏ (x - ρ_i)^{l_i+1}) dx` (§3.3 L799). -/
noncomputable def omegaMu (μ : ℕ) : Ω[F⁄k] :=
  ((((μ - 1 : ℕ) : F) * Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 2)) /
      Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1))) •
    KaehlerDifferential.D k F A.x

/-- Lift function `tildeH μ ν = g_{p-μ}(x) y^{μ-1} / x^ν` (`asH1OFun A μ ν`, §3.3 L801). -/
noncomputable def tildeH (μ ν : ℕ) : F := A.asH1OFun μ ν

/-- Literal `ω₀` component of `a_{μ,ν}` in L804. -/
noncomputable def omegaZeroLit (μ ν : ℕ) : Ω[F⁄k] :=
  (Polynomial.aeval A.x (polyTruncLT (A.varphiPoly μ ν) (ν + 1)) / A.x ^ (ν + 1)) •
      A.asOmegaDiff (μ - 1) 1 +
    (Polynomial.aeval A.x (polyTruncLT A.psiASPoly ν) / A.x ^ ν) • A.omegaMu μ

/-- Literal `ω_∞` component of `a_{μ,ν}` in L804–805 (entered with a minus sign in the cocycle). -/
noncomputable def omegaInftyLit (μ ν : ℕ) : Ω[F⁄k] :=
  (Polynomial.aeval A.x (polyTruncGE (A.varphiPoly μ ν) (ν + 1)) / A.x ^ (ν + 1)) •
      A.asOmegaDiff (μ - 1) 1 +
    (Polynomial.aeval A.x (polyTruncGE A.psiASPoly ν) / A.x ^ ν) • A.omegaMu μ

private lemma prodLin_ne_zero : (∏ i : Fin A.r, (X - C (A.ρ i)) : k[X]) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (A.ρ i)

private lemma aeval_prodLin_ne_zero :
    Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i))) ≠ 0 := by
  rw [A.aeval_x_eq_algebraMap, map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (RatFunc k) F)]
  exact RatFunc.algebraMap_ne_zero A.prodLin_ne_zero

private lemma prod_denomSucc_eq :
    (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1)) =
      A.denomPoly * ∏ i : Fin A.r, (X - C (A.ρ i)) := by
  rw [denomPoly_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pow_succ]

private lemma aeval_prod_denomSucc_ne_zero :
    Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1)) ≠ 0 := by
  rw [A.prod_denomSucc_eq, map_mul]
  exact mul_ne_zero A.aeval_denomPoly_ne_zero A.aeval_prodLin_ne_zero

private lemma derivative_denomPoly_mul_prodLin :
    Polynomial.derivative A.denomPoly * (∏ i : Fin A.r, (X - C (A.ρ i))) =
      A.denomPoly *
        ∑ i : Fin A.r, C (A.l i : k) * ∏ j ∈ Finset.univ.erase i, (X - C (A.ρ j)) := by
  rw [denomPoly_def, Polynomial.derivative_prod_finset, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one, C_eq_natCast]
  have hden :
      (∏ j : Fin A.r, (X - C (A.ρ j)) ^ A.l j) =
        (X - C (A.ρ i)) ^ A.l i * ∏ j ∈ Finset.univ.erase i, (X - C (A.ρ j)) ^ A.l j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hlin :
      (∏ j : Fin A.r, (X - C (A.ρ j))) =
        (X - C (A.ρ i)) * ∏ j ∈ Finset.univ.erase i, (X - C (A.ρ j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hpow : (X - C (A.ρ i)) ^ (A.l i - 1) * (X - C (A.ρ i)) = (X - C (A.ρ i)) ^ A.l i := by
    rw [← pow_succ, Nat.sub_add_cancel (A.hl_pos i)]
  calc
    (∏ b ∈ Finset.univ.erase i, (X - C (A.ρ b)) ^ A.l b) *
        (↑(A.l i) * (X - C (A.ρ i)) ^ (A.l i - 1)) *
        (∏ i : Fin A.r, (X - C (A.ρ i)))
      = ↑(A.l i) * ((X - C (A.ρ i)) ^ (A.l i - 1) * (X - C (A.ρ i))) *
          (∏ b ∈ Finset.univ.erase i, (X - C (A.ρ b)) ^ A.l b) *
          (∏ j ∈ Finset.univ.erase i, (X - C (A.ρ j))) := by
        rw [hlin]
        ring
    _ = (∏ j : Fin A.r, (X - C (A.ρ j)) ^ A.l j) *
          (C (A.l i : k) * ∏ j ∈ Finset.univ.erase i, (X - C (A.ρ j))) := by
        rw [hpow, hden, C_eq_natCast]
        ring

/-- Formula for `dy` in `Ω[F⁄k]` (§3.3 L831):
`dy = (ψ(x) / ∏ (x - ρ_i)^{l_i+1}) dx`. -/
theorem kaehlerD_y :
    KaehlerDifferential.D k F A.y =
      (Polynomial.aeval A.x A.psiASPoly /
          Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1))) •
        KaehlerDifferential.D k F A.x := by
  have _ := A.charP_F
  have hy := congrArg (KaehlerDifferential.D k F) A.y_pow_sub_self
  rw [map_sub, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul,
    zero_sub, rhs_def, map_div₀, ← A.aeval_x_eq_algebraMap, ← A.aeval_x_eq_algebraMap,
    Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval] at hy
  have hneg := congrArg Neg.neg hy
  rw [neg_neg] at hneg
  rw [hneg]
  have hden := A.aeval_denomPoly_ne_zero
  have hlin := A.aeval_prodLin_ne_zero
  have hsucc : Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1)) =
      Polynomial.aeval A.x A.denomPoly * Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i))) := by
    rw [A.prod_denomSucc_eq, map_mul]
  have hder := congrArg (Polynomial.aeval A.x) A.derivative_denomPoly_mul_prodLin
  simp only [map_mul, psiASPoly, map_sub] at hder ⊢
  simp only [smul_smul, ← sub_smul, ← neg_smul]
  congr 1
  rw [hsucc]
  field_simp [hden, hlin]
  linear_combination (Polynomial.aeval A.x A.f) * hder

/-- Explicit differential of `tildeH μ ν` (§3.3 L834). -/
theorem kaehlerD_tildeH {μ ν : ℕ} (hμ : 2 ≤ μ) (hν : 1 ≤ ν) :
    KaehlerDifferential.D k F (A.tildeH μ ν) =
      (Polynomial.aeval A.x (A.varphiPoly μ ν) / A.x ^ (ν + 1)) • A.asOmegaDiff (μ - 1) 1 +
        (Polynomial.aeval A.x A.psiASPoly / A.x ^ ν) • A.omegaMu μ := by
  have hpow_y : A.y ^ (μ - 1) = A.y * A.y ^ (μ - 2) := by
    conv_lhs => rw [show μ - 1 = (μ - 2) + 1 by omega, pow_succ']
  rw [tildeH, asH1OFun_def, Derivation.leibniz_div, Derivation.leibniz,
    (KaehlerDifferential.D k F).leibniz_pow A.y (μ - 1),
    (KaehlerDifferential.D k F).leibniz_pow A.x ν, Derivation.map_aeval, A.kaehlerD_y]
  rw [asOmegaDiff_one, omegaMu, varphiPoly]
  simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast,
    ← Nat.cast_smul_eq_nsmul F, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  have hx := A.x_ne_zero
  have hg := A.aeval_gPoly_ne_zero (μ - 1)
  have hds := A.aeval_prod_denomSucc_ne_zero
  have hxn : A.x ^ (ν - 1) * A.x = A.x ^ ν := by
    rw [← pow_succ, Nat.sub_add_cancel hν]
  have hy_sub : A.y ^ (μ - 1 - 1) = A.y ^ (μ - 2) := by rw [Nat.sub_sub]
  rw [hy_sub, hpow_y]
  field_simp [hx, hg, hds]
  rw [pow_succ A.x ν]
  calc
    (A.x ^ ν *
          (Polynomial.aeval A.x (A.gPoly (A.p - μ)) * ((μ - 1 : ℕ) : F) *
            Polynomial.aeval A.x A.psiASPoly +
          Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1)) * A.y *
            Polynomial.aeval A.x (A.gPoly (A.p - μ)).derivative) -
        Polynomial.aeval A.x (A.gPoly (A.p - μ)) *
          Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1)) * A.y *
          ((ν : ℕ) : F) * A.x ^ (ν - 1)) *
        (A.x ^ ν * A.x)
      = A.x ^ ν *
          (A.x ^ ν *
              Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1)) * A.y *
              (Polynomial.aeval A.x (A.gPoly (A.p - μ)).derivative * A.x -
                Polynomial.aeval A.x (A.gPoly (A.p - μ)) * ((ν : ℕ) : F)) +
            Polynomial.aeval A.x (A.gPoly (A.p - μ)) * ((μ - 1 : ℕ) : F) *
              Polynomial.aeval A.x A.psiASPoly * (A.x ^ ν * A.x)) -
          A.x ^ ν * Polynomial.aeval A.x (A.gPoly (A.p - μ)) *
            Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1)) * A.y *
            ((ν : ℕ) : F) * (A.x ^ (ν - 1) * A.x - A.x ^ ν) := by ring
    _ = _ := by rw [hxn, sub_self, mul_zero, sub_zero]

/-- At `μ = p`, the degree-`ν` coefficient of `φ_{p,ν}(X)` vanishes universally (§3.3). -/
theorem coeff_varphiPoly_p (ν : ℕ) : (A.varphiPoly A.p ν).coeff ν = 0 := by
  rw [varphiPoly, Nat.sub_self, gPoly_p_sub_one, mul_one, mul_one]
  rcases ν with _ | m
  · simp
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_derivative]
    push_cast
    ring

theorem omegaZeroLit_add_omegaInftyLit {μ ν : ℕ} :
    A.omegaZeroLit μ ν + A.omegaInftyLit μ ν =
      (Polynomial.aeval A.x (A.varphiPoly μ ν) / A.x ^ (ν + 1)) • A.asOmegaDiff (μ - 1) 1 +
        (Polynomial.aeval A.x A.psiASPoly / A.x ^ ν) • A.omegaMu μ := by
  have h1 : A.varphiPoly μ ν =
      polyTruncLT (A.varphiPoly μ ν) (ν + 1) + polyTruncGE (A.varphiPoly μ ν) (ν + 1) :=
    (polyTruncLT_add_polyTruncGE (A.varphiPoly μ ν) (ν + 1)).symm
  have h2 : A.psiASPoly =
      polyTruncLT A.psiASPoly ν + polyTruncGE A.psiASPoly ν :=
    (polyTruncLT_add_polyTruncGE A.psiASPoly ν).symm
  rw [omegaZeroLit, omegaInftyLit]
  conv_rhs => rw [h1, h2]
  simp only [map_add, add_div, add_smul]
  abel

private noncomputable def omegaMuCoeff (μ : ℕ) : F :=
  (((μ - 1 : ℕ) : F) * Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 2)) /
    Polynomial.aeval A.x (∏ i : Fin A.r, (X - C (A.ρ i)) ^ (A.l i + 1))

private lemma omegaMu_eq_smul (μ : ℕ) :
    A.omegaMu μ = A.omegaMuCoeff μ • KaehlerDifferential.D k F A.x :=
  rfl

private lemma natCast_mu_sub_one_ne_zero {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p) :
    ((μ - 1 : ℕ) : F) ≠ 0 := by
  have _ := A.charP_F
  rw [ne_eq, CharP.cast_eq_zero_iff F A.p]
  intro hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma omegaMuNum_ne_zero {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p) :
    ((μ - 1 : ℕ) : F) * Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 2) ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (A.natCast_mu_sub_one_ne_zero hμ2 hμp) (A.aeval_gPoly_ne_zero _))
    (pow_ne_zero _ A.y_ne_zero)

private lemma omegaMuCoeff_ne_zero {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p) :
    A.omegaMuCoeff μ ≠ 0 :=
  div_ne_zero (A.omegaMuNum_ne_zero hμ2 hμp) A.aeval_prod_denomSucc_ne_zero

private lemma ord_omegaMu_branchPlace {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p) (i : Fin A.r) :
    (A.branchPlace i).ord (A.omegaMuCoeff μ) +
      weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero (A.branchPlace i) =
      (A.p : ℤ) - 2 - A.upsilonCoeff (A.p - μ) i := by
  have _ := A.isIntegral
  have _ := A.finiteDimensional
  have _ := A.isSeparable
  have hmu_ne := A.natCast_mu_sub_one_ne_zero hμ2 hμp
  rw [omegaMuCoeff, (A.branchPlace i).ord_div (A.omegaMuNum_ne_zero hμ2 hμp)
      A.aeval_prod_denomSucc_ne_zero,
    (A.branchPlace i).ord_mul (mul_ne_zero hmu_ne (A.aeval_gPoly_ne_zero _))
      (pow_ne_zero _ A.y_ne_zero),
    (A.branchPlace i).ord_mul hmu_ne (A.aeval_gPoly_ne_zero _),
    ord_natCast_eq_zero, zero_add, A.ord_gPoly_branchPlace (A.p - μ) i,
    (A.branchPlace i).ord_pow, A.ord_y_branchPlace i,
    A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k),
    A.ramificationIdx_branchPlace i, A.branchPlace_restrict i,
    A.ord_branchPlaceRatFunc_prod_X_sub_C_pow (fun j ↦ A.l j + 1) i,
    A.weilDifferentialOrder_dx_branchPlace i]
  have hdiv := A.mCoeff_mul_add_upsilonCoeff (A.p - μ) i
  rw [show A.p - 1 - (A.p - μ) = μ - 1 by omega] at hdiv
  have hp1 : 1 ≤ A.p := by have := A.hp3; omega
  zify [hp1, hμ2, (by omega : 1 ≤ μ)] at hdiv ⊢
  linarith

private lemma ord_omegaMu_infty [Algebra.IsIntegral (RatFunc k) F] {μ : ℕ} (hμ2 : 2 ≤ μ)
    (hμp : μ ≤ A.p) {Q : Place k F} (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    -1 ≤ Q.ord (A.omegaMuCoeff μ) +
      weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero Q := by
  have _ := A.finiteDimensional
  have _ := A.isSeparable
  have hmu_ne := A.natCast_mu_sub_one_ne_zero hμ2 hμp
  have hdeg_prod :
      (∏ j : Fin A.r, (X - C (A.ρ j)) ^ (A.l j + 1)).natDegree = ∑ j : Fin A.r, (A.l j + 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _
      fun j _ ↦ (monic_X_sub_C (A.ρ j)).pow (A.l j + 1)]
    simp
  have hden_ord : Q.ord (Polynomial.aeval A.x (∏ j : Fin A.r, (X - C (A.ρ j)) ^ (A.l j + 1))) =
      -(∑ j : Fin A.r, ((A.l j + 1 : ℕ) : ℤ)) := by
    rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
      A.ramificationIdx_eq_one_of_ne (A.ne_branchPlace_of_restrict_eq_infty hQ),
      Place.ord_infty, RatFunc.intDegree_polynomial, hdeg_prod]
    simp
  rw [omegaMuCoeff, Q.ord_div (A.omegaMuNum_ne_zero hμ2 hμp) A.aeval_prod_denomSucc_ne_zero,
    Q.ord_mul (mul_ne_zero hmu_ne (A.aeval_gPoly_ne_zero _)) (pow_ne_zero _ A.y_ne_zero),
    Q.ord_mul hmu_ne (A.aeval_gPoly_ne_zero _),
    ord_natCast_eq_zero, zero_add, A.ord_gPoly_of_infty (A.p - μ) hQ,
    Q.ord_pow, A.ord_y_eq_zero_of_infty hQ, hden_ord, A.weilDifferentialOrder_dx_infty hQ]
  have hsum : (1 : ℤ) ≤ ∑ j : Fin A.r, ((A.l j : ℤ) - A.mCoeff (A.p - μ) j + 1) := by
    have hterm : ∀ j : Fin A.r, (1 : ℤ) ≤ (A.l j : ℤ) - A.mCoeff (A.p - μ) j + 1 := fun j ↦
      A.l_sub_mCoeff_add_one_pos (by have := A.hp3; omega) j
    exact (hterm ⟨0, A.hr⟩).trans
      (Finset.single_le_sum (f := fun j ↦ (A.l j : ℤ) - A.mCoeff (A.p - μ) j + 1)
        (fun j _ ↦ by have := hterm j; omega) (Finset.mem_univ (⟨0, A.hr⟩ : Fin A.r)))
  rw [tCoeff_def]
  push_cast
  have hsum_eq : ∑ j : Fin A.r, ((A.l j : ℤ) + 1) - ∑ j : Fin A.r, (A.mCoeff (A.p - μ) j : ℤ) =
      ∑ j : Fin A.r, ((A.l j : ℤ) - A.mCoeff (A.p - μ) j + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  omega

private lemma smul_omegaMu_mem_range_map [PerfectField k] [Algebra.IsIntegral (RatFunc k) F]
    {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p) {c : F} {Q : Place k F}
    (hc : ∀ (_ : Q.restrict k (RatFunc k) = Place.infty k), c = 0 ∨ 1 ≤ Q.ord c)
    (hc_fin : Q.restrict k (RatFunc k) ≠ Place.infty k → c ∈ Q.integers) :
    c • A.omegaMu μ ∈ (KaehlerDifferential.map k k Q.integers F).range := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul]
    exact Submodule.zero_mem _
  · have _ := A.finiteDimensional
    have _ := A.isSeparable
    have hmu_ne := A.natCast_mu_sub_one_ne_zero hμ2 hμp
    have hcoeff_ne := A.omegaMuCoeff_ne_zero hμ2 hμp
    rw [omegaMu_eq_smul, smul_smul, A.smul_D_x_mem_range_map_iff Q (mul_ne_zero hc0 hcoeff_ne),
      Q.ord_mul hc0 hcoeff_ne, add_assoc]
    by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
    · have hc1 : 1 ≤ Q.ord c := (hc hinf).resolve_left hc0
      have hord := A.ord_omegaMu_infty hμ2 hμp hinf
      omega
    · have hc_ord : 0 ≤ Q.ord c := Q.mem_integers_iff_ord_nonneg.mp (hc_fin hinf)
      by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
      · obtain ⟨i, rfl⟩ := hbr
        have hord := A.ord_omegaMu_branchPlace hμ2 hμp i
        have hu := A.upsilonCoeff_le_p_sub_two (μ := A.p - μ) (by have := A.hp3; omega) i
        omega
      · push Not at hbr
        have hden_ord : Q.ord (Polynomial.aeval A.x
            (∏ j : Fin A.r, (X - C (A.ρ j)) ^ (A.l j + 1))) = 0 := by
          rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k),
            A.ord_ne_prod_X_sub_C_pow _ hinf fun i h ↦
              hbr i (A.restrict_eq_branchPlaceRatFunc_iff.mp h), mul_zero]
        have hord_coeff : Q.ord (A.omegaMuCoeff μ) = ((μ - 2 : ℕ) : ℤ) * Q.ord A.y := by
          rw [omegaMuCoeff, Q.ord_div (A.omegaMuNum_ne_zero hμ2 hμp) A.aeval_prod_denomSucc_ne_zero,
            Q.ord_mul (mul_ne_zero hmu_ne (A.aeval_gPoly_ne_zero _)) (pow_ne_zero _ A.y_ne_zero),
            Q.ord_mul hmu_ne (A.aeval_gPoly_ne_zero _), ord_natCast_eq_zero, zero_add,
            A.ord_gPoly_of_ne (A.p - μ) hinf hbr, zero_add, Q.ord_pow, hden_ord, sub_zero]
        rw [hord_coeff, A.weilDifferentialOrder_dx_of_ne hinf hbr, add_zero]
        have hy0 := A.ord_y_nonneg_of_ne hbr
        nlinarith

private lemma aeval_poly_mem_integers {Q : Place k F} (hx : A.x ∈ Q.integers) (q : k[X]) :
    Polynomial.aeval A.x q ∈ Q.integers := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (Q.algebraMap_mem_integers a) (pow_mem hx n)

private lemma aeval_polyTruncLT_div_x_pow_mem_integers_fin [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQinv : A.x⁻¹ ∈ Q.integers) (q : k[X]) (m : ℕ) :
    Polynomial.aeval A.x (polyTruncLT q m) / A.x ^ m ∈ Q.integers := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_mem (A.aeval_poly_mem_integers (A.x_mem_integers_iff.mpr hQinf) _) (pow_mem hQinv m)

private lemma aeval_polyTruncLT_div_x_pow_ord_infty
    [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k)
    (q : k[X]) {d m : ℕ} (hdeg : (polyTruncLT q m).natDegree < d)
    (hne : Polynomial.aeval A.x (polyTruncLT q m) / A.x ^ m ≠ 0) :
    (m : ℤ) - d + 1 ≤ Q.ord (Polynomial.aeval A.x (polyTruncLT q m) / A.x ^ m) := by
  have hnum_ne : Polynomial.aeval A.x (polyTruncLT q m) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [Q.ord_div hnum_ne (pow_ne_zero m A.x_ne_zero), Q.ord_pow, A.ord_x_of_infty hQ,
    A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
    A.ramificationIdx_eq_one_of_ne (A.ne_branchPlace_of_restrict_eq_infty hQ),
    Place.ord_infty, RatFunc.intDegree_polynomial]
  omega

private lemma smul_asOmegaDiff_one_mem_range_map [PerfectField k]
    [Algebra.IsIntegral (RatFunc k) F] {μ : ℕ} (hμ : μ ≤ A.p - 1) {c : F} {Q : Place k F}
    (hc : ∀ (_ : Q.restrict k (RatFunc k) = Place.infty k),
      c = 0 ∨ 2 - (A.tCoeff μ : ℤ) ≤ Q.ord c)
    (hc_fin : Q.restrict k (RatFunc k) ≠ Place.infty k → c ∈ Q.integers) :
    c • A.asOmegaDiff μ 1 ∈ (KaehlerDifferential.map k k Q.integers F).range := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul]
    exact Submodule.zero_mem _
  · have hcy : A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ)
    rw [asOmegaDiff_one, smul_smul, A.smul_D_x_mem_range_map_iff Q (mul_ne_zero hc0 hcy),
      Q.ord_mul hc0 hcy, add_assoc, ← A.weilDifferentialOrder_smulDx hcy Q]
    by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
    · have hc_ord := (hc hinf).resolve_left hc0
      rw [A.weilDifferentialOrder_y_pow_div_gPoly_infty μ hinf]
      omega
    · have hc_ord : 0 ≤ Q.ord c := Q.mem_integers_iff_ord_nonneg.mp (hc_fin hinf)
      have hpart := A.weilDifferentialOrder_y_pow_div_gPoly_nonneg hμ Q hinf
      omega

theorem omegaZeroLit_mem_range_kaehlerOfDiffSection_chartZero [PerfectField k]
    {μ ν : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p) (hν : 1 ≤ ν) :
    A.omegaZeroLit μ ν ∈
      Set.range (kaehlerOfDiffSection A.transcendental_x
        (chartZero A.isFunctionField A.x_ne_zero)) := by
  have _ := A.isIntegral
  rw [mem_range_kaehlerOfDiffSection_chartZero_iff]
  intro Q hQinv
  refine Submodule.add_mem _ ?_ ?_
  · refine A.smul_asOmegaDiff_one_mem_range_map (by omega) (fun hinf ↦ ?_) (fun hinf ↦ ?_)
    · by_cases h0 : Polynomial.aeval A.x (polyTruncLT (A.varphiPoly μ ν) (ν + 1)) / A.x ^ (ν + 1) =
          0
      · exact Or.inl h0
      · right
        by_cases hmp : μ = A.p
        · subst hmp
          have htr := polyTruncLT_succ_of_coeff_eq_zero (A.coeff_varphiPoly_p ν)
          have hdeg : (polyTruncLT (A.varphiPoly A.p ν) (ν + 1)).natDegree < ν := by
            rw [htr]
            exact natDegree_polyTruncLT_lt _ hν
          have hord := A.aeval_polyTruncLT_div_x_pow_ord_infty hinf (A.varphiPoly A.p ν) hdeg h0
          simp only [tCoeff_p_sub_one, Nat.cast_zero, sub_zero]
          omega
        · have hdeg := natDegree_polyTruncLT_lt (A.varphiPoly μ ν) (Nat.add_pos_right ν one_pos)
          have hord := A.aeval_polyTruncLT_div_x_pow_ord_infty hinf (A.varphiPoly μ ν) hdeg h0
          have ht1 : 1 ≤ A.tCoeff (μ - 1) := A.one_le_tCoeff (μ := μ - 1) (by have := A.hp3; omega)
          omega
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (A.aeval_poly_mem_integers (A.x_mem_integers_iff.mpr hinf) _)
        (pow_mem hQinv (ν + 1))
  · refine A.smul_omegaMu_mem_range_map hμ2 hμp (fun hinf ↦ ?_) (fun hinf ↦ ?_)
    · by_cases h0 : Polynomial.aeval A.x (polyTruncLT A.psiASPoly ν) / A.x ^ ν = 0
      · exact Or.inl h0
      · right
        have hdeg := natDegree_polyTruncLT_lt A.psiASPoly hν
        have hord := A.aeval_polyTruncLT_div_x_pow_ord_infty hinf A.psiASPoly hdeg h0
        omega
    · exact A.aeval_polyTruncLT_div_x_pow_mem_integers_fin hinf hQinv A.psiASPoly ν

theorem neg_omegaInftyLit_mem_range_kaehlerOfDiffSection_chartInfty [PerfectField k]
    {μ ν : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p) :
    -(A.omegaInftyLit μ ν) ∈
      Set.range (kaehlerOfDiffSection A.transcendental_x
        (chartInfty A.isFunctionField A.x_ne_zero)) := by
  have _ := A.isIntegral
  rw [mem_range_kaehlerOfDiffSection_chartInfty_iff]
  intro Q hxQ
  have hinf : Q.restrict k (RatFunc k) ≠ Place.infty k := A.x_mem_integers_iff.mp hxQ
  refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
  · obtain ⟨q₁, hq₁⟩ := X_pow_dvd_polyTruncGE (A.varphiPoly μ ν) (ν + 1)
    have heq : Polynomial.aeval A.x (polyTruncGE (A.varphiPoly μ ν) (ν + 1)) / A.x ^ (ν + 1) =
        Polynomial.aeval A.x q₁ := by
      rw [hq₁, map_mul, map_pow, Polynomial.aeval_X,
        mul_div_cancel_left₀ _ (pow_ne_zero _ A.x_ne_zero)]
    rw [heq]
    exact A.smul_asOmegaDiff_one_mem_range_map (by omega)
      (fun h ↦ absurd h hinf) (fun _ ↦ A.aeval_poly_mem_integers hxQ q₁)
  · obtain ⟨q₂, hq₂⟩ := X_pow_dvd_polyTruncGE A.psiASPoly ν
    have heq : Polynomial.aeval A.x (polyTruncGE A.psiASPoly ν) / A.x ^ ν =
        Polynomial.aeval A.x q₂ := by
      rw [hq₂, map_mul, map_pow, Polynomial.aeval_X,
        mul_div_cancel_left₀ _ (pow_ne_zero _ A.x_ne_zero)]
    rw [heq]
    exact A.smul_omegaMu_mem_range_map hμ2 hμp
      (fun h ↦ absurd h hinf) (fun _ ↦ A.aeval_poly_mem_integers hxQ q₂)

private lemma tildeH_eq_asH1OFun (μ ν : ℕ) : A.tildeH μ ν = A.asH1OFun μ ν := rfl

private lemma tildeH_mem_range_functionOfSection_overlap {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p)
    (ν : ℕ) :
    A.tildeH μ ν ∈ Set.range
      (functionOfSection A.transcendental_x (chartOverlap A.isFunctionField A.x_ne_zero)) :=
  A.tildeH_eq_asH1OFun μ ν ▸ A.asH1OFun_mem_range_functionOfSection_overlap hμ2 hμp ν

end ArtinSchreierCover

/-- Čech de Rham lift `a_{μ,ν} = [(ω₀, -ω_∞, tildeH μ ν)] ∈ H¹_dR(X/k)` indexed by
`ArtinSchreierH1OIndex A`. -/
noncomputable def artinSchreierDeRhamA [PerfectField k] (j : ArtinSchreierH1OIndex A) :
    DeRhamH1 A.isFunctionField A.x_ne_zero :=
  deRhamH1OfFunctions A.isFunctionField A.x_ne_zero A.transcendental_x
    (A.omegaZeroLit j.1.1 j.1.2) (-(A.omegaInftyLit j.1.1 j.1.2))
    (A.tildeH j.1.1 j.1.2)
    (A.omegaZeroLit_mem_range_kaehlerOfDiffSection_chartZero j.2.1 j.2.2.1 j.2.2.2.2.1)
    (A.neg_omegaInftyLit_mem_range_kaehlerOfDiffSection_chartInfty j.2.1 j.2.2.1)
    (A.tildeH_mem_range_functionOfSection_overlap j.2.1 j.2.2.1 j.1.2)
    (by
      rw [sub_neg_eq_add, A.omegaZeroLit_add_omegaInftyLit,
        A.kaehlerD_tildeH j.2.1 j.2.2.2.2.1])

/-- **Repaired Theorem (`Artin-Schreier_basis`, §3.3 L793–814)**:
over an algebraically closed field of characteristic `p ≥ 3`, the families
`(ω_{μ,ν})` (`0 ≤ μ ≤ p - 2`), `(h_{μ,ν})` (`2 ≤ μ ≤ p`), and
`(i(ω_{μ,ν}), a_{μ,ν})` (with `-ω_∞` in `a_{μ,ν}`) form `k`-bases of
`H⁰(X, Ω_X)`, `H¹(X, 𝒪_X)`, and `H¹_dR(X/k)`. -/
theorem artinSchreier_bases [IsAlgClosed k] :
    LinearIndependent k (artinSchreierOmegaDiff A) ∧
      Submodule.span k (Set.range (artinSchreierOmegaDiff A)) = ⊤ ∧
      LinearIndependent k (artinSchreierH1O A) ∧
      Submodule.span k (Set.range (artinSchreierH1O A)) = ⊤ ∧
      LinearIndependent k
        (Sum.elim (fun i ↦ hodgeDeRhamI A.isFunctionField A.x_ne_zero (artinSchreierOmegaDiff A i))
          (artinSchreierDeRhamA A)) ∧
      Submodule.span k
        (Set.range (Sum.elim
          (fun i ↦ hodgeDeRhamI A.isFunctionField A.x_ne_zero (artinSchreierOmegaDiff A i))
          (artinSchreierDeRhamA A))) = ⊤ :=
  bases_of_serreResiduePairing A.isFunctionField A.x_ne_zero A.transcendental_x 1
    (artinSchreierEquiv A) (card_artinSchreierOmegaIndex A)
    (artinSchreierOmegaDiff A) (artinSchreierH1O A) (artinSchreierDeRhamA A)
    (serreResiduePairing_artinSchreierOmegaDiff_artinSchreierH1O A)
    (fun j ↦ by
      rw [artinSchreierDeRhamA, hodgeDeRhamP_deRhamH1OfFunctions, artinSchreierH1O]
      exact cechH1OOfFunction_eq_of_eq A.isFunctionField A.x_ne_zero A.transcendental_x _ _
        (A.tildeH_eq_asH1OFun j.1.1 j.1.2))

end DeRhamBasis

section ErratumThreeRefutations

private noncomputable def buildQuadAS (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    Σ' (k F : Type) (_ : Field k) (_ : Field F) (_ : Algebra k F)
      (_ : Algebra (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F) (_ : IsAlgClosed k)
      (A : ArtinSchreierCover k F),
      A.p = p ∧ A.r = 1 ∧ (∀ i, A.ρ i = 1) ∧ (∀ i, A.l i = 2) ∧ A.f = X ^ 2 + 1 := by
  let k := AlgebraicClosure (ZMod p)
  let _ : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  let f : k[X] := X ^ 2 + 1
  let d : k[X] := (X - C (1 : k)) ^ 2
  let u : RatFunc k := algebraMap k[X] (RatFunc k) f / algebraMap k[X] (RatFunc k) d
  let P₁ : Place k (RatFunc k) := Place.adicOfIrreducible (irreducible_X_sub_C (1 : k))
  have h2ne : (2 : k) ≠ 0 := by
    rw [ne_eq, show (2 : k) = ((2 : ℕ) : k) by norm_num, CharP.cast_eq_zero_iff k p 2]
    intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  have hf1 : f.eval (1 : k) ≠ 0 := by
    simp only [f, eval_add, eval_pow, eval_X, eval_one, one_pow]
    norm_num
    exact h2ne
  have hf0 : f.eval (0 : k) ≠ 0 := by
    simp [f]
  have hfdeg : f.natDegree = 2 := by
    simp [f]
  have hord : P₁.ord u = -2 := by
    rw [show u = algebraMap k[X] (RatFunc k) f / algebraMap k[X] (RatFunc k) d from rfl,
      P₁.ord_div (RatFunc.algebraMap_ne_zero (by intro h; simp [h] at hf0))
        (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 1)))]
    have ha : P₁.ord (algebraMap k[X] (RatFunc k) f) = 0 :=
      ArtinSchreierCover.ord_adicOfIrreducible_eq_zero_of_not_dvd (irreducible_X_sub_C (1 : k))
        fun h ↦ hf1 (Polynomial.dvd_iff_isRoot.mp h)
    have hb : P₁.ord (algebraMap k[X] (RatFunc k) ((X - C (1 : k)) ^ 2)) = 2 := by
      rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      norm_num
    rw [ha, hb]
    norm_num
  have hndvd : ¬ p ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hu : ∀ w : RatFunc k, w ^ p - w ≠ u := by
    let _ : CharP (RatFunc k) p :=
      charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k (RatFunc k)) p
    refine TauCeti.ne_pow_sub_self_of_exists_reduced_artinSchreier_pole
      (v := P₁.valuation) p ⟨0, ?_, ?_⟩
    · rw [zero_pow ‹Fact (Nat.Prime p)›.out.ne_zero, sub_zero, sub_zero, Place.ord_valuation,
        hord]
      norm_num
    · rw [zero_pow ‹Fact (Nat.Prime p)›.out.ne_zero, sub_zero, sub_zero, Place.ord_valuation,
        hord, dvd_neg]
      exact_mod_cast hndvd
  have hirr : Fact (Irreducible (X ^ p - X - C u : (RatFunc k)[X])) :=
    ⟨TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hu⟩
  let F := AdjoinRoot (X ^ p - X - C u : (RatFunc k)[X])
  let y : F := AdjoinRoot.root (X ^ p - X - C u : (RatFunc k)[X])
  have hy : y ^ p - y = algebraMap (RatFunc k) F u := by
    have hr := AdjoinRoot.eval₂_root (X ^ p - X - C u : (RatFunc k)[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at hr
    exact sub_eq_zero.mp hr
  exact ⟨k, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, {
      p := p, hp := inferInstance, hchar := inferInstance, hp3 := hp3,
      r := 1, hr := one_pos, ρ := fun _ ↦ 1, hρ_inj := fun _ _ _ ↦ Subsingleton.elim _ _,
      l := fun _ ↦ 2, hl_pos := fun _ ↦ by decide, hl_coprime := fun _ ↦ hndvd,
      f := f, hf_eval := fun _ ↦ hf1, hf_zero := hf0, hf_deg := by simpa using hfdeg,
      y := y, hgen := IntermediateField.adjoin_root_eq_top _, hy := by simpa [u, d] using hy },
    rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

private lemma sum_fin_one {M : Type*} [AddCommMonoid M] {r : ℕ} (hr1 : r = 1) (hr : 0 < r)
    (g : Fin r → M) : ∑ i : Fin r, g i = g ⟨0, hr⟩ :=
  Finset.sum_eq_single ⟨0, hr⟩ (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma prod_fin_one {M : Type*} [CommMonoid M] {r : ℕ} (hr1 : r = 1) (hr : 0 < r)
    (g : Fin r → M) : ∏ i : Fin r, g i = g ⟨0, hr⟩ :=
  Finset.prod_eq_single ⟨0, hr⟩ (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
    (fun h ↦ absurd (Finset.mem_univ _) h)

/-- **Erratum #3 refutation (part 1)**: on `y^3 - y = (x^2 + 1)/(x - 1)^2` over
`AlgebraicClosure (ZMod 3)`, we have `genus = 1`, `finrank H⁰(Ω) = 1`, `finrank H¹(𝒪) = 1`, and
`finrank H¹_dR = 2`, yet the literal `1 ≤ μ ≤ p - 1` index sets of L707 and L711 are both empty
and cannot span `H⁰(X, Ω_X)` or `H¹(X, 𝒪_X)`. -/
theorem artinSchreier_literal_index_empty :
    ∃ (k F : Type) (_ : Field k) (_ : Field F) (_ : Algebra k F)
      (_ : Algebra (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F) (_ : IsAlgClosed k)
      (A : ArtinSchreierCover k F),
      A.p = 3 ∧ genus k F = 1 ∧
      Module.finrank k
        (Γ((twoChartModel A.isFunctionField A.x_ne_zero).relativeDifferentials k, ⊤)) = 1 ∧
      Module.finrank k (CechH1O A.isFunctionField A.x_ne_zero) = 1 ∧
      Module.finrank k (DeRhamH1 A.isFunctionField A.x_ne_zero) = 2 ∧
      IsEmpty { q : ℕ × ℕ //
        1 ≤ q.1 ∧ q.1 ≤ A.p - 1 ∧ 2 ≤ A.tCoeff q.1 ∧ 1 ≤ q.2 ∧ q.2 < A.tCoeff q.1 } ∧
      IsEmpty { q : ℕ × ℕ //
        1 ≤ q.1 ∧ q.1 ≤ A.p - 1 ∧ 2 ≤ A.tCoeff (A.p - q.1) ∧
          1 ≤ q.2 ∧ q.2 < A.tCoeff (A.p - q.1) } ∧
      (∀ (ι : Type) (ω : ι →
          Γ((twoChartModel A.isFunctionField A.x_ne_zero).relativeDifferentials k, ⊤)),
        IsEmpty ι → Submodule.span k (Set.range ω) ≠ ⊤) ∧
      (∀ (κ : Type) (h : κ → CechH1O A.isFunctionField A.x_ne_zero),
        IsEmpty κ → Submodule.span k (Set.range h) ≠ ⊤) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨k, F, _, _, _, _, _, _, A, hp_eq, hr_eq, _, hl_eq, _⟩ := buildQuadAS 3 le_rfl
  have _ := nonempty_top_twoChartModel A.isFunctionField A.x_ne_zero
  have _ : Smooth (twoChartModel A.isFunctionField A.x_ne_zero ↘ Spec (.of k)) :=
    ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (f := twoChartModel A.isFunctionField A.x_ne_zero ↘ Spec (.of k)) 1).mp
        (smoothOfRelativeDimension_one_of_perfectField
          (hF := A.isFunctionField) (hx := A.x_ne_zero) A.transcendental_x)).1
  have _ := twoChartModel.isInvertible_relativeDifferentials
    (hF := A.isFunctionField) (hx := A.x_ne_zero) A.transcendental_x
  have ht0 : A.tCoeff 0 = 2 := by
    rw [ArtinSchreierCover.tCoeff_def, sum_fin_one hr_eq A.hr,
      ArtinSchreierCover.mCoeff_def, hp_eq, hl_eq]
  have ht1 : A.tCoeff 1 = 1 := by
    rw [ArtinSchreierCover.tCoeff_def, sum_fin_one hr_eq A.hr,
      ArtinSchreierCover.mCoeff_def, hp_eq, hl_eq]
  have ht2 : A.tCoeff 2 = 0 := by
    rw [ArtinSchreierCover.tCoeff_def, sum_fin_one hr_eq A.hr,
      ArtinSchreierCover.mCoeff_def, hp_eq, hl_eq]
  have hg : genus k F = 1 := by
    rw [A.genus_eq_sum_tCoeff_sub_one, hp_eq]
    simp [Finset.sum_range_succ, ht0, ht1]
  have hfin_Ω :
      Module.finrank k
          (Γ((twoChartModel A.isFunctionField A.x_ne_zero).relativeDifferentials k, ⊤)) = 1 := by
    let e0 := (Scheme.Modules.cohomologyZeroBaseLinearEquiv k
      (twoChartModel A.isFunctionField A.x_ne_zero)
      ((twoChartModel A.isFunctionField A.x_ne_zero).relativeDifferentials k)).symm
    rw [e0.finrank_eq, twoChartModel.finrank_cohomology_zero_relativeDifferentials
      A.transcendental_x A.isIntegrallyClosedIn, hg]
  have hfin_O : Module.finrank k (CechH1O A.isFunctionField A.x_ne_zero) = 1 := by
    rw [finrank_cechH1O A.isFunctionField A.x_ne_zero A.transcendental_x A.isIntegrallyClosedIn,
      hg]
  have hfin_dR : Module.finrank k (DeRhamH1 A.isFunctionField A.x_ne_zero) = 2 := by
    rw [finrank_deRhamH1 A.isFunctionField A.x_ne_zero A.transcendental_x, hg]
  have hempty1 : IsEmpty { q : ℕ × ℕ //
      1 ≤ q.1 ∧ q.1 ≤ A.p - 1 ∧ 2 ≤ A.tCoeff q.1 ∧ 1 ≤ q.2 ∧ q.2 < A.tCoeff q.1 } := by
    refine ⟨fun ⟨⟨μ, ν⟩, h1, h2, ht, _, _⟩ ↦ ?_⟩
    rw [hp_eq] at h2
    have hμ : μ = 1 ∨ μ = 2 := by omega
    rcases hμ with rfl | rfl <;> simp [ht1, ht2] at ht
  have hempty2 : IsEmpty { q : ℕ × ℕ //
      1 ≤ q.1 ∧ q.1 ≤ A.p - 1 ∧ 2 ≤ A.tCoeff (A.p - q.1) ∧
        1 ≤ q.2 ∧ q.2 < A.tCoeff (A.p - q.1) } := by
    refine ⟨fun ⟨⟨μ, ν⟩, h1, h2, ht, _, _⟩ ↦ ?_⟩
    rw [hp_eq] at h2 ht
    have hμ : μ = 1 ∨ μ = 2 := by omega
    rcases hμ with rfl | rfl <;> simp [ht1, ht2] at ht
  refine ⟨k, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, A, hp_eq, hg, hfin_Ω, hfin_O, hfin_dR, hempty1, hempty2, ?_, ?_⟩
  · intro ι ω hι hsp
    rw [Set.range_eq_empty, Submodule.span_empty] at hsp
    have htop := congrArg (fun S : Submodule k _ ↦ Module.finrank k S) hsp
    simp [hfin_Ω] at htop
  · intro κ h hκ hsp
    rw [Set.range_eq_empty, Submodule.span_empty] at hsp
    have htop := congrArg (fun S : Submodule k _ ↦ Module.finrank k S) hsp
    simp [hfin_O] at htop

/-- **Erratum #3 refutation (part 2)**: on `y^5 - y = (x^2 + 1)/(x - 1)^2` over
`AlgebraicClosure (ZMod 5)`, at `μ = 4 ∈ [1, p - 1]` and `ν = 1`, we have `t^(p - μ) = 2 ≥ 2` and
`1 ≤ ν ≤ t^(p - μ) - 1`, yet `d(tildeH 4 1) ≠ ω₀^{lit} - ω_∞^{lit}`, refuting the `+ω_∞` sign
in L804–805 of `DeRhamCohomologyCyclicCovers-Part1.tex`. -/
theorem artinSchreier_literal_cocycle_false :
    ∃ (k F : Type) (_ : Field k) (_ : Field F) (_ : Algebra k F)
      (_ : Algebra (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F) (_ : IsAlgClosed k)
      (A : ArtinSchreierCover k F),
      A.p = 5 ∧ 1 ≤ 4 ∧ 4 ≤ A.p - 1 ∧ 2 ≤ A.tCoeff (A.p - 4) ∧
      1 ≤ 1 ∧ 1 < A.tCoeff (A.p - 4) ∧
      KaehlerDifferential.D k F (A.tildeH 4 1) ≠ A.omegaZeroLit 4 1 - A.omegaInftyLit 4 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨k, F, _, _, _, _, _, _, A, hp_eq, hr_eq, hρ_eq, hl_eq, hf_eq⟩ := buildQuadAS 5 (by decide)
  have _ := A.charP_F
  have _ := A.isSeparable_adjoin_x
  have ht : A.tCoeff (A.p - 4) = 2 := by
    rw [ArtinSchreierCover.tCoeff_def, sum_fin_one hr_eq A.hr,
      ArtinSchreierCover.mCoeff_def, hp_eq, hl_eq]
  have hm1 : A.gPoly 1 = (X - C (1 : k)) ^ 2 := by
    rw [ArtinSchreierCover.gPoly_def, prod_fin_one hr_eq A.hr, hρ_eq]
    have hm : A.mCoeff 1 ⟨0, A.hr⟩ = 2 := by
      rw [ArtinSchreierCover.mCoeff_def, hp_eq, hl_eq]
    rw [hm]
  have hm3 : A.gPoly 3 = X - C (1 : k) := by
    rw [ArtinSchreierCover.gPoly_def, prod_fin_one hr_eq A.hr, hρ_eq]
    have hm : A.mCoeff 3 ⟨0, A.hr⟩ = 1 := by
      rw [ArtinSchreierCover.mCoeff_def, hp_eq, hl_eq]
    rw [hm, pow_one]
  have hphi_poly : A.varphiPoly 4 1 = X ^ 3 - X ^ 2 - X + 1 := by
    rw [ArtinSchreierCover.varphiPoly, hp_eq, show (5 - 4 : ℕ) = 1 by rfl,
      show (4 - 1 : ℕ) = 3 by rfl, hm1, hm3, Polynomial.derivative_pow,
      Polynomial.derivative_X_sub_C]
    norm_num
    simp only [Polynomial.C_ofNat]
    ring
  have hphi_ge : polyTruncGE (A.varphiPoly 4 1) 2 = X ^ 2 * (X - C (1 : k)) := by
    rw [hphi_poly]
    ext n
    rw [coeff_polyTruncGE, show X ^ 2 * (X - C (1 : k)) = X ^ 3 - X ^ 2 by rw [map_one]; ring]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp
    · have h2 : 2 ≤ n := by omega
      have h3 : n ≠ 3 := by omega
      have h2' : n ≠ 2 := by omega
      have h1 : 1 ≠ n := by omega
      have h0 : n ≠ 0 := by omega
      simp [h2, h3, h2', h1, h0]
  have hpsi_poly : A.psiASPoly = C (2 : k) * X + C (2 : k) := by
    rw [ArtinSchreierCover.psiASPoly, hf_eq, sum_fin_one hr_eq A.hr, prod_fin_one hr_eq A.hr]
    have herase : (Finset.univ : Finset (Fin A.r)).erase ⟨0, A.hr⟩ = ∅ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
        iff_false, not_ne_iff]
      exact Fin.ext (by omega)
    rw [herase, Finset.prod_empty, mul_one, hl_eq, hρ_eq, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero]
    norm_num
    ring
  have hpsi_ge : polyTruncGE A.psiASPoly 1 = C (2 : k) * X := by
    rw [hpsi_poly]
    ext n
    rw [coeff_polyTruncGE]
    rcases n with _ | _ | n <;> simp
  have hx1 : A.x - 1 ≠ 0 := by
    intro h
    have heq : A.x = 1 := sub_eq_zero.mp h
    have htr : ¬ IsAlgebraic k A.x := A.transcendental_x
    exact htr (heq ▸ isAlgebraic_one)
  have hinf_eq :
      A.omegaInftyLit 4 1 =
        (A.y ^ 3 + (6 : F) * A.y ^ 2 / (A.x - 1)) • KaehlerDifferential.D k F A.x := by
    rw [ArtinSchreierCover.omegaInftyLit, hphi_ge, hpsi_ge, ArtinSchreierCover.asOmegaDiff_one,
      ArtinSchreierCover.omegaMu, hp_eq, show (5 - 4 : ℕ) = 1 by rfl,
      show (4 - 1 : ℕ) = 3 by rfl, hm3, hm1, prod_fin_one hr_eq A.hr, hρ_eq, hl_eq]
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X,
      map_one, map_ofNat, smul_smul, ← add_smul]
    congr 1
    have hx : A.x ≠ 0 := A.x_ne_zero
    field_simp [hx, hx1]
    norm_num
    ring
  have h6 : (6 : F) ≠ 0 := by
    rw [ne_eq, show (6 : F) = ((6 : ℕ) : F) by norm_num, CharP.cast_eq_zero_iff F A.p 6, hp_eq]
    decide
  have hc1_ne : A.y ^ 3 ≠ 0 := pow_ne_zero 3 A.y_ne_zero
  have hc2_ne : (6 : F) * A.y ^ 2 / (A.x - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero h6 (pow_ne_zero 2 A.y_ne_zero)) hx1
  let i₀ : Fin A.r := ⟨0, A.hr⟩
  have hord1 : (A.branchPlace i₀).ord (A.y ^ 3) = -6 := by
    rw [Place.ord_pow, A.ord_y_branchPlace i₀, hl_eq i₀]
    norm_num
  have hord2 : (A.branchPlace i₀).ord ((6 : F) * A.y ^ 2 / (A.x - 1)) = -9 := by
    have _ := A.isIntegral
    have hord_x1 : (A.branchPlace i₀).ord (A.x - 1) = 5 := by
      have heq : A.x - 1 =
          algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X - C (1 : k))) := by
        rw [← A.aeval_x_eq_algebraMap, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
      rw [heq, Place.ord_algebraMap_restrict k (RatFunc k), A.ramificationIdx_branchPlace i₀,
        A.branchPlace_restrict i₀, ArtinSchreierCover.branchPlaceRatFunc_def,
        hρ_eq i₀, hp_eq, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      norm_num
    rw [(A.branchPlace i₀).ord_div (mul_ne_zero h6 (pow_ne_zero 2 A.y_ne_zero)) hx1,
      (A.branchPlace i₀).ord_mul h6 (pow_ne_zero 2 A.y_ne_zero),
      show (6 : F) = ((6 : ℕ) : F) by norm_num, ord_natCast_eq_zero,
      zero_add, Place.ord_pow, A.ord_y_branchPlace i₀, hl_eq i₀, hord_x1]
    norm_num
  have hcoeff_ne : A.y ^ 3 + (6 : F) * A.y ^ 2 / (A.x - 1) ≠ 0 := by
    intro h0
    have hmin := (A.branchPlace i₀).ord_add_eq_min_of_ord_ne hc1_ne hc2_ne
      (by rw [hord1, hord2]; decide)
    rw [h0, hord1, hord2, Place.ord_zero] at hmin
    norm_num at hmin
  have hinf_ne : A.omegaInftyLit 4 1 ≠ 0 := by
    intro h0
    rw [hinf_eq, smul_eq_zero] at h0
    rcases h0 with h | h
    · exact hcoeff_ne h
    · exact TauCeti.D_ne_zero_of_separating A.transcendental_x h
  refine ⟨k, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, A, hp_eq, by decide, hp_eq ▸ le_rfl, ht ▸ le_rfl, by decide,
    ht ▸ one_lt_two, ?_⟩
  intro heq
  rw [A.kaehlerD_tildeH (by decide) le_rfl, ← A.omegaZeroLit_add_omegaInftyLit] at heq
  have hdiff : (2 : F) • A.omegaInftyLit 4 1 = 0 := by
    rw [two_smul]
    calc
      A.omegaInftyLit 4 1 + A.omegaInftyLit 4 1
        = (A.omegaZeroLit 4 1 + A.omegaInftyLit 4 1) -
            (A.omegaZeroLit 4 1 - A.omegaInftyLit 4 1) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have h2ne : (2 : F) ≠ 0 := by
    rw [ne_eq, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero_iff F A.p 2, hp_eq]
    decide
  rw [smul_eq_zero] at hdiff
  exact hinf_ne (hdiff.resolve_left h2ne)

end ErratumThreeRefutations

end Papers.arxiv_2511_19696
