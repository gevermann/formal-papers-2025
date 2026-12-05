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

public import Papers.arxiv_2511_19696.KummerDifferentials
public import Papers.arxiv_2511_19696.SerreDuality
import Mathlib.RingTheory.Derivation.Basic

/-!
# Kummer Cohomology Bases, Dual Pairing, and Erratum #1 Refutation

This module formalizes §2.2–2.3 of `arXiv:2511.19696` ("On the de Rham cohomology of cyclic
covers"): the Serre duality orthogonality proposition `⟨ω_{μ₁,ν₁}, h_{μ₂,ν₂}⟩ = δ_{i,j}` with
`c = -(n : k)⁻¹`, the derivative identity for `d(x^{-ν} y^μ / g_μ(x))` via `ψ_{μ,ν}`, the
sharp repaired `k`-bases of `H⁰(X, Ω_X)`, `H¹(X, 𝒪_X)`, and `H¹_dR(X/k)`, and the Erratum #1
refutation of the literal §2.3 `Kummer_basis` formula on `y^3 = (x - 1)(x - 2)(x - 3)` over
`AlgebraicClosure (ZMod 5)` at `μ = 2, ν = 1`. All theorems rely solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2511.19696».KummerIndex`, `card_kummerIndex`: index set
  `{(μ, ν) | 1 ≤ μ < n, 2 ≤ t^(μ), 1 ≤ ν < t^(μ)}` of cardinality `genus k F`.
* `Papers.«arxiv-2511.19696».kummerH1O` and `Papers.«arxiv-2511.19696».kummerOmegaDiff`:
  Čech classes `h_{μ,ν}` in `H¹(X, 𝒪_X)` and holomorphic differentials `ω_{μ,ν}` in `H⁰(X, Ω_X)`.
* `Papers.«arxiv-2511.19696».serreResiduePairing_kummerOmegaDiff_kummerH1O`: the §2.2 duality
  proposition `⟨ω_{μ₁,ν₁}, h_{μ₂,ν₂}⟩ = δ_{i,j}` with `c = -(n : k)⁻¹`.
* `Papers.«arxiv-2511.19696».KummerCover.psiPoly`, `D_zpow_neg_mul_extraEl_eq_psiPoly`: the
  auxiliary polynomial `ψ_{μ,ν}` and the differential identity for `d(x^{-ν} y^μ / g_μ(x))`.
* `Papers.«arxiv-2511.19696».kummerOmegaZero`, `kummerOmegaInfty`, `kummerDeRhamA`, and
  `kummer_bases`: sharp repaired §2.3 `k`-bases of `H⁰(X, Ω_X)`, `H¹(X, 𝒪_X)`, and `H¹_dR(X/k)`.
* `Papers.«arxiv-2511.19696».kummer_basis_literal_false`: Erratum #1 disproof of both literal
  truncation degree `≤ ν + 1` and `+` sign on `ω_∞` in `Kummer_basis`.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§2.2 L387–501, §2.3 L529–621).

## Formalization notes

* **Note #1 (`DeRhamCohomologyCyclicCovers-Part1.tex` L538, L618)**: Theorem `Kummer_basis`
  writes `ψ_{μ,ν}^{\le ν+1}` on `U₀` and `+ ψ_{μ,ν}^{> ν+1}` on `U_∞`, which yields a pole of
  order `1` at infinity on `U₀` (when `t^(n-μ) = 1`) and `ω₀ - ω_∞ ≠ d f₀∞`. The sharp repair
  uses `ψ_{μ,ν}^{\le ν}` and `- ψ_{μ,ν}^{> ν}`, verified in `kummer_bases`; the literal formula is
  refuted in `kummer_basis_literal_false` on `y^3 = (x - 1)(x - 2)(x - 3)` over
  `AlgebraicClosure (ZMod 5)` at `μ = 2, ν = 1`.
-/

public section

open AlgebraicGeometry Polynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.twoChartModel
open scoped IntermediateField

namespace Papers.arxiv_2511_19696

section IndexAndDuality

universe u

variable {k F : Type u} [Field k] [Field F]
variable [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
variable (K : KummerCover k F)

/-- Index set `{(μ, ν) | 1 ≤ μ < n, 2 ≤ t^(μ), 1 ≤ ν < t^(μ)}` for the Kummer cohomology
bases (§2.2 L391, L402). -/
abbrev KummerIndex : Type :=
  { p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < K.n ∧ 2 ≤ K.tCoeff p.1 ∧ 1 ≤ p.2 ∧ p.2 < K.tCoeff p.1 }

/-- Finite set of `(μ, ν)` pairs realizing `KummerIndex K`. -/
def kummerIndexFinset : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 K.n).filter (2 ≤ K.tCoeff ·)).biUnion fun μ ↦
    (Finset.Ico 1 (K.tCoeff μ)).image (μ, ·)

theorem mem_kummerIndexFinset_iff (p : ℕ × ℕ) :
    p ∈ kummerIndexFinset K ↔
      1 ≤ p.1 ∧ p.1 < K.n ∧ 2 ≤ K.tCoeff p.1 ∧ 1 ≤ p.2 ∧ p.2 < K.tCoeff p.1 := by
  simp only [kummerIndexFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_image]
  constructor
  · rintro ⟨μ, ⟨⟨h1, h2⟩, ht⟩, ν, ⟨h3, h4⟩, rfl⟩
    exact ⟨h1, h2, ht, h3, h4⟩
  · rintro ⟨h1, h2, ht, h3, h4⟩
    exact ⟨p.1, ⟨⟨h1, h2⟩, ht⟩, p.2, ⟨h3, h4⟩, rfl⟩

noncomputable instance : Fintype (KummerIndex K) :=
  Fintype.subtype (kummerIndexFinset K) (mem_kummerIndexFinset_iff K)

/-- Cardinality of `KummerIndex K` equals the genus `g` (`eq. (47)` of Boseck, §2.2 L393–397). -/
theorem card_kummerIndex [IsAlgClosed k] :
    Fintype.card (KummerIndex K) = genus k F := by
  rw [Fintype.subtype_card (kummerIndexFinset K) (mem_kummerIndexFinset_iff K),
    kummerIndexFinset, Finset.card_biUnion]
  · simp_rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2), Nat.card_Ico]
    exact K.genus_eq_sum_filter_tCoeff_sub_one.symm
  · intro μ₁ _ μ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨ν₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨ν₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private lemma algebraMap_x_zpow_sub (a b : ℕ) (ha : 1 ≤ a) :
    K.x ^ (-(b : ℤ)) * K.x ^ (a - 1) =
      algebraMap (RatFunc k) F ((RatFunc.X : RatFunc k) ^ ((a : ℤ) - (b : ℤ) - 1)) := by
  have ha' : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  rw [← zpow_natCast, ha', ← zpow_add₀ K.x_ne_zero, K.x_def, ← map_zpow₀]
  congr 2
  ring

private lemma extraEl_mul_inv_extraEl (μ₁ μ₂ : ℕ) :
    K.extraEl μ₂ * (K.extraEl μ₁)⁻¹ =
      algebraMap (RatFunc k) F
        (algebraMap k[X] (RatFunc k) (K.gPoly μ₁) / algebraMap k[X] (RatFunc k) (K.gPoly μ₂)) *
        K.y ^ ((μ₂ : ℤ) - (μ₁ : ℤ)) := by
  rw [KummerCover.extraEl_def, KummerCover.extraEl_def, inv_div, map_div₀, ← zpow_natCast,
    ← zpow_natCast, zpow_sub₀ K.y_ne_zero]
  ring

section Duality

variable [IsAlgClosed k]

/-- Čech 1-cocycle class `h_{μ,ν} = [x^{-ν} y^μ / g_μ(x)]` in `H¹(X, 𝒪_X)` (§2.2 L389). -/
noncomputable def kummerH1O (idx : KummerIndex K) : CechH1O K.isFunctionField K.x_ne_zero :=
  cechH1OOfFunction K.isFunctionField K.x_ne_zero K.transcendental_x
    (K.x ^ (-(idx.1.2 : ℤ)) * K.extraEl idx.1.1)
    (K.zpow_mul_extraEl_mem_range_functionOfSection_chartOverlap idx.1.1 (-(idx.1.2 : ℤ)))

/-- Regularity of `ω_{μ,ν}` on the chart `U₀`. -/
theorem omegaDiff_mem_range_kaehlerOfDiffSection_chartZero {μ ν : ℕ} (hν1 : 1 ≤ ν)
    (hν2 : ν < K.tCoeff μ) :
    K.omegaDiff μ ν ∈ Set.range
      (kaehlerOfDiffSection K.transcendental_x (chartZero K.isFunctionField K.x_ne_zero)) :=
  (mem_range_kaehlerOfDiffSection_chartZero_iff K.transcendental_x _).mpr
    fun Q _ ↦ K.omegaDiff_mem_range_map Q hν1 hν2

/-- Regularity of `ω_{μ,ν}` on the chart `U_∞`. -/
theorem omegaDiff_mem_range_kaehlerOfDiffSection_chartInfty {μ ν : ℕ} (hν1 : 1 ≤ ν)
    (hν2 : ν < K.tCoeff μ) :
    K.omegaDiff μ ν ∈ Set.range
      (kaehlerOfDiffSection K.transcendental_x (chartInfty K.isFunctionField K.x_ne_zero)) :=
  (mem_range_kaehlerOfDiffSection_chartInfty_iff K.transcendental_x _).mpr
    fun Q _ ↦ K.omegaDiff_mem_range_map Q hν1 hν2

/-- Holomorphic differential `ω_{μ,ν} = x^{ν-1} (g_μ(x) / y^μ) dx` in `H⁰(X, Ω_X)`
(`eq:omegadef`, §2.2 L401). -/
noncomputable def kummerOmegaDiff (idx : KummerIndex K) :
    Γ((twoChartModel K.isFunctionField K.x_ne_zero).relativeDifferentials k, ⊤) :=
  have _ := nonempty_top_twoChartModel K.isFunctionField K.x_ne_zero
  diffSectionOfKaehler K.transcendental_x ⊤ (K.omegaDiff idx.1.1 idx.1.2)
    (K.omegaDiff_mem_range_kaehlerOfDiffSection_top idx.2.2.2.2.1 idx.2.2.2.2.2)

/-- **Proposition (§2.2 L454–501)**: under the Serre residue pairing with `c = -(n : k)⁻¹`,
`{h_{μ,ν}}` is dual to `{ω_{μ,ν}}`: `⟨ω_{μ₁,ν₁}, h_{μ₂,ν₂}⟩ = δ_{(μ₁,ν₁),(μ₂,ν₂)}`. -/
theorem serreResiduePairing_kummerOmegaDiff_kummerH1O (i j : KummerIndex K) :
    serreResiduePairing K.isFunctionField K.x_ne_zero K.transcendental_x (-(K.n : k)⁻¹)
        (kummerOmegaDiff K i) (kummerH1O K j) =
      if i = j then 1 else 0 := by
  classical
  have _ := K.finiteDimensional
  have _ := K.isSeparable
  have _ := K.isIntegral
  have _ := nonempty_top_twoChartModel K.isFunctionField K.x_ne_zero
  have hsepX : Algebra.IsSeparable k⟮(RatFunc.X : RatFunc k)⟯ (RatFunc k) := by
    have h := isSeparable_adjoin_algebraMap_X_iff (k := k) (F := RatFunc k)
    simpa using h.mpr inferInstance
  rw [kummerOmegaDiff, kummerH1O, serreResiduePairing_apply]
  have hfn : (K.x ^ (-(j.1.2 : ℤ)) * K.extraEl j.1.1) • K.omegaDiff i.1.1 i.1.2 =
      (algebraMap (RatFunc k) F
          ((RatFunc.X : RatFunc k) ^ ((i.1.2 : ℤ) - (j.1.2 : ℤ) - 1) *
            (algebraMap k[X] (RatFunc k) (K.gPoly i.1.1) /
              algebraMap k[X] (RatFunc k) (K.gPoly j.1.1))) *
          K.y ^ ((j.1.1 : ℤ) - (i.1.1 : ℤ))) •
        KaehlerDifferential.D k F (algebraMap (RatFunc k) F RatFunc.X) := by
    rw [KummerCover.omegaDiff_def, smul_smul, ← K.x_def]
    congr 1
    calc
      (K.x ^ (-(j.1.2 : ℤ)) * K.extraEl j.1.1) * (K.x ^ (i.1.2 - 1) * (K.extraEl i.1.1)⁻¹)
        = (K.x ^ (-(j.1.2 : ℤ)) * K.x ^ (i.1.2 - 1)) *
            (K.extraEl j.1.1 * (K.extraEl i.1.1)⁻¹) := by
            ring
      _ = _ := by
            rw [algebraMap_x_zpow_sub K i.1.2 j.1.2 i.2.2.2.2.1,
              extraEl_mul_inv_extraEl K i.1.1 j.1.1, map_mul]
            ring
  rw [hfn]
  have hres :
      (∑ᶠ (P : Place k F) (_ : K.x ∉ P.integers),
        P.kaehlerResidueOfPerfectField
          (P.degree_eq_one_of_isAlgClosed_of_isFunctionField K.isFunctionField) K.isFunctionField
          ((algebraMap (RatFunc k) F
              ((RatFunc.X : RatFunc k) ^ ((i.1.2 : ℤ) - (j.1.2 : ℤ) - 1) *
                (algebraMap k[X] (RatFunc k) (K.gPoly i.1.1) /
                  algebraMap k[X] (RatFunc k) (K.gPoly j.1.1))) *
              K.y ^ ((j.1.1 : ℤ) - (i.1.1 : ℤ))) •
            KaehlerDifferential.D k F (algebraMap (RatFunc k) F RatFunc.X))) =
        (Place.infty k).kaehlerResidueOfPerfectField (Place.degree_infty k)
          (IsFunctionField.ratFunc k)
          (((RatFunc.X : RatFunc k) ^ ((i.1.2 : ℤ) - (j.1.2 : ℤ) - 1) *
              (algebraMap k[X] (RatFunc k) (K.gPoly i.1.1) /
                algebraMap k[X] (RatFunc k) (K.gPoly j.1.1)) *
              Algebra.trace (RatFunc k) F (K.y ^ ((j.1.1 : ℤ) - (i.1.1 : ℤ)))) •
            KaehlerDifferential.D k (RatFunc k) RatFunc.X) := by
    have hnot : ∀ P : Place k F,
        (K.x ∉ P.integers) = (P.restrict k (RatFunc k) = Place.infty k) :=
      fun P ↦ propext (by rw [K.x_mem_integers_iff P, not_not])
    simp_rw [hnot]
    rw [finsum_kaehlerResidueOfPerfectField_eq_kaehlerTrace
      (IsFunctionField.ratFunc k) K.isFunctionField RatFunc.transcendental_X (Place.infty k),
      kaehlerTrace_smul_D]
    have htr : Algebra.trace (RatFunc k) F
          (algebraMap (RatFunc k) F
              ((RatFunc.X : RatFunc k) ^ ((i.1.2 : ℤ) - (j.1.2 : ℤ) - 1) *
                (algebraMap k[X] (RatFunc k) (K.gPoly i.1.1) /
                  algebraMap k[X] (RatFunc k) (K.gPoly j.1.1))) *
            K.y ^ ((j.1.1 : ℤ) - (i.1.1 : ℤ))) =
        (RatFunc.X : RatFunc k) ^ ((i.1.2 : ℤ) - (j.1.2 : ℤ) - 1) *
          (algebraMap k[X] (RatFunc k) (K.gPoly i.1.1) /
            algebraMap k[X] (RatFunc k) (K.gPoly j.1.1)) *
          Algebra.trace (RatFunc k) F (K.y ^ ((j.1.1 : ℤ) - (i.1.1 : ℤ))) := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [htr]
  rw [hres]
  by_cases hμ : i.1.1 = j.1.1
  · have hm : ((j.1.1 : ℤ) - (i.1.1 : ℤ)) = 0 := by omega
    rw [hm, zpow_zero, ← map_one (algebraMap (RatFunc k) F), Algebra.trace_algebraMap,
      K.finrank_eq, nsmul_eq_mul, mul_one, hμ, div_self
        (RatFunc.algebraMap_ne_zero (K.gPoly_ne_zero j.1.1)), mul_one]
    have hsm : ((RatFunc.X : RatFunc k) ^ ((i.1.2 : ℤ) - (j.1.2 : ℤ) - 1) * (K.n : RatFunc k)) •
          KaehlerDifferential.D k (RatFunc k) RatFunc.X =
        (K.n : k) • ((RatFunc.X : RatFunc k) ^ ((i.1.2 : ℤ) - (j.1.2 : ℤ) - 1) •
          KaehlerDifferential.D k (RatFunc k) RatFunc.X) := by
      have hcast : (K.n : RatFunc k) = algebraMap k (RatFunc k) (K.n : k) := by
        simp [map_natCast]
      rw [mul_comm, ← smul_smul, hcast, algebraMap_smul]
    rw [hsm, map_smul, smul_eq_mul, kaehlerResidue_infty_zpow_mul_D_X]
    by_cases hν : i.1.2 = j.1.2
    · have hij : i = j := Subtype.ext (Prod.ext hμ hν)
      have hpow : (i.1.2 : ℤ) - (j.1.2 : ℤ) - 1 = -1 := by omega
      rw [hpow]
      simp [hij, K.hn_char]
    · have hij : i ≠ j := fun h ↦ hν (congrArg (fun x ↦ x.1.2) h)
      have hpow : (i.1.2 : ℤ) - (j.1.2 : ℤ) - 1 ≠ -1 := by omega
      simp [hij, hpow]
  · obtain ⟨ζ, hζ⟩ := K.exists_isPrimitiveRoot
    have hζ' : IsPrimitiveRoot (algebraMap k (RatFunc k) ζ) K.n :=
      hζ.map_of_injective (algebraMap k (RatFunc k)).injective
    have hndvd : ¬ (K.n : ℤ) ∣ ((j.1.1 : ℤ) - (i.1.1 : ℤ)) := by
      rintro ⟨q, hq⟩
      have h1 := i.2.1
      have h2 := i.2.2.1
      have h3 := j.2.1
      have h4 := j.2.2.1
      rcases lt_trichotomy q 0 with hqn | rfl | hqp
      · have hle : (K.n : ℤ) * q ≤ -(K.n : ℤ) := by nlinarith
        omega
      · simp at hq; omega
      · have hge : (K.n : ℤ) ≤ (K.n : ℤ) * q := by nlinarith
        omega
    have htr0 : Algebra.trace (RatFunc k) F (K.y ^ ((j.1.1 : ℤ) - (i.1.1 : ℤ))) = 0 :=
      trace_zpow_eq_zero_of_kummer K.hn_pos K.hgen ⟨K.u, K.hy_u.symm⟩ hζ' K.finrank_eq hndvd
    have hij : i ≠ j := fun h ↦ hμ (congrArg (fun x ↦ x.1.1) h)
    simp [htr0, hij]

end Duality

end IndexAndDuality

section DeRhamBasis

universe u

variable {k F : Type u} [Field k] [Field F]
variable [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
variable (K : KummerCover k F)

namespace KummerCover

/-- Auxiliary polynomial `ψ_{μ,ν}` (`DeRhamCohomologyCyclicCovers-Part1.tex` §2.3 L535). -/
noncomputable def psiPoly (μ ν : ℕ) : k[X] :=
  (∑ i : Fin K.r,
      C ((K.gIdx i * K.upsilonCoeff μ i : ℕ) : k) * X *
        ∏ j ∈ (K.branchSet μ).erase i, (X - C (K.ρ j))) -
    C ((ν * K.n : ℕ) : k) * ∏ i ∈ K.branchSet μ, (X - C (K.ρ i))

theorem psiPoly_def (μ ν : ℕ) :
    K.psiPoly μ ν =
      (∑ i : Fin K.r,
          C ((K.gIdx i * K.upsilonCoeff μ i : ℕ) : k) * X *
            ∏ j ∈ (K.branchSet μ).erase i, (X - C (K.ρ j))) -
        C ((ν * K.n : ℕ) : k) * ∏ i ∈ K.branchSet μ, (X - C (K.ρ i)) :=
  (rfl)

private lemma branchProd_mul_derivative_phiPoly (μ : ℕ) :
    (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) * (K.phiPoly μ).derivative =
      K.phiPoly μ *
        ∑ i : Fin K.r,
          C ((K.gIdx i * K.upsilonCoeff μ i : ℕ) : k) *
            ∏ j ∈ (K.branchSet μ).erase i, (X - C (K.ρ j)) := by
  rw [K.phiPoly_def μ, Polynomial.derivative_prod_finset, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : K.upsilonCoeff μ i = 0
  · simp [hi]
  · have hi_mem : i ∈ K.branchSet μ := K.mem_branchSet_iff.mpr hi
    have hpos : 0 < K.gIdx i * K.upsilonCoeff μ i :=
      Nat.mul_pos (K.gIdx_pos i) (Nat.pos_of_ne_zero hi)
    have hder :
        ((X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i)).derivative =
          C ((K.gIdx i * K.upsilonCoeff μ i : ℕ) : k) *
            (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i - 1) := by
      rw [Polynomial.derivative_pow, derivative_X_sub_C, mul_one, C_eq_natCast]
    have hB : (∏ j ∈ K.branchSet μ, (X - C (K.ρ j))) =
        (X - C (K.ρ i)) * ∏ j ∈ (K.branchSet μ).erase i, (X - C (K.ρ j)) :=
      (Finset.mul_prod_erase (K.branchSet μ) (fun j ↦ X - C (K.ρ j)) hi_mem).symm
    have hPhi : (∏ j ∈ Finset.univ, (X - C (K.ρ j)) ^ (K.gIdx j * K.upsilonCoeff μ j)) =
        (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i) *
          ∏ j ∈ Finset.univ.erase i, (X - C (K.ρ j)) ^ (K.gIdx j * K.upsilonCoeff μ j) :=
      (Finset.mul_prod_erase Finset.univ
        (fun j ↦ (X - C (K.ρ j)) ^ (K.gIdx j * K.upsilonCoeff μ j)) (Finset.mem_univ i)).symm
    have hpow : (X - C (K.ρ i)) * (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i - 1) =
        (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hder, hB, hPhi]
    calc
      (X - C (K.ρ i)) * (∏ j ∈ (K.branchSet μ).erase i, (X - C (K.ρ j))) *
          ((∏ j ∈ Finset.univ.erase i, (X - C (K.ρ j)) ^ (K.gIdx j * K.upsilonCoeff μ j)) *
            (C ((K.gIdx i * K.upsilonCoeff μ i : ℕ) : k) *
              (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i - 1)))
        = ((X - C (K.ρ i)) * (X - C (K.ρ i)) ^ (K.gIdx i * K.upsilonCoeff μ i - 1)) *
            (∏ j ∈ Finset.univ.erase i, (X - C (K.ρ j)) ^ (K.gIdx j * K.upsilonCoeff μ j)) *
            (C ((K.gIdx i * K.upsilonCoeff μ i : ℕ) : k) *
              ∏ j ∈ (K.branchSet μ).erase i, (X - C (K.ρ j))) := by ring
      _ = _ := by rw [hpow]

private lemma branchProd_mul_psi_identity (μ ν : ℕ) :
    (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) *
        (X * (K.phiPoly μ).derivative - C ((ν * K.n : ℕ) : k) * K.phiPoly μ) =
      K.phiPoly μ * K.psiPoly μ ν := by
  rw [psiPoly_def, mul_sub, mul_left_comm (∏ i ∈ K.branchSet μ, _) X,
    K.branchProd_mul_derivative_phiPoly μ, mul_sub]
  congr 1
  · rw [mul_left_comm X (K.phiPoly μ)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · ring

private lemma extraEl_mul_comp {μ : ℕ} (hμ : μ ≤ K.n) :
    K.extraEl μ * K.extraEl (K.n - μ) =
      Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) := by
  have hg1 : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (K.gPoly μ)) ≠ 0 :=
    K.algebraMap_gPoly_ne_zero μ
  have hg2 : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (K.gPoly (K.n - μ))) ≠ 0 :=
    K.algebraMap_gPoly_ne_zero (K.n - μ)
  rw [K.algebraMap_polynomial_eq_aeval_x] at hg1 hg2
  rw [extraEl_def, extraEl_def, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hμ, K.hy,
    ← K.f_def, ← K.gPoly_mul_comp hμ, map_mul, map_mul, map_mul, map_mul,
    K.algebraMap_polynomial_eq_aeval_x, K.algebraMap_polynomial_eq_aeval_x,
    K.algebraMap_polynomial_eq_aeval_x]
  field_simp

private lemma aeval_ne_zero {p : k[X]} (hp : p ≠ 0) : Polynomial.aeval K.x p ≠ 0 :=
  fun h ↦ hp (transcendental_iff.mp K.transcendental_x p h)

private lemma aeval_branchProd_ne_zero (μ : ℕ) :
    Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) ≠ 0 :=
  K.aeval_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (K.ρ i))

private lemma natCast_n_ne_zero : (K.n : F) ≠ 0 := by
  have h : (K.n : F) = algebraMap k F (K.n : k) := by simp [map_natCast]
  rw [h]
  exact (_root_.map_ne_zero _).mpr K.hn_char

/-- **Derivative identity (§2.3 `eq:logder`, `eq:derder`, `eq:gg`)**:
`d(x^{-ν} y^μ / g_μ(x)) = (ψ_{μ,ν}(x) / (n x^{ν+1})) ω_{n-μ, 1}`. -/
theorem D_zpow_neg_mul_extraEl_eq_psiPoly {μ ν : ℕ} (hμ : μ ≤ K.n) :
    KaehlerDifferential.D k F (K.x ^ (-(ν : ℤ)) * K.extraEl μ) =
      (Polynomial.aeval K.x (K.psiPoly μ ν) / ((K.n : F) * K.x ^ (ν + 1))) •
        K.omegaDiff (K.n - μ) 1 := by
  let z : F := K.x ^ (-(ν : ℤ)) * K.extraEl μ
  have hz0 : z ≠ 0 := mul_ne_zero (zpow_ne_zero _ K.x_ne_zero) (K.extraEl_ne_zero μ)
  have hzn : z ^ K.n =
      Polynomial.aeval K.x (K.phiPoly μ) / K.x ^ (ν * K.n) := by
    rw [show z = K.x ^ (-(ν : ℤ)) * K.extraEl μ from rfl, mul_pow, K.extraEl_pow_n,
      K.algebraMap_polynomial_eq_aeval_x, zpow_neg, inv_pow, zpow_natCast, ← pow_mul,
      div_eq_mul_inv, mul_comm]
  have hD1 : KaehlerDifferential.D k F (z ^ K.n) =
      ((K.n : F) * z ^ (K.n - 1)) • KaehlerDifferential.D k F z := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F K.n, smul_smul]
  have hDphi : KaehlerDifferential.D k F (Polynomial.aeval K.x (K.phiPoly μ)) =
      Polynomial.aeval K.x (K.phiPoly μ).derivative • KaehlerDifferential.D k F K.x :=
    (KaehlerDifferential.D k F).map_aeval (K.phiPoly μ) K.x
  have hDxpow : KaehlerDifferential.D k F (K.x ^ (ν * K.n)) =
      (((ν * K.n : ℕ) : F) * K.x ^ (ν * K.n - 1)) • KaehlerDifferential.D k F K.x := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F (ν * K.n), smul_smul]
  have hD2 : KaehlerDifferential.D k F (z ^ K.n) =
      ((K.x * Polynomial.aeval K.x (K.phiPoly μ).derivative -
          ((ν * K.n : ℕ) : F) * Polynomial.aeval K.x (K.phiPoly μ)) /
        K.x ^ (ν * K.n + 1)) • KaehlerDifferential.D k F K.x := by
    rw [hzn, Derivation.leibniz_div, hDphi, hDxpow]
    simp only [smul_smul, ← sub_smul]
    congr 1
    have hx0 : K.x ≠ 0 := K.x_ne_zero
    by_cases hvn : ν * K.n = 0
    · simp only [hvn, pow_zero, Nat.cast_zero, zero_mul, mul_zero, sub_zero, inv_one, one_pow,
        one_mul, zero_add, pow_one]
      field_simp
    · set m := ν * K.n - 1
      have hm : ν * K.n = m + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hvn)).symm
      have hm1 : ν * K.n + 1 = m + 2 := by omega
      rw [hm1, hm]
      have hxm : K.x ^ m ≠ 0 := pow_ne_zero _ hx0
      field_simp
      ring
  have hRHS :
      (Polynomial.aeval K.x (K.psiPoly μ ν) / ((K.n : F) * K.x ^ (ν + 1))) •
          K.omegaDiff (K.n - μ) 1 =
        (Polynomial.aeval K.x (K.psiPoly μ ν) * K.extraEl μ /
          ((K.n : F) * K.x ^ (ν + 1) *
            Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))))) •
          KaehlerDifferential.D k F K.x := by
    rw [omegaDiff_one, smul_smul]
    congr 1
    have heq : (K.extraEl (K.n - μ))⁻¹ =
        K.extraEl μ / Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) := by
      rw [eq_div_iff (K.aeval_branchProd_ne_zero μ), ← K.extraEl_mul_comp hμ, mul_left_comm,
        inv_mul_cancel₀ (K.extraEl_ne_zero (K.n - μ)), mul_one]
    rw [heq]
    ring
  have hscal : ((K.n : F) * z ^ (K.n - 1)) *
        (Polynomial.aeval K.x (K.psiPoly μ ν) * K.extraEl μ /
          ((K.n : F) * K.x ^ (ν + 1) *
            Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))))) =
      (K.x * Polynomial.aeval K.x (K.phiPoly μ).derivative -
          ((ν * K.n : ℕ) : F) * Polynomial.aeval K.x (K.phiPoly μ)) /
        K.x ^ (ν * K.n + 1) := by
    have hpoly := congrArg (Polynomial.aeval K.x) (K.branchProd_mul_psi_identity μ ν)
    simp only [map_mul, map_sub, Polynomial.aeval_X, map_natCast] at hpoly
    have hzn1 : z ^ (K.n - 1) * z = z ^ K.n := by
      rw [← pow_succ, Nat.sub_add_cancel K.hn_pos]
    have hzp : z ^ (K.n - 1) * K.extraEl μ =
        Polynomial.aeval K.x (K.phiPoly μ) * K.x ^ ν / K.x ^ (ν * K.n) := by
      have hx0 : K.x ≠ 0 := K.x_ne_zero
      apply mul_right_cancel₀ (zpow_ne_zero (-(ν : ℤ)) hx0)
      have hmul : (z ^ (K.n - 1) * K.extraEl μ) * K.x ^ (-(ν : ℤ)) =
          Polynomial.aeval K.x (K.phiPoly μ) / K.x ^ (ν * K.n) := by
        rw [mul_assoc, mul_comm (K.extraEl μ),
          show K.x ^ (-(ν : ℤ)) * K.extraEl μ = z from rfl, hzn1, hzn]
      rw [hmul, zpow_neg, zpow_natCast]
      field_simp
    have hB0 : Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) ≠ 0 :=
      K.aeval_branchProd_ne_zero μ
    have hn0 : (K.n : F) ≠ 0 := K.natCast_n_ne_zero
    have hx0 : K.x ≠ 0 := K.x_ne_zero
    calc
      ((K.n : F) * z ^ (K.n - 1)) *
          (Polynomial.aeval K.x (K.psiPoly μ ν) * K.extraEl μ /
            ((K.n : F) * K.x ^ (ν + 1) *
              Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i)))))
        = (z ^ (K.n - 1) * K.extraEl μ) * Polynomial.aeval K.x (K.psiPoly μ ν) /
            (K.x ^ (ν + 1) * Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i)))) := by
            field_simp
      _ = (Polynomial.aeval K.x (K.phiPoly μ) * Polynomial.aeval K.x (K.psiPoly μ ν)) *
            K.x ^ ν /
            (K.x ^ (ν * K.n) * K.x ^ (ν + 1) *
              Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i)))) := by
            rw [hzp]
            ring
      _ = (Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))) *
              (K.x * Polynomial.aeval K.x (K.phiPoly μ).derivative -
                ((ν * K.n : ℕ) : F) * Polynomial.aeval K.x (K.phiPoly μ))) * K.x ^ ν /
            (K.x ^ (ν * K.n) * K.x ^ (ν + 1) *
              Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i)))) := by
            rw [← hpoly]
      _ = (K.x * Polynomial.aeval K.x (K.phiPoly μ).derivative -
            ((ν * K.n : ℕ) : F) * Polynomial.aeval K.x (K.phiPoly μ)) /
            K.x ^ (ν * K.n + 1) := by
            rw [pow_succ K.x ν, pow_succ K.x (ν * K.n)]
            field_simp
  have hnz : ((K.n : F) * z ^ (K.n - 1)) ≠ 0 :=
    mul_ne_zero K.natCast_n_ne_zero (pow_ne_zero _ hz0)
  rw [hRHS]
  have hscaled :
      ((K.n : F) * z ^ (K.n - 1)) • KaehlerDifferential.D k F z =
        ((K.n : F) * z ^ (K.n - 1)) •
          ((Polynomial.aeval K.x (K.psiPoly μ ν) * K.extraEl μ /
            ((K.n : F) * K.x ^ (ν + 1) *
              Polynomial.aeval K.x (∏ i ∈ K.branchSet μ, (X - C (K.ρ i))))) •
            KaehlerDifferential.D k F K.x) := by
    rw [← hD1, hD2, smul_smul, hscal]
  have hinv := congrArg (((K.n : F) * z ^ (K.n - 1))⁻¹ • ·) hscaled
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hnz, one_smul, one_mul] using hinv

end KummerCover

private lemma ord_eq_zero_of_mem_both {k₀ F₀ : Type*} [Field k₀] [Field F₀] [Algebra k₀ F₀]
    {Q : Place k₀ F₀} {a : F₀} (ha : a ∈ Q.integers) (hainv : a⁻¹ ∈ Q.integers) :
    Q.ord a = 0 := by
  have h1 : 0 ≤ Q.ord a := Q.mem_integers_iff_ord_nonneg.mp ha
  have h2 : Q.ord a ≤ 0 := by
    have h3 := Q.mem_integers_iff_ord_nonneg.mp hainv
    rwa [Place.ord_inv, neg_nonneg] at h3
  exact le_antisymm h2 h1

private lemma natCast_n_mem_integers (Q : Place k F) : (K.n : F) ∈ Q.integers := by
  have h : (K.n : F) = algebraMap k F (K.n : k) := by simp [map_natCast]
  rw [h]
  exact Q.algebraMap_mem_integers _

private lemma inv_natCast_n_mem_integers (Q : Place k F) : (K.n : F)⁻¹ ∈ Q.integers := by
  have h : (K.n : F)⁻¹ = algebraMap k F (K.n : k)⁻¹ := by simp [map_natCast]
  rw [h]
  exact Q.algebraMap_mem_integers _

private lemma ord_natCast_n (Q : Place k F) : Q.ord (K.n : F) = 0 :=
  ord_eq_zero_of_mem_both (natCast_n_mem_integers K Q) (inv_natCast_n_mem_integers K Q)

private lemma aeval_mem_integers_of_x_mem {Q : Place k F} (hx : K.x ∈ Q.integers) (p : k[X]) :
    Polynomial.aeval K.x p ∈ Q.integers := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact mul_mem (Q.algebraMap_mem_integers _) (pow_mem hx i)

private lemma ord_aeval_above_infty [IsAlgClosed k] [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} (hQ : Q.restrict k (RatFunc k) = Place.infty k) (p : k[X]) :
    Q.ord (Polynomial.aeval K.x p) = -(p.natDegree : ℤ) := by
  rw [← K.algebraMap_polynomial_eq_aeval_x, Place.ord_algebraMap_restrict k (RatFunc k) Q,
    K.ramificationIdx_above_infty hQ, hQ, Place.ord_infty, RatFunc.intDegree_polynomial,
    Nat.cast_one, one_mul]

/-- The sharp repaired `U₀`-component of `a_{μ,ν}` using `polyTruncLE ... ν` (cutoff `≤ ν`). -/
noncomputable def kummerOmegaZero (μ ν : ℕ) : Ω[F⁄k] :=
  (Polynomial.aeval K.x (polyTruncLE (K.psiPoly μ ν) ν) / ((K.n : F) * K.x ^ (ν + 1))) •
    K.omegaDiff (K.n - μ) 1

/-- The sharp repaired `U_∞`-component of `a_{μ,ν}` using `-polyTruncGT ... ν`. -/
noncomputable def kummerOmegaInfty (μ ν : ℕ) : Ω[F⁄k] :=
  (-(Polynomial.aeval K.x (polyTruncGT (K.psiPoly μ ν) ν)) / ((K.n : F) * K.x ^ (ν + 1))) •
    K.omegaDiff (K.n - μ) 1

theorem kummerOmegaZero_sub_kummerOmegaInfty {μ ν : ℕ} (hμ : μ ≤ K.n) :
    kummerOmegaZero K μ ν - kummerOmegaInfty K μ ν =
      KaehlerDifferential.D k F (K.x ^ (-(ν : ℤ)) * K.extraEl μ) := by
  rw [kummerOmegaZero, kummerOmegaInfty, ← sub_smul, neg_div, sub_neg_eq_add,
    ← add_div, ← map_add, polyTruncLE_add_polyTruncGT, K.D_zpow_neg_mul_extraEl_eq_psiPoly hμ]

section SharpBasis

variable [IsAlgClosed k]

/-- Regularity of the sharp `kummerOmegaZero` on `U₀`. -/
theorem kummerOmegaZero_mem_range_chartZero {μ ν : ℕ} (hμ1 : 1 ≤ μ) (hμn : μ < K.n) :
    kummerOmegaZero K μ ν ∈ Set.range
      (kaehlerOfDiffSection K.transcendental_x (chartZero K.isFunctionField K.x_ne_zero)) := by
  have _ := K.isIntegral
  rw [mem_range_kaehlerOfDiffSection_chartZero_iff]
  intro Q hxInv
  let p := polyTruncLE (K.psiPoly μ ν) ν
  by_cases hp : p = 0
  · rw [kummerOmegaZero]
    change (Polynomial.aeval K.x p / _) • _ ∈ _
    rw [hp, map_zero, zero_div, zero_smul]
    exact Submodule.zero_mem _
  · by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
    · have hc0 : Polynomial.aeval K.x p / ((K.n : F) * K.x ^ (ν + 1)) ≠ 0 :=
        div_ne_zero (K.aeval_ne_zero hp)
          (mul_ne_zero K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero))
      rw [kummerOmegaZero]
      change (Polynomial.aeval K.x p / ((K.n : F) * K.x ^ (ν + 1))) •
        K.omegaDiff (K.n - μ) 1 ∈ _
      rw [K.smul_omegaDiff_one_mem_range_map_above_infty_iff hQinf (K.n - μ) hc0,
        Q.ord_div (K.aeval_ne_zero hp)
          (mul_ne_zero K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero)),
        Q.ord_mul K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero),
        ord_aeval_above_infty K hQinf p, ord_natCast_n K Q, zero_add, Place.ord_pow,
        K.ord_x_above_infty hQinf, Nat.cast_add, Nat.cast_one]
      have hdeg : (p.natDegree : ℤ) ≤ ν := by exact_mod_cast natDegree_polyTruncLE_le _ ν
      have ht : (1 : ℤ) ≤ K.tCoeff (K.n - μ) := by
        exact_mod_cast K.tCoeff_pos (by omega) (by omega)
      linarith
    · have hx : K.x ∈ Q.integers := (K.x_mem_integers_iff Q).mpr hQinf
      have hx_ord : Q.ord K.x = 0 := ord_eq_zero_of_mem_both hx hxInv
      have hc_mem : Polynomial.aeval K.x p / ((K.n : F) * K.x ^ (ν + 1)) ∈ Q.integers := by
        rw [Q.mem_integers_iff_ord_nonneg,
          Q.ord_div (K.aeval_ne_zero hp)
            (mul_ne_zero K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero)),
          Q.ord_mul K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero),
          ord_natCast_n K Q, zero_add, Place.ord_pow, hx_ord, mul_zero, sub_zero]
        exact Q.mem_integers_iff_ord_nonneg.mp (aeval_mem_integers_of_x_mem K hx p)
      exact K.smul_omegaDiff_one_mem_range_map_of_ne_infty hQinf (K.n - μ) hc_mem

/-- Regularity of the sharp `kummerOmegaInfty` on `U_∞`. -/
theorem kummerOmegaInfty_mem_range_chartInfty (μ ν : ℕ) :
    kummerOmegaInfty K μ ν ∈ Set.range
      (kaehlerOfDiffSection K.transcendental_x (chartInfty K.isFunctionField K.x_ne_zero)) := by
  have _ := K.isIntegral
  rw [mem_range_kaehlerOfDiffSection_chartInfty_iff]
  intro Q hx
  have hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k := (K.x_mem_integers_iff Q).mp hx
  obtain ⟨q, hq⟩ := X_pow_succ_dvd_polyTruncGT (K.psiPoly μ ν) ν
  have hcoeff :
      -(Polynomial.aeval K.x (polyTruncGT (K.psiPoly μ ν) ν)) / ((K.n : F) * K.x ^ (ν + 1)) =
        -(Polynomial.aeval K.x q) * (K.n : F)⁻¹ := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X]
    have hx0 : K.x ≠ 0 := K.x_ne_zero
    have hn0 : (K.n : F) ≠ 0 := K.natCast_n_ne_zero
    field_simp
  rw [kummerOmegaInfty, hcoeff]
  refine K.smul_omegaDiff_one_mem_range_map_of_ne_infty hQinf (K.n - μ) ?_
  exact mul_mem (neg_mem (aeval_mem_integers_of_x_mem K hx q)) (inv_natCast_n_mem_integers K Q)

/-- Explicit Čech de Rham class `a_{μ,ν}` in `H¹_dR(X/k)` lifting `h_{μ,ν}` (sharp repaired §2.3
`Kummer_basis`). -/
noncomputable def kummerDeRhamA (idx : KummerIndex K) :
    DeRhamH1 K.isFunctionField K.x_ne_zero :=
  deRhamH1OfFunctions K.isFunctionField K.x_ne_zero K.transcendental_x
    (kummerOmegaZero K idx.1.1 idx.1.2)
    (kummerOmegaInfty K idx.1.1 idx.1.2)
    (K.x ^ (-(idx.1.2 : ℤ)) * K.extraEl idx.1.1)
    (kummerOmegaZero_mem_range_chartZero K idx.2.1 idx.2.2.1)
    (kummerOmegaInfty_mem_range_chartInfty K idx.1.1 idx.1.2)
    (K.zpow_mul_extraEl_mem_range_functionOfSection_chartOverlap idx.1.1 (-(idx.1.2 : ℤ)))
    (kummerOmegaZero_sub_kummerOmegaInfty K idx.2.2.1.le).symm

@[simp]
theorem hodgeDeRhamP_kummerDeRhamA (idx : KummerIndex K) :
    hodgeDeRhamP K.isFunctionField K.x_ne_zero (kummerDeRhamA K idx) = kummerH1O K idx :=
  hodgeDeRhamP_deRhamH1OfFunctions K.isFunctionField K.x_ne_zero K.transcendental_x _ _ _ _ _ _ _

/-- **Theorem (§2.2–2.3 `Kummer_basis`, sharp repaired)**: the families `(ω_{μ,ν})`, `(h_{μ,ν})`,
and `(i(ω_{μ,ν}), a_{μ,ν})` form `k`-bases of `H⁰(X, Ω_X)`, `H¹(X, 𝒪_X)`, and `H¹_dR(X/k)`. -/
theorem kummer_bases :
    LinearIndependent k (kummerOmegaDiff K) ∧
      Submodule.span k (Set.range (kummerOmegaDiff K)) = ⊤ ∧
      LinearIndependent k (kummerH1O K) ∧
      Submodule.span k (Set.range (kummerH1O K)) = ⊤ ∧
      LinearIndependent k
        (Sum.elim (fun i ↦ hodgeDeRhamI K.isFunctionField K.x_ne_zero (kummerOmegaDiff K i))
          (kummerDeRhamA K)) ∧
      Submodule.span k
        (Set.range (Sum.elim
          (fun i ↦ hodgeDeRhamI K.isFunctionField K.x_ne_zero (kummerOmegaDiff K i))
          (kummerDeRhamA K))) = ⊤ :=
  bases_of_serreResiduePairing K.isFunctionField K.x_ne_zero K.transcendental_x (-(K.n : k)⁻¹)
    (Equiv.refl (KummerIndex K)) (card_kummerIndex K)
    (kummerOmegaDiff K) (kummerH1O K) (kummerDeRhamA K)
    (serreResiduePairing_kummerOmegaDiff_kummerH1O K)
    (hodgeDeRhamP_kummerDeRhamA K)

end SharpBasis

end DeRhamBasis

section ErratumOneRefutation

universe u

private lemma cubicKummer_l (i : Fin cubicKummerCover.r) : cubicKummerCover.l i = 1 := by
  rcases i with ⟨v, hv⟩
  have hv3 : v < 3 := cubicKummerCover_r ▸ hv
  interval_cases v <;> rfl

private lemma cubicKummer_gIdx (i : Fin cubicKummerCover.r) :
    cubicKummerCover.gIdx i = 1 := by
  rw [KummerCover.gIdx_def (K := cubicKummerCover) (i := i), cubicKummerCover_n,
    cubicKummer_l i]
  decide

private lemma cubicKummer_eIdx (i : Fin cubicKummerCover.r) :
    cubicKummerCover.eIdx i = 3 := by
  rw [KummerCover.eIdx_def (K := cubicKummerCover) (i := i), cubicKummerCover_n,
    cubicKummer_gIdx i]

private lemma cubicKummer_lambdaIdx (i : Fin cubicKummerCover.r) :
    cubicKummerCover.lambdaIdx i = 1 := by
  rw [KummerCover.lambdaIdx_def (K := cubicKummerCover) (i := i), cubicKummer_l i,
    cubicKummer_gIdx i]

private lemma cubicKummer_upsilonCoeff_one (i : Fin cubicKummerCover.r) :
    cubicKummerCover.upsilonCoeff 1 i = 1 := by
  rw [KummerCover.upsilonCoeff_def (K := cubicKummerCover) (μ := 1) (i := i),
    cubicKummer_lambdaIdx i, cubicKummer_eIdx i]

private lemma cubicKummer_upsilonCoeff_two (i : Fin cubicKummerCover.r) :
    cubicKummerCover.upsilonCoeff 2 i = 2 := by
  rw [KummerCover.upsilonCoeff_def (K := cubicKummerCover) (μ := 2) (i := i),
    cubicKummer_lambdaIdx i, cubicKummer_eIdx i]

private lemma cubicKummer_tCoeff_one : cubicKummerCover.tCoeff 1 = 1 := by
  rw [KummerCover.tCoeff_def, cubicKummerCover_n]
  simp_rw [cubicKummer_gIdx, cubicKummer_upsilonCoeff_one]
  change (∑ _ : Fin 3, 1 * 1) / 3 = 1
  decide

private lemma cubicKummer_tCoeff_two : cubicKummerCover.tCoeff 2 = 2 := by
  rw [KummerCover.tCoeff_def, cubicKummerCover_n]
  simp_rw [cubicKummer_gIdx, cubicKummer_upsilonCoeff_two]
  change (∑ _ : Fin 3, 1 * 2) / 3 = 2
  decide

private lemma cubicKummer_branchSet_two : cubicKummerCover.branchSet 2 = Finset.univ := by
  ext i
  rw [KummerCover.mem_branchSet_iff, cubicKummer_upsilonCoeff_two i]
  exact iff_of_true (by decide) (Finset.mem_univ i)

private lemma cubicKummer_psiPoly_two_one :
    cubicKummerCover.psiPoly 2 1 =
      3 * X ^ 3 - 6 * X ^ 2 - 11 * X + 18 := by
  rw [KummerCover.psiPoly_def, cubicKummer_branchSet_two]
  simp_rw [cubicKummer_gIdx, cubicKummer_upsilonCoeff_two]
  rw [cubicKummerCover_n]
  change (∑ i : Fin 3,
      C ((1 * 2 : ℕ) : CubicKummerBase) * X *
        ∏ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
          (X - C ((![1, 2, 3] : Fin 3 → CubicKummerBase) j))) -
      C ((1 * 3 : ℕ) : CubicKummerBase) *
        ∏ i : Fin 3, (X - C ((![1, 2, 3] : Fin 3 → CubicKummerBase) i)) =
    3 * X ^ 3 - 6 * X ^ 2 - 11 * X + 18
  rw [Fin.sum_univ_three, Fin.prod_univ_three]
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [he0, he1, he2]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  norm_num
  simp only [Polynomial.C_ofNat]
  ring

private lemma cubicKummer_coeff_two_ne_zero :
    (cubicKummerCover.psiPoly 2 1).coeff 2 ≠ 0 := by
  rw [cubicKummer_psiPoly_two_one, show (18 : CubicKummerBase[X]) = C 18 from rfl]
  simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  intro h
  have h6 : ((6 : ℕ) : CubicKummerBase) = 0 := by
    have h' := congrArg (- ·) h
    simpa [neg_zero] using h'
  rw [CharP.cast_eq_zero_iff CubicKummerBase 5 6] at h6
  revert h6; decide

private lemma cubicKummer_coeff_three_ne_zero :
    (cubicKummerCover.psiPoly 2 1).coeff 3 ≠ 0 := by
  rw [cubicKummer_psiPoly_two_one, show (18 : CubicKummerBase[X]) = C 18 from rfl]
  simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  exact cubicKummer_three_ne_zero

private lemma cubicKummer_two_ne_zero : (2 : CubicKummerBase) ≠ 0 := by
  change ((2 : ℕ) : CubicKummerBase) ≠ 0
  rw [ne_eq, CharP.cast_eq_zero_iff CubicKummerBase 5 2]
  decide

private lemma smul_D_x_eq_zero_iff_eq_zero {k F : Type u} [Field k] [Field F]
    [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [IsAlgClosed k] (K : KummerCover k F) {a : F} :
    a • KaehlerDifferential.D k F K.x = 0 ↔ a = 0 := by
  constructor
  · intro ha
    have _ := K.isSeparable_adjoin_x
    have hcoord := congrArg ((kaehlerBasisOfSeparating K.transcendental_x).coord ()) ha
    rw [map_zero, map_smul, ← kaehlerBasisOfSeparating_apply K.transcendental_x (),
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hcoord
    exact hcoord
  · rintro rfl
    exact zero_smul _ _

/-- **Erratum #1 witness index**: `(2, 1)` lies in `KummerIndex cubicKummerCover` since
`t^(2) = 2 ≥ 2`. -/
theorem cubicKummerCover_two_one_mem :
    1 ≤ 2 ∧ 2 < cubicKummerCover.n ∧ 2 ≤ cubicKummerCover.tCoeff 2 ∧
      1 ≤ 1 ∧ 1 < cubicKummerCover.tCoeff 2 := by
  rw [cubicKummerCover_n, cubicKummer_tCoeff_two]
  decide

/-- **Erratum #1 refutation (`DeRhamCohomologyCyclicCovers-Part1.tex` L538, L618)**:
on the valid Kummer cover `y^3 = (x - 1)(x - 2)(x - 3)` over `k = AlgebraicClosure (ZMod 5)` at
`(μ, ν) = (2, 1)`, the literal `Kummer_basis` formula fails both on `U₀` (cutoff `≤ ν + 1`
introduces a pole at infinity) and in the Čech cocycle equation (wrong `+` sign on `ω_∞`). -/
theorem kummer_basis_literal_false :
    let K := cubicKummerCover
    let ψ := K.psiPoly 2 1
    let ω₀ :=
      (Polynomial.aeval K.x (polyTruncLE ψ (1 + 1)) /
          ((K.n : CubicKummerField) * K.x ^ (1 + 1))) •
        K.omegaDiff (K.n - 2) 1
    let ωInf :=
      (Polynomial.aeval K.x (polyTruncGT ψ (1 + 1)) /
          ((K.n : CubicKummerField) * K.x ^ (1 + 1))) •
        K.omegaDiff (K.n - 2) 1
    ω₀ ∉ Set.range
        (kaehlerOfDiffSection K.transcendental_x (chartZero K.isFunctionField K.x_ne_zero)) ∧
      ω₀ - ωInf ≠
        KaehlerDifferential.D CubicKummerBase CubicKummerField (K.x⁻¹ * K.extraEl 2) := by
  intro K ψ ω₀ ωInf
  have _ := K.isIntegral
  constructor
  · intro hreg
    obtain ⟨Q, hQmem⟩ := Finset.card_pos.mp
      (K.card_fiberFinset_above_infty ▸ K.hn_pos : 0 < (K.fiberFinset (Place.infty _)).card)
    have hQ :
        Q.restrict CubicKummerBase (RatFunc CubicKummerBase) = Place.infty CubicKummerBase :=
      (K.mem_fiberFinset_iff _ _).mp hQmem
    have hxInv : K.x⁻¹ ∈ Q.integers := by
      rw [Q.mem_integers_iff_ord_nonneg, Place.ord_inv, K.ord_x_above_infty hQ]
      decide
    have hQreg :=
      (mem_range_kaehlerOfDiffSection_chartZero_iff K.transcendental_x ω₀).mp hreg Q hxInv
    let p₀ := polyTruncLE ψ (1 + 1)
    have hp₀_coeff : p₀.coeff 2 ≠ 0 := by
      dsimp only [p₀, ψ]
      rw [coeff_polyTruncLE]
      simpa using cubicKummer_coeff_two_ne_zero
    have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hp₀_coeff (by simp [h0])
    have hp₀_deg : p₀.natDegree = 2 := by
      apply le_antisymm
      · exact natDegree_polyTruncLE_le ψ 2
      · exact Polynomial.le_natDegree_of_ne_zero hp₀_coeff
    have hc₀ : Polynomial.aeval K.x p₀ / ((K.n : CubicKummerField) * K.x ^ (1 + 1)) ≠ 0 :=
      div_ne_zero (K.aeval_ne_zero hp₀_ne)
        (mul_ne_zero K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero))
    have hord := (K.smul_omegaDiff_one_mem_range_map_above_infty_iff hQ (K.n - 2) hc₀).mp hQreg
    rw [Q.ord_div (K.aeval_ne_zero hp₀_ne)
        (mul_ne_zero K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero)),
      Q.ord_mul K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero),
      ord_aeval_above_infty K hQ p₀, ord_natCast_n K Q, zero_add, Place.ord_pow,
      K.ord_x_above_infty hQ, hp₀_deg] at hord
    have hsub : K.n - 2 = 1 := by rw [cubicKummerCover_n]
    rw [hsub, cubicKummer_tCoeff_one] at hord
    omega
  · intro heq
    have hD :=
      K.D_zpow_neg_mul_extraEl_eq_psiPoly (μ := 2) (ν := 1) (by rw [cubicKummerCover_n]; decide)
    simp only [Nat.cast_one, zpow_neg_one] at hD
    have hdiff :
        ω₀ - ωInf - KaehlerDifferential.D CubicKummerBase CubicKummerField (K.x⁻¹ * K.extraEl 2) =
          0 := sub_eq_zero.mpr heq
    rw [hD] at hdiff
    dsimp only [ω₀, ωInf] at hdiff
    rw [← sub_smul, ← sub_smul] at hdiff
    have htrunc : polyTruncLE ψ (1 + 1) - polyTruncGT ψ (1 + 1) - ψ =
        -(2 : CubicKummerBase) • polyTruncGT ψ (1 + 1) := by
      conv_lhs => rhs; rw [← polyTruncLE_add_polyTruncGT ψ (1 + 1)]
      rw [neg_smul, ← one_add_one_eq_two, add_smul, one_smul]
      abel
    have hnum :
        Polynomial.aeval K.x (polyTruncLE ψ (1 + 1)) /
              ((K.n : CubicKummerField) * K.x ^ (1 + 1)) -
            Polynomial.aeval K.x (polyTruncGT ψ (1 + 1)) /
              ((K.n : CubicKummerField) * K.x ^ (1 + 1)) -
            Polynomial.aeval K.x ψ / ((K.n : CubicKummerField) * K.x ^ (1 + 1)) =
          Polynomial.aeval K.x (-(2 : CubicKummerBase) • polyTruncGT ψ (1 + 1)) /
            ((K.n : CubicKummerField) * K.x ^ (1 + 1)) := by
      rw [← htrunc, map_sub, map_sub]
      ring
    rw [hnum, KummerCover.omegaDiff_one, smul_smul, smul_D_x_eq_zero_iff_eq_zero] at hdiff
    have hpgt_coeff : (polyTruncGT ψ (1 + 1)).coeff 3 ≠ 0 := by
      dsimp only [ψ]
      rw [coeff_polyTruncGT]
      simpa using cubicKummer_coeff_three_ne_zero
    have hpgt_ne : polyTruncGT ψ (1 + 1) ≠ 0 := fun h0 ↦ hpgt_coeff (by simp [h0])
    have h2p_ne : -(2 : CubicKummerBase) • polyTruncGT ψ (1 + 1) ≠ 0 :=
      smul_ne_zero (neg_ne_zero.mpr cubicKummer_two_ne_zero) hpgt_ne
    have haeval_ne : Polynomial.aeval K.x (-(2 : CubicKummerBase) • polyTruncGT ψ (1 + 1)) ≠ 0 :=
      K.aeval_ne_zero h2p_ne
    have hprod_ne :
        Polynomial.aeval K.x (-(2 : CubicKummerBase) • polyTruncGT ψ (1 + 1)) /
            ((K.n : CubicKummerField) * K.x ^ (1 + 1)) * (K.extraEl (K.n - 2))⁻¹ ≠ 0 :=
      mul_ne_zero
        (div_ne_zero haeval_ne (mul_ne_zero K.natCast_n_ne_zero (pow_ne_zero _ K.x_ne_zero)))
        (inv_ne_zero (K.extraEl_ne_zero _))
    exact hprod_ne hdiff

end ErratumOneRefutation

end Papers.arxiv_2511_19696
