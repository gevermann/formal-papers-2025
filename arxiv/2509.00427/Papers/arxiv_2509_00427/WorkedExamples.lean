module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Băloi, "A new approach in
   constructing isogenies of elliptic curves in characteristic three", arXiv:2509.00427,
   https://arxiv.org/abs/2509.00427. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2509_00427.FormalEndomorphisms
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability

/-!
# Worked Examples in Characteristic Three

Formalizes Section 3 (`art_MB.tex` L581–L700), Examples 1–4:
- **Example 1** (L586–L613): `y^2 = x^3 + x + 1`, `α = X, c = 1`; `\label{wond}` (`β = 0`),
  char-3 classification `η = X + C c₀` (`c₀^3 + c₀ = 0`), `F₃` uniqueness (`TauCeti.Isogeny.id`),
  and all three automorphisms over `F₉`. Repaired `c₀^3 + c₀ = 0` (`Errata.lean` refutes `F₃`
  claim `c₀ = 1, 2`).
- **Example 2** (L617–L648): `y^2 = x^3 - x` over `F₃`, `α = X, c = 1`; `\label{wond}` (`β = 0`),
  classification `η = X + C c₀`, and translation automorphisms via `variableChangeIsogeny`.
- **Example 3** (L656–L678): `y^2 = x^3 - x` over `F₃`, `β = -1/X, c = 1`; `\label{wond}`
  (`α = 0`), classification `η = -1/X + C c₀`, and rational morphism identity.
- **Example 4** (L681–L699): `y^2 = x^3 + x + 2` over `F₉`, `β = x^2 / (x^9 + x^3 - 1)`;
  `\label{wond}`, `γ ∈ V₀` with `γ(0) = 2` (repaired `c₀^3 + c₀ = 1`), `α + β + γ = example4Eta`,
  `RatFunc.deriv`, formal endomorphism for `c = ±1`, and `[2]` (`c = -1 = 2`, `-y η'`) vs `[-2]`.
-/

public section

namespace Papers.arxiv_2509_00427

open HahnSeries Polynomial WeierstrassCurve
open scoped LaurentSeries PowerSeries RatFunc

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instIsEllipticEx1 : (shortCurve (1 : ZMod 3) 1).IsElliptic :=
  (isElliptic_shortCurve_iff_of_char_three 1 1).mpr one_ne_zero
local instance instIsEllipticEx1F9 : (shortCurve (1 : GaloisField 3 2) 1).IsElliptic :=
  (isElliptic_shortCurve_iff_of_char_three 1 1).mpr one_ne_zero
local instance instIsEllipticEx2 : (shortCurve (-1 : ZMod 3) 0).IsElliptic :=
  (isElliptic_shortCurve_iff_of_char_three (-1) 0).mpr (by decide)
local instance instIsEllipticEx4 (K : Type*) [Field K] [CharP K 3] :
    (shortCurve (1 : K) 2).IsElliptic :=
  (isElliptic_shortCurve_iff_of_char_three 1 2).mpr one_ne_zero

section PrivateHelpers

private lemma two_ne_zero_char3 {K : Type*} [Field K] [CharP K 3] : (2 : K) ≠ 0 := fun h ↦ by
  rw [← Nat.cast_two (R := K), CharP.cast_eq_zero_iff K 3 2] at h; omega

private lemma three_ratFunc_eq_zero {K : Type*} [Field K] [CharP K 3] : (3 : RatFunc K) = 0 := by
  have h := congrArg (RatFunc.C : K →+* RatFunc K) (CharP.cast_eq_zero K 3)
  rw [map_natCast, map_zero] at h; exact_mod_cast h

private lemma three_poly_eq_zero {K : Type*} [Field K] [CharP K 3] : (3 : K[X]) = 0 := by
  have h := congrArg (Polynomial.C : K →+* K[X]) (CharP.cast_eq_zero K 3)
  rw [map_natCast, map_zero] at h; exact_mod_cast h

private lemma zmod3_cubic_sub_self (x : ZMod 3) : x ^ 3 + (-1 : ZMod 3) * x = 0 := by
  revert x; decide

private lemma coe_ratFunc_C {K : Type*} [Field K] (r : K) :
    ((RatFunc.C r : RatFunc K) : K⸨X⸩) = HahnSeries.C r := by
  change algebraMap (RatFunc K) K⸨X⸩ (RatFunc.C r) = HahnSeries.C r
  rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    IsScalarTower.algebraMap_apply K[X] K⟦X⟧ K⸨X⸩, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K K[X] K⟦X⟧, PowerSeries.algebraMap_eq,
    LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]

private lemma coe_ratFunc_X {K : Type*} [Field K] :
    ((RatFunc.X : RatFunc K) : K⸨X⸩) = single (1 : ℤ) 1 := RatFunc.coe_X

private lemma coe_ratFunc_two {K : Type*} [Field K] :
    ((2 : RatFunc K) : K⸨X⸩) = HahnSeries.C 2 := by
  change algebraMap (RatFunc K) K⸨X⸩ 2 = HahnSeries.C 2
  rw [map_ofNat, ← map_ofNat (HahnSeries.C : K →+* K⸨X⸩) 2]

private lemma algebraMap_ratFunc_eq_coe {K : Type*} [Field K] (f : RatFunc K) :
    algebraMap (RatFunc K) K⸨X⸩ f = (f : K⸨X⸩) := rfl

private lemma ratFunc_coe_ne_zero_of_coeff {K : Type*} [Field K] {p : K[X]} {n : ℕ}
    (hn : p.coeff n ≠ 0) : algebraMap K[X] (RatFunc K) p ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun hp ↦ hn (by rw [hp, Polynomial.coeff_zero])

private lemma isPowerSeries_inv_poly {K : Type*} [Field K] {p : K[X]} (hp0 : p.coeff 0 ≠ 0) :
    IsPowerSeries ((algebraMap K[X] (RatFunc K) p : RatFunc K) : K⸨X⸩)⁻¹ := by
  have hcoe : ((algebraMap K[X] (RatFunc K) p : RatFunc K) : K⸨X⸩) = ((p : K⟦X⟧) : K⸨X⸩) := by
    change algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) p) = _
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
      IsScalarTower.algebraMap_apply K[X] K⟦X⟧ K⸨X⸩]; rfl
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr
    (Ne.isUnit (by simpa using hp0 : PowerSeries.constantCoeff (p : K⟦X⟧) ≠ 0))
  rw [hcoe, inv_eq_of_mul_eq_one_right (a := ((p : K⟦X⟧) : K⸨X⸩))
    (b := (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⸨X⸩))
    (by rw [← hu, ← PowerSeries.coe_mul, Units.mul_inv, PowerSeries.coe_one])]
  exact isPowerSeries_coe_powerSeries _

private lemma single_one_pow_nat {K : Type*} [Field K] (n : ℕ) :
    single (1 : ℤ) (1 : K) ^ n = single (n : ℤ) 1 := by simp

private lemma single_ne_zero' {K : Type*} [Field K] (m : ℤ) {a : K} (ha : a ≠ 0) :
    single m a ≠ 0 := fun h ↦ by
  have hm := congrArg (fun f : K⸨X⸩ ↦ f.coeff m) h; simp [ha] at hm

private lemma exists_c₀_of_gamma_cubic {K : Type*} [Field K] [CharP K 3]
    {A : K} (hA : A ≠ 0) {η : K⸨X⸩} (hγPS : IsPowerSeries (gammaPart η))
    (hγeq : gammaPart η ^ 3 + HahnSeries.C A * gammaPart η = 0) :
    ∃ c₀ : K, c₀ ^ 3 + A * c₀ = 0 ∧ gammaPart η = HahnSeries.C c₀ := by
  set c₀ : K := (gammaPart η).coeff 0
  have hc₀ : c₀ ^ 3 + A * c₀ = 0 := by
    have h0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hγeq
    rw [HahnSeries.coeff_add, show (gammaPart η ^ 3).coeff 0 = c₀ ^ 3 by
        simpa [c₀] using coeff_pow_three_mul_three (gammaPart η) 0,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h0
    exact h0
  exact ⟨c₀, hc₀, detgamma_unique_of_coeff_zero_eq hA (gammaPart_mem_V0 η) hγPS hγeq
    (C_mem_V0 c₀) (isPowerSeries_C c₀) (by rw [← map_pow, ← map_mul, ← map_add, hc₀, map_zero])
    (by simp [c₀])⟩

private lemma translation_smul_shortCurve_eq {K : Type*} [Field K] [CharP K 3]
    (A B c₀ : K) (hc₀ : c₀ ^ 3 + A * c₀ = 0) :
    VariableChange.mk (1 : Kˣ) c₀ 0 0 • shortCurve A B = shortCurve A B := by
  ext <;> simp only [variableChange_def, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
    shortCurve_a₄, shortCurve_a₆, inv_one, Units.val_one, one_pow, one_mul, mul_zero,
    add_zero, sub_zero, zero_add]
  · linear_combination c₀ * CharP.cast_eq_zero K 3
  · linear_combination c₀ ^ 2 * CharP.cast_eq_zero K 3
  · linear_combination hc₀

private lemma translation_isogeny_props {K : Type*} [Field K] [CharP K 3]
    {A B c₀ : K} [(shortCurve A B).IsElliptic] (hc₀ : c₀ ^ 3 + A * c₀ = 0) :
    let E := (shortCurve A B).toAffine
    let C : VariableChange K := VariableChange.mk 1 (-c₀) 0 0
    have hC : C • shortCurve A B = shortCurve A B :=
      translation_smul_shortCurve_eq A B (-c₀) (by linear_combination -hc₀)
    let φ : TauCeti.Isogeny E E := TauCeti.Isogeny.variableChangeIsogeny C hC
    φ.degree = 1 ∧ Algebra.IsSeparable φ.fieldPullback.fieldRange E.FunctionField ∧
      φ.pullbackDifferential (Affine.invariantDifferential E) = Affine.invariantDifferential E ∧
      φ.xRatFunc = RatFunc.X + RatFunc.C c₀ ∧
      φ.fieldPullback E.genericX = E.genericX + algebraMap K E.FunctionField c₀ ∧
      φ.fieldPullback E.genericY = E.genericY := by
  intro E C hC φ
  have hω : φ.pullbackDifferential (Affine.invariantDifferential E) =
      Affine.invariantDifferential E := by
    simpa [C] using
      TauCeti.Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential
        (W₁ := E) (W₂ := E) C hC
  have hx : φ.fieldPullback E.genericX = E.genericX + algebraMap K E.FunctionField c₀ := by
    rw [Affine.genericX_def, TauCeti.Isogeny.fieldPullback_algebraMap,
      TauCeti.Isogeny.variableChangeIsogeny_pullback,
      TauCeti.Isogeny.variableChangePullback_apply, Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
      Affine.CoordinateRing.variableChangeEquiv_symm_of_X]
    simp [C, VariableChange.inv_def, ← IsScalarTower.algebraMap_apply]
  have hy : φ.fieldPullback E.genericY = E.genericY := by
    rw [Affine.genericY_def, TauCeti.Isogeny.fieldPullback_algebraMap,
      TauCeti.Isogeny.variableChangeIsogeny_pullback,
      TauCeti.Isogeny.variableChangePullback_apply, Affine.CoordinateRing.mk, AdjoinRoot.mk_X,
      Affine.CoordinateRing.variableChangeEquiv_symm_root]
    simp [C, VariableChange.inv_def]
  have hxrat : φ.xRatFunc = RatFunc.X + RatFunc.C c₀ := by
    symm; rw [TauCeti.Isogeny.eq_xRatFunc_iff, map_add, ← RatFunc.algebraMap_eq_C,
      ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) E.FunctionField,
      ← IsScalarTower.algebraMap_apply K (RatFunc K) E.FunctionField,
      ← Affine.genericX_eq_algebraMap, hx]
  exact ⟨TauCeti.Isogeny.degree_variableChangeIsogeny C hC,
    (TauCeti.Isogeny.isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul φ
      (by rw [hω, one_smul] : _ = (1 : K) • Affine.invariantDifferential E)).mpr one_ne_zero,
    hω, hxrat, hx, hy⟩

private lemma galoisField32_cubic_roots :
    ∃ i : GaloisField 3 2, i ^ 2 = -1 ∧ i ≠ 0 ∧ i ≠ -i ∧
      ∀ d : GaloisField 3 2, d ^ 3 + d = 0 ↔ d = 0 ∨ d = i ∨ d = -i := by
  have hcard : Nat.card (GaloisField 3 2) = 9 := by
    rw [GaloisField.card 3 2 (by decide)]; norm_num
  have hsplit : Polynomial.Splits (X ^ 9 - X : (GaloisField 3 2)[X]) := by
    simpa [hcard] using Polynomial.splits_X_pow_nat_card_sub_X (K := GaloisField 3 2)
  have hsplit2 : Polynomial.Splits (X ^ 2 + 1 : (GaloisField 3 2)[X]) :=
    hsplit.of_dvd (Polynomial.X_pow_sub_X_ne_zero (by decide))
      ⟨X * (X ^ 2 - 1) * (X ^ 4 + 1), by ring⟩
  obtain ⟨i, hi⟩ := hsplit2.exists_eval_eq_zero (by
    rw [← Polynomial.C_1, Polynomial.degree_X_pow_add_C (by decide : 0 < 2)]; decide)
  simp only [eval_add, eval_pow, eval_X, eval_one] at hi
  have hi2 : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left hi
  have hi0 : i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_add] at hi; exact one_ne_zero hi
  refine ⟨i, hi2, hi0, fun hneg ↦ (mul_eq_zero.mp (by linear_combination hneg :
      (2 : GaloisField 3 2) * i = 0)).elim two_ne_zero_char3 hi0, fun d ↦ ?_⟩
  rw [show d ^ 3 + d = d * (d - i) * (d + i) by linear_combination d * hi2,
    mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]; tauto

end PrivateHelpers

section Example1

/-- **Example 1** (`art_MB.tex` L586–L599): on `y^2 = x^3 + x + 1` in characteristic 3,
`\label{wond}` with `α = X` and `c = 1` uniquely forces `β = 0`. -/
theorem example1_wond_sol {K : Type*} [Field K] {β : K⸨X⸩}
    (hwond : HahnSeries.C (1 ^ 2 * 1) * single (1 : ℤ) 1 * single (1 : ℤ) 1 +
        HahnSeries.C (1 ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C 1) * β =
      HahnSeries.C 1 * single (1 : ℤ) 1 ^ 2) : β = 0 := by
  rw [wond_beta_of_alpha (A := (1 : K)) (B := 1) (c := 1) one_ne_zero hwond, wondBeta_def]
  simp only [mul_one, HahnSeries.C_one, one_mul, pow_two]; rw [sub_self, zero_div]

/-- General characteristic-3 classification for **Example 1** (`art_MB.tex` L600–L612):
`(1, 1, 1, η)` is a separable formal endomorphism with `alphaPart η = X` iff
`η = X + C c₀` for some `c₀ : K` with `c₀^3 + c₀ = 0` (repaired from `c₀^3 - c₀ = 0`). -/
theorem example1_formal_classification_char_three {K : Type*} [Field K] [CharP K 3]
    (η : K⸨X⸩) :
    (IsSeparableFormalEndomorphism (1 : K) 1 1 η ∧ alphaPart η = single (1 : ℤ) 1) ↔
      ∃ c₀ : K, c₀ ^ 3 + c₀ = 0 ∧ η = single (1 : ℤ) 1 + HahnSeries.C c₀ := by
  have hψ0 : psiSeries (1 : K) 1 1 (single (1 : ℤ) 1) 0 = 0 := by
    rw [psiSeries_def, sub_zero, div_self (single_ne_zero' 1 one_ne_zero)]
    simp only [one_pow, HahnSeries.C_one, one_mul, zero_pow three_ne_zero, mul_zero]; ring
  have hX_V1 : single (1 : ℤ) (1 : K) ∈ subspaceV1 K := single_mem_V1 (by decide) 1
  constructor
  · rintro ⟨hη, hα⟩
    have hfwd := space_part_a_forward (one_ne_zero : (1 : K) ≠ 0) hη
    have hβ : betaPart η = 0 :=
      example1_wond_sol (by simpa [hα] using separableFormalEndomorphism_wond hη)
    have hpt := hfwd.2.2.2.2.1; rw [hα, hβ] at hpt
    have hγeq : gammaPart η ^ 3 + HahnSeries.C (1 : K) * gammaPart η = 0 := by
      rw [← hψ0]
      exact (planeCubicEq2_iff_psiSeries 1 1 1 _ _ _).mp
        ((isPlaneCubicPoint_iff _ _ _ _ _ _).mp hpt).2
    obtain ⟨c₀, hc₀, hγ⟩ := exists_c₀_of_gamma_cubic one_ne_zero
      ((isPowerSeriesTriple_iff_isPowerSeries _ _ _).mp hfwd.2.2.2.1).2.2 hγeq
    exact ⟨c₀, by simpa using hc₀,
      by rw [← alphaPart_add_betaPart_add_gammaPart η, hα, hβ, hγ, add_zero]⟩
  · rintro ⟨c₀, hc₀, rfl⟩
    have hpart := eq_parts_of_add_eq hX_V1 (zero_mem _) (C_mem_V0 c₀)
      (by simp : _ = single (1 : ℤ) 1 + HahnSeries.C c₀)
    have hpt : IsPlaneCubicPoint (1 : K) 1 1 (single (1 : ℤ) 1) 0 (HahnSeries.C c₀) := by
      rw [isPlaneCubicPoint_iff]
      refine ⟨by simp [pow_two], (planeCubicEq2_iff_psiSeries 1 1 1 _ _ _).mpr ?_⟩
      rw [hψ0, ← map_pow, HahnSeries.C_one, one_mul, ← map_add, hc₀, map_zero]
    have hse := space_part_a_backward (one_ne_zero : (1 : K) ≠ 0) one_ne_zero hX_V1
      (zero_mem _) (C_mem_V0 c₀) ((isPowerSeriesTriple_iff_isPowerSeries _ _ _).mpr
        ⟨isPowerSeries_single_of_nonneg (by omega) 1, isPowerSeries_zero, isPowerSeries_C c₀⟩) hpt
    exact ⟨by simp only [add_zero] at hse; exact hse, hpart.1.symm⟩

/-- **Example 1** over `F₃ = ZMod 3` (`art_MB.tex` L600–L613): `c₀^3 + c₀ = 0` has unique
solution `c₀ = 0` in `ZMod 3`, so `η = X` is realized by `TauCeti.Isogeny.id E₁`. -/
theorem example1_formal_classification :
    let E₁ := (shortCurve (1 : ZMod 3) 1).toAffine
    (shortCurve (1 : ZMod 3) 1).IsElliptic ∧
      (∀ c₀ : ZMod 3, c₀ ^ 3 + c₀ = 0 ↔ c₀ = 0) ∧
      (∀ η : (ZMod 3)⸨X⸩,
        (IsSeparableFormalEndomorphism 1 1 1 η ∧ alphaPart η = single (1 : ℤ) 1) ↔
          η = single (1 : ℤ) 1) ∧
      (Algebra.IsSeparable (TauCeti.Isogeny.id E₁).fieldPullback.fieldRange E₁.FunctionField ∧
        (TauCeti.Isogeny.id E₁).xRatFunc = RatFunc.X ∧
        (TauCeti.Isogeny.id E₁).fieldPullback E₁.genericY = E₁.genericY ∧
        IsSeparableFormalEndomorphism (1 : ZMod 3) 1 1
          (((TauCeti.Isogeny.id E₁).xRatFunc : RatFunc (ZMod 3)) : (ZMod 3)⸨X⸩)) := by
  intro E₁
  have hF3 : ∀ c₀ : ZMod 3, c₀ ^ 3 + c₀ = 0 ↔ c₀ = 0 := by decide
  have hx : (TauCeti.Isogeny.id E₁).xRatFunc = RatFunc.X := by
    symm; rw [TauCeti.Isogeny.eq_xRatFunc_iff, TauCeti.Isogeny.id_fieldPullback, AlgHom.id_apply,
      ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply (ZMod 3)[X] (RatFunc (ZMod 3)) _,
      ← Affine.genericX_eq_algebraMap]
  refine ⟨instIsEllipticEx1, hF3, fun η ↦ ?_,
    (TauCeti.Isogeny.isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul _
      (by rw [TauCeti.Isogeny.pullbackDifferential_id, LinearMap.id_apply, one_smul] :
        _ = (1 : ZMod 3) • Affine.invariantDifferential E₁)).mpr one_ne_zero,
    hx, by rw [TauCeti.Isogeny.id_fieldPullback, AlgHom.id_apply], ?_⟩
  · rw [example1_formal_classification_char_three]
    exact ⟨fun ⟨c₀, hc₀, h⟩ ↦ by rw [h, (hF3 c₀).mp hc₀, map_zero, add_zero],
      fun hη ↦ ⟨0, by decide, by simpa using hη⟩⟩
  · rw [hx, coe_ratFunc_X]
    exact ((example1_formal_classification_char_three (single (1 : ℤ) (1 : ZMod 3))).mpr
      ⟨0, by decide, by simp⟩).1

/-- **Example 1** over `F₉ = GaloisField 3 2`: `c₀^3 + c₀ = 0` has solutions `0, ±i` (`i^2 = -1`),
each giving an actual degree-1 automorphism `(x, y) ↦ (x + c₀, y)` of `y^2 = x^3 + x + 1`. -/
theorem example1_galoisField_automorphisms :
    let E₁₉ := (shortCurve (1 : GaloisField 3 2) 1).toAffine
    (shortCurve (1 : GaloisField 3 2) 1).IsElliptic ∧
      (∃ i : GaloisField 3 2, i ^ 2 = -1 ∧ i ≠ 0 ∧ i ≠ -i ∧
        ∀ c₀ : GaloisField 3 2, c₀ ^ 3 + c₀ = 0 ↔ c₀ = 0 ∨ c₀ = i ∨ c₀ = -i) ∧
      (∀ c₀ : GaloisField 3 2, c₀ ^ 3 + c₀ = 0 →
        ∃ hC : VariableChange.mk (1 : (GaloisField 3 2)ˣ) (-c₀) 0 0 •
            shortCurve (1 : GaloisField 3 2) 1 = shortCurve (1 : GaloisField 3 2) 1,
          let φ := TauCeti.Isogeny.variableChangeIsogeny _ hC
          φ.degree = 1 ∧
            Algebra.IsSeparable φ.fieldPullback.fieldRange E₁₉.FunctionField ∧
            φ.xRatFunc = RatFunc.X + RatFunc.C c₀ ∧
            φ.fieldPullback E₁₉.genericY = E₁₉.genericY ∧
            IsSeparableFormalEndomorphism (1 : GaloisField 3 2) 1 1
              ((φ.xRatFunc : RatFunc (GaloisField 3 2)) : (GaloisField 3 2)⸨X⸩)) := by
  refine ⟨instIsEllipticEx1F9, galoisField32_cubic_roots, fun c₀ hc₀ ↦ ?_⟩
  have hc₀' : c₀ ^ 3 + 1 * c₀ = 0 := by simpa using hc₀
  obtain ⟨hdeg, hsep, _, hxrat, _, hy⟩ :=
    translation_isogeny_props (A := (1 : GaloisField 3 2)) (B := 1) hc₀'
  refine ⟨translation_smul_shortCurve_eq 1 1 (-c₀) (by linear_combination -hc₀'),
    hdeg, hsep, hxrat, hy, ?_⟩
  rw [hxrat, map_add, coe_ratFunc_X, coe_ratFunc_C]
  exact ((example1_formal_classification_char_three _).mpr ⟨c₀, hc₀, rfl⟩).1

end Example1

section Example2

/-- **Example 2** (`art_MB.tex` L617–L634): on `y^2 = x^3 - x` in characteristic 3,
`\label{wond}` with `α = X` and `c = 1` uniquely forces `β = 0`. -/
theorem example2_wond_sol {K : Type*} [Field K] {β : K⸨X⸩}
    (hwond : HahnSeries.C (1 ^ 2 * (-1 : K)) * single (1 : ℤ) 1 * single (1 : ℤ) 1 +
        HahnSeries.C (1 ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C 0) * β =
      HahnSeries.C (-1 : K) * single (1 : ℤ) 1 ^ 2) : β = 0 := by
  rw [wond_beta_of_alpha (A := (-1 : K)) (B := 0) (c := 1) one_ne_zero hwond, wondBeta_def]
  simp only [mul_one, HahnSeries.C_one, one_mul, pow_two]; rw [mul_assoc, sub_self, zero_div]

/-- **Example 2** formal endomorphisms (`art_MB.tex` L635–L647): over `ZMod 3`, `η = X + C c₀`
exhausts all separable formal endomorphisms on `y^2 = x^3 - x` with `alphaPart η = X, c = 1`. -/
theorem example2_formal_endomorphisms :
    (∀ c₀ : ZMod 3,
      let η : (ZMod 3)⸨X⸩ := single (1 : ℤ) 1 + HahnSeries.C c₀
      IsSeparableFormalEndomorphism (-1 : ZMod 3) 0 1 η ∧
        alphaPart η = single (1 : ℤ) 1 ∧ betaPart η = 0 ∧ gammaPart η = HahnSeries.C c₀) ∧
    (∀ η : (ZMod 3)⸨X⸩,
      (IsSeparableFormalEndomorphism (-1 : ZMod 3) 0 1 η ∧ alphaPart η = single (1 : ℤ) 1) ↔
        ∃ c₀ : ZMod 3, η = single (1 : ℤ) 1 + HahnSeries.C c₀) := by
  have hX_V1 : single (1 : ℤ) (1 : ZMod 3) ∈ subspaceV1 (ZMod 3) := single_mem_V1 (by decide) 1
  have hψ0 : psiSeries (-1 : ZMod 3) 0 1 (single (1 : ℤ) 1) 0 = 0 := by
    rw [psiSeries_def, sub_zero, div_self (single_ne_zero' 1 one_ne_zero)]
    simp only [one_pow, HahnSeries.C_one, one_mul, zero_pow three_ne_zero, mul_zero, map_zero]
    ring
  have hfor : ∀ c₀ : ZMod 3,
      let η : (ZMod 3)⸨X⸩ := single (1 : ℤ) 1 + HahnSeries.C c₀
      IsSeparableFormalEndomorphism (-1 : ZMod 3) 0 1 η ∧
        alphaPart η = single (1 : ℤ) 1 ∧ betaPart η = 0 ∧ gammaPart η = HahnSeries.C c₀ := by
    intro c₀ η
    have hpart := eq_parts_of_add_eq hX_V1 (zero_mem _) (C_mem_V0 c₀) (by simp [η] : _ = η)
    have hpt : IsPlaneCubicPoint (-1 : ZMod 3) 0 1 (single (1 : ℤ) 1) 0 (HahnSeries.C c₀) := by
      rw [isPlaneCubicPoint_iff]
      refine ⟨by simp [pow_two], (planeCubicEq2_iff_psiSeries (-1) 0 1 _ _ _).mpr ?_⟩
      rw [hψ0, ← map_pow, ← map_mul, ← map_add, zmod3_cubic_sub_self c₀, map_zero]
    have hse := space_part_b_backward (A := (-1 : ZMod 3)) (c := 1) (by decide) one_ne_zero
      hX_V1 (zero_mem _) (C_mem_V0 c₀) (isPowerSeries_single_of_nonneg (by omega) 1)
      isInPoleOneSubmodule_zero (isPowerSeries_C c₀) hpt
    exact ⟨by simp only [add_zero] at hse; exact hse,
      hpart.1.symm, hpart.2.1.symm, hpart.2.2.symm⟩
  refine ⟨hfor, fun η ↦ ⟨?_, fun ⟨c₀, h⟩ ↦ h ▸ ⟨(hfor c₀).1, (hfor c₀).2.1⟩⟩⟩
  rintro ⟨hη, hα⟩
  have hfwd := space_part_b_forward hη
  have hβ : betaPart η = 0 :=
    example2_wond_sol (by simpa [hα] using separableFormalEndomorphism_wond hη)
  have hpt := hfwd.2.2.2.2.2.2.1; rw [hα, hβ] at hpt
  have hγeq : gammaPart η ^ 3 + HahnSeries.C (-1 : ZMod 3) * gammaPart η = 0 := by
    rw [← hψ0]
    exact (planeCubicEq2_iff_psiSeries (-1) 0 1 _ _ _).mp
      ((isPlaneCubicPoint_iff _ _ _ _ _ _).mp hpt).2
  obtain ⟨c₀, _, hγ⟩ := exists_c₀_of_gamma_cubic (by decide) hfwd.2.2.2.2.2.1 hγeq
  exact ⟨c₀, by rw [← alphaPart_add_betaPart_add_gammaPart η, hα, hβ, hγ, add_zero]⟩

/-- **Example 2** actual isogenies (`art_MB.tex` L645–L648): for every `c₀ : ZMod 3`,
`(x, y) ↦ (x + c₀, y)` gives a degree-1 separable endomorphism of `E₂ : y^2 = x^3 - x`. -/
theorem example2_actual_isogenies :
    let E₂ := (shortCurve (-1 : ZMod 3) 0).toAffine
    (shortCurve (-1 : ZMod 3) 0).IsElliptic ∧
      (∀ c₀ : ZMod 3,
        VariableChange.mk (1 : (ZMod 3)ˣ) c₀ 0 0 • shortCurve (-1 : ZMod 3) 0 =
          shortCurve (-1 : ZMod 3) 0 ∧
        ∃ hC : VariableChange.mk (1 : (ZMod 3)ˣ) (-c₀) 0 0 • shortCurve (-1 : ZMod 3) 0 =
            shortCurve (-1 : ZMod 3) 0,
          let φ := TauCeti.Isogeny.variableChangeIsogeny _ hC
          φ.degree = 1 ∧
            Algebra.IsSeparable φ.fieldPullback.fieldRange E₂.FunctionField ∧
            φ.pullbackDifferential (Affine.invariantDifferential E₂) =
              Affine.invariantDifferential E₂ ∧
            φ.xRatFunc = RatFunc.X + RatFunc.C c₀ ∧
            φ.fieldPullback E₂.genericY = E₂.genericY) := by
  refine ⟨instIsEllipticEx2, fun c₀ ↦ ?_⟩
  have hc₀ := zmod3_cubic_sub_self c₀
  obtain ⟨hdeg, hsep, hω, hxrat, _, hy⟩ :=
    translation_isogeny_props (A := (-1 : ZMod 3)) (B := 0) hc₀
  exact ⟨translation_smul_shortCurve_eq (-1) 0 c₀ hc₀,
    translation_smul_shortCurve_eq (-1) 0 (-c₀) (by linear_combination -hc₀),
    hdeg, hsep, hω, hxrat, hy⟩

end Example2

section Example3

/-- **Example 3** (`art_MB.tex` L656–L665): on `y^2 = x^3 - x` in characteristic 3,
`\label{wond}` with `β = -1/X` and `c = 1` uniquely forces `α = 0`. -/
theorem example3_wond_sol {K : Type*} [Field K] {α : K⸨X⸩}
    (hwond : HahnSeries.C (1 ^ 2 * (-1 : K)) * single (1 : ℤ) 1 * α +
        HahnSeries.C (1 ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C 0) *
          single (-1 : ℤ) (-1) =
      HahnSeries.C (-1 : K) * single (1 : ℤ) 1 ^ 2) : α = 0 := by
  rw [wond_alpha_of_beta (A := (-1 : K)) (B := 0) (c := 1)
    (neg_ne_zero.mpr one_ne_zero) one_ne_zero hwond, wondAlpha_def]
  have hnum : (HahnSeries.C (-1 : K) * single (1 : ℤ) 1 ^ 2 -
      (single (1 : ℤ) 1 ^ 3 + HahnSeries.C 0) * single (-1 : ℤ) (-1) : K⸨X⸩) = 0 := by
    simp only [HahnSeries.C_apply, map_zero, add_zero, pow_two, pow_three, single_mul_single,
      zero_add, one_mul, mul_one]
    rw [show (1 : ℤ) + 1 = 2 from rfl, show (1 : ℤ) + 2 + -1 = 2 from rfl, sub_self]
  simp only [one_pow, HahnSeries.C_one, one_mul, hnum, zero_div]

/-- **Example 3** formal endomorphisms (`art_MB.tex` L666–L675): over `ZMod 3`, `η = -1/X + C c₀`
exhausts all separable formal endomorphisms on `y^2 = x^3 - x` with `betaPart η = -1/X, c = 1`. -/
theorem example3_formal_endomorphisms :
    (∀ c₀ : ZMod 3,
      let η : (ZMod 3)⸨X⸩ := single (-1 : ℤ) (-1) + HahnSeries.C c₀
      IsSeparableFormalEndomorphism (-1 : ZMod 3) 0 1 η ∧
        alphaPart η = 0 ∧ betaPart η = single (-1 : ℤ) (-1) ∧ gammaPart η = HahnSeries.C c₀) ∧
    (∀ η : (ZMod 3)⸨X⸩,
      (IsSeparableFormalEndomorphism (-1 : ZMod 3) 0 1 η ∧
          betaPart η = single (-1 : ℤ) (-1)) ↔
        ∃ c₀ : ZMod 3, η = single (-1 : ℤ) (-1) + HahnSeries.C c₀) := by
  have hβ_V2 : single (-1 : ℤ) (-1 : ZMod 3) ∈ subspaceV2 (ZMod 3) :=
    single_mem_V2 (by decide) (-1)
  have hψ0 : psiSeries (-1 : ZMod 3) 0 1 0 (single (-1 : ℤ) (-1)) = 0 := by
    rw [psiSeries_def, zero_sub, zero_pow three_ne_zero, mul_zero, sub_zero, sub_zero, map_zero,
      sub_zero, one_pow, HahnSeries.C_one, one_mul, add_zero,
      div_single_one_eq_single_neg_one_mul]
    have hq : single (-1 : ℤ) (1 : ZMod 3) * (-single (-1 : ℤ) (-1 : ZMod 3)) =
        single (-2 : ℤ) 1 := by
      rw [mul_neg, single_mul_single, one_mul, ← HahnSeries.single_neg]; norm_num
    have h1 : (single (1 : ℤ) (1 : ZMod 3) ^ 3 +
          HahnSeries.C (-1 : ZMod 3) * single (1 : ℤ) 1) *
        single (-2 : ℤ) 1 ^ 2 = single (-1 : ℤ) 1 + single (-3 : ℤ) (-1) := by
      simp only [HahnSeries.C_apply, add_mul, pow_two, pow_three, single_mul_single]; norm_num
    have h2 : single (-1 : ℤ) (-1 : ZMod 3) ^ 3 = single (-3 : ℤ) (-1) := by
      simp only [pow_three, single_mul_single]; norm_num
    have h3 : HahnSeries.C (-1 : ZMod 3) * single (-1 : ℤ) (-1) = single (-1 : ℤ) 1 := by
      simp only [HahnSeries.C_apply, single_mul_single, zero_add]; norm_num
    rw [hq, h1, h2, h3]; abel
  have hfor : ∀ c₀ : ZMod 3,
      let η : (ZMod 3)⸨X⸩ := single (-1 : ℤ) (-1) + HahnSeries.C c₀
      IsSeparableFormalEndomorphism (-1 : ZMod 3) 0 1 η ∧
        alphaPart η = 0 ∧ betaPart η = single (-1 : ℤ) (-1) ∧ gammaPart η = HahnSeries.C c₀ := by
    intro c₀ η
    have hpart := eq_parts_of_add_eq (zero_mem _) hβ_V2 (C_mem_V0 c₀) (by simp [η] : _ = η)
    have hpt : IsPlaneCubicPoint (-1 : ZMod 3) 0 1 0 (single (-1 : ℤ) (-1))
        (HahnSeries.C c₀) := by
      rw [isPlaneCubicPoint_iff]
      refine ⟨?_, (planeCubicEq2_iff_psiSeries (-1) 0 1 _ _ _).mpr ?_⟩
      · simp only [mul_zero, zero_add, map_zero, add_zero, pow_two, pow_three,
          one_mul, HahnSeries.C_apply, single_mul_single]; norm_num
      · rw [hψ0, ← map_pow, ← map_mul, ← map_add, zmod3_cubic_sub_self c₀, map_zero]
    have hse := space_part_b_backward (A := (-1 : ZMod 3)) (c := 1) (by decide) one_ne_zero
      (zero_mem _) hβ_V2 (C_mem_V0 c₀) isPowerSeries_zero
      (isInPoleOneSubmodule_single_neg_one (-1)) (isPowerSeries_C c₀) hpt
    exact ⟨by simp only [zero_add] at hse; exact hse,
      hpart.1.symm, hpart.2.1.symm, hpart.2.2.symm⟩
  refine ⟨hfor, fun η ↦ ⟨?_, fun ⟨c₀, h⟩ ↦ h ▸ ⟨(hfor c₀).1, (hfor c₀).2.2.1⟩⟩⟩
  rintro ⟨hη, hβ⟩
  have hfwd := space_part_b_forward hη
  have hα : alphaPart η = 0 :=
    example3_wond_sol (by simpa [hβ] using separableFormalEndomorphism_wond hη)
  have hpt := hfwd.2.2.2.2.2.2.1; rw [hα, hβ] at hpt
  have hγeq : gammaPart η ^ 3 + HahnSeries.C (-1 : ZMod 3) * gammaPart η = 0 := by
    rw [← hψ0]
    exact (planeCubicEq2_iff_psiSeries (-1) 0 1 _ _ _).mp
      ((isPlaneCubicPoint_iff _ _ _ _ _ _).mp hpt).2
  obtain ⟨c₀, _, hγ⟩ := exists_c₀_of_gamma_cubic (by decide) hfwd.2.2.2.2.2.1 hγeq
  exact ⟨c₀, by rw [← alphaPart_add_betaPart_add_gammaPart η, hα, hβ, hγ, zero_add]⟩

/-- **Example 3** rational morphism identity (`art_MB.tex` L675–L677): for every `c₀ : ZMod 3`,
`η(x) = -1/x + c₀` satisfies `η'(x) = 1/x^2` and `η^3 - η = (x^3 - x) (η')^2` in `RatFunc`. -/
theorem example3_rational_morphism (c₀ : ZMod 3) :
    let r : RatFunc (ZMod 3) := -1 / RatFunc.X + RatFunc.C c₀
    RatFunc.deriv r = 1 / RatFunc.X ^ 2 ∧
      r ^ 3 - r = (RatFunc.X ^ 3 - RatFunc.X) * (RatFunc.deriv r) ^ 2 ∧
      (r : (ZMod 3)⸨X⸩) = single (-1 : ℤ) (-1) + HahnSeries.C c₀ := by
  intro r
  have hder : RatFunc.deriv r = 1 / RatFunc.X ^ 2 := by
    simp [r, RatFunc.deriv_add, RatFunc.deriv_C, RatFunc.deriv_div', RatFunc.deriv_neg]
  have heq : r ^ 3 - r = (RatFunc.X ^ 3 - RatFunc.X) * (RatFunc.deriv r) ^ 2 := by
    rw [hder]; dsimp [r]
    have hcube : (-1 / RatFunc.X + RatFunc.C c₀) ^ 3 =
        (-1 / RatFunc.X) ^ 3 + RatFunc.C (c₀ ^ 3) := by
      rw [map_pow]
      linear_combination ((-1 / RatFunc.X) ^ 2 * RatFunc.C c₀ +
        (-1 / RatFunc.X) * RatFunc.C c₀ ^ 2) * three_ratFunc_eq_zero (K := ZMod 3)
    rw [hcube, congrArg RatFunc.C (by linear_combination zmod3_cubic_sub_self c₀ : c₀ ^ 3 = c₀)]
    field_simp [RatFunc.X_ne_zero]; ring
  have hcoe : (r : (ZMod 3)⸨X⸩) = single (-1 : ℤ) (-1) + HahnSeries.C c₀ := by
    change algebraMap (RatFunc (ZMod 3)) (ZMod 3)⸨X⸩ r = _; dsimp [r]
    rw [map_add, map_div₀, map_neg, map_one, coe_ratFunc_C, algebraMap_ratFunc_eq_coe,
      coe_ratFunc_X, neg_div, show -(1 / single (1 : ℤ) (1 : ZMod 3)) = single (-1 : ℤ) (-1) by
        rw [one_div, show (single (1 : ℤ) (1 : ZMod 3))⁻¹ = single (-1) 1 from
          inv_eq_of_mul_eq_one_right (by simp), ← single_neg]]
  exact ⟨hder, heq, hcoe⟩

end Example3

section Example4

/-- `β(x) = x^2 / (x^9 + x^3 - 1)` in **Example 4** (`art_MB.tex` L683). -/
noncomputable def example4Beta {K : Type*} [Field K] : RatFunc K :=
  RatFunc.X ^ 2 / (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1)

/-- `α(x) = x^{10} / (x^9 + x^3 - 1)` in **Example 4** (`art_MB.tex` L691). -/
noncomputable def example4Alpha {K : Type*} [Field K] : RatFunc K :=
  RatFunc.X ^ 10 / (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1)

/-- `γ(x) = (x^6 + x^3 + 1) / (x^9 + x^3 + 2)` in **Example 4** (`art_MB.tex` L697). -/
noncomputable def example4Gamma {K : Type*} [Field K] : RatFunc K :=
  (RatFunc.X ^ 6 + RatFunc.X ^ 3 + 1) / (RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2)

/-- `η(x) = (x^4 + x^2 + 2x + 1) / (x^3 + x + 2)` in **Example 4** (`art_MB.tex` L697). -/
noncomputable def example4Eta {K : Type*} [Field K] : RatFunc K :=
  (RatFunc.X ^ 4 + RatFunc.X ^ 2 + 2 * RatFunc.X + 1) / (RatFunc.X ^ 3 + RatFunc.X + 2)

theorem example4Beta_def {K : Type*} [Field K] :
    (example4Beta : RatFunc K) = RatFunc.X ^ 2 / (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1) := by rfl

theorem example4Alpha_def {K : Type*} [Field K] :
    (example4Alpha : RatFunc K) = RatFunc.X ^ 10 / (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1) := by rfl

theorem example4Gamma_def {K : Type*} [Field K] : (example4Gamma : RatFunc K) =
    (RatFunc.X ^ 6 + RatFunc.X ^ 3 + 1) / (RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2) := by rfl

theorem example4Eta_def {K : Type*} [Field K] : (example4Eta : RatFunc K) =
    (RatFunc.X ^ 4 + RatFunc.X ^ 2 + 2 * RatFunc.X + 1) /
      (RatFunc.X ^ 3 + RatFunc.X + 2) := by rfl

private lemma ex4_eta_num_coe {K : Type*} [Field K] :
    (RatFunc.X ^ 4 + RatFunc.X ^ 2 + 2 * RatFunc.X + 1 : RatFunc K) =
      algebraMap K[X] (RatFunc K) (X ^ 4 + X ^ 2 + 2 * X + 1) := by simp [map_ofNat]

private lemma ex4_eta_den_coe {K : Type*} [Field K] :
    (RatFunc.X ^ 3 + RatFunc.X + 2 : RatFunc K) =
      algebraMap K[X] (RatFunc K) (X ^ 3 + X + 2) := by simp [map_ofNat]

private lemma ex4_denom_ne_zero {K : Type*} [Field K] :
    (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1 : RatFunc K) ≠ 0 := by
  rw [show (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1 : RatFunc K) =
      algebraMap K[X] (RatFunc K) (X ^ 9 + X ^ 3 - 1) by simp]
  exact ratFunc_coe_ne_zero_of_coeff (n := 0) (by simp)

private lemma ex4_denom2_eq {K : Type*} [Field K] [CharP K 3] :
    (RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) = RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1 := by
  linear_combination three_ratFunc_eq_zero (K := K)

private lemma ex4_eta_denom_ne_zero {K : Type*} [Field K] [CharP K 3] :
    (RatFunc.X ^ 3 + RatFunc.X + 2 : RatFunc K) ≠ 0 := by
  rw [ex4_eta_den_coe]
  exact ratFunc_coe_ne_zero_of_coeff (n := 0) (by simpa using two_ne_zero_char3 (K := K))

private lemma ex4_eta_denom_cube {K : Type*} [Field K] [CharP K 3] :
    (RatFunc.X ^ 3 + RatFunc.X + 2 : RatFunc K) ^ 3 = RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 := by
  linear_combination (RatFunc.X ^ 7 + RatFunc.X ^ 5 + 2 * (RatFunc.X ^ 3 + RatFunc.X) ^ 2 +
    4 * (RatFunc.X ^ 3 + RatFunc.X) + 2) * three_ratFunc_eq_zero (K := K)

private lemma ex4_denom_laurent_eq {K : Type*} [Field K] :
    ((RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩) =
      single (9 : ℤ) 1 + single (3 : ℤ) 1 + HahnSeries.C 2 := by
  change algebraMap (RatFunc K) K⸨X⸩ _ = _
  rw [map_add, map_add, map_pow, map_pow, algebraMap_ratFunc_eq_coe, coe_ratFunc_X,
    single_one_pow_nat 9, single_one_pow_nat 3, coe_ratFunc_two]; rfl

private lemma ex4_gamma_num_laurent_eq {K : Type*} [Field K] :
    ((RatFunc.X ^ 6 + RatFunc.X ^ 3 + 1 : RatFunc K) : K⸨X⸩) =
      single (6 : ℤ) 1 + single (3 : ℤ) 1 + 1 := by
  change algebraMap (RatFunc K) K⸨X⸩ _ = _
  rw [map_add, map_add, map_pow, map_pow, map_one, algebraMap_ratFunc_eq_coe, coe_ratFunc_X,
    single_one_pow_nat 6, single_one_pow_nat 3]; rfl

private lemma ex4_denom_laurent_isPowerSeries {K : Type*} [Field K] [CharP K 3] :
    IsPowerSeries ((RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩)⁻¹ := by
  rw [show (RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) =
      algebraMap K[X] (RatFunc K) (X ^ 9 + X ^ 3 + 2) by simp [map_ofNat]]
  exact isPowerSeries_inv_poly (p := (X ^ 9 + X ^ 3 + 2 : K[X]))
    (by simpa using two_ne_zero_char3 (K := K))

private lemma ex4_denom_laurent_mem_V0 {K : Type*} [Field K] [CharP K 3] :
    ((RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩) ∈ subspaceV0 K := by
  rw [ex4_denom_laurent_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (single_mem_V0 (by decide) 1)
    (single_mem_V0 (by decide) 1)) (C_mem_V0 2)

private lemma ex4_X_pow_div_denom {K : Type*} [Field K] [CharP K 3] (n : ℕ) :
    ((RatFunc.X ^ n / (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1) : RatFunc K) : K⸨X⸩) =
      single (n : ℤ) 1 * ((RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩)⁻¹ := by
  rw [← ex4_denom2_eq]; change algebraMap (RatFunc K) K⸨X⸩ _ = _
  rw [map_div₀, map_pow, algebraMap_ratFunc_eq_coe, coe_ratFunc_X, single_one_pow_nat,
    div_eq_mul_inv]

private lemma ex4_X_pow_div_denom_PS {K : Type*} [Field K] [CharP K 3] (n : ℕ) :
    IsPowerSeries
      ((RatFunc.X ^ n / (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1) : RatFunc K) : K⸨X⸩) := by
  rw [ex4_X_pow_div_denom]
  exact isPowerSeries_mul (isPowerSeries_single_of_nonneg (by omega) 1)
    ex4_denom_laurent_isPowerSeries

/-- **Example 4** Lemma `\label{wond}` (`art_MB.tex` L683–L691): over `[Field K] [CharP K 3]`,
`example4Alpha ∈ V₁ ∩ K[[X]]`, `example4Beta ∈ V₂ ∩ K[[X]]`, satisfying `\label{wond}` (`c=1`). -/
theorem example4_wond {K : Type*} [Field K] [CharP K 3] :
    (example4Alpha (K := K) : K⸨X⸩) ∈ subspaceV1 K ∧
      (example4Beta (K := K) : K⸨X⸩) ∈ subspaceV2 K ∧
      IsPowerSeries (example4Alpha (K := K) : K⸨X⸩) ∧
      IsPowerSeries (example4Beta (K := K) : K⸨X⸩) ∧
      (HahnSeries.C (1 ^ 2 * 1) * single (1 : ℤ) 1 * (example4Alpha (K := K) : K⸨X⸩) +
          HahnSeries.C (1 ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C 2) *
            (example4Beta (K := K) : K⸨X⸩) =
        HahnSeries.C 1 * single (1 : ℤ) 1 ^ 2) ∧
      (example4Alpha (K := K) : K⸨X⸩) = wondAlpha 1 2 1 (example4Beta (K := K) : K⸨X⸩) ∧
      (example4Beta (K := K) : K⸨X⸩) = wondBeta 1 2 1 (example4Alpha (K := K) : K⸨X⸩) := by
  have hwrat : RatFunc.X * example4Alpha + (RatFunc.X ^ 3 + 2) * example4Beta =
      (RatFunc.X ^ 2 : RatFunc K) := by
    rw [example4Alpha_def, example4Beta_def, mul_div_assoc', mul_div_assoc', ← add_div,
      div_eq_iff ex4_denom_ne_zero]
    linear_combination RatFunc.X ^ 2 * three_ratFunc_eq_zero (K := K)
  have hwond : HahnSeries.C (1 ^ 2 * 1) * single (1 : ℤ) 1 * (example4Alpha (K := K) : K⸨X⸩) +
      HahnSeries.C (1 ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C 2) *
        (example4Beta (K := K) : K⸨X⸩) = HahnSeries.C 1 * single (1 : ℤ) 1 ^ 2 := by
    have hcomp := congrArg (algebraMap (RatFunc K) K⸨X⸩) hwrat
    rw [map_add, map_mul, map_mul, map_add, map_pow, map_pow, algebraMap_ratFunc_eq_coe,
      algebraMap_ratFunc_eq_coe, algebraMap_ratFunc_eq_coe, coe_ratFunc_X,
      coe_ratFunc_two] at hcomp
    simpa [HahnSeries.C_one] using hcomp
  refine ⟨?_, ?_, ?_, ?_, hwond, wond_alpha_of_beta one_ne_zero one_ne_zero hwond,
    wond_beta_of_alpha one_ne_zero hwond⟩
  · rw [example4Alpha_def, ex4_X_pow_div_denom 10]
    exact single_mul_mem_V1_of_mem_V0 (by decide) 1 (inv_mem_V0 ex4_denom_laurent_mem_V0)
  · rw [example4Beta_def, ex4_X_pow_div_denom 2]
    exact single_mul_mem_V2_of_mem_V0 (by decide) 1 (inv_mem_V0 ex4_denom_laurent_mem_V0)
  · rw [example4Alpha_def]; exact ex4_X_pow_div_denom_PS 10
  · rw [example4Beta_def]; exact ex4_X_pow_div_denom_PS 2

/-- **Example 4** `γ` and `η = α + β + γ` (`art_MB.tex` L692–L697): `example4Gamma ∈ V₀ ∩ K[[X]]`,
`γ(0) = 2` (repaired compatibility `2^3 + 2 = 1`), and `α + β + γ = example4Eta`. -/
theorem example4_gamma_and_eta_sum {K : Type*} [Field K] [CharP K 3] :
    (example4Gamma (K := K) : K⸨X⸩) ∈ subspaceV0 K ∧
      IsPowerSeries (example4Gamma (K := K) : K⸨X⸩) ∧
      (example4Gamma (K := K) : K⸨X⸩).coeff 0 = 2 ∧
      ((2 : K) ^ 3 + 1 * 2 =
        1 ^ 2 * 2 * ((example4Alpha (K := K) : K⸨X⸩).coeff 1) ^ 2 - 2) ∧
      example4Alpha + example4Beta + example4Gamma = (example4Eta : RatFunc K) ∧
      (example4Alpha (K := K) : K⸨X⸩) + (example4Beta (K := K) : K⸨X⸩) +
        (example4Gamma (K := K) : K⸨X⸩) = (example4Eta (K := K) : K⸨X⸩) := by
  have hγ_eq : (example4Gamma (K := K) : K⸨X⸩) =
      ((RatFunc.X ^ 6 + RatFunc.X ^ 3 + 1 : RatFunc K) : K⸨X⸩) *
        ((RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩)⁻¹ := by
    rw [example4Gamma_def]; change algebraMap (RatFunc K) K⸨X⸩ _ = _
    rw [map_div₀, div_eq_mul_inv]
  have h63 : IsPowerSeries (single (6 : ℤ) (1 : K) + single (3 : ℤ) 1) :=
    isPowerSeries_add (isPowerSeries_single_of_nonneg (by omega) 1)
      (isPowerSeries_single_of_nonneg (by omega) 1)
  have hγPS : IsPowerSeries (example4Gamma (K := K) : K⸨X⸩) := by
    rw [hγ_eq, ex4_gamma_num_laurent_eq]
    exact isPowerSeries_mul (isPowerSeries_add h63 isPowerSeries_one)
      ex4_denom_laurent_isPowerSeries
  have hγ0 : (example4Gamma (K := K) : K⸨X⸩).coeff 0 = 2 := by
    have hDrat : (RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) ≠ 0 := by
      rw [ex4_denom2_eq]; exact ex4_denom_ne_zero
    have hsub : (example4Gamma (K := K) : RatFunc K) - 2 = RatFunc.X ^ 3 *
        ((RatFunc.X ^ 6 + RatFunc.X ^ 3 + 2) / (RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2)) := by
      rw [example4Gamma_def, mul_div_assoc', eq_div_iff hDrat, sub_mul, div_mul_cancel₀ _ hDrat]
      linear_combination -(RatFunc.X ^ 9 + RatFunc.X ^ 3 + 1) * three_ratFunc_eq_zero (K := K)
    have hgPS : IsPowerSeries (((RatFunc.X ^ 6 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩) *
        ((RatFunc.X ^ 9 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩)⁻¹) := by
      have h1 : ((RatFunc.X ^ 6 + RatFunc.X ^ 3 + 2 : RatFunc K) : K⸨X⸩) =
          single (6 : ℤ) 1 + single (3 : ℤ) 1 + 2 := by
        rw [show (RatFunc.X ^ 6 + RatFunc.X ^ 3 + 2 : RatFunc K) =
          (RatFunc.X ^ 6 + RatFunc.X ^ 3 + 1) + 1 by ring]
        change algebraMap (RatFunc K) K⸨X⸩ (_ + 1) = _
        rw [map_add, map_one, algebraMap_ratFunc_eq_coe, ex4_gamma_num_laurent_eq]; ring
      rw [h1]
      exact isPowerSeries_mul (isPowerSeries_add h63 (by
        rw [← one_add_one_eq_two]; exact isPowerSeries_add isPowerSeries_one isPowerSeries_one))
        ex4_denom_laurent_isPowerSeries
    have hL := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) (congrArg (algebraMap (RatFunc K) K⸨X⸩) hsub)
    rw [map_sub, map_mul, map_div₀, map_pow, algebraMap_ratFunc_eq_coe, algebraMap_ratFunc_eq_coe,
      coe_ratFunc_X, single_one_pow_nat 3, coe_ratFunc_two, div_eq_mul_inv, HahnSeries.coeff_sub,
      HahnSeries.C_apply, coeff_single_same, coeff_single_mul, one_mul,
      (isPowerSeries_iff _).mp hgPS _ (by omega), sub_eq_zero] at hL
    exact hL
  have hα1 : (example4Alpha (K := K) : K⸨X⸩).coeff 1 = 0 := by
    rw [example4Alpha_def, ex4_X_pow_div_denom 10, coeff_single_mul, one_mul]
    exact (isPowerSeries_iff _).mp ex4_denom_laurent_isPowerSeries _ (by omega)
  have hsum : example4Alpha + example4Beta + example4Gamma = (example4Eta : RatFunc K) := by
    rw [example4Alpha_def, example4Beta_def, example4Gamma_def, example4Eta_def,
      ← ex4_denom2_eq, ← ex4_eta_denom_cube]
    have hd := ex4_eta_denom_ne_zero (K := K)
    rw [← add_div, ← add_div, div_eq_div_iff (pow_ne_zero 3 hd) hd]
    linear_combination -(RatFunc.X ^ 11 + 2 * RatFunc.X ^ 10 + 2 * RatFunc.X ^ 9 +
      8 * RatFunc.X ^ 8 + 10 * RatFunc.X ^ 7 + 9 * RatFunc.X ^ 6 + 17 * RatFunc.X ^ 5 +
      17 * RatFunc.X ^ 4 + 11 * RatFunc.X ^ 3 + 12 * RatFunc.X ^ 2 + 9 * RatFunc.X + 2) *
      three_ratFunc_eq_zero (K := K)
  refine ⟨?_, hγPS, hγ0, by rw [hα1]; linear_combination 4 * CharP.cast_eq_zero K 3, hsum,
    by simpa [map_add] using congrArg (algebraMap (RatFunc K) K⸨X⸩) hsum⟩
  rw [hγ_eq, ex4_gamma_num_laurent_eq]
  exact mul_mem_V0_of_mem_V0 (Submodule.add_mem _ (Submodule.add_mem _
    (single_mem_V0 (by decide) 1) (single_mem_V0 (by decide) 1))
    (by simpa using C_mem_V0 (1 : K))) (inv_mem_V0 ex4_denom_laurent_mem_V0)

/-- Repaired compatibility solutions `c₀^3 + c₀ = 1` for **Example 4** (`art_MB.tex` L692):
uniquely `c₀ = 2` in `F₃ = ZMod 3`, and `c₀ ∈ {2, 2 + i, 2 - i}` (`i^2 = -1`) in `F₉`. -/
theorem example4_compat_solutions :
    (∀ c₀ : ZMod 3, c₀ ^ 3 + c₀ = 1 ↔ c₀ = 2) ∧
    (∃ i : GaloisField 3 2, i ^ 2 = -1 ∧ i ≠ 0 ∧ i ≠ -i ∧
       ∀ c₀ : GaloisField 3 2, c₀ ^ 3 + c₀ = 1 ↔ c₀ = 2 ∨ c₀ = 2 + i ∨ c₀ = 2 - i) := by
  obtain ⟨i, hi2, hi0, hineg, hroots⟩ := galoisField32_cubic_roots
  refine ⟨by decide, i, hi2, hi0, hineg, fun c₀ ↦ ?_⟩
  have hshift : c₀ ^ 3 + c₀ - 1 = (c₀ - 2) ^ 3 + (c₀ - 2) := by
    linear_combination (2 * c₀ ^ 2 - 4 * c₀ + 3) * CharP.cast_eq_zero (GaloisField 3 2) 3
  rw [← sub_eq_zero, hshift, hroots (c₀ - 2)]
  constructor <;> rintro (h | h | h) <;>
    first | exact Or.inl (by linear_combination h)
          | exact Or.inr (Or.inl (by linear_combination h))
          | exact Or.inr (Or.inr (by linear_combination h))

/-- **Example 4** derivative (`art_MB.tex` L698): over any `[Field K] [CharP K 3]`,
`η'(x) = (x^6 + 2x^4 + x^3 + x^2 + x) / (x^6 + 2x^4 + x^3 + x^2 + x + 1)`. -/
theorem example4_deriv {K : Type*} [Field K] [CharP K 3] :
    RatFunc.deriv (example4Eta (K := K)) =
      (RatFunc.X ^ 6 + 2 * RatFunc.X ^ 4 + RatFunc.X ^ 3 + RatFunc.X ^ 2 + RatFunc.X) /
        (RatFunc.X ^ 6 + 2 * RatFunc.X ^ 4 + RatFunc.X ^ 3 + RatFunc.X ^ 2 +
          RatFunc.X + 1) := by
  rw [example4Eta_def, ex4_eta_num_coe, ex4_eta_den_coe, RatFunc.deriv_div]
  set p : K[X] := X ^ 4 + X ^ 2 + 2 * X + 1
  set q : K[X] := X ^ 3 + X + 2
  have hp' : p.derivative = 4 * X ^ 3 + 2 * X + 2 := by
    simp only [p, derivative_add, derivative_mul, derivative_X_pow, derivative_X,
      derivative_one, derivative_ofNat, Nat.cast_ofNat, map_ofNat]; ring
  have hq' : q.derivative = 3 * X ^ 2 + 1 := by
    simp only [q, derivative_add, derivative_X_pow, derivative_X, derivative_ofNat,
      Nat.cast_ofNat, map_ofNat]; ring
  rw [show p.derivative * q - p * q.derivative = X ^ 6 + 2 * X ^ 4 + X ^ 3 + X ^ 2 + X by
        rw [hp', hq']; linear_combination (X ^ 3 - X ^ 2 + X + 1) * three_poly_eq_zero (K := K),
    show q ^ 2 = X ^ 6 + 2 * X ^ 4 + X ^ 3 + X ^ 2 + X + 1 by
      linear_combination (X ^ 3 + X + 1) * three_poly_eq_zero (K := K)]
  simp [map_ofNat]

private lemma example4_formal_endomorphism_general {K : Type*} [Field K] [CharP K 3] :
    IsSeparableFormalEndomorphism (1 : K) 2 1 (example4Eta (K := K) : K⸨X⸩) ∧
      IsSeparableFormalEndomorphism (1 : K) 2 (-1) (example4Eta (K := K) : K⸨X⸩) := by
  obtain ⟨_, _, hαPS, hβPS, _, _, _⟩ := example4_wond (K := K)
  obtain ⟨_, hγPS, _, _, _, hsum⟩ := example4_gamma_and_eta_sum (K := K)
  have hQne : (RatFunc.X ^ 3 + RatFunc.X + 2 : RatFunc K) ≠ 0 := ex4_eta_denom_ne_zero
  have hden_eq : (RatFunc.X ^ 6 + 2 * RatFunc.X ^ 4 + RatFunc.X ^ 3 + RatFunc.X ^ 2 +
      RatFunc.X + 1 : RatFunc K) = (RatFunc.X ^ 3 + RatFunc.X + 2) ^ 2 := by
    linear_combination -(RatFunc.X ^ 3 + RatFunc.X + 1) * three_ratFunc_eq_zero (K := K)
  have heq_rat :
      RatFunc.C (1 ^ 2 : K) * (RatFunc.X ^ 3 + RatFunc.C 1 * RatFunc.X + RatFunc.C 2) *
          (RatFunc.deriv (example4Eta (K := K))) ^ 2 =
        example4Eta ^ 3 + RatFunc.C (1 : K) * example4Eta + RatFunc.C 2 := by
    rw [example4_deriv, example4Eta_def]
    have hC2 : RatFunc.C (2 : K) = 2 := by rw [← map_ofNat (RatFunc.C : K →+* RatFunc K) 2]
    simp only [one_pow, map_one, one_mul, hC2]
    rw [hden_eq, div_pow, div_pow, mul_div_assoc',
      show ((RatFunc.X ^ 3 + RatFunc.X + 2 : RatFunc K) ^ 2) ^ 2 =
        (RatFunc.X ^ 3 + RatFunc.X + 2) * (RatFunc.X ^ 3 + RatFunc.X + 2) ^ 3 by ring,
      mul_div_mul_left _ _ hQne]
    have hQ3 : (RatFunc.X ^ 3 + RatFunc.X + 2 : RatFunc K) ^ 3 ≠ 0 := pow_ne_zero 3 hQne
    rw [show (RatFunc.X ^ 4 + RatFunc.X ^ 2 + 2 * RatFunc.X + 1 : RatFunc K) ^ 3 /
          (RatFunc.X ^ 3 + RatFunc.X + 2) ^ 3 +
        (RatFunc.X ^ 4 + RatFunc.X ^ 2 + 2 * RatFunc.X + 1) /
          (RatFunc.X ^ 3 + RatFunc.X + 2) + 2 =
        ((RatFunc.X ^ 4 + RatFunc.X ^ 2 + 2 * RatFunc.X + 1) ^ 3 +
          (RatFunc.X ^ 4 + RatFunc.X ^ 2 + 2 * RatFunc.X + 1) *
            (RatFunc.X ^ 3 + RatFunc.X + 2) ^ 2 +
          2 * (RatFunc.X ^ 3 + RatFunc.X + 2) ^ 3) / (RatFunc.X ^ 3 + RatFunc.X + 2) ^ 3 by
      rw [eq_div_iff hQ3, add_mul, add_mul, div_mul_cancel₀ _ hQ3,
        show (RatFunc.X ^ 3 + RatFunc.X + 2 : RatFunc K) ^ 3 =
          (RatFunc.X ^ 3 + RatFunc.X + 2) * (RatFunc.X ^ 3 + RatFunc.X + 2) ^ 2 by ring,
        ← mul_assoc, div_mul_cancel₀ _ hQne]]
    congr 1
    linear_combination (-2 * RatFunc.X ^ 9 - RatFunc.X ^ 8 - 6 * RatFunc.X ^ 7 -
      10 * RatFunc.X ^ 6 - 10 * RatFunc.X ^ 5 - 18 * RatFunc.X ^ 4 -
      18 * RatFunc.X ^ 3 - 13 * RatFunc.X ^ 2 - 14 * RatFunc.X - 7) *
      three_ratFunc_eq_zero (K := K)
  have hcomp := congrArg (algebraMap (RatFunc K) K⸨X⸩) heq_rat
  simp only [map_mul, map_add, map_pow, algebraMap_ratFunc_eq_coe, coe_ratFunc_C, coe_ratFunc_X,
    coe_ratFunc_deriv, one_pow] at hcomp
  have hpole : IsInPoleOneSubmodule (example4Eta (K := K) : K⸨X⸩) := by
    rw [← hsum]
    exact (isPowerSeries_add (isPowerSeries_add hαPS hβPS) hγPS).isInPoleOneSubmodule
  have hder0 : LaurentSeries.derivative K (example4Eta (K := K) : K⸨X⸩) ≠ 0 := by
    rw [← coe_ratFunc_deriv, example4_deriv, hden_eq]
    change algebraMap (RatFunc K) K⸨X⸩ _ ≠ 0
    rw [map_ne_zero_iff _ (algebraMap (RatFunc K) K⸨X⸩).injective, div_ne_zero_iff]
    refine ⟨?_, pow_ne_zero 2 hQne⟩
    rw [show (RatFunc.X ^ 6 + 2 * RatFunc.X ^ 4 + RatFunc.X ^ 3 + RatFunc.X ^ 2 +
          RatFunc.X : RatFunc K) =
          algebraMap K[X] (RatFunc K) (X ^ 6 + 2 * X ^ 4 + X ^ 3 + X ^ 2 + X) by simp [map_ofNat]]
    exact ratFunc_coe_ne_zero_of_coeff (n := 1) (by simp)
  refine ⟨(isSeparableFormalEndomorphism_iff 1 2 1 _).mpr ⟨one_ne_zero, hpole, hder0, ?_⟩,
    (isSeparableFormalEndomorphism_iff 1 2 (-1) _).mpr
      ⟨neg_ne_zero.mpr one_ne_zero, hpole, hder0, ?_⟩⟩ <;> simpa using hcomp

/-- **Example 4** formal endomorphism (`art_MB.tex` L697–L698): over `F₉ = GaloisField 3 2`,
`example4Eta` is a separable formal endomorphism of `y^2 = x^3 + x + 2` for `c = 1` and `-1`. -/
theorem example4_formal_endomorphism :
    IsSeparableFormalEndomorphism (1 : GaloisField 3 2) 2 1
        (example4Eta (K := GaloisField 3 2) : (GaloisField 3 2)⸨X⸩) ∧
      IsSeparableFormalEndomorphism (1 : GaloisField 3 2) 2 (-1)
        (example4Eta (K := GaloisField 3 2) : (GaloisField 3 2)⸨X⸩) :=
  example4_formal_endomorphism_general

/-- **Example 4** identification with `[2]` (`art_MB.tex` L698–L699): on
`E₄ : y^2 = x^3 + x + 2` over `F₉ = GaloisField 3 2`, `[2]` has `xRatFunc = example4Eta`,
`c = -1 = 2`, and `y`-pullback `-genericY * η'(x)`, whereas `[-2]` has `c = 1`
and `genericY * η'`. -/
theorem example4_eq_mulByInt_two :
    let E₄ := (shortCurve (1 : GaloisField 3 2) 2).toAffine
    let φ := TauCeti.Isogeny.mulByIntIsogenyOfNeZero E₄ (n := 2) (by decide)
    let ψ := TauCeti.Isogeny.mulByIntIsogenyOfNeZero E₄ (n := -2) (by decide)
    (shortCurve (1 : GaloisField 3 2) 2).IsElliptic ∧
      Algebra.IsSeparable φ.fieldPullback.fieldRange E₄.FunctionField ∧
      φ.xRatFunc = example4Eta ∧
      (-1 : GaloisField 3 2) • φ.pullbackDifferential (Affine.invariantDifferential E₄) =
        Affine.invariantDifferential E₄ ∧
      φ.fieldPullback E₄.genericY =
        -E₄.genericY *
          algebraMap (RatFunc (GaloisField 3 2)) E₄.FunctionField (RatFunc.deriv example4Eta) ∧
      Algebra.IsSeparable ψ.fieldPullback.fieldRange E₄.FunctionField ∧
      ψ.xRatFunc = example4Eta ∧
      (1 : GaloisField 3 2) • ψ.pullbackDifferential (Affine.invariantDifferential E₄) =
        Affine.invariantDifferential E₄ ∧
      ψ.fieldPullback E₄.genericY =
        E₄.genericY *
          algebraMap (RatFunc (GaloisField 3 2)) E₄.FunctionField
            (RatFunc.deriv example4Eta) := by
  intro E₄ φ ψ
  have hΦ2 : (shortCurve (1 : GaloisField 3 2) 2).Φ 2 = X ^ 4 + X ^ 2 + 2 * X + 1 := by
    rw [Φ_two, b₄_of_isShortNF_of_char_three, b₆_of_isShortNF_of_char_three, b₈_of_isShortNF,
      shortCurve_a₄, shortCurve_a₆, show (2 * (2 : GaloisField 3 2)) = 1 by
        linear_combination CharP.cast_eq_zero (GaloisField 3 2) 3]
    simp only [one_pow, Polynomial.C_1, one_mul, Polynomial.C_neg, sub_neg_eq_add]
    linear_combination -X * three_poly_eq_zero (K := GaloisField 3 2)
  have hΨ2 : (shortCurve (1 : GaloisField 3 2) 2).ΨSq 2 = X ^ 3 + X + 2 := by
    rw [ΨSq_two, Ψ₂Sq, b₂_of_isShortNF, b₄_of_isShortNF_of_char_three,
      b₆_of_isShortNF_of_char_three, shortCurve_a₄, shortCurve_a₆,
      show Polynomial.C (4 : GaloisField 3 2) = Polynomial.C 1 from
        congrArg Polynomial.C (by linear_combination CharP.cast_eq_zero (GaloisField 3 2) 3),
      show (2 * (-1 : GaloisField 3 2)) = 1 by
        linear_combination -CharP.cast_eq_zero (GaloisField 3 2) 3]
    simp [map_ofNat]
  have hpart : ∀ {n : ℤ} (hn : n ≠ 0) (c₀ : GaloisField 3 2), c₀ * (n : GaloisField 3 2) = 1 →
      (shortCurve (1 : GaloisField 3 2) 2).Φ n = X ^ 4 + X ^ 2 + 2 * X + 1 →
      (shortCurve (1 : GaloisField 3 2) 2).ΨSq n = X ^ 3 + X + 2 →
      let f := TauCeti.Isogeny.mulByIntIsogenyOfNeZero E₄ hn
      Algebra.IsSeparable f.fieldPullback.fieldRange E₄.FunctionField ∧
        f.xRatFunc = example4Eta ∧
        c₀ • f.pullbackDifferential (Affine.invariantDifferential E₄) =
          Affine.invariantDifferential E₄ ∧
        f.fieldPullback E₄.genericY =
          algebraMap (GaloisField 3 2) E₄.FunctionField c₀ * E₄.genericY *
            algebraMap (RatFunc (GaloisField 3 2)) E₄.FunctionField
              (RatFunc.deriv example4Eta) := by
    intro n hn c₀ hcn hΦn hΨn f
    have hfx : f.xRatFunc = example4Eta := by
      symm
      rw [TauCeti.Isogeny.eq_xRatFunc_iff, TauCeti.Isogeny.fieldPullback_mulByIntIsogeny_genericX,
        TauCeti.Isogeny.mulByIntX_def, ← TauCeti.Isogeny.aeval_genericX_Φ,
        ← TauCeti.Isogeny.aeval_genericX_ΨSq, hΦn, hΨn, example4Eta_def, ex4_eta_num_coe,
        ex4_eta_den_coe, map_div₀,
        ← IsScalarTower.algebraMap_apply (GaloisField 3 2)[X] (RatFunc (GaloisField 3 2))
          E₄.FunctionField,
        ← IsScalarTower.algebraMap_apply (GaloisField 3 2)[X] (RatFunc (GaloisField 3 2))
          E₄.FunctionField,
        E₄.algebraMap_eq_aeval_genericX, E₄.algebraMap_eq_aeval_genericX]
    have hsep : Algebra.IsSeparable f.fieldPullback.fieldRange E₄.FunctionField :=
      (TauCeti.Isogeny.isSeparable_mulByIntIsogeny_iff E₄ _).mpr
        (right_ne_zero_of_mul_eq_one hcn)
    have hω : c₀ • f.pullbackDifferential (Affine.invariantDifferential E₄) =
        Affine.invariantDifferential E₄ := by
      rw [TauCeti.Isogeny.pullbackDifferential_mulByIntIsogeny_invariantDifferential,
        ← Int.cast_smul_eq_zsmul (GaloisField 3 2), smul_smul, hcn, one_smul]
    obtain ⟨c, _, hcω, _, hy, _, _⟩ := separable_isogeny_coords_and_eq f
    have hcc₀ : c = c₀ := sub_eq_zero.mp ((smul_eq_zero.mp (show
        (c - c₀) • f.pullbackDifferential (Affine.invariantDifferential E₄) = 0 by
      rw [sub_smul, hcω, hω, sub_self])).resolve_right
      ((TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero f).mp hsep))
    exact ⟨hsep, hfx, hω, by rw [hy, hcc₀, hfx]⟩
  obtain ⟨hsepφ, hφx, hωφ, hφy⟩ := hpart (n := 2) (by decide) (-1)
    (by rw [Int.cast_ofNat]; linear_combination -CharP.cast_eq_zero (GaloisField 3 2) 3) hΦ2 hΨ2
  obtain ⟨hsepψ, hψx, hωψ, hψy⟩ := hpart (n := -2) (by decide) 1
    (by rw [Int.cast_neg, Int.cast_ofNat]
        linear_combination -CharP.cast_eq_zero (GaloisField 3 2) 3)
    (by rw [Φ_neg, hΦ2]) (by rw [ΨSq_neg, hΨ2])
  exact ⟨instIsEllipticEx4 (GaloisField 3 2), hsepφ, hφx, hωφ,
    by rw [hφy, map_neg, map_one, neg_one_mul], hsepψ, hψx, hωψ,
    by rw [hψy, map_one, one_mul]⟩

end Example4

end Papers.arxiv_2509_00427
