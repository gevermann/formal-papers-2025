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

public import Papers.arxiv_2511_19696.ArtinSchreierDivisors
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace
public import TauCeti.FieldTheory.FunctionField.Differential.LocalOrder
public import TauCeti.FieldTheory.FunctionField.Differential.Regular

import Mathlib.Data.ZMod.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Canonical Differentials, Regularity, and Genus of Artin–Schreier Covers

This module develops the Kähler and Weil differential theory for normalized Artin–Schreier curves
`y^p - y = f(x) / ∏ (x - ρ_i)^{l_i}` (`DeRhamCohomologyCyclicCovers-Part1.tex` §3.1–3.2),
computing the divisor of `dx`, the parameter arithmetic `m_i^(μ)`, `υ_i^(μ)`, `g_μ(x)`, `t^(μ)` for
`0 ≤ μ ≤ p - 1`, regularity of the basis differentials `(x^{ν-1} y^μ / g_μ(x)) dx` and Čech
cocycles `g_{p-μ}(x) y^{μ-1} / x^ν`, and the genus formula `g = ∑_{μ=0}^{p-2} (t^(μ) - 1)`.

## Main declarations

* `Papers.«arxiv-2511.19696».ArtinSchreierCover.dxWeil`, `kaehlerToWeil`, `smulDx`,
  `weilDifferentialOrder_dx`, `weilDifferentialDivisor_dx_eq`,
  `weilDifferentialDivisor_y_pow_dx_eq`: the Weil differential `dx`, its divisor, and `(y^μ dx)`.
* `Papers.«arxiv-2511.19696».ArtinSchreierCover.mCoeff`, `upsilonCoeff`, `gPoly`, `tCoeff`,
  `principal_gPoly_eq`, `weilDifferentialDivisor_y_pow_div_gPoly_eq`,
  `principal_gPoly_mul_y_pow_eq`: §3.1 divisor computations for `0 ≤ μ ≤ p - 1`.
* `Papers.«arxiv-2511.19696».ArtinSchreierCover.lt_p_sub_one_of_two_le_tCoeff`,
  `one_lt_of_two_le_tCoeff_sub`: Remark L714–716 index bounds from `t^(μ) ≥ 2`.
* `Papers.«arxiv-2511.19696».ArtinSchreierCover.genus_eq_sum_tCoeff_sub_one`,
  `genus_eq_sum_filter_range`, `genus_eq_sum_filter_Icc`: Boseck-type genus formulas.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§3.1 L652–685, §3.2 L691–716).

## Formalization notes

* L660, L666, L715 restrict `μ` to `1 ≤ μ ≤ p - 1`, whereas L822–824 require `μ = 0` (`g₀`,
  `ω_{0,1}`). Extending `mCoeff`, `upsilonCoeff`, `gPoly`, `tCoeff` to `0 ≤ μ ≤ p - 1` covers
  `μ = 0` and yields the corrected `genus_eq_sum_filter_range` and `genus_eq_sum_filter_Icc`.
* L681 writes `(f(x))₀` in `(g_{p-μ}(x) y^{μ-1})`; `principal_gPoly_mul_y_pow_eq` uses the sharp
  `(y)₀`.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry Polynomial
open scoped IntermediateField

namespace Papers.arxiv_2511_19696

section CanonicalDifferential

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (A : ArtinSchreierCover k F)

namespace ArtinSchreierCover

/-- The Weil differential `dx` associated with `A.x`. -/
noncomputable def dxWeil : ↥(weilDifferentialSpace k F) :=
  let _ := A.isSeparable_adjoin_x
  weilDifferentialOfSeparating A.isFunctionField A.transcendental_x

theorem dxWeil_ne_zero : A.dxWeil ≠ 0 :=
  let _ := A.isSeparable_adjoin_x
  weilDifferentialOfSeparating_ne_zero A.isFunctionField A.transcendental_x

theorem coe_dxWeil_ne_zero : (A.dxWeil : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 :=
  let _ := A.isSeparable_adjoin_x
  coe_weilDifferentialOfSeparating_ne_zero A.isFunctionField A.transcendental_x

/-- The Kähler–Weil comparison `Ω[F⁄k] ≃ₗ[F] ↥(weilDifferentialSpace k F)` via `A.x`. -/
noncomputable def kaehlerToWeil :
    let _ := weilDifferentialSpaceModule A.isFunctionField
    Ω[F⁄k] ≃ₗ[F] ↥(weilDifferentialSpace k F) :=
  let _ := A.isSeparable_adjoin_x
  kaehlerDifferentialEquivWeilDifferentialOfSeparating A.isFunctionField
    A.isIntegrallyClosedIn A.transcendental_x

@[simp]
theorem kaehlerToWeil_D_x :
    A.kaehlerToWeil (KaehlerDifferential.D k F A.x) = A.dxWeil :=
  let _ := A.isSeparable_adjoin_x
  kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self A.isFunctionField
    A.isIntegrallyClosedIn A.transcendental_x

/-- The Weil differential corresponding to `c • dx` (`c ∈ F`). -/
noncomputable def smulDx (c : F) : ↥(weilDifferentialSpace k F) :=
  A.kaehlerToWeil (c • KaehlerDifferential.D k F A.x)

theorem smulDx_def (c : F) :
    A.smulDx c = A.kaehlerToWeil (c • KaehlerDifferential.D k F A.x) := (rfl)

theorem coe_smulDx_ne_zero {c : F} (hc : c ≠ 0) :
    ((A.smulDx c : ↥(weilDifferentialSpace k F)) :
      Module.Dual k ↥(repartitionSpace k F)) ≠ 0 := by
  let _ := weilDifferentialSpaceModule A.isFunctionField
  have h1 : A.smulDx c = c • A.dxWeil := by rw [smulDx_def, map_smul, A.kaehlerToWeil_D_x]
  rw [h1, coe_weilDifferentialSpaceModule_smul]
  exact repartitionDualMul_ne_zero A.isFunctionField hc A.coe_dxWeil_ne_zero

theorem weilDifferentialOrder_smulDx {c : F} (hc : c ≠ 0) (Q : Place k F) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        (A.smulDx c).2 (A.coe_smulDx_ne_zero hc) Q =
      Q.ord c + weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero Q := by
  let _ := weilDifferentialSpaceModule A.isFunctionField
  have hcoe : ((A.smulDx c : ↥(weilDifferentialSpace k F)) :
      Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualMul A.isFunctionField c
        (A.dxWeil : Module.Dual k ↥(repartitionSpace k F)) := by
    have h1 : A.smulDx c = c • A.dxWeil := by rw [smulDx_def, map_smul, A.kaehlerToWeil_D_x]
    rw [h1, coe_weilDifferentialSpaceModule_smul]
  exact weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul A.isFunctionField
    A.isIntegrallyClosedIn (A.smulDx c).2 (A.coe_smulDx_ne_zero hc)
    A.dxWeil.2 A.coe_dxWeil_ne_zero hcoe Q

omit [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] A in
private lemma algebraMap_ratFuncAlgebraOfTranscendental_poly {x : F} (hx : Transcendental k x)
    (q : k[X]) :
    (let _ := ratFuncAlgebraOfTranscendental hx;
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q)) = Polynomial.aeval x q := by
  let _ := ratFuncAlgebraOfTranscendental hx
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  dsimp only
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algebraMap_apply,
    algebraMap_ratFuncAlgebraOfTranscendental_X hx]

omit [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] A in
private lemma algebraMap_ratFuncAlgebraOfTranscendental_ratFunc {x : F} (hx : Transcendental k x)
    (r : RatFunc k) :
    (let _ := ratFuncAlgebraOfTranscendental hx; algebraMap (RatFunc k) F r) =
      Polynomial.aeval x r.num / Polynomial.aeval x r.denom := by
  let _ := ratFuncAlgebraOfTranscendental hx
  dsimp only
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, algebraMap_ratFuncAlgebraOfTranscendental_poly hx,
    algebraMap_ratFuncAlgebraOfTranscendental_poly hx]

private lemma ratFuncAlgebraOfTranscendental_eq :
    ratFuncAlgebraOfTranscendental A.transcendental_x =
      (inferInstance : Algebra (RatFunc k) F) := by
  refine Algebra.algebra_ext _ _ fun r ↦ ?_
  rw [algebraMap_ratFuncAlgebraOfTranscendental_ratFunc A.transcendental_x r]
  conv_rhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, ← A.aeval_x_eq_algebraMap, ← A.aeval_x_eq_algebraMap]

omit [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] A in
private lemma differentExponent_eq_of_algebra_eq
    (inst₁ inst₂ : Algebra (RatFunc k) F)
    (ht₁ : @IsScalarTower k (RatFunc k) F _ inst₁.toSMul _)
    (ht₂ : @IsScalarTower k (RatFunc k) F _ inst₂.toSMul _)
    (hfd₁ : @FiniteDimensional (RatFunc k) F _ _ inst₁.toModule)
    (hfd₂ : @FiniteDimensional (RatFunc k) F _ _ inst₂.toModule)
    (hs₁ : @Algebra.IsSeparable (RatFunc k) F _ _ inst₁)
    (hs₂ : @Algebra.IsSeparable (RatFunc k) F _ _ inst₂)
    (h : inst₁ = inst₂) (Q : Place k F) :
    (let _ := inst₁; let _ := ht₁; let _ := hfd₁; let _ := hs₁;
     Place.differentExponent k (RatFunc k) Q) =
      (let _ := inst₂; let _ := ht₂; let _ := hfd₂; let _ := hs₂;
       Place.differentExponent k (RatFunc k) Q) := by
  subst h
  rfl

theorem weilDifferentialOrder_dx [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] (Q : Place k F) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero Q =
      -2 * ((-Q.ord A.x) ⊔ 0) + (Place.differentExponent k (RatFunc k) Q : ℤ) := by
  let _ := A.finiteDimensional_adjoin_x
  let _ := A.isSeparable_adjoin_x
  have hdiv := weilDifferentialDivisor_weilDifferentialOfSeparating
    A.isFunctionField A.isIntegrallyClosedIn A.transcendental_x
  have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff Q) hdiv
  rw [coeff_weilDifferentialDivisor, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    Divisor.coeff_poles, Units.val_mk0, Divisor.coeff_different] at hcoeff
  have hdiff := differentExponent_eq_of_algebra_eq
    (ratFuncAlgebraOfTranscendental A.transcendental_x) inferInstance
    (isScalarTower_ratFuncAlgebraOfTranscendental A.transcendental_x) inferInstance
    (finiteDimensional_ratFuncAlgebraOfTranscendental A.transcendental_x) inferInstance
    (isSeparable_ratFuncAlgebraOfTranscendental A.transcendental_x) inferInstance
    A.ratFuncAlgebraOfTranscendental_eq Q
  rw [← hdiff]
  convert hcoeff using 2
  rfl

theorem weilDifferentialOrder_dx_branchPlace (i : Fin A.r) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero (A.branchPlace i) =
      ((A.p - 1) * (A.l i + 1) : ℕ) := by
  let _ := A.finiteDimensional
  let _ := A.isSeparable
  rw [A.weilDifferentialOrder_dx, A.differentExponent_branchPlace i]
  have hx0 : 0 ≤ (A.branchPlace i).ord A.x := by
    by_cases h0 : (A.branchPlace i).restrict k (RatFunc k) =
        Place.adicOfIrreducible (irreducible_X (R := k))
    · rw [A.ord_x_of_zero h0]
      exact Int.natCast_nonneg _
    · rw [A.ord_x_of_ne (by rw [A.branchPlace_restrict i]; exact A.branchPlaceRatFunc_ne_infty i)
        h0]
  rw [max_eq_right (neg_nonpos.mpr hx0), mul_zero, zero_add]

theorem weilDifferentialOrder_dx_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero Q = -2 := by
  let _ := A.finiteDimensional
  let _ := A.isSeparable
  rw [A.weilDifferentialOrder_dx, A.ord_x_of_infty hQ,
    A.differentExponent_eq_zero_of_ne (A.ne_branchPlace_of_restrict_eq_infty hQ)]
  simp

theorem weilDifferentialOrder_dx_of_ne [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQbr : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero Q = 0 := by
  let _ := A.finiteDimensional
  let _ := A.isSeparable
  rw [A.weilDifferentialOrder_dx, A.differentExponent_eq_zero_of_ne hQbr]
  have hx0 : 0 ≤ Q.ord A.x := by
    by_cases h0 : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))
    · rw [A.ord_x_of_zero h0]; exact Int.natCast_nonneg _
    · rw [A.ord_x_of_ne hQinf h0]
  rw [max_eq_right (neg_nonpos.mpr hx0)]
  simp

/-- Explicit divisor `(dx) = ∑_i (p - 1)(l_i + 1) P_i - 2 ∑_{P ∣ ∞} P` (§3.1 L654). -/
theorem weilDifferentialDivisor_dx_eq :
    weilDifferentialDivisor A.isFunctionField A.isIntegrallyClosedIn
        A.dxWeil.2 A.coe_dxWeil_ne_zero =
      (∑ i : Fin A.r, (((A.p - 1) * (A.l i + 1) : ℕ) : ℤ) •
          WeilDivisor.ofPoint (A.branchPlace i)) -
        (2 : ℤ) • ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  let _ := A.isIntegral
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_weilDifferentialDivisor, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint]
  simp only [A.mem_fiberFinset_iff]
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    have hne : (A.branchPlace i).restrict k (RatFunc k) ≠ Place.infty k := by
      rw [A.branchPlace_restrict i]
      exact A.branchPlaceRatFunc_ne_infty i
    rw [A.weilDifferentialOrder_dx_branchPlace i, A.coeff_sum_zsmul_branchPlace_self]
    simp [hne]
  · push Not at hbr
    rw [A.coeff_sum_zsmul_branchPlace_of_ne _ hbr, zero_sub]
    by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
    · simp [A.weilDifferentialOrder_dx_infty hinf, hinf]
    · simp [A.weilDifferentialOrder_dx_of_ne hinf hbr, hinf]

private lemma divisor_eq_zsmul_zeros_y_add_branch_add_infty
    [Algebra.IsIntegral (RatFunc k) F]
    (D : Divisor k F) (a b : ℤ) (c : Fin A.r → ℤ)
    (hbr : ∀ i : Fin A.r, D.coeff (A.branchPlace i) = c i)
    (hinf : ∀ Q : Place k F, Q.restrict k (RatFunc k) = Place.infty k → D.coeff Q = b)
    (hne : ∀ Q : Place k F, Q.restrict k (RatFunc k) ≠ Place.infty k →
      (∀ i : Fin A.r, Q ≠ A.branchPlace i) → D.coeff Q = a * Q.ord A.y) :
    D = a • Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) +
      (∑ i : Fin A.r, c i • WeilDivisor.ofPoint (A.branchPlace i)) +
      b • ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_zsmul, Divisor.coeff_zeros, Units.val_mk0, WeilDivisor.coeff_sum_ofPoint]
  simp only [A.mem_fiberFinset_iff]
  by_cases hQbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hQbr
    have hy : (A.branchPlace i).ord A.y ≤ 0 := by rw [A.ord_y_branchPlace i]; omega
    have hQinf : (A.branchPlace i).restrict k (RatFunc k) ≠ Place.infty k := by
      rw [A.branchPlace_restrict i]
      exact A.branchPlaceRatFunc_ne_infty i
    rw [hbr i, max_eq_right hy, mul_zero, zero_add, A.coeff_sum_zsmul_branchPlace_self]
    simp [hQinf]
  · push Not at hQbr
    rw [A.coeff_sum_zsmul_branchPlace_of_ne _ hQbr, add_zero]
    by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
    · simp [hinf Q hQinf, A.ord_y_eq_zero_of_infty hQinf, hQinf]
    · simp [hne Q hQinf hQbr, max_eq_left (A.ord_y_nonneg_of_ne hQbr), hQinf]

/-- Explicit divisor `(y^μ dx) = μ (y)₀ + ∑_i ((p - 1 - μ) l_i + (p - 1)) P_i - 2 ∑_{P ∣ ∞} P`
(§3.1 L658). -/
theorem weilDifferentialDivisor_y_pow_dx_eq (μ : ℕ) :
    weilDifferentialDivisor A.isFunctionField A.isIntegrallyClosedIn
        (A.smulDx (A.y ^ μ)).2 (A.coe_smulDx_ne_zero (pow_ne_zero μ A.y_ne_zero)) =
      (μ : ℤ) • Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) +
        (∑ i : Fin A.r, (((A.p : ℤ) - 1 - μ) * A.l i + (A.p - 1)) •
          WeilDivisor.ofPoint (A.branchPlace i)) -
        (2 : ℤ) • ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  let _ := A.isIntegral
  let _ := A.finiteDimensional
  let _ := A.isSeparable
  rw [sub_eq_add_neg, ← neg_smul]
  refine A.divisor_eq_zsmul_zeros_y_add_branch_add_infty _ (μ : ℤ) (-2) _
    (fun i ↦ ?_) (fun Q hinf ↦ ?_) (fun Q hinf hbr ↦ ?_)
  · rw [coeff_weilDifferentialDivisor, A.weilDifferentialOrder_smulDx (pow_ne_zero μ A.y_ne_zero),
      (A.branchPlace i).ord_pow, A.ord_y_branchPlace i, A.weilDifferentialOrder_dx_branchPlace i]
    have hp1 : 1 ≤ A.p := by have := A.hp3; omega
    push_cast [hp1]
    ring
  · rw [coeff_weilDifferentialDivisor, A.weilDifferentialOrder_smulDx (pow_ne_zero μ A.y_ne_zero),
      Q.ord_pow, A.ord_y_eq_zero_of_infty hinf, A.weilDifferentialOrder_dx_infty hinf]
    ring
  · rw [coeff_weilDifferentialDivisor, A.weilDifferentialOrder_smulDx (pow_ne_zero μ A.y_ne_zero),
      Q.ord_pow, A.weilDifferentialOrder_dx_of_ne hinf hbr, add_zero]

theorem smul_D_x_mem_range_map_iff [PerfectField k] (Q : Place k F) {z : F} (hz : z ≠ 0) :
    z • KaehlerDifferential.D k F A.x ∈ (KaehlerDifferential.map k k Q.integers F).range ↔
      0 ≤ Q.ord z +
        weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
          A.dxWeil.2 A.coe_dxWeil_ne_zero Q := by
  let _ := A.isSeparable_adjoin_x
  have hsymm :
      (kaehlerDifferentialEquivWeilDifferentialOfSeparating A.isFunctionField
        A.isIntegrallyClosedIn A.transcendental_x).symm (A.smulDx z) =
        z • KaehlerDifferential.D k F A.x :=
    LinearEquiv.symm_apply_apply _ _
  rw [← hsymm, Place.mem_range_map_iff_weilDifferentialOrder_nonneg Q A.isFunctionField
    A.isIntegrallyClosedIn A.transcendental_x (A.smulDx z) (A.coe_smulDx_ne_zero hz),
    A.weilDifferentialOrder_smulDx hz Q]

end ArtinSchreierCover

end CanonicalDifferential

section ParametersRegularityAndGenus

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (A : ArtinSchreierCover k F)

namespace ArtinSchreierCover

/-- Quotient `m_i^(μ)` in `(p - 1 - μ) l_i + (p - 1) = m_i^(μ) p + υ_i^(μ)`. -/
def mCoeff (μ : ℕ) (i : Fin A.r) : ℕ :=
  ((A.p - 1 - μ) * A.l i + (A.p - 1)) / A.p

theorem mCoeff_def (μ : ℕ) (i : Fin A.r) :
    A.mCoeff μ i = ((A.p - 1 - μ) * A.l i + (A.p - 1)) / A.p := (rfl)

/-- Remainder `υ_i^(μ)` in `(p - 1 - μ) l_i + (p - 1) = m_i^(μ) p + υ_i^(μ)`. -/
def upsilonCoeff (μ : ℕ) (i : Fin A.r) : ℕ :=
  ((A.p - 1 - μ) * A.l i + (A.p - 1)) % A.p

theorem upsilonCoeff_def (μ : ℕ) (i : Fin A.r) :
    A.upsilonCoeff μ i = ((A.p - 1 - μ) * A.l i + (A.p - 1)) % A.p := (rfl)

/-- Polynomial `g_μ(X) = ∏ i, (X - ρ_i) ^ m_i^(μ)`. -/
noncomputable def gPoly (μ : ℕ) : k[X] :=
  ∏ i : Fin A.r, (X - C (A.ρ i)) ^ A.mCoeff μ i

theorem gPoly_def (μ : ℕ) :
    A.gPoly μ = ∏ i : Fin A.r, (X - C (A.ρ i)) ^ A.mCoeff μ i := (rfl)

/-- Degree sum `t^(μ) = ∑ i, m_i^(μ)`. -/
def tCoeff (μ : ℕ) : ℕ :=
  ∑ i : Fin A.r, A.mCoeff μ i

theorem tCoeff_def (μ : ℕ) : A.tCoeff μ = ∑ i : Fin A.r, A.mCoeff μ i := (rfl)

theorem mCoeff_mul_add_upsilonCoeff (μ : ℕ) (i : Fin A.r) :
    A.mCoeff μ i * A.p + A.upsilonCoeff μ i = (A.p - 1 - μ) * A.l i + (A.p - 1) :=
  Nat.div_add_mod' _ _

theorem upsilonCoeff_lt (μ : ℕ) (i : Fin A.r) : A.upsilonCoeff μ i < A.p :=
  Nat.mod_lt _ A.hp.out.pos

@[simp]
theorem mCoeff_p_sub_one (i : Fin A.r) : A.mCoeff (A.p - 1) i = 0 := by
  rw [mCoeff_def, Nat.sub_self, zero_mul, zero_add]
  exact Nat.div_eq_of_lt (Nat.sub_lt A.hp.out.pos one_pos)

@[simp]
theorem upsilonCoeff_p_sub_one (i : Fin A.r) : A.upsilonCoeff (A.p - 1) i = A.p - 1 := by
  rw [upsilonCoeff_def, Nat.sub_self, zero_mul, zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt A.hp.out.pos one_pos)

@[simp]
theorem gPoly_p_sub_one : A.gPoly (A.p - 1) = 1 := by
  simp [gPoly_def]

@[simp]
theorem tCoeff_p_sub_one : A.tCoeff (A.p - 1) = 0 := by
  simp [tCoeff_def]

theorem upsilonCoeff_ne_p_sub_one {μ : ℕ} (hμ : μ ≤ A.p - 2) (i : Fin A.r) :
    A.upsilonCoeff μ i ≠ A.p - 1 := by
  intro heq
  have hdiv := A.mCoeff_mul_add_upsilonCoeff μ i
  rw [heq] at hdiv
  have hdvd : A.p ∣ (A.p - 1 - μ) * A.l i := ⟨A.mCoeff μ i, by linarith⟩
  have hpd := (A.hp.out.dvd_mul.mp hdvd).resolve_right (A.hl_coprime i)
  have hpos : 0 < A.p - 1 - μ := by have := A.hp3; omega
  have hlt : A.p - 1 - μ < A.p := by have := A.hp3; omega
  exact absurd (Nat.le_of_dvd hpos hpd) (not_le_of_gt hlt)

theorem upsilonCoeff_le_p_sub_two {μ : ℕ} (hμ : μ ≤ A.p - 2) (i : Fin A.r) :
    A.upsilonCoeff μ i ≤ A.p - 2 := by
  have hlt := A.upsilonCoeff_lt μ i
  have hne := A.upsilonCoeff_ne_p_sub_one hμ i
  omega

theorem one_le_mCoeff {μ : ℕ} (hμ : μ ≤ A.p - 2) (i : Fin A.r) : 1 ≤ A.mCoeff μ i := by
  have hdiv := A.mCoeff_mul_add_upsilonCoeff μ i
  have hlt := A.upsilonCoeff_lt μ i
  have hmul : 1 ≤ (A.p - 1 - μ) * A.l i :=
    Nat.mul_pos (by have := A.hp3; omega) (A.hl_pos i)
  by_contra hm
  have hm0 : A.mCoeff μ i = 0 := by omega
  rw [hm0, zero_mul, zero_add] at hdiv
  omega

theorem one_le_tCoeff {μ : ℕ} (hμ : μ ≤ A.p - 2) : 1 ≤ A.tCoeff μ := by
  rw [tCoeff_def]
  exact (A.one_le_mCoeff hμ ⟨0, A.hr⟩).trans
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, A.hr⟩ : Fin A.r)))

/-- Remark (§3.2 L714–716): `t^(μ) ≥ 2` and `μ ≤ p - 1` imply `μ < p - 1`. -/
theorem lt_p_sub_one_of_two_le_tCoeff {μ : ℕ} (hμ : μ ≤ A.p - 1) (ht : 2 ≤ A.tCoeff μ) :
    μ < A.p - 1 := by
  by_contra h
  have heq : μ = A.p - 1 := by omega
  subst heq
  simp at ht

/-- Remark (§3.2 L714–716): `t^(p - μ) ≥ 2` and `1 ≤ μ ≤ p` imply `1 < μ`. -/
theorem one_lt_of_two_le_tCoeff_sub {μ : ℕ} (hμ1 : 1 ≤ μ) (hμp : μ ≤ A.p)
    (ht : 2 ≤ A.tCoeff (A.p - μ)) : 1 < μ := by
  by_contra h
  have heq : μ = 1 := by omega
  subst heq
  simp at ht

theorem int_mul_l_sub_mCoeff_add_one {μ : ℕ} (hμ : μ ≤ A.p - 1) (i : Fin A.r) :
    ((A.p : ℤ) - 1) * ((A.l i : ℤ) - A.mCoeff μ i + 1) =
      (μ : ℤ) * A.l i + A.mCoeff μ i + A.upsilonCoeff μ i := by
  have hnat := A.mCoeff_mul_add_upsilonCoeff μ i
  have hp1 : 1 ≤ A.p := by have := A.hp3; omega
  zify [hp1, hμ] at hnat
  linarith

theorem mCoeff_le_l {μ : ℕ} (hμ : μ ≤ A.p - 1) (i : Fin A.r) : A.mCoeff μ i ≤ A.l i := by
  by_cases hμ2 : μ ≤ A.p - 2
  · have hid := A.int_mul_l_sub_mCoeff_add_one hμ i
    have hp1 : (0 : ℤ) < (A.p : ℤ) - 1 := by have := A.hp3; omega
    have hm : (1 : ℤ) ≤ A.mCoeff μ i := by exact_mod_cast A.one_le_mCoeff hμ2 i
    have hrhs : (0 : ℤ) < (μ : ℤ) * A.l i + A.mCoeff μ i + A.upsilonCoeff μ i := by positivity
    have hpos : (0 : ℤ) < (A.l i : ℤ) - A.mCoeff μ i + 1 :=
      pos_of_mul_pos_right (hid.symm ▸ hrhs) hp1.le
    omega
  · have hpeq : μ = A.p - 1 := by omega
    subst hpeq
    rw [A.mCoeff_p_sub_one i]
    exact Nat.zero_le _

theorem l_sub_mCoeff_add_one_pos {μ : ℕ} (hμ : μ ≤ A.p - 2) (i : Fin A.r) :
    (0 : ℤ) < (A.l i : ℤ) - A.mCoeff μ i + 1 := by
  have hle := A.mCoeff_le_l (by omega : μ ≤ A.p - 1) i
  omega

theorem gPoly_monic (μ : ℕ) : (A.gPoly μ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (A.ρ i)).pow (A.mCoeff μ i)

@[simp]
theorem gPoly_ne_zero (μ : ℕ) : A.gPoly μ ≠ 0 :=
  (A.gPoly_monic μ).ne_zero

theorem natDegree_gPoly (μ : ℕ) : (A.gPoly μ).natDegree = A.tCoeff μ := by
  rw [gPoly_def, Polynomial.natDegree_prod_of_monic _ _
    fun i _ ↦ (monic_X_sub_C (A.ρ i)).pow (A.mCoeff μ i)]
  simp [tCoeff_def]

@[simp]
theorem aeval_gPoly_ne_zero (μ : ℕ) : Polynomial.aeval A.x (A.gPoly μ) ≠ 0 := by
  rw [A.aeval_x_eq_algebraMap, map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (RatFunc k) F)]
  exact RatFunc.algebraMap_ne_zero (A.gPoly_ne_zero μ)

theorem ord_gPoly_branchPlace (μ : ℕ) (i : Fin A.r) :
    (A.branchPlace i).ord (Polynomial.aeval A.x (A.gPoly μ)) = A.p * A.mCoeff μ i := by
  let _ := A.isIntegral
  rw [A.aeval_x_eq_algebraMap, gPoly_def, Place.ord_algebraMap_restrict k (RatFunc k),
    A.ramificationIdx_branchPlace i, A.branchPlace_restrict i,
    A.ord_branchPlaceRatFunc_prod_X_sub_C_pow (A.mCoeff μ) i]

theorem ord_gPoly_of_infty [Algebra.IsIntegral (RatFunc k) F] (μ : ℕ) {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    Q.ord (Polynomial.aeval A.x (A.gPoly μ)) = -(A.tCoeff μ : ℤ) := by
  rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
    A.ramificationIdx_eq_one_of_ne (A.ne_branchPlace_of_restrict_eq_infty hQ),
    Place.ord_infty, RatFunc.intDegree_polynomial, A.natDegree_gPoly μ]
  simp

theorem ord_gPoly_of_ne [Algebra.IsIntegral (RatFunc k) F] (μ : ℕ) {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQbr : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    Q.ord (Polynomial.aeval A.x (A.gPoly μ)) = 0 := by
  rw [A.aeval_x_eq_algebraMap, gPoly_def, Place.ord_algebraMap_restrict k (RatFunc k),
    A.ord_ne_prod_X_sub_C_pow (A.mCoeff μ) hQinf fun i h ↦
      hQbr i (A.restrict_eq_branchPlaceRatFunc_iff.mp h), mul_zero]

/-- Explicit principal divisor `(g_μ(x)) = p ∑_i m_i^(μ) P_i - t^(μ) ∑_{P ∣ ∞} P`
(§3.1 L669). -/
theorem principal_gPoly_eq (μ : ℕ) :
    Divisor.principal A.isFunctionField
        (Units.mk0 (Polynomial.aeval A.x (A.gPoly μ)) (A.aeval_gPoly_ne_zero μ)) =
      (A.p : ℤ) • (∑ i : Fin A.r, (A.mCoeff μ i : ℤ) • WeilDivisor.ofPoint (A.branchPlace i)) -
        (A.tCoeff μ : ℤ) • ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  let _ := A.isIntegral
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint]
  simp only [A.mem_fiberFinset_iff]
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    have hne : (A.branchPlace i).restrict k (RatFunc k) ≠ Place.infty k := by
      rw [A.branchPlace_restrict i]
      exact A.branchPlaceRatFunc_ne_infty i
    rw [A.ord_gPoly_branchPlace μ i, A.coeff_sum_zsmul_branchPlace_self]
    simp [hne]
  · push Not at hbr
    rw [A.coeff_sum_zsmul_branchPlace_of_ne _ hbr, mul_zero, zero_sub]
    by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
    · simp [A.ord_gPoly_of_infty μ hinf, hinf]
    · simp [A.ord_gPoly_of_ne μ hinf hbr, hinf]

theorem weilDifferentialOrder_y_pow_div_gPoly_branchPlace {μ : ℕ} (hμ : μ ≤ A.p - 1)
    (i : Fin A.r) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        (A.smulDx (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))).2
        (A.coe_smulDx_ne_zero (div_ne_zero (pow_ne_zero _ A.y_ne_zero)
          (A.aeval_gPoly_ne_zero μ)))
        (A.branchPlace i) =
      A.upsilonCoeff μ i := by
  have hc : A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ)
  rw [A.weilDifferentialOrder_smulDx hc (A.branchPlace i),
    (A.branchPlace i).ord_div (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ),
    (A.branchPlace i).ord_pow, A.ord_y_branchPlace i, A.ord_gPoly_branchPlace μ i,
    A.weilDifferentialOrder_dx_branchPlace i]
  have hdiv := A.mCoeff_mul_add_upsilonCoeff μ i
  have hp1 : 1 ≤ A.p := by have := A.hp3; omega
  zify [hp1, hμ] at hdiv
  push_cast [hp1]
  linarith

theorem weilDifferentialOrder_y_pow_div_gPoly_infty [Algebra.IsIntegral (RatFunc k) F]
    (μ : ℕ) {Q : Place k F} (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        (A.smulDx (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))).2
        (A.coe_smulDx_ne_zero (div_ne_zero (pow_ne_zero _ A.y_ne_zero)
          (A.aeval_gPoly_ne_zero μ)))
        Q =
      (A.tCoeff μ : ℤ) - 2 := by
  have hc : A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ)
  rw [A.weilDifferentialOrder_smulDx hc Q,
    Q.ord_div (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ), Q.ord_pow,
    A.ord_y_eq_zero_of_infty hQ, A.ord_gPoly_of_infty μ hQ, A.weilDifferentialOrder_dx_infty hQ]
  ring

theorem weilDifferentialOrder_y_pow_div_gPoly_of_ne [Algebra.IsIntegral (RatFunc k) F]
    (μ : ℕ) {Q : Place k F} (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQbr : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
        (A.smulDx (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))).2
        (A.coe_smulDx_ne_zero (div_ne_zero (pow_ne_zero _ A.y_ne_zero)
          (A.aeval_gPoly_ne_zero μ)))
        Q =
      (μ : ℤ) * Q.ord A.y := by
  have hc : A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ)
  rw [A.weilDifferentialOrder_smulDx hc Q,
    Q.ord_div (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ), Q.ord_pow,
    A.ord_gPoly_of_ne μ hQinf hQbr, A.weilDifferentialOrder_dx_of_ne hQinf hQbr, sub_zero,
    add_zero]

theorem weilDifferentialOrder_y_pow_div_gPoly_nonneg [Algebra.IsIntegral (RatFunc k) F]
    {μ : ℕ} (hμ : μ ≤ A.p - 1) (Q : Place k F) (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k) :
    0 ≤ weilDifferentialOrder A.isFunctionField A.isIntegrallyClosedIn
      (A.smulDx (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))).2
      (A.coe_smulDx_ne_zero (div_ne_zero (pow_ne_zero _ A.y_ne_zero)
        (A.aeval_gPoly_ne_zero μ)))
      Q := by
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    rw [A.weilDifferentialOrder_y_pow_div_gPoly_branchPlace hμ i]
    exact Int.natCast_nonneg _
  · push Not at hbr
    rw [A.weilDifferentialOrder_y_pow_div_gPoly_of_ne μ hQinf hbr]
    exact mul_nonneg (Nat.cast_nonneg _) (A.ord_y_nonneg_of_ne hbr)

/-- Explicit divisor of `(y^μ / g_μ(x)) dx` (§3.1 L676). -/
theorem weilDifferentialDivisor_y_pow_div_gPoly_eq {μ : ℕ} (hμ : μ ≤ A.p - 1) :
    weilDifferentialDivisor A.isFunctionField A.isIntegrallyClosedIn
        (A.smulDx (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))).2
        (A.coe_smulDx_ne_zero (div_ne_zero (pow_ne_zero _ A.y_ne_zero)
          (A.aeval_gPoly_ne_zero μ))) =
      (μ : ℤ) • Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) +
        (∑ i : Fin A.r, (A.upsilonCoeff μ i : ℤ) • WeilDivisor.ofPoint (A.branchPlace i)) +
        ((A.tCoeff μ : ℤ) - 2) •
          ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  let _ := A.isIntegral
  refine A.divisor_eq_zsmul_zeros_y_add_branch_add_infty _ (μ : ℤ) ((A.tCoeff μ : ℤ) - 2) _
    (fun i ↦ ?_) (fun Q hinf ↦ ?_) (fun Q hinf hbr ↦ ?_)
  · rw [coeff_weilDifferentialDivisor, A.weilDifferentialOrder_y_pow_div_gPoly_branchPlace hμ i]
  · rw [coeff_weilDifferentialDivisor, A.weilDifferentialOrder_y_pow_div_gPoly_infty μ hinf]
  · rw [coeff_weilDifferentialDivisor, A.weilDifferentialOrder_y_pow_div_gPoly_of_ne μ hinf hbr]

theorem mem_range_map_x_pow_mul_y_pow_div_gPoly_dx [PerfectField k]
    {μ ν : ℕ} (hμ : μ ≤ A.p - 1) (hν1 : 1 ≤ ν) (hν2 : ν ≤ A.tCoeff μ - 1) (Q : Place k F) :
    ((A.x ^ (ν - 1) * (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ))) •
        KaehlerDifferential.D k F A.x) ∈
      (KaehlerDifferential.map k k Q.integers F).range := by
  let _ := A.isIntegral
  have hcy : A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ A.y_ne_zero) (A.aeval_gPoly_ne_zero μ)
  have hc : A.x ^ (ν - 1) * (A.y ^ μ / Polynomial.aeval A.x (A.gPoly μ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ A.x_ne_zero) hcy
  rw [A.smul_D_x_mem_range_map_iff Q hc, Q.ord_mul (pow_ne_zero _ A.x_ne_zero) hcy,
    Q.ord_pow, add_assoc, ← A.weilDifferentialOrder_smulDx hcy Q]
  by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
  · rw [A.ord_x_of_infty hinf, A.weilDifferentialOrder_y_pow_div_gPoly_infty μ hinf]
    omega
  · have hpart := A.weilDifferentialOrder_y_pow_div_gPoly_nonneg hμ Q hinf
    have hx0 : 0 ≤ Q.ord A.x := Q.mem_integers_iff_ord_nonneg.mp (A.x_mem_integers_iff.mpr hinf)
    nlinarith

theorem ord_gPoly_mul_y_pow_branchPlace {μ : ℕ} (hμ1 : 1 ≤ μ) (hμp : μ ≤ A.p) (i : Fin A.r) :
    (A.branchPlace i).ord (Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1)) =
      (A.p : ℤ) - 1 - A.upsilonCoeff (A.p - μ) i := by
  rw [(A.branchPlace i).ord_mul (A.aeval_gPoly_ne_zero _) (pow_ne_zero _ A.y_ne_zero),
    (A.branchPlace i).ord_pow, A.ord_gPoly_branchPlace (A.p - μ) i, A.ord_y_branchPlace i]
  have hdiv := A.mCoeff_mul_add_upsilonCoeff (A.p - μ) i
  rw [show A.p - 1 - (A.p - μ) = μ - 1 by omega] at hdiv
  have hp1 : 1 ≤ A.p := by have := A.hp3; omega
  zify [hp1, hμ1] at hdiv ⊢
  linarith

theorem ord_gPoly_mul_y_pow_infty [Algebra.IsIntegral (RatFunc k) F] (μ : ℕ) {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    Q.ord (Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1)) =
      -(A.tCoeff (A.p - μ) : ℤ) := by
  rw [Q.ord_mul (A.aeval_gPoly_ne_zero _) (pow_ne_zero _ A.y_ne_zero), Q.ord_pow,
    A.ord_gPoly_of_infty (A.p - μ) hQ, A.ord_y_eq_zero_of_infty hQ]
  ring

theorem ord_gPoly_mul_y_pow_of_ne [Algebra.IsIntegral (RatFunc k) F] (μ : ℕ)
    {Q : Place k F} (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQbr : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    Q.ord (Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1)) =
      ((μ - 1 : ℕ) : ℤ) * Q.ord A.y := by
  rw [Q.ord_mul (A.aeval_gPoly_ne_zero _) (pow_ne_zero _ A.y_ne_zero), Q.ord_pow,
    A.ord_gPoly_of_ne (A.p - μ) hQinf hQbr, zero_add]

theorem ord_gPoly_mul_y_pow_nonneg_of_ne [Algebra.IsIntegral (RatFunc k) F] (μ : ℕ)
    {Q : Place k F} (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQbr : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    0 ≤ Q.ord (Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1)) := by
  rw [A.ord_gPoly_mul_y_pow_of_ne μ hQinf hQbr]
  exact mul_nonneg (Nat.cast_nonneg _) (A.ord_y_nonneg_of_ne hQbr)

theorem ord_gPoly_mul_y_pow_nonneg [Algebra.IsIntegral (RatFunc k) F] {μ : ℕ} (hμ1 : 1 ≤ μ)
    (hμp : μ ≤ A.p) {Q : Place k F} (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k) :
    0 ≤ Q.ord (Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1)) := by
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    rw [A.ord_gPoly_mul_y_pow_branchPlace hμ1 hμp i]
    have hu := A.upsilonCoeff_lt (A.p - μ) i
    omega
  · push Not at hbr
    exact A.ord_gPoly_mul_y_pow_nonneg_of_ne μ hQinf hbr

/-- Repaired principal divisor `(g_{p-μ}(x) y^{μ-1})` with `(y)₀` instead of `(f(x))₀`
(§3.1 L679–684). -/
theorem principal_gPoly_mul_y_pow_eq {μ : ℕ} (hμ1 : 1 ≤ μ) (hμp : μ ≤ A.p) :
    Divisor.principal A.isFunctionField
        (Units.mk0 (Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1))
          (mul_ne_zero (A.aeval_gPoly_ne_zero _) (pow_ne_zero _ A.y_ne_zero))) =
      (∑ i : Fin A.r, ((A.p : ℤ) - 1 - A.upsilonCoeff (A.p - μ) i) •
          WeilDivisor.ofPoint (A.branchPlace i)) +
        ((μ : ℤ) - 1) • Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) -
        (A.tCoeff (A.p - μ) : ℤ) •
          ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  let _ := A.isIntegral
  rw [add_comm (∑ i : Fin A.r, _), sub_eq_add_neg, ← neg_smul]
  refine A.divisor_eq_zsmul_zeros_y_add_branch_add_infty _ ((μ : ℤ) - 1)
    (-(A.tCoeff (A.p - μ) : ℤ)) _ (fun i ↦ ?_) (fun Q hinf ↦ ?_) (fun Q hinf hbr ↦ ?_)
  · rw [Divisor.coeff_principal, Units.val_mk0, A.ord_gPoly_mul_y_pow_branchPlace hμ1 hμp i]
  · rw [Divisor.coeff_principal, Units.val_mk0, A.ord_gPoly_mul_y_pow_infty μ hinf]
  · rw [Divisor.coeff_principal, Units.val_mk0, A.ord_gPoly_mul_y_pow_of_ne μ hinf hbr,
      Nat.cast_sub hμ1, Nat.cast_one]

theorem gPoly_mul_y_pow_mem_integers_infty {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p)
    {Q : Place k F} (hQ : A.x ∈ Q.integers) :
    Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1) ∈ Q.integers := by
  let _ := A.isIntegral
  exact Q.mem_integers_iff_ord_nonneg.mpr
    (A.ord_gPoly_mul_y_pow_nonneg (by omega) hμp (A.x_mem_integers_iff.mp hQ))

theorem gPoly_mul_y_pow_div_x_pow_mem_integers_overlap {μ : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p)
    (ν : ℕ) {Q : Place k F} (hQ0 : A.x⁻¹ ∈ Q.integers) (hQinf : A.x ∈ Q.integers) :
    Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1) / A.x ^ ν ∈ Q.integers := by
  let _ := A.isIntegral
  rw [Q.mem_integers_iff_ord_nonneg,
    Q.ord_div (mul_ne_zero (A.aeval_gPoly_ne_zero _) (pow_ne_zero _ A.y_ne_zero))
      (pow_ne_zero _ A.x_ne_zero),
    Q.ord_pow, A.ord_x_of_ne (A.x_mem_integers_iff.mp hQinf) (A.x_inv_mem_integers_iff.mp hQ0),
    mul_zero, sub_zero]
  exact A.ord_gPoly_mul_y_pow_nonneg (by omega) hμp (A.x_mem_integers_iff.mp hQinf)

theorem gPoly_mul_y_pow_div_x_pow_mem_integers_zero {μ ν : ℕ} (hμ2 : 2 ≤ μ) (hμp : μ ≤ A.p)
    (hν : A.tCoeff (A.p - μ) ≤ ν) {Q : Place k F} (hQ0 : A.x⁻¹ ∈ Q.integers) :
    Polynomial.aeval A.x (A.gPoly (A.p - μ)) * A.y ^ (μ - 1) / A.x ^ ν ∈ Q.integers := by
  let _ := A.isIntegral
  rw [Q.mem_integers_iff_ord_nonneg,
    Q.ord_div (mul_ne_zero (A.aeval_gPoly_ne_zero _) (pow_ne_zero _ A.y_ne_zero))
      (pow_ne_zero _ A.x_ne_zero), Q.ord_pow]
  by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
  · rw [A.ord_gPoly_mul_y_pow_infty μ hinf, A.ord_x_of_infty hinf]
    omega
  · rw [A.ord_x_of_ne hinf (A.x_inv_mem_integers_iff.mp hQ0), mul_zero, sub_zero]
    exact A.ord_gPoly_mul_y_pow_nonneg (by omega) hμp hinf

theorem two_mul_sum_mCoeff_eq (i : Fin A.r) :
    2 * ∑ μ ∈ Finset.range (A.p - 1), A.mCoeff μ i = (A.p - 1) * (A.l i + 1) := by
  let _ := A.hp
  let _ : NeZero A.p := ⟨A.hp.out.ne_zero⟩
  have hsum_ups : ∑ μ ∈ Finset.range (A.p - 1), A.upsilonCoeff μ i =
      ∑ u ∈ Finset.range (A.p - 1), u := by
    have hinj : Set.InjOn (fun μ ↦ A.upsilonCoeff μ i) (Finset.range (A.p - 1)) := by
      intro μ₁ hμ₁ μ₂ hμ₂ heq
      have h1 : μ₁ < A.p - 1 := Finset.mem_range.mp hμ₁
      have h2 : μ₂ < A.p - 1 := Finset.mem_range.mp hμ₂
      have hz : ((A.upsilonCoeff μ₁ i : ℕ) : ZMod A.p) = (A.upsilonCoeff μ₂ i : ZMod A.p) :=
        congrArg Nat.cast heq
      have hcast (μ : ℕ) : ((A.upsilonCoeff μ i : ℕ) : ZMod A.p) =
          ((A.p - 1 - μ : ℕ) : ZMod A.p) * (A.l i : ZMod A.p) +
            ((A.p - 1 : ℕ) : ZMod A.p) := by
        have h := congrArg (Nat.cast (R := ZMod A.p)) (A.mCoeff_mul_add_upsilonCoeff μ i)
        push_cast at h
        simpa [ZMod.natCast_self, mul_zero, zero_add] using h
      rw [hcast μ₁, hcast μ₂] at hz
      have hl0 : (A.l i : ZMod A.p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact A.hl_coprime i
      have hz' := congrArg ZMod.val (mul_right_cancel₀ hl0 (add_right_cancel hz))
      rw [ZMod.val_natCast_of_lt (by have := A.hp3; omega),
        ZMod.val_natCast_of_lt (by have := A.hp3; omega)] at hz'
      omega
    have himg : (Finset.range (A.p - 1)).image (fun μ ↦ A.upsilonCoeff μ i) =
        Finset.range (A.p - 1) := by
      refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_)
        (by rw [Finset.card_image_of_injOn hinj])
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at hμ ⊢
      have hu2 := A.upsilonCoeff_le_p_sub_two (μ := μ) (by have := A.hp3; omega) i
      have := A.hp3
      omega
    conv_rhs => rw [← himg]
    symm
    exact Finset.sum_image (f := id) fun x hx y hy hxy ↦ hinj hx hy hxy
  have hdivsum : A.p * (∑ μ ∈ Finset.range (A.p - 1), A.mCoeff μ i) +
      (∑ μ ∈ Finset.range (A.p - 1), A.upsilonCoeff μ i) =
      ∑ μ ∈ Finset.range (A.p - 1), ((A.p - 1 - μ) * A.l i + (A.p - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [mul_comm, A.mCoeff_mul_add_upsilonCoeff μ i]
  have hid := Finset.sum_range_id (A.p - 1)
  have hmul := Nat.mul_div_cancel' (Nat.even_mul_pred_self (A.p - 1)).two_dvd
  rw [← hid, Nat.sub_sub] at hmul
  have hp2 : 2 ≤ A.p := by have := A.hp3; omega
  have hp1 : 1 ≤ A.p := by omega
  have hups2 : 2 * ∑ u ∈ Finset.range (A.p - 1), u = (A.p - 2) * (A.p - 1) := by
    zify [hp2, hp1] at hmul ⊢
    linarith
  have hrhs1 : 2 * ∑ μ ∈ Finset.range (A.p - 1), (A.p - 1 - μ) = (A.p - 1) * A.p := by
    have href : ∑ μ ∈ Finset.range (A.p - 1), (A.p - 1 - μ) =
        ∑ j ∈ Finset.range (A.p - 1), (j + 1) := by
      rw [← Finset.sum_range_reflect (fun j ↦ j + 1) (A.p - 1)]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [Finset.mem_range] at hμ
      omega
    rw [href, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    zify [hp2, hp1] at hmul ⊢
    linarith
  rw [hsum_ups, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    smul_eq_mul] at hdivsum
  have h2 := congrArg (2 * ·) hdivsum
  rw [mul_add, ← mul_assoc, mul_comm 2 A.p, mul_assoc A.p 2, mul_add, ← mul_assoc, ← mul_assoc,
    hrhs1, hups2] at h2
  have hfinal : A.p * (2 * ∑ μ ∈ Finset.range (A.p - 1), A.mCoeff μ i) =
      A.p * ((A.p - 1) * (A.l i + 1)) := by
    zify [hp2, hp1] at h2 ⊢
    linarith
  exact mul_left_cancel₀ A.hp.out.ne_zero hfinal

theorem genus_eq_sum_tCoeff_sub_one :
    genus k F = ∑ μ ∈ Finset.range (A.p - 1), (A.tCoeff μ - 1) := by
  classical
  let _ := A.hp
  let _ := A.charP_ratFunc
  let S : Finset (Place k (RatFunc k)) := Finset.univ.image A.branchPlaceRatFunc
  let m : Place k (RatFunc k) → ℕ :=
    fun P ↦ if h : ∃ i, A.branchPlaceRatFunc i = P then A.l h.choose else 0
  have hm : ∀ i : Fin A.r, m (A.branchPlaceRatFunc i) = A.l i := fun i ↦ by
    dsimp only [m]
    split_ifs with h
    · exact congrArg A.l (A.branchPlaceRatFunc_injective h.choose_spec)
    · exact False.elim (h ⟨i, rfl⟩)
  have hS : S.Nonempty :=
    ⟨A.branchPlaceRatFunc ⟨0, A.hr⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hord : ∀ P ∈ S, ∃ w : RatFunc k, P.ord (A.rhs - (w ^ A.p - w)) = -(m P : ℤ) := by
    intro P hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨0, ?_⟩
    rw [zero_pow A.hp.out.ne_zero, sub_zero, sub_zero, A.ord_rhs_branchPlaceRatFunc i, hm i]
  have hprime : ∀ P ∈ S, ¬ A.p ∣ m P := by
    intro P hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
    rw [hm i]
    exact A.hl_coprime i
  have hreg : ∀ Q : Place k (RatFunc k), Q ∉ S →
      ∃ w : RatFunc k, A.rhs - (w ^ A.p - w) ∈ Q.integers := fun Q hQ ↦ ⟨0, by
    rw [zero_pow A.hp.out.ne_zero, sub_zero, sub_zero]
    exact A.rhs_mem_integers_of_ne fun i hQi ↦
      hQ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hQi.symm⟩)⟩
  have hg := TauCeti.two_mul_genus_eq_of_exists_reduced_artinSchreier_poles_ratFunc
    A.p A.hgen A.y_pow_sub_self S m hS hord hprime hreg
  have hsumS : ∑ P ∈ S, ((m P : ℤ) + 1) * (P.degree : ℤ) = ∑ i : Fin A.r, ((A.l i : ℤ) + 1) := by
    dsimp only [S]
    rw [Finset.sum_image (fun i _ j _ h ↦ A.branchPlaceRatFunc_injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm i, A.branchPlaceRatFunc_def i, Place.degree_adicOfIrreducible_X_sub_C]
    simp
  rw [hsumS, mul_sub] at hg
  have hsum_t : 2 * ∑ μ ∈ Finset.range (A.p - 1), A.tCoeff μ =
      (A.p - 1) * ∑ i : Fin A.r, (A.l i + 1) := by
    simp_rw [tCoeff_def]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ A.two_mul_sum_mCoeff_eq i
  have hsub_t : ((∑ μ ∈ Finset.range (A.p - 1), (A.tCoeff μ - 1) : ℕ) : ℤ) =
      (∑ μ ∈ Finset.range (A.p - 1), (A.tCoeff μ : ℤ)) - ((A.p - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hcongr : ∑ μ ∈ Finset.range (A.p - 1), ((A.tCoeff μ - 1 : ℕ) : ℤ) =
        ∑ μ ∈ Finset.range (A.p - 1), ((A.tCoeff μ : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [Finset.mem_range] at hμ
      have ht1 := A.one_le_tCoeff (μ := μ) (by have := A.hp3; omega)
      rw [Nat.cast_sub ht1, Nat.cast_one]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hp1 : 1 ≤ A.p := by have := A.hp3; omega
  zify [hp1] at hsum_t hsub_t
  have hlin : (2 : ℤ) * (genus k F : ℤ) =
      2 * ((∑ μ ∈ Finset.range (A.p - 1), (A.tCoeff μ - 1) : ℕ) : ℤ) := by
    push_cast
    rw [hg, ← hsum_t, hsub_t]
    ring
  omega

theorem genus_eq_sum_filter_range :
    genus k F = ∑ μ ∈ (Finset.range (A.p - 1)).filter (2 ≤ A.tCoeff ·), (A.tCoeff μ - 1) := by
  rw [A.genus_eq_sum_tCoeff_sub_one, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Finset.mem_range] at hμ
  split_ifs with h2
  · rfl
  · have ht1 := A.one_le_tCoeff (μ := μ) (by have := A.hp3; omega)
    omega

theorem genus_eq_sum_filter_Icc :
    genus k F = ∑ μ ∈ (Finset.Icc 2 A.p).filter (fun μ ↦ 2 ≤ A.tCoeff (A.p - μ)),
      (A.tCoeff (A.p - μ) - 1) := by
  rw [A.genus_eq_sum_filter_range]
  symm
  refine Finset.sum_bij (fun μ _ ↦ A.p - μ) ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hμ ⊢
    exact ⟨by omega, hμ.2⟩
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hμ₁ hμ₂
    omega
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hν ⊢
    refine ⟨A.p - ν, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    simpa [show A.p - (A.p - ν) = ν by omega] using hν.2
  · intro μ _
    rfl

end ArtinSchreierCover

end ParametersRegularityAndGenus

end Papers.arxiv_2511_19696
