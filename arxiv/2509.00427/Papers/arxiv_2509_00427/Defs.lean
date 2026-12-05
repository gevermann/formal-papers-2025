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

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.GenericPoint

/-!
# Definitions and Separable Isogeny Equations in Characteristic Three

This module develops the characteristic-three Weierstrass curve properties (WNF1 and WNF2),
proves compatibility of `RatFunc.deriv` with `LaurentSeries.derivative`, derives the affine
coordinate form `(η(x), c y η'(x))` and functional equation of any separable isogeny on WNF1,
and defines separable formal endomorphisms in `(1 / X) K[[X]]` and the plane cubic system `E_c`.

## Main declarations

- `shortCurve_Δ_of_char_three`, `isElliptic_shortCurve_iff_of_char_three`: discriminant `-A^3`
  and nonsingularity criterion `A ≠ 0` for WNF1 `Y^2 = X^3 + A X + B` in characteristic 3.
- `wnf2Curve_j_ne_zero_of_char_three`: a curve in WNF2 `Y^2 = X^3 + A X^2 + B` over a field of
  characteristic 3 has nonzero `j`-invariant (`A ≠ 0`), hence is non-supersingular.
- `coe_ratFunc_deriv`: formal differentiation commutes with `RatFunc K →+* K⸨X⸩`.
- `separable_isogeny_coords_and_eq`: any separable isogeny on WNF1 acts on `(genericX, genericY)`
  by `(η(x), c y η'(x))` with `c ≠ 0` and satisfies `c^2 (X^3 + A X + B) (η')^2 = η^3 + A η + B`.
- `IsInPoleOneSubmodule`: membership in `(1 / X) K[[X]] ⊆ K((X))`.
- `IsSeparableFormalEndomorphism`: separable solutions `η ∈ (1 / X) K[[X]]` of the formal
  isogeny differential equation.
- `IsPlaneCubicPoint`: solutions `(α, β, γ)` of the plane cubic system `E_c` over `K((X))`.
- `IsPowerSeriesTriple`: triples `(α, β, γ)` whose components all belong to `K[[X]]`.

## Source correspondence

- `\label{wnf1}`, `\label{wnf2}` (`art_MB.tex` L156–L165):
  `shortCurve_Δ_of_char_three`, `isElliptic_shortCurve_iff_of_char_three`,
  `wnf2Curve_j_ne_zero_of_char_three`.
- `\label{cohel}`, `\label{isof}` (`art_MB.tex` L166–L195):
  `separable_isogeny_coords_and_eq`, `IsInPoleOneSubmodule`, `IsSeparableFormalEndomorphism`.
- `\label{space}` (`art_MB.tex` L328–L337):
  `IsPlaneCubicPoint`, `IsPowerSeriesTriple`.

## Formalization notes

None in the definitions themselves; the pole-order claim at `art_MB.tex` L194 does not hold for
genuine separable isogenies when `B ≠ 0` and is refuted in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2509_00427

open HahnSeries Polynomial WeierstrassCurve

open scoped LaurentSeries PowerSeries RatFunc

section CharThreeCurves

variable {K : Type*} [Field K] [CharP K 3]

/-- In characteristic 3, the Weierstrass curve `Y^2 = X^3 + A X + B` (`shortCurve A B`) has
discriminant `-A^3`. -/
theorem shortCurve_Δ_of_char_three (A B : K) :
    (shortCurve A B).Δ = -A ^ 3 := by
  rw [Δ_of_char_three, b₂_of_char_three, b₄_of_char_three, b₈_of_char_three]
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆]
  linear_combination 3 * A ^ 3 * CharP.cast_eq_zero K 3

/-- In characteristic 3, `Y^2 = X^3 + A X + B` (`shortCurve A B`) is elliptic iff `A ≠ 0`. -/
theorem isElliptic_shortCurve_iff_of_char_three (A B : K) :
    (shortCurve A B).IsElliptic ↔ A ≠ 0 := by
  rw [isElliptic_iff, shortCurve_Δ_of_char_three, isUnit_iff_ne_zero, neg_ne_zero,
    pow_ne_zero_iff three_ne_zero]

/-- An elliptic curve in WNF2 `Y^2 = X^3 + A X^2 + B` in characteristic 3 has nonzero
`j`-invariant (it is non-supersingular). -/
theorem wnf2Curve_j_ne_zero_of_char_three (A B : K)
    [(⟨0, A, 0, 0, B⟩ : WeierstrassCurve K).IsElliptic] :
    (⟨0, A, 0, 0, B⟩ : WeierstrassCurve K).j ≠ 0 := by
  set W : WeierstrassCurve K := ⟨0, A, 0, 0, B⟩
  have hΔ : W.Δ ≠ 0 := W.Δ'.ne_zero
  have hb₂ : W.b₂ = A := by
    rw [b₂_of_char_three]
    simp [W]
  rw [ne_eq, W.j_eq_zero_iff_of_char_three]
  intro hb
  have hA : A = 0 := hb₂.symm.trans hb
  apply hΔ
  rw [W.Δ_of_char_three, hb, W.b₄_of_char_three]
  simp [W]

end CharThreeCurves

section DerivativeBridge

variable {K : Type*} [Field K]

private lemma coe_polynomial_derivative (p : K[X]) :
    ((p.derivative : K[X]) : K⟦X⟧) = PowerSeries.derivative (p : K⟦X⟧) := by
  ext n
  simp only [Polynomial.coeff_coe, Polynomial.coeff_derivative, PowerSeries.coeff_derivative]

/-- Formal differentiation commutes with the embedding `RatFunc K →+* K⸨X⸩`. -/
theorem coe_ratFunc_deriv (f : RatFunc K) :
    ((RatFunc.deriv f : RatFunc K) : K⸨X⸩) = LaurentSeries.derivative K (f : K⸨X⸩) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  conv_rhs => rw [← RatFunc.num_div_denom f]
  rw [RatFunc.deriv_div]
  change algebraMap (RatFunc K) K⸨X⸩ _ = LaurentSeries.derivative K (algebraMap (RatFunc K) K⸨X⸩ _)
  rw [map_div₀, map_div₀,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    LaurentSeries.derivative_div]
  have hcoe (p : K[X]) :
      algebraMap K[X] K⸨X⸩ p = ((p : K⟦X⟧) : K⸨X⸩) := by
    rw [IsScalarTower.algebraMap_apply K[X] K⟦X⟧ K⸨X⸩]
    rfl
  have hderiv (p : K[X]) :
      LaurentSeries.derivative K (algebraMap K[X] K⸨X⸩ p) =
        algebraMap K[X] K⸨X⸩ p.derivative := by
    rw [hcoe p, hcoe p.derivative, coe_polynomial_derivative, PowerSeries.coe_derivative]
  rw [hderiv f.num, hderiv f.denom]
  simp only [map_sub, map_mul, map_pow]

private lemma kaehler_D_algebraMap_poly (W : WeierstrassCurve.Affine K) (p : K[X]) :
    KaehlerDifferential.D K W.FunctionField (algebraMap K[X] W.FunctionField p) =
      algebraMap K[X] W.FunctionField p.derivative •
        KaehlerDifferential.D K W.FunctionField W.genericX := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_smul, hp, hq]
  | monomial n a =>
    conv_lhs =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X] W.FunctionField, ← Algebra.smul_def,
        (KaehlerDifferential.D K W.FunctionField).map_smul,
        ← algebraMap_smul W.FunctionField a, map_pow, Derivation.leibniz_pow,
        ← Nat.cast_smul_eq_nsmul W.FunctionField, smul_smul, smul_smul]
    rw [← C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp only [map_mul, map_natCast, map_pow, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K K[X] W.FunctionField, W.genericX_eq_algebraMap]

private lemma kaehler_D_div {L : Type*} [Field L] [Algebra K L] (a b : L) (hb : b ≠ 0) :
    KaehlerDifferential.D K L (a / b) =
      (b ^ 2)⁻¹ • (b • KaehlerDifferential.D K L a - a • KaehlerDifferential.D K L b) := by
  have h1 := (KaehlerDifferential.D K L).leibniz (a / b) b
  rw [div_mul_cancel₀ a hb] at h1
  have h2 : b • KaehlerDifferential.D K L (a / b) =
      KaehlerDifferential.D K L a - (a / b) • KaehlerDifferential.D K L b :=
    eq_sub_of_add_eq' h1.symm
  have h3 := congrArg (fun ω ↦ (b ^ 2)⁻¹ • (b • ω)) h2
  rw [smul_smul, smul_smul,
    show (b ^ 2)⁻¹ * b * b = 1 from by rw [pow_two]; field_simp [hb],
    one_smul] at h3
  rw [h3, smul_sub, smul_smul]
  congr 2
  rw [div_eq_mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hb, mul_one]

private lemma kaehler_D_algebraMap_ratFunc (W : WeierstrassCurve.Affine K) (r : RatFunc K) :
    KaehlerDifferential.D K W.FunctionField (algebraMap (RatFunc K) W.FunctionField r) =
      algebraMap (RatFunc K) W.FunctionField (RatFunc.deriv r) •
        KaehlerDifferential.D K W.FunctionField W.genericX := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) W.FunctionField,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) W.FunctionField]
  have hd : algebraMap K[X] W.FunctionField r.denom ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] W.FunctionField)).mpr
      r.denom_ne_zero
  rw [kaehler_D_div _ _ hd, kaehler_D_algebraMap_poly, kaehler_D_algebraMap_poly, smul_smul,
    smul_smul, ← sub_smul, smul_smul]
  congr 1
  rw [RatFunc.deriv_def, map_div₀,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) W.FunctionField,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) W.FunctionField, map_sub, map_mul, map_mul,
    map_pow, div_eq_inv_mul]
  ring

end DerivativeBridge

section SeparableIsogenyEquation

variable {K : Type*} [Field K] [CharP K 3]

private lemma two_ne_zero_of_char_three : (2 : K) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : K) = 0 := by simpa using h
  rw [CharP.cast_eq_zero_iff K 3 2] at h2
  omega

/-- Any separable isogeny `φ : E → E` on a characteristic-3 WNF1 elliptic curve
`E : Y^2 = X^3 + A X + B` acts on affine function-field coordinates by `(η(x), c y η'(x))` for
`η = φ.xRatFunc ∈ K(X)` and a nonzero constant `c ∈ K^*` with `c • φ^* ω = ω`, and `η`
satisfies `c^2 (X^3 + A X + B) (η')^2 = η^3 + A η + B` in `K(X)` (and in `K((X))`). -/
theorem separable_isogeny_coords_and_eq {A B : K}
    (φ : TauCeti.Isogeny (shortCurve A B).toAffine (shortCurve A B).toAffine)
    [(shortCurve A B).IsElliptic]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange (shortCurve A B).toAffine.FunctionField] :
    ∃ c : K, c ≠ 0 ∧
      c • φ.pullbackDifferential (Affine.invariantDifferential (shortCurve A B).toAffine) =
        Affine.invariantDifferential (shortCurve A B).toAffine ∧
      φ.fieldPullback (Affine.genericX (shortCurve A B).toAffine) =
        algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField φ.xRatFunc ∧
      φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine) =
        algebraMap K (shortCurve A B).toAffine.FunctionField c *
          Affine.genericY (shortCurve A B).toAffine *
          algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
            (RatFunc.deriv φ.xRatFunc) ∧
      RatFunc.deriv φ.xRatFunc ≠ 0 ∧
      RatFunc.C (c ^ 2) * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) *
          (RatFunc.deriv φ.xRatFunc) ^ 2 =
        φ.xRatFunc ^ 3 + RatFunc.C A * φ.xRatFunc + RatFunc.C B := by
  obtain ⟨d, hd, -⟩ :=
    TauCeti.Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ
  have hd0 : d ≠ 0 :=
    (TauCeti.Isogeny.isSeparable_iff_ne_zero_of_pullbackDifferential_eq_smul φ hd).mp ‹_›
  refine ⟨d⁻¹, inv_ne_zero hd0, ?_, φ.algebraMap_xRatFunc.symm, ?_⟩
  · rw [hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_char_three
  have h2F : (2 : (shortCurve A B).toAffine.FunctionField) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (shortCurve A B).toAffine.FunctionField) 2]
    exact (map_ne_zero_iff _ (algebraMap K (shortCurve A B).toAffine.FunctionField).injective).mpr
      h2K
  have hy0 : Affine.genericY (shortCurve A B).toAffine ≠ 0 :=
    Affine.genericY_ne_zero (shortCurve A B).toAffine
  have hfy0 : φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine) ≠ 0 :=
    (map_ne_zero φ.fieldPullback).2 hy0
  have hpb := TauCeti.Isogeny.pullbackDifferential_invariantDifferential φ
  rw [TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint, Affine.Point.xCoord_map,
    Affine.Point.yCoord_map, Affine.xCoord_genericPoint, Affine.yCoord_genericPoint,
    Affine.evalEval_polynomialY] at hpb
  simp only [WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, shortCurve_a₁, shortCurve_a₃, map_zero,
    zero_mul, add_zero] at hpb
  rw [φ.algebraMap_xRatFunc.symm, kaehler_D_algebraMap_ratFunc] at hpb
  have hDx :
      KaehlerDifferential.D K (shortCurve A B).toAffine.FunctionField
          (Affine.genericX (shortCurve A B).toAffine) =
        (2 * Affine.genericY (shortCurve A B).toAffine) •
          Affine.invariantDifferential (shortCurve A B).toAffine := by
    rw [Affine.invariantDifferential_def, smul_smul, Affine.invariantDifferentialDenom_def]
    simp only [shortCurve_a₁, shortCurve_a₃, map_zero, zero_mul, add_zero]
    rw [mul_inv_cancel₀ (mul_ne_zero h2F hy0), one_smul]
  rw [hDx, smul_smul, smul_smul] at hpb
  have hscale :
      (2 * φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine))⁻¹ *
          algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
            (RatFunc.deriv φ.xRatFunc) *
          (2 * Affine.genericY (shortCurve A B).toAffine) =
        algebraMap K (shortCurve A B).toAffine.FunctionField d := by
    have hinv := hd.symm.trans hpb
    rw [← algebraMap_smul (shortCurve A B).toAffine.FunctionField d] at hinv
    have hsub :
        (algebraMap K (shortCurve A B).toAffine.FunctionField d -
            (2 * φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine))⁻¹ *
              algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
                (RatFunc.deriv φ.xRatFunc) *
              (2 * Affine.genericY (shortCurve A B).toAffine)) •
          Affine.invariantDifferential (shortCurve A B).toAffine = 0 := by
      rw [sub_smul, hinv, sub_self]
    rcases smul_eq_zero.mp hsub with hc0 | hω0
    · exact (sub_eq_zero.mp hc0).symm
    · exact absurd hω0 (Affine.invariantDifferential_ne_zero (shortCurve A B).toAffine)
  have hy_eq :
      φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine) =
        algebraMap K (shortCurve A B).toAffine.FunctionField d⁻¹ *
          Affine.genericY (shortCurve A B).toAffine *
          algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
            (RatFunc.deriv φ.xRatFunc) := by
    have hmul := congrArg
      (fun z ↦ (2 * φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine)) * z) hscale
    rw [mul_assoc _ _ (2 * Affine.genericY (shortCurve A B).toAffine),
      ← mul_assoc (2 * φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine)),
      mul_inv_cancel₀ (mul_ne_zero h2F hfy0), one_mul] at hmul
    have hmul2 :
        2 * φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine) *
            algebraMap K (shortCurve A B).toAffine.FunctionField d =
          2 * (Affine.genericY (shortCurve A B).toAffine *
            algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
              (RatFunc.deriv φ.xRatFunc)) := by
      calc
        2 * φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine) *
            algebraMap K (shortCurve A B).toAffine.FunctionField d
            = algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
                (RatFunc.deriv φ.xRatFunc) *
              (2 * Affine.genericY (shortCurve A B).toAffine) := hmul.symm
        _ = 2 * (Affine.genericY (shortCurve A B).toAffine *
              algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
                (RatFunc.deriv φ.xRatFunc)) := by ring
    have hmul3 :
        φ.fieldPullback (Affine.genericY (shortCurve A B).toAffine) *
            algebraMap K (shortCurve A B).toAffine.FunctionField d =
          Affine.genericY (shortCurve A B).toAffine *
            algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
              (RatFunc.deriv φ.xRatFunc) := by
      apply mul_left_cancel₀ h2F
      linear_combination hmul2
    have hmul4 := congrArg (fun z ↦ z * algebraMap K (shortCurve A B).toAffine.FunctionField d⁻¹)
      hmul3
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hd0, map_one, mul_one] at hmul4
    rw [hmul4]
    ring
  have hder0 : RatFunc.deriv φ.xRatFunc ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hy_eq
    exact hfy0 hy_eq
  refine ⟨hy_eq, hder0, ?_⟩
  have heq := Affine.equation_genericX_genericY (shortCurve A B).toAffine
  rw [Affine.equation_iff] at heq
  simp only [WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, shortCurve_a₁, shortCurve_a₂,
    shortCurve_a₃, shortCurve_a₄, shortCurve_a₆, map_zero, zero_mul, add_zero] at heq
  have hfeq := congrArg φ.fieldPullback heq
  simp only [map_pow, map_add, map_mul, AlgHom.commutes] at hfeq
  rw [hy_eq, φ.algebraMap_xRatFunc.symm] at hfeq
  have h2eq :
      (algebraMap K (shortCurve A B).toAffine.FunctionField d⁻¹ *
          Affine.genericY (shortCurve A B).toAffine *
          algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
            (RatFunc.deriv φ.xRatFunc)) ^ 2 =
        algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
          (RatFunc.C (d⁻¹ ^ 2) *
            (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) *
            (RatFunc.deriv φ.xRatFunc) ^ 2) := by
    have hX :
        Affine.genericX (shortCurve A B).toAffine =
          algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField RatFunc.X := by
      rw [Affine.genericX_eq_algebraMap, ← RatFunc.algebraMap_X,
        ← IsScalarTower.algebraMap_apply K[X] (RatFunc K)
          (shortCurve A B).toAffine.FunctionField]
    have hC (r : K) :
        algebraMap K (shortCurve A B).toAffine.FunctionField r =
          algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField (RatFunc.C r) := by
      rw [← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) (shortCurve A B).toAffine.FunctionField]
    rw [mul_pow, mul_pow, heq, hX, hC d⁻¹, hC A, hC B]
    simp only [map_add, map_mul, map_pow]
  rw [h2eq] at hfeq
  have hrhs :
      algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField φ.xRatFunc ^ 3 +
          algebraMap K (shortCurve A B).toAffine.FunctionField A *
            algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField φ.xRatFunc +
          algebraMap K (shortCurve A B).toAffine.FunctionField B =
        algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField
          (φ.xRatFunc ^ 3 + RatFunc.C A * φ.xRatFunc + RatFunc.C B) := by
    have hC (r : K) :
        algebraMap K (shortCurve A B).toAffine.FunctionField r =
          algebraMap (RatFunc K) (shortCurve A B).toAffine.FunctionField (RatFunc.C r) := by
      rw [← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) (shortCurve A B).toAffine.FunctionField]
    rw [hC A, hC B]
    simp only [map_add, map_mul, map_pow]
  rw [hrhs] at hfeq
  exact FaithfulSMul.algebraMap_injective (RatFunc K)
    (shortCurve A B).toAffine.FunctionField hfeq

end SeparableIsogenyEquation

section FormalDefinitions

variable {K : Type*} [Field K]

/-- Membership of a Laurent series `f ∈ K⸨X⸩` in the `K⟦X⟧`-submodule `(1 / X) K[[X]]`,
meaning every coefficient at exponent `< -1` vanishes. -/
def IsInPoleOneSubmodule (f : K⸨X⸩) : Prop :=
  ∀ n : ℤ, n < -1 → f.coeff n = 0

/-- Definitional characterization of `IsInPoleOneSubmodule`. -/
theorem isInPoleOneSubmodule_def (f : K⸨X⸩) :
    IsInPoleOneSubmodule f = (∀ n : ℤ, n < -1 → f.coeff n = 0) := (rfl)

/-- `f ∈ (1 / X) K[[X]]` iff all coefficients at indices `< -1` vanish. -/
theorem isInPoleOneSubmodule_iff (f : K⸨X⸩) :
    IsInPoleOneSubmodule f ↔ ∀ n : ℤ, n < -1 → f.coeff n = 0 :=
  Iff.rfl

/-- Zero belongs to `(1 / X) K[[X]]`. -/
@[simp]
theorem isInPoleOneSubmodule_zero : IsInPoleOneSubmodule (0 : K⸨X⸩) := fun _ _ ↦ rfl

/-- `(1 / X) K[[X]]` is closed under addition. -/
theorem isInPoleOneSubmodule_add {f g : K⸨X⸩}
    (hf : IsInPoleOneSubmodule f) (hg : IsInPoleOneSubmodule g) :
    IsInPoleOneSubmodule (f + g) := by
  intro n hn
  rw [HahnSeries.coeff_add, hf n hn, hg n hn, add_zero]

/-- `(1 / X) K[[X]]` is closed under negation. -/
theorem isInPoleOneSubmodule_neg {f : K⸨X⸩} (hf : IsInPoleOneSubmodule f) :
    IsInPoleOneSubmodule (-f) := by
  intro n hn
  rw [HahnSeries.coeff_neg, hf n hn, neg_zero]

/-- Every power series belongs to `(1 / X) K[[X]]`. -/
@[simp]
theorem isInPoleOneSubmodule_coe_powerSeries (g : K⟦X⟧) :
    IsInPoleOneSubmodule (g : K⸨X⸩) := by
  intro n hn
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · omega

/-- A monomial `single (-1) c` belongs to `(1 / X) K[[X]]`. -/
@[simp]
theorem isInPoleOneSubmodule_single_neg_one (c : K) :
    IsInPoleOneSubmodule (single (-1 : ℤ) c) := by
  intro n hn
  exact coeff_single_of_ne (by omega)

/-- `f ∈ (1 / X) K[[X]]` iff `f = X⁻¹ * g` for some power series `g : K⟦X⟧`. -/
theorem isInPoleOneSubmodule_iff_exists_powerSeries (f : K⸨X⸩) :
    IsInPoleOneSubmodule f ↔ ∃ g : K⟦X⟧, f = single (-1 : ℤ) 1 * (g : K⸨X⸩) := by
  constructor
  · intro hf
    refine ⟨PowerSeries.mk fun n ↦ f.coeff ((n : ℤ) - 1), ?_⟩
    ext k
    rw [coeff_single_mul, one_mul, PowerSeries.coeff_coe]
    split_ifs with hk
    · exact hf k (by omega)
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  · rintro ⟨g, rfl⟩ n hn
    rw [coeff_single_mul, one_mul, PowerSeries.coeff_coe]
    split_ifs with h
    · rfl
    · omega

/-- A Laurent series `η ∈ (1 / X) K[[X]]` is a *separable formal endomorphism* of the WNF1
elliptic curve `Y^2 = X^3 + A X + B` with scalar `c ∈ K^*` when `η' ≠ 0` and
`c^2 (X^3 + A X + B) (η')^2 = η^3 + A η + B` in `K((X))`. -/
def IsSeparableFormalEndomorphism (A B c : K) (η : K⸨X⸩) : Prop :=
  c ≠ 0 ∧ IsInPoleOneSubmodule η ∧ LaurentSeries.derivative K η ≠ 0 ∧
    HahnSeries.C (c ^ 2) *
        (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B) *
        (LaurentSeries.derivative K η) ^ 2 =
      η ^ 3 + HahnSeries.C A * η + HahnSeries.C B

/-- Definitional unfolding of `IsSeparableFormalEndomorphism`. -/
theorem isSeparableFormalEndomorphism_def (A B c : K) (η : K⸨X⸩) :
    IsSeparableFormalEndomorphism A B c η =
      (c ≠ 0 ∧ IsInPoleOneSubmodule η ∧ LaurentSeries.derivative K η ≠ 0 ∧
        HahnSeries.C (c ^ 2) *
            (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B) *
            (LaurentSeries.derivative K η) ^ 2 =
          η ^ 3 + HahnSeries.C A * η + HahnSeries.C B) := (rfl)

/-- Characterization of `IsSeparableFormalEndomorphism`. -/
@[simp]
theorem isSeparableFormalEndomorphism_iff (A B c : K) (η : K⸨X⸩) :
    IsSeparableFormalEndomorphism A B c η ↔
      c ≠ 0 ∧ IsInPoleOneSubmodule η ∧ LaurentSeries.derivative K η ≠ 0 ∧
        HahnSeries.C (c ^ 2) *
            (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B) *
            (LaurentSeries.derivative K η) ^ 2 =
          η ^ 3 + HahnSeries.C A * η + HahnSeries.C B :=
  Iff.rfl

/-- The two defining equations of the plane cubic `E_c` over `K((X))` for a triple
`(α, β, γ) ∈ K((X))^3`:
1. `c^2 A X α + c^2 (X^3 + B) β = A X^2`, and
2. `c^2 (X^3 + A X + B) ((α - β) / X)^2 = (α + β + γ)^3 + A (α + β + γ) + B`. -/
def IsPlaneCubicPoint (A B c : K) (α β γ : K⸨X⸩) : Prop :=
  HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
      HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
    HahnSeries.C A * single (1 : ℤ) 1 ^ 2 ∧
  HahnSeries.C (c ^ 2) *
      (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B) *
      ((α - β) / single (1 : ℤ) 1) ^ 2 =
    (α + β + γ) ^ 3 + HahnSeries.C A * (α + β + γ) + HahnSeries.C B

/-- Definitional unfolding of `IsPlaneCubicPoint`. -/
theorem isPlaneCubicPoint_def (A B c : K) (α β γ : K⸨X⸩) :
    IsPlaneCubicPoint A B c α β γ =
      (HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
          HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
        HahnSeries.C A * single (1 : ℤ) 1 ^ 2 ∧
      HahnSeries.C (c ^ 2) *
          (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B) *
          ((α - β) / single (1 : ℤ) 1) ^ 2 =
        (α + β + γ) ^ 3 + HahnSeries.C A * (α + β + γ) + HahnSeries.C B) := (rfl)

/-- Characterization of `IsPlaneCubicPoint`. -/
@[simp]
theorem isPlaneCubicPoint_iff (A B c : K) (α β γ : K⸨X⸩) :
    IsPlaneCubicPoint A B c α β γ ↔
      HahnSeries.C (c ^ 2 * A) * single (1 : ℤ) 1 * α +
          HahnSeries.C (c ^ 2) * (single (1 : ℤ) 1 ^ 3 + HahnSeries.C B) * β =
        HahnSeries.C A * single (1 : ℤ) 1 ^ 2 ∧
      HahnSeries.C (c ^ 2) *
          (single (1 : ℤ) 1 ^ 3 + HahnSeries.C A * single (1 : ℤ) 1 + HahnSeries.C B) *
          ((α - β) / single (1 : ℤ) 1) ^ 2 =
        (α + β + γ) ^ 3 + HahnSeries.C A * (α + β + γ) + HahnSeries.C B :=
  Iff.rfl

/-- Predicate stating that a triple `(α, β, γ) ∈ K((X))^3` is `K[[X]]`-rational (all negative
coefficients of `α`, `β`, `γ` vanish). -/
def IsPowerSeriesTriple (α β γ : K⸨X⸩) : Prop :=
  (∀ n : ℤ, n < 0 → α.coeff n = 0) ∧
  (∀ n : ℤ, n < 0 → β.coeff n = 0) ∧
  (∀ n : ℤ, n < 0 → γ.coeff n = 0)

/-- Definitional unfolding of `IsPowerSeriesTriple`. -/
theorem isPowerSeriesTriple_def (α β γ : K⸨X⸩) :
    IsPowerSeriesTriple α β γ =
      ((∀ n : ℤ, n < 0 → α.coeff n = 0) ∧
       (∀ n : ℤ, n < 0 → β.coeff n = 0) ∧
       (∀ n : ℤ, n < 0 → γ.coeff n = 0)) := (rfl)

/-- Characterization of `IsPowerSeriesTriple`. -/
@[simp]
theorem isPowerSeriesTriple_iff (α β γ : K⸨X⸩) :
    IsPowerSeriesTriple α β γ ↔
      (∀ n : ℤ, n < 0 → α.coeff n = 0) ∧
      (∀ n : ℤ, n < 0 → β.coeff n = 0) ∧
      (∀ n : ℤ, n < 0 → γ.coeff n = 0) :=
  Iff.rfl

/-- Any separable isogeny `φ : E → E` whose `x`-coordinate rational function lies in
`(1 / X) K[[X]]` produces a `IsSeparableFormalEndomorphism`. -/
theorem isSeparableFormalEndomorphism_of_isogeny {A B : K} [CharP K 3]
    (φ : TauCeti.Isogeny (shortCurve A B).toAffine (shortCurve A B).toAffine)
    [(shortCurve A B).IsElliptic]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange (shortCurve A B).toAffine.FunctionField]
    (hpole : IsInPoleOneSubmodule (φ.xRatFunc : K⸨X⸩)) :
    ∃ c : K, IsSeparableFormalEndomorphism A B c (φ.xRatFunc : K⸨X⸩) := by
  obtain ⟨c, hc0, _, _, _, hder, heq⟩ := separable_isogeny_coords_and_eq φ
  refine ⟨c, hc0, hpole, ?_, ?_⟩
  · rw [← coe_ratFunc_deriv]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) K⸨X⸩).injective).mpr hder
  · have hcomp := congrArg (algebraMap (RatFunc K) K⸨X⸩) heq
    have hC (r : K) : algebraMap (RatFunc K) K⸨X⸩ (RatFunc.C r) = HahnSeries.C r := by
      rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
        IsScalarTower.algebraMap_apply K[X] K⟦X⟧ K⸨X⸩, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X] K⟦X⟧, PowerSeries.algebraMap_eq,
        LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]
    have hX : algebraMap (RatFunc K) K⸨X⸩ RatFunc.X = single (1 : ℤ) 1 := RatFunc.coe_X
    have hcoe (f : RatFunc K) : algebraMap (RatFunc K) K⸨X⸩ f = (f : K⸨X⸩) := rfl
    simp only [map_mul, map_add, map_pow, hC, hX, hcoe, coe_ratFunc_deriv] at hcomp
    rw [← map_pow HahnSeries.C] at hcomp
    exact hcomp

end FormalDefinitions

end Papers.arxiv_2509_00427
