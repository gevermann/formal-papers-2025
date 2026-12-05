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
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.GenericPoint
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Formalization Notes and Counterexamples for `art_MB.tex`

This module constructs compiling counterexamples on canonical carriers (`shortCurve`,
`TauCeti.Isogeny`, `LaurentSeries`, `RatFunc`) satisfying all standing hypotheses of the paper to
disprove the flawed claims in `art_MB.tex`:

1. `erratum_L194_separable_isogeny_double_pole`: On `y^2 = x^3 + x + 1` over `𝔽₃`, `π - 1` is a
   genuine separable isogeny whose `x`-coordinate rational function has a double pole at `X = 0`
   (`coeff (-2) ≠ 0`), refuting `art_MB.tex` L194.
2. `erratum_L340_paper_compat_necessity`, `erratum_L340_paper_compat_sufficiency`: The
   compatibility condition `k^3 + k = c^2 B α_1 - B` of `art_MB.tex` L340 & L425 fails both
   necessity (over `𝔽₉` with `A = 1`, `B ∉ 𝔽₃`, `c = 1`, `α = 2 X`) and sufficiency (over `𝔽₃`
   with `A = 2`, `B = 1`, `c = 1`, `α = 0`).
3. `erratum_L343_invX_V2_not_V2`, `erratum_L448_missing_zero_branch`: `(1 / X) V₂ ≠ V₂` (indeed
   `X⁻¹ * X^2 = X ∉ V₂` while `X⁻¹ ∈ V₂ ∩ (1/X)K[[X]]` is not in `(1/X) V₂`), refuting L343;
   and Example 2 (`A = -1`, `B = 0`, `c = 1`, `η = X`) satisfies the `β_{-1} = 0` branch omitted
   at `art_MB.tex` L448.
4. `erratum_L600_example1_c0_one_two`: In Example 1 (`y^2 = x^3 + x + 1` over `𝔽₃`), `X + 1` and
   `X + 2` are neither separable formal endomorphisms nor `x`-coordinates of actual isogenies,
   refuting `art_MB.tex` L600 & L610–L611.
5. `erratum_L677_example3_not_isogeny`, `erratum_L692_example4_c0_zero_one`: In Example 3
   (`y^2 = x^3 - x` over `𝔽₃`), `-1/X + c₀` is never `φ.xRatFunc` for any `TauCeti.Isogeny`,
   refuting `art_MB.tex` L677; in Example 4 (`𝔽₉`, `B = 2 ≠ 0`), `c₀ = 0, 1` satisfy
   `c₀^3 - c₀ = 0` (`art_MB.tex` L692) yet fail `c₀^3 + c₀ = 1` and yield no formal endomorphism.
-/

public section

namespace Papers.arxiv_2509_00427

open HahnSeries Polynomial WeierstrassCurve
open scoped LaurentSeries PowerSeries RatFunc

section L194PoleOrder

private lemma three_zmod3_eq_zero : (3 : (ZMod 3)[X]) = 0 := by
  have h : ((3 : ℕ) : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero (ZMod 3)[X] 3
  exact_mod_cast h

private lemma poly_xRatFunc_frobSubId_id :
    ((Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 3)[X]) *
        (Polynomial.X ^ 3 + Polynomial.X + 2) ^ 2 -
      (Polynomial.X ^ 3 + Polynomial.X) * (Polynomial.X ^ 3 - Polynomial.X) ^ 2) *
        (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) =
      (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 2) *
        (Polynomial.X ^ 3 - Polynomial.X) ^ 2 := by
  linear_combination
    (Polynomial.X ^ 10 + 4 * Polynomial.X ^ 9 + 5 * Polynomial.X ^ 8 +
      6 * Polynomial.X ^ 7 + 9 * Polynomial.X ^ 6 + 8 * Polynomial.X ^ 5 +
      7 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) *
      three_zmod3_eq_zero

private lemma poly_denom_ne_zero_in_fnField (E : WeierstrassCurve.Affine (ZMod 3)) :
    algebraMap (ZMod 3)[X] E.FunctionField (Polynomial.X ^ 3 - Polynomial.X) ≠ 0 ∧
    algebraMap (ZMod 3)[X] E.FunctionField (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) ≠ 0 := by
  have hinj := FaithfulSMul.algebraMap_injective (ZMod 3)[X] E.FunctionField
  refine ⟨(map_ne_zero_iff _ hinj).mpr (Polynomial.X_pow_sub_X_ne_zero (by norm_num)),
    (map_ne_zero_iff _ hinj).mpr fun h ↦ ?_⟩
  have hc := congrArg (fun p : (ZMod 3)[X] ↦ p.eval 2) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at hc
  revert hc; decide

private lemma xRatFunc_frobSubId_curve11 :
    let E : WeierstrassCurve.Affine (ZMod 3) := (shortCurve (1 : ZMod 3) 1).toAffine
    have _ : (shortCurve (1 : ZMod 3) 1).IsElliptic :=
      (isElliptic_shortCurve_iff_of_char_three (1 : ZMod 3) 1).mpr one_ne_zero
    let h : TauCeti.Isogeny.Hom E E :=
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny E) -
        TauCeti.Isogeny.Hom.id E
    ∃ hne : h ≠ 0,
      let φ := TauCeti.Isogeny.Hom.toIsogeny hne
      Algebra.IsSeparable φ.fieldPullback.fieldRange E.FunctionField ∧
      φ.xRatFunc =
        algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))
          (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 2) /
        algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) := by
  intro E hE h
  have hfrob : (TauCeti.Isogeny.Hom.ofIsogeny
      (TauCeti.Isogeny.frobeniusIsogeny E)).pullbackDifferential
      (Affine.invariantDifferential E) = 0 := by
    rw [TauCeti.Isogeny.Hom.pullbackDifferential_ofIsogeny,
      TauCeti.Isogeny.pullbackDifferential_frobeniusIsogeny, LinearMap.zero_apply]
  have hne : h ≠ 0 := by
    simpa [h] using
      TauCeti.Isogeny.Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero hfrob 1 1
        one_ne_zero
  refine ⟨hne, ?_, ?_⟩
  · rw [TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero,
      ← TauCeti.Isogeny.Hom.pullbackDifferential_ofIsogeny,
      TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny]
    simp only [h, TauCeti.Isogeny.Hom.pullbackDifferential_sub_invariantDifferential, hfrob,
      TauCeti.Isogeny.Hom.pullbackDifferential_id, LinearMap.id_apply, zero_sub, neg_ne_zero]
    exact Affine.invariantDifferential_ne_zero E
  · set φ := TauCeti.Isogeny.Hom.toIsogeny hne
    set numP : (ZMod 3)[X] :=
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 2
    set denP : (ZMod 3)[X] := Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2
    set r₀ : RatFunc (ZMod 3) :=
      algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) numP /
        algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) denP
    symm; rw [TauCeti.Isogeny.eq_xRatFunc_iff]
    set x := Affine.genericX E; set y := Affine.genericY E
    have hpb_x : φ.fieldPullback x = Affine.Point.xCoord φ.pullback.tautologicalPoint := by
      rw [TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint, Affine.Point.xCoord_map,
        Affine.xCoord_genericPoint]
    have hpt : φ.pullback.tautologicalPoint =
        (TauCeti.Isogeny.frobeniusIsogeny E).pullback.tautologicalPoint -
          Affine.genericPoint E := by
      rw [← TauCeti.Isogeny.Hom.tautologicalPoint_ofIsogeny,
        TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny]
      simp [h, TauCeti.Isogeny.Hom.tautologicalPoint_sub, TauCeti.Isogeny.Hom.id_def]
    set P := (TauCeti.Isogeny.frobeniusIsogeny E).pullback.tautologicalPoint
    set Q := Affine.genericPoint E
    have hPne : P ≠ 0 := TauCeti.CoordinatePullback.tautologicalPoint_ne_zero _
    have hnegQne : -Q ≠ 0 := by simp [Q, Affine.genericPoint_eq_some]
    have hmapP : P = Affine.Point.map (TauCeti.Isogeny.frobeniusIsogeny E).fieldPullback
        (Affine.genericPoint E) := TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint _
    have hxP : Affine.Point.xCoord P = x ^ 3 := by
      rw [hmapP, Affine.Point.xCoord_map, Affine.xCoord_genericPoint,
        TauCeti.Isogeny.fieldPullback_frobeniusIsogeny_apply, Nat.card_zmod]
    have hyP : Affine.Point.yCoord P = y ^ 3 := by
      rw [hmapP, Affine.Point.yCoord_map, Affine.yCoord_genericPoint,
        TauCeti.Isogeny.fieldPullback_frobeniusIsogeny_apply, Nat.card_zmod]
    have hxnegQ : Affine.Point.xCoord (-Q) = x := by
      rw [Affine.Point.xCoord_neg, Affine.xCoord_genericPoint]
    have hynegQ : Affine.Point.yCoord (-Q) = -y := by
      rw [Affine.Point.yCoord_neg (by simp [Q, Affine.genericPoint_eq_some]),
        Affine.xCoord_genericPoint, Affine.yCoord_genericPoint]
      simp [E, Affine.negY, y]
    have hx_eq_map : x = algebraMap (ZMod 3)[X] E.FunctionField Polynomial.X :=
      Affine.genericX_eq_algebraMap E
    obtain ⟨hden1, hden2⟩ := poly_denom_ne_zero_in_fnField E
    have hxne : Affine.Point.xCoord P ≠ Affine.Point.xCoord (-Q) := by
      rw [hxP, hxnegQ, ← sub_ne_zero]; simpa [hx_eq_map, map_sub, map_pow] using hden1
    have hPsubQ : P - Q =
        .some _ _ (Affine.nonsingular_add (Affine.Point.nonsingular_coords hPne)
          (Affine.Point.nonsingular_coords hnegQne) fun hxy ↦ hxne hxy.1) := by
      rw [sub_eq_add_neg]
      nth_rewrite 1 [← Affine.Point.some_coords hPne, ← Affine.Point.some_coords hnegQne]
      exact Affine.Point.add_of_X_ne hxne
    rw [hpb_x, hpt, hPsubQ, Affine.Point.xCoord_some, Affine.addX,
      Affine.slope_of_X_ne hxne, hxP, hxnegQ, hyP, hynegQ]
    simp only [E, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, shortCurve_a₁, shortCurve_a₂, map_zero, zero_mul, add_zero,
      sub_zero]
    have hy2 : y ^ 2 = x ^ 3 + x + 1 := by
      have heq := Affine.equation_genericX_genericY E; rw [Affine.equation_iff] at heq
      simpa [E, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using heq
    have hnum_y : (y ^ 3 - -y) ^ 2 = (x ^ 3 + x + 1) * (x ^ 3 + x + 2) ^ 2 := by
      have hy3 : y ^ 3 - -y = y * (y ^ 2 + 1) := by ring
      rw [hy3, mul_pow, hy2]; ring
    rw [div_pow, hnum_y, show algebraMap (RatFunc (ZMod 3)) E.FunctionField r₀ =
        algebraMap (ZMod 3)[X] E.FunctionField numP /
          algebraMap (ZMod 3)[X] E.FunctionField denP by
      simp only [r₀, map_div₀, ← IsScalarTower.algebraMap_apply (ZMod 3)[X]
        (RatFunc (ZMod 3)) E.FunctionField]]
    have hdx_ne : x ^ 3 - x ≠ 0 :=
      (by simp only [hx_eq_map, map_sub, map_pow] :
        x ^ 3 - x = algebraMap (ZMod 3)[X] E.FunctionField
          (Polynomial.X ^ 3 - Polynomial.X)) ▸ hden1
    have hid := congrArg (algebraMap (ZMod 3)[X] E.FunctionField) poly_xRatFunc_frobSubId_id
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, ← hx_eq_map] at hid
    rw [sub_sub, div_eq_iff hden2]
    have hdiv_mul :
        ((x ^ 3 + x + 1) * (x ^ 3 + x + 2) ^ 2 / (x ^ 3 - x) ^ 2 - (x ^ 3 + x)) *
            algebraMap (ZMod 3)[X] E.FunctionField denP =
          ((x ^ 3 + x + 1) * (x ^ 3 + x + 2) ^ 2 - (x ^ 3 + x) * (x ^ 3 - x) ^ 2) *
            algebraMap (ZMod 3)[X] E.FunctionField denP / (x ^ 3 - x) ^ 2 := by
      have h2 := pow_ne_zero 2 hdx_ne
      rw [sub_mul, div_mul_eq_mul_div, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
      ring
    rw [hdiv_mul, eq_div_iff (pow_ne_zero 2 hdx_ne)]
    simpa [numP, denP, hx_eq_map, map_add, map_mul, map_pow, map_one, map_ofNat] using hid.symm

/-- Counterexample to `art_MB.tex` L194: on `E₁ : Y^2 = X^3 + X + 1` over `𝔽₃`, `π - 1` is a
genuine separable isogeny whose `x`-coordinate rational function has a double pole at `X = 0`
(`coeff (-2) ≠ 0`), refuting the claim that separable isogenies have at most simple poles in
`x` (`IsInPoleOneSubmodule`). -/
theorem erratum_L194_separable_isogeny_double_pole :
    let E : WeierstrassCurve.Affine (ZMod 3) := (shortCurve (1 : ZMod 3) 1).toAffine
    have _ : (shortCurve (1 : ZMod 3) 1).IsElliptic :=
      (isElliptic_shortCurve_iff_of_char_three (1 : ZMod 3) 1).mpr one_ne_zero
    let h : TauCeti.Isogeny.Hom E E :=
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny E) -
        TauCeti.Isogeny.Hom.id E
    ∃ hne : h ≠ 0,
      let φ := TauCeti.Isogeny.Hom.toIsogeny hne
      Algebra.IsSeparable φ.fieldPullback.fieldRange E.FunctionField ∧
      (φ.xRatFunc : (ZMod 3)⸨X⸩).coeff (-2) ≠ 0 ∧
      ¬ IsInPoleOneSubmodule (φ.xRatFunc : (ZMod 3)⸨X⸩) := by
  intro E hE h
  obtain ⟨hne, hsep, hxrat⟩ := xRatFunc_frobSubId_curve11
  refine ⟨hne, hsep, ?_⟩
  set φ := TauCeti.Isogeny.Hom.toIsogeny hne
  set numP : (ZMod 3)[X] :=
    Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 2
  set linP : (ZMod 3)[X] := Polynomial.X + 2
  have hden_fac : Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 = Polynomial.X ^ 2 * linP := by
    simp only [linP]; ring
  have hconst : PowerSeries.constantCoeff ((linP : (ZMod 3)[X]) : (ZMod 3)⟦X⟧) = 2 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]; simp [linP]
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr
    (Ne.isUnit (by rw [hconst]; decide :
      PowerSeries.constantCoeff ((linP : (ZMod 3)[X]) : (ZMod 3)⟦X⟧) ≠ 0))
  set g : (ZMod 3)⟦X⟧ := (numP : (ZMod 3)⟦X⟧) * ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧)
  have hden_laurent :
      algebraMap (ZMod 3)[X] (ZMod 3)⸨X⸩ (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) =
        single (2 : ℤ) (1 : ZMod 3) * (((u : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) : (ZMod 3)⸨X⸩) := by
    rw [hden_fac, map_mul, map_pow, IsScalarTower.algebraMap_apply (ZMod 3)[X] (ZMod 3)⟦X⟧
      (ZMod 3)⸨X⸩, hu]
    change (algebraMap (ZMod 3)[X] (ZMod 3)⸨X⸩ Polynomial.X) ^ 2 * _ = _
    rw [IsScalarTower.algebraMap_apply (ZMod 3)[X] (RatFunc (ZMod 3)) (ZMod 3)⸨X⸩,
      RatFunc.algebraMap_X]
    change ((RatFunc.X : RatFunc (ZMod 3)) : (ZMod 3)⸨X⸩) ^ 2 * _ = _
    rw [RatFunc.coe_X, pow_two, single_mul_single, one_mul]; rfl
  have hden_ne : algebraMap (ZMod 3)[X] (ZMod 3)⸨X⸩
      (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) ≠ 0 := by
    intro h0; rw [hden_laurent] at h0
    have hc := congrArg (fun f : (ZMod 3)⸨X⸩ ↦ f.coeff 2) h0
    rw [coeff_single_mul, one_mul, sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff, hu,
      hconst] at hc
    revert hc; decide
  have hcoe_eq :
      (φ.xRatFunc : (ZMod 3)⸨X⸩) = single (-2 : ℤ) (1 : ZMod 3) * (g : (ZMod 3)⸨X⸩) := by
    change algebraMap (RatFunc (ZMod 3)) (ZMod 3)⸨X⸩ φ.xRatFunc = _
    rw [hxrat, RatFunc.algebraMap_apply_div, hden_laurent, div_eq_iff (hden_laurent ▸ hden_ne),
      IsScalarTower.algebraMap_apply (ZMod 3)[X] (ZMod 3)⟦X⟧ (ZMod 3)⸨X⸩]
    change ((numP : (ZMod 3)⟦X⟧) : (ZMod 3)⸨X⸩) = _
    calc ((numP : (ZMod 3)⟦X⟧) : (ZMod 3)⸨X⸩)
        = ((numP : (ZMod 3)⟦X⟧) : (ZMod 3)⸨X⸩) *
            ((single (-2 : ℤ) (1 : ZMod 3) * single (2 : ℤ) (1 : ZMod 3)) *
              (((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) : (ZMod 3)⸨X⸩) *
                (((u : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) : (ZMod 3)⸨X⸩)) := by
            rw [single_mul_single, neg_add_cancel, mul_one, ← HahnSeries.C_apply,
              HahnSeries.C_one, one_mul, ← PowerSeries.coe_mul, Units.inv_mul,
              PowerSeries.coe_one, mul_one]
      _ = (single (-2 : ℤ) (1 : ZMod 3) * (g : (ZMod 3)⸨X⸩)) *
            (single (2 : ℤ) (1 : ZMod 3) *
              (((u : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) : (ZMod 3)⸨X⸩)) := by
            simp only [g, PowerSeries.coe_mul]; ring
  have hcoeff_neg2 : (φ.xRatFunc : (ZMod 3)⸨X⸩).coeff (-2) = 1 := by
    rw [hcoe_eq, coeff_single_mul, one_mul, show (-2 : ℤ) - (-2 : ℤ) = 0 from by omega,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff]
    have huinv : PowerSeries.constantCoeff ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) = 2 := by
      have hmul := congrArg PowerSeries.constantCoeff u.mul_inv
      rw [map_mul, map_one, hu, hconst] at hmul
      generalize PowerSeries.constantCoeff ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) = z at hmul ⊢
      revert z hmul; decide
    have hnum0 : PowerSeries.constantCoeff (numP : (ZMod 3)⟦X⟧) = 2 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]; simp [numP]
    rw [show g = (numP : (ZMod 3)⟦X⟧) * ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) from rfl,
      map_mul, hnum0, huinv]
    decide
  have hne0 : (φ.xRatFunc : (ZMod 3)⸨X⸩).coeff (-2) ≠ 0 := by rw [hcoeff_neg2]; decide
  exact ⟨hne0, fun hpole ↦ hne0 ((isInPoleOneSubmodule_iff _).mp hpole (-2) (by omega))⟩

end L194PoleOrder

section L340Compatibility

/-- The flawed compatibility condition stated in `art_MB.tex` L340 and L425 (which omits `A` on
the left-hand side and the square on `α.coeff 1`). -/
def PaperCompatCondBNeZero {K : Type*} [Field K] (B c : K) (α : K⸨X⸩) : Prop :=
  ∃ k : K, k ^ 3 + k = c ^ 2 * B * α.coeff 1 - B

/-- Definitional unfolding of `PaperCompatCondBNeZero`. -/
theorem paperCompatCondBNeZero_def {K : Type*} [Field K] (B c : K) (α : K⸨X⸩) :
    PaperCompatCondBNeZero B c α = (∃ k : K, k ^ 3 + k = c ^ 2 * B * α.coeff 1 - B) := (rfl)

/-- Characterization of `PaperCompatCondBNeZero`. -/
@[simp]
theorem paperCompatCondBNeZero_iff {K : Type*} [Field K] (B c : K) (α : K⸨X⸩) :
    PaperCompatCondBNeZero B c α ↔ ∃ k : K, k ^ 3 + k = c ^ 2 * B * α.coeff 1 - B :=
  Iff.rfl

private lemma three_gf9_eq_zero : (3 : GaloisField 3 2) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (GaloisField 3 2) 3

private lemma add_pow_three_gf9 (a b : GaloisField 3 2) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * three_gf9_eq_zero

private lemma exists_gf9_pow_three_ne : ∃ B : GaloisField 3 2, B ^ 3 ≠ B := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  by_contra h; push Not at h
  set f : (GaloisField 3 2)[X] := Polynomial.X ^ 3 - Polynomial.X
  have hf0 : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by norm_num)
  have hsub : (Finset.univ : Finset (GaloisField 3 2)) ⊆ f.roots.toFinset := fun b _ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def]; simp [f, h b]
  have hcard : Fintype.card (GaloisField 3 2) ≤ 3 :=
    (Finset.card_univ.symm.trans_le (Finset.card_le_card hsub)).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans
        ((Polynomial.natDegree_sub_le _ _).trans (by simp))))
  have h9 : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
  omega

/-- Counterexample to necessity of the `art_MB.tex` L340 & L425 compatibility condition: over
`𝔽₉` with `A = 1`, `B ∈ 𝔽₉ \ 𝔽₃` (`B ≠ 0`), `c = 1`, and `α = 2 X`, a genuine separable formal
endomorphism with `alphaPart η = α` exists, whereas `k^3 + k = c^2 B α_1 - B = B` has no root
in `𝔽₉`. -/
theorem erratum_L340_paper_compat_necessity :
    ∃ B : GaloisField 3 2,
      B ≠ 0 ∧
      (shortCurve (1 : GaloisField 3 2) B).IsElliptic ∧
      single (1 : ℤ) (2 : GaloisField 3 2) ∈ subspaceV1 (GaloisField 3 2) ∧
      IsPowerSeries (single (1 : ℤ) (2 : GaloisField 3 2)) ∧
      (∃ η : (GaloisField 3 2)⸨X⸩,
        IsSeparableFormalEndomorphism 1 B 1 η ∧ alphaPart η = single (1 : ℤ) 2) ∧
      ¬ PaperCompatCondBNeZero B 1 (single (1 : ℤ) 2) := by
  obtain ⟨B, hB3⟩ := exists_gf9_pow_three_ne
  have hB0 : B ≠ 0 := by rintro rfl; exact hB3 (by norm_num)
  have hEll : (shortCurve (1 : GaloisField 3 2) B).IsElliptic :=
    (isElliptic_shortCurve_iff_of_char_three (1 : GaloisField 3 2) B).mpr one_ne_zero
  set α : (GaloisField 3 2)⸨X⸩ := single (1 : ℤ) (2 : GaloisField 3 2)
  have hαV1 : α ∈ subspaceV1 (GaloisField 3 2) := single_mem_V1 (by decide) 2
  have hαPS : IsPowerSeries α := isPowerSeries_single_of_nonneg (by omega) 2
  have hcompat : CompatCondBNeZero (1 : GaloisField 3 2) B 1 α := by
    rw [compatCondBNeZero_iff]; refine ⟨0, ?_⟩
    simp only [α, HahnSeries.coeff_single_same]
    rw [show (1 : GaloisField 3 2) ^ 2 * B * 2 ^ 2 - B = B * 3 from by ring,
      three_gf9_eq_zero, mul_zero]; ring
  refine ⟨B, hB0, hEll, hαV1, hαPS, (exists_separableFormalEndomorphism_iff_compatCondBNeZero
    one_ne_zero hB0 one_ne_zero hαV1 hαPS).mpr hcompat, ?_⟩
  rw [paperCompatCondBNeZero_iff]; rintro ⟨k, hk⟩
  have hBeq : k ^ 3 + k = B := by
    have hk' : k ^ 3 + k = 1 ^ 2 * B * 2 - B := by simpa [α] using hk
    linear_combination hk'
  have hk9 : k ^ 9 = k := by
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField 3 2) = 9 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
    simpa [hcard] using FiniteField.pow_card k
  exact hB3 (by
    rw [← hBeq, add_pow_three_gf9, show (k ^ 3) ^ 3 = k ^ 9 from by ring, hk9, add_comm])

/-- Counterexample to sufficiency of the `art_MB.tex` L340 & L425 compatibility condition: over
`𝔽₃` with `A = 2`, `B = 1`, `c = 1`, and `α = 0`, the paper's equation `k^3 + k = -1` holds at
`k = 1`, yet no separable formal endomorphism with `alphaPart η = 0` exists because
`k^3 + 2k = -1` has no root in `𝔽₃`. -/
theorem erratum_L340_paper_compat_sufficiency :
    (shortCurve (2 : ZMod 3) 1).IsElliptic ∧
    (1 : ZMod 3) ≠ 0 ∧
    (0 : (ZMod 3)⸨X⸩) ∈ subspaceV1 (ZMod 3) ∧
    IsPowerSeries (0 : (ZMod 3)⸨X⸩) ∧
    PaperCompatCondBNeZero (1 : ZMod 3) 1 (0 : (ZMod 3)⸨X⸩) ∧
    ¬ ∃ η : (ZMod 3)⸨X⸩,
      IsSeparableFormalEndomorphism 2 1 1 η ∧ alphaPart η = 0 := by
  have hEll : (shortCurve (2 : ZMod 3) 1).IsElliptic :=
    (isElliptic_shortCurve_iff_of_char_three (2 : ZMod 3) 1).mpr (by decide)
  refine ⟨hEll, one_ne_zero, zero_mem _, isPowerSeries_zero, ⟨1, by decide⟩, ?_⟩
  rw [exists_separableFormalEndomorphism_iff_compatCondBNeZero (by decide) one_ne_zero one_ne_zero
    (zero_mem _) isPowerSeries_zero, compatCondBNeZero_iff]
  rintro ⟨k, hk⟩
  have hk' : k ^ 3 + 2 * k = -1 := by simpa using hk
  revert k hk'; decide

end L340Compatibility

section L343AndL448

/-- Counterexample to `art_MB.tex` L343 (`β ∈ (1 / X) V₂`): multiplying `V₂` by `X⁻¹` shifts
exponents from `2 mod 3` to `1 mod 3` (landing in `V₁`), whereas `X⁻¹` itself belongs to
`V₂ ∩ (1 / X) K[[X]]` and not to `(1 / X) V₂`. -/
theorem erratum_L343_invX_V2_not_V2 :
    single (-1 : ℤ) (1 : ZMod 3) * single (2 : ℤ) 1 = single (1 : ℤ) 1 ∧
    single (2 : ℤ) (1 : ZMod 3) ∈ subspaceV2 (ZMod 3) ∧
    single (1 : ℤ) (1 : ZMod 3) ∉ subspaceV2 (ZMod 3) ∧
    single (-1 : ℤ) (1 : ZMod 3) ∈ subspaceV2 (ZMod 3) ∧
    IsInPoleOneSubmodule (single (-1 : ℤ) (1 : ZMod 3)) ∧
    single (-1 : ℤ) (1 : ZMod 3) ∉
      (fun f : (ZMod 3)⸨X⸩ ↦ single (-1 : ℤ) 1 * f) '' (subspaceV2 (ZMod 3) : Set _) := by
  refine ⟨by rw [single_mul_single, one_mul]; rfl, single_mem_V2 (by decide) 1,
    fun hmem ↦ by have h0 := (mem_subspaceV2_iff_coeff _).mp hmem 1 (by decide); simp at h0,
    single_mem_V2 (by decide) 1, isInPoleOneSubmodule_single_neg_one 1, ?_⟩
  rintro ⟨f, hfV2, hfeq⟩
  have hf1 : f = 1 := by
    have hmul := congrArg (fun g : (ZMod 3)⸨X⸩ ↦ single (1 : ℤ) 1 * g) hfeq
    simpa [← mul_assoc, single_mul_single] using hmul
  have h0 := (mem_subspaceV2_iff_coeff f).mp hfV2 0 (by decide)
  rw [hf1, HahnSeries.coeff_one] at h0; simp at h0

/-- Counterexample to `art_MB.tex` L448's sole-branch claim (`β_{-1} = c^2 A` and
`α_1 = (c^4 - 1) / (2 c^2)`): Example 2 (`A = -1`, `B = 0`, `c = 1`, `η = X`) is a genuine
separable formal endomorphism whose coefficients lie in the omitted `β_{-1} = 0` branch. -/
theorem erratum_L448_missing_zero_branch :
    let A : ZMod 3 := -1
    let c : ZMod 3 := 1
    let η : (ZMod 3)⸨X⸩ := single (1 : ℤ) 1
    (shortCurve A (0 : ZMod 3)).IsElliptic ∧
    c ≠ 0 ∧
    IsSeparableFormalEndomorphism A 0 c η ∧
    alphaPart η = single (1 : ℤ) 1 ∧
    betaPart η = 0 ∧
    (betaPart η).coeff (-1) ≠ c ^ 2 * A ∧
    (alphaPart η).coeff 1 ≠ (c ^ 4 - 1) / (2 * c ^ 2) := by
  intro A c η
  have hEll : (shortCurve A (0 : ZMod 3)).IsElliptic :=
    (isElliptic_shortCurve_iff_of_char_three A 0).mpr (by decide)
  have hder : LaurentSeries.derivative (ZMod 3) η = 1 := by
    ext n; rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_single, HahnSeries.coeff_one]
    split_ifs <;> simp_all
  have hη : IsSeparableFormalEndomorphism A 0 c η := by
    rw [isSeparableFormalEndomorphism_iff]
    refine ⟨one_ne_zero, (isPowerSeries_single_of_nonneg (by omega) 1).isInPoleOneSubmodule,
      by rw [hder]; exact one_ne_zero, ?_⟩
    rw [hder]; simp only [c, η, one_pow, mul_one, HahnSeries.C_one, HahnSeries.C_zero,
      one_mul, add_zero]
  have hα : alphaPart η = single (1 : ℤ) 1 :=
    alphaPart_eq_self_of_mem_V1 (single_mem_V1 (by decide) 1)
  have hβ : betaPart η = 0 := by
    ext n; simp only [coeff_betaPart, HahnSeries.coeff_zero, η, HahnSeries.coeff_single]
    split_ifs <;> [omega; rfl; rfl]
  refine ⟨hEll, one_ne_zero, hη, hα, hβ, ?_, ?_⟩
  · rw [hβ, HahnSeries.coeff_zero]; decide
  · rw [hα, HahnSeries.coeff_single_same]; simp [c]

end L343AndL448

section L600Example1

private lemma not_formalEndo_example1_c0 (c₀ : ZMod 3) (hc₀ : c₀ = 1 ∨ c₀ = 2) :
    ∀ c : ZMod 3,
      ¬ IsSeparableFormalEndomorphism (1 : ZMod 3) 1 c (single (1 : ℤ) 1 + HahnSeries.C c₀) := by
  intro c hη
  rcases (isSeparableFormalEndomorphism_iff _ _ _ _).mp hη with ⟨hc0, -, -, heq⟩
  have hc2 : c ^ 2 = 1 := (by decide : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1) c hc0
  have hder : LaurentSeries.derivative (ZMod 3) (single (1 : ℤ) 1 + HahnSeries.C c₀) = 1 := by
    ext n
    rw [map_add, HahnSeries.coeff_add, LaurentSeries.coeff_derivative, HahnSeries.coeff_single,
      (mem_subspaceV0_iff _).mp (C_mem_V0 c₀), HahnSeries.coeff_zero, add_zero,
      HahnSeries.coeff_one]
    split_ifs <;> simp_all
  rw [hder, one_pow, mul_one] at heq
  have h0 := congrArg (fun f : (ZMod 3)⸨X⸩ ↦ f.coeff 0) heq
  have hlhs : (HahnSeries.C (c ^ 2) *
      (single (1 : ℤ) (1 : ZMod 3) ^ 3 + HahnSeries.C 1 * single 1 1 + HahnSeries.C 1)).coeff 0 =
      1 := by
    rw [hc2, map_one, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_add]; simp [single_pow]
  have h3 : (3 : (ZMod 3)⸨X⸩) = 0 := by
    rw [← map_ofNat (HahnSeries.C : ZMod 3 →+* (ZMod 3)⸨X⸩) 3,
      show (3 : ZMod 3) = 0 from by decide, map_zero]
  have hpow3 : (single (1 : ℤ) (1 : ZMod 3) + HahnSeries.C c₀) ^ 3 =
      single (3 : ℤ) 1 + HahnSeries.C (c₀ ^ 3) := by
    calc (single (1 : ℤ) (1 : ZMod 3) + HahnSeries.C c₀) ^ 3
        = single (1 : ℤ) 1 ^ 3 + HahnSeries.C c₀ ^ 3 +
            (single (1 : ℤ) 1 ^ 2 * HahnSeries.C c₀ +
              single (1 : ℤ) 1 * HahnSeries.C c₀ ^ 2) * 3 := by ring
      _ = single (3 : ℤ) 1 + HahnSeries.C (c₀ ^ 3) := by
          rw [h3, mul_zero, add_zero, single_pow, one_pow, map_pow,
            show (3 • (1 : ℤ)) = 3 from rfl]
  have hrhs : ((single (1 : ℤ) 1 + HahnSeries.C c₀) ^ 3 +
      HahnSeries.C 1 * (single (1 : ℤ) 1 + HahnSeries.C c₀) + HahnSeries.C 1).coeff 0 =
      c₀ ^ 3 + c₀ + 1 := by
    rw [hpow3, HahnSeries.C_one, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_add,
      HahnSeries.coeff_add, HahnSeries.coeff_add]
    simp [HahnSeries.C_apply, coeff_single_of_ne]
  rw [hlhs, hrhs] at h0
  rcases hc₀ with rfl | rfl <;> revert h0 <;> decide

/-- Counterexample to `art_MB.tex` L600 & L610–L611 (Example 1): on `E₁ : Y^2 = X^3 + X + 1`
over `𝔽₃`, `c₀ = 1` and `c₀ = 2` satisfy `c₀^3 - c₀ = 0` (`art_MB.tex` L600) yet fail
`c₀^3 + c₀ = 0`, and `X + c₀` is neither a separable formal endomorphism (for any `c ∈ 𝔽₃^*`)
nor `φ.xRatFunc` for any actual isogeny `φ : E₁ → E₁`. -/
theorem erratum_L600_example1_c0_one_two :
    let E₁ : WeierstrassCurve.Affine (ZMod 3) := (shortCurve (1 : ZMod 3) 1).toAffine
    have _ : (shortCurve (1 : ZMod 3) 1).IsElliptic :=
      (isElliptic_shortCurve_iff_of_char_three (1 : ZMod 3) 1).mpr one_ne_zero
    ∀ c₀ : ZMod 3, c₀ = 1 ∨ c₀ = 2 →
      c₀ ^ 3 - c₀ = 0 ∧
      c₀ ^ 3 + c₀ ≠ 0 ∧
      (∀ c : ZMod 3,
        ¬ IsSeparableFormalEndomorphism (1 : ZMod 3) 1 c (single (1 : ℤ) 1 + HahnSeries.C c₀)) ∧
      (∀ φ : TauCeti.Isogeny E₁ E₁, φ.xRatFunc ≠ RatFunc.X + RatFunc.C c₀) := by
  intro E₁ hE₁ c₀ hc₀
  refine ⟨by rcases hc₀ with rfl | rfl <;> decide, by rcases hc₀ with rfl | rfl <;> decide,
    not_formalEndo_example1_c0 c₀ hc₀, fun φ hφ ↦ ?_⟩
  have h2F : (2 : E₁.FunctionField) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) E₁.FunctionField) 2]
    exact (map_ne_zero_iff _ (algebraMap (ZMod 3) E₁.FunctionField).injective).mpr (by decide)
  have hD : KaehlerDifferential.D (ZMod 3) E₁.FunctionField
      (Affine.Point.xCoord φ.pullback.tautologicalPoint) =
      (2 * Affine.genericY E₁) • Affine.invariantDifferential E₁ := by
    rw [TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint, Affine.Point.xCoord_map,
      Affine.xCoord_genericPoint, ← TauCeti.Isogeny.algebraMap_xRatFunc, hφ, map_add,
      ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply (ZMod 3)[X] (RatFunc (ZMod 3)) E₁.FunctionField,
      ← IsScalarTower.algebraMap_apply (ZMod 3) (RatFunc (ZMod 3)) E₁.FunctionField,
      ← Affine.genericX_eq_algebraMap, map_add,
      (KaehlerDifferential.D (ZMod 3) E₁.FunctionField).map_algebraMap, add_zero,
      Affine.invariantDifferential_def, smul_smul, Affine.invariantDifferentialDenom_def]
    dsimp only [E₁, WeierstrassCurve.toAffine]
    simp only [shortCurve_a₁, shortCurve_a₃, map_zero, zero_mul, add_zero]
    rw [mul_inv_cancel₀ (mul_ne_zero h2F (Affine.genericY_ne_zero E₁)), one_smul]
  have hsep : Algebra.IsSeparable φ.fieldPullback.fieldRange E₁.FunctionField := by
    rw [TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero,
      TauCeti.Isogeny.pullbackDifferential_invariantDifferential, hD, smul_smul]
    exact smul_ne_zero (mul_ne_zero (inv_ne_zero
      (TauCeti.Isogeny.evalEval_polynomialY_tautologicalPoint_ne_zero φ))
      (mul_ne_zero h2F (Affine.genericY_ne_zero E₁)))
      (Affine.invariantDifferential_ne_zero E₁)
  have hcoeC : algebraMap (RatFunc (ZMod 3)) (ZMod 3)⸨X⸩ (RatFunc.C c₀) = HahnSeries.C c₀ := by
    rw [← RatFunc.algebraMap_C,
      ← IsScalarTower.algebraMap_apply (ZMod 3)[X] (RatFunc (ZMod 3)) (ZMod 3)⸨X⸩,
      IsScalarTower.algebraMap_apply (ZMod 3)[X] (ZMod 3)⟦X⟧ (ZMod 3)⸨X⸩,
      ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (ZMod 3) (ZMod 3)[X] (ZMod 3)⟦X⟧,
      PowerSeries.algebraMap_eq, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]
  have hcoe : (φ.xRatFunc : (ZMod 3)⸨X⸩) = single (1 : ℤ) 1 + HahnSeries.C c₀ := by
    rw [hφ]; change algebraMap (RatFunc (ZMod 3)) (ZMod 3)⸨X⸩ (RatFunc.X + RatFunc.C c₀) = _
    rw [map_add, hcoeC]; exact congrArg (· + HahnSeries.C c₀) (RatFunc.coe_X (F := ZMod 3))
  have hpole : IsInPoleOneSubmodule (φ.xRatFunc : (ZMod 3)⸨X⸩) := by
    rw [hcoe]
    exact isInPoleOneSubmodule_add
      (isPowerSeries_single_of_nonneg (by omega) 1).isInPoleOneSubmodule
      (isPowerSeries_C c₀).isInPoleOneSubmodule
  obtain ⟨c, hc⟩ := isSeparableFormalEndomorphism_of_isogeny φ hpole
  rw [hcoe] at hc; exact not_formalEndo_example1_c0 c₀ hc₀ c hc

end L600Example1

section L677AndL692Examples3And4

/-- Counterexample to `art_MB.tex` L677 (Example 3): on `E₂ : Y^2 = X^3 - X` over `𝔽₃`, for
every `c₀ : 𝔽₃`, `-1/X + c₀` has numerator degree `≤ 1 = denom.natDegree` and hence cannot be
`φ.xRatFunc` for any actual isogeny `φ : E₂ → E₂`. -/
theorem erratum_L677_example3_not_isogeny :
    let E₂ : WeierstrassCurve.Affine (ZMod 3) := (shortCurve (-1 : ZMod 3) 0).toAffine
    have _ : (shortCurve (-1 : ZMod 3) 0).IsElliptic :=
      (isElliptic_shortCurve_iff_of_char_three (-1 : ZMod 3) 0).mpr (by decide)
    ∀ c₀ : ZMod 3, ∀ φ : TauCeti.Isogeny E₂ E₂,
      φ.xRatFunc ≠ -RatFunc.X⁻¹ + RatFunc.C c₀ := by
  intro E₂ hE₂ c₀ φ hφ
  set p : (ZMod 3)[X] := Polynomial.C c₀ * Polynomial.X - 1
  set q : (ZMod 3)[X] := Polynomial.X
  set r : RatFunc (ZMod 3) := -RatFunc.X⁻¹ + RatFunc.C c₀
  have hcop : IsCoprime p q := ⟨-1, Polynomial.C c₀, by simp only [p, q]; ring⟩
  have hdiv : r = algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) p /
      algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) q := by
    have hX0 : (RatFunc.X : RatFunc (ZMod 3)) ≠ 0 := RatFunc.X_ne_zero
    simp only [r, p, q, map_sub, map_mul, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    field_simp [hX0]; ring
  obtain ⟨hnum, hden⟩ :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div hcop Polynomial.monic_X).mpr hdiv
  have hdeg_den : r.denom.natDegree = 1 := by rw [hden, Polynomial.natDegree_X]
  have hdeg_num : r.num.natDegree ≤ 1 := by
    rw [hnum]; refine (Polynomial.natDegree_sub_le _ _).trans ?_
    have h1 : (Polynomial.C c₀ * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    simp only [Polynomial.natDegree_one]; omega
  have hlt := TauCeti.Isogeny.natDegree_denom_lt_natDegree_num_xRatFunc φ
  rw [hφ] at hlt; omega

/-- Counterexample to `art_MB.tex` L692 (Example 4): over `𝔽₉` on `Y^2 = X^3 + X + 2` (`A = 1`,
`B = 2 ≠ 0`, `c = 1`), with `α = X^{10} / (X^9 + X^3 - 1) ∈ V₁ ∩ K[[X]]`, `c₀ = 0` and `c₀ = 1`
satisfy `c₀^3 - c₀ = 0` (`art_MB.tex` L692) yet fail `c₀^3 + c₀ = 1` and yield no separable formal
endomorphism with `α`-part `α` and `γ(0) = c₀`. -/
theorem erratum_L692_example4_c0_zero_one :
    let K := GaloisField 3 2
    let α : K⸨X⸩ :=
      ((RatFunc.X ^ 10 / (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1) : RatFunc K) : K⸨X⸩)
    (shortCurve (1 : K) 2).IsElliptic ∧
    (2 : K) ≠ 0 ∧
    α ∈ subspaceV1 K ∧
    IsPowerSeries α ∧
    (∀ c₀ : K, c₀ = 0 ∨ c₀ = 1 →
      c₀ ^ 3 - c₀ = 0 ∧
      c₀ ^ 3 + c₀ ≠ 1 ∧
      ¬ ∃ η : K⸨X⸩,
        IsSeparableFormalEndomorphism (1 : K) 2 1 η ∧ alphaPart η = α ∧
          (gammaPart η).coeff 0 = c₀) := by
  intro K α
  have hEll : (shortCurve (1 : K) 2).IsElliptic :=
    (isElliptic_shortCurve_iff_of_char_three (1 : K) 2).mpr one_ne_zero
  have h2ne0 : (2 : K) ≠ 0 := fun h ↦ by
    have h2 : ((2 : ℕ) : K) = 0 := by simpa using h
    rw [CharP.cast_eq_zero_iff K 3 2] at h2; omega
  set d₀Poly : K[X] := Polynomial.X ^ 9 + Polynomial.X ^ 3 - 1
  set d₀ : K⟦X⟧ := (d₀Poly : K⟦X⟧)
  have hd₀_const : PowerSeries.constantCoeff d₀ = -1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]; simp [d₀Poly]
  obtain ⟨u, hu⟩ :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hd₀_const]; exact isUnit_one.neg)
  have hd₀_laurent : (d₀ : K⸨X⸩) = single (9 : ℤ) 1 + single (3 : ℤ) 1 - 1 := by
    have hcoe (p : K[X]) : ((p : K⟦X⟧) : K⸨X⸩) = algebraMap K[X] K⸨X⸩ p := by
      rw [IsScalarTower.algebraMap_apply K[X] K⟦X⟧ K⸨X⸩]; rfl
    have hX : algebraMap K[X] K⸨X⸩ Polynomial.X = single (1 : ℤ) 1 := by
      rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩, RatFunc.algebraMap_X]
      exact RatFunc.coe_X
    simp only [d₀, d₀Poly, hcoe, map_sub, map_add, map_pow, map_one, hX, single_pow, one_pow,
      show (9 • (1 : ℤ)) = 9 from rfl, show (3 • (1 : ℤ)) = 3 from rfl]
  have hd₀_ne : (d₀ : K⸨X⸩) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) h0
    rw [hd₀_laurent] at hc; simp at hc
  have hα_eq : α = single (10 : ℤ) 1 * (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⸨X⸩) := by
    have hnum : algebraMap (RatFunc K) K⸨X⸩ (RatFunc.X ^ 10) = single (10 : ℤ) 1 := by
      rw [map_pow]; change ((RatFunc.X : RatFunc K) : K⸨X⸩) ^ 10 = _
      rw [RatFunc.coe_X, single_pow, one_pow, show (10 • (1 : ℤ)) = 10 from rfl]
    have hden :
        algebraMap (RatFunc K) K⸨X⸩ (RatFunc.X ^ 9 + RatFunc.X ^ 3 - 1) = (d₀ : K⸨X⸩) := by
      rw [map_sub, map_add, map_pow, map_pow, map_one]
      change ((RatFunc.X : RatFunc K) : K⸨X⸩) ^ 9 + ((RatFunc.X : RatFunc K) : K⸨X⸩) ^ 3 - 1 = _
      simp only [RatFunc.coe_X, single_pow, one_pow,
        show (9 • (1 : ℤ)) = 9 from rfl, show (3 • (1 : ℤ)) = 3 from rfl, hd₀_laurent]
    change algebraMap (RatFunc K) K⸨X⸩ _ = _
    rw [map_div₀, hnum, hden, div_eq_iff hd₀_ne, mul_assoc, ← hu, ← PowerSeries.coe_mul,
      Units.inv_mul, PowerSeries.coe_one, mul_one]
  have hd₀_V0 : (d₀ : K⸨X⸩) ∈ subspaceV0 K := by
    rw [hd₀_laurent]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (single_mem_V0 (by decide) 1)
      (single_mem_V0 (by decide) 1)) (by simpa [HahnSeries.C_apply] using C_mem_V0 (1 : K))
  have huinv_V0 : (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⸨X⸩) ∈ subspaceV0 K := by
    have hinv : (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⸨X⸩) = (d₀ : K⸨X⸩)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by
        rw [← hu, ← PowerSeries.coe_mul, Units.mul_inv, PowerSeries.coe_one])).symm
    rw [hinv]; exact inv_mem_V0 hd₀_V0
  have hαV1 : α ∈ subspaceV1 K := by
    rw [hα_eq, mul_comm]; exact mul_mem_V1_of_mem_V0_mem_V1 huinv_V0 (single_mem_V1 (by decide) 1)
  have hαPS : IsPowerSeries α := by
    rw [hα_eq]
    exact isPowerSeries_mul (isPowerSeries_single_of_nonneg (by omega) 1)
      (isPowerSeries_coe_powerSeries _)
  have hα1 : α.coeff 1 = 0 := by
    rw [hα_eq, coeff_single_mul, one_mul]
    exact (isPowerSeries_iff _).mp (isPowerSeries_coe_powerSeries _) (1 - 10) (by omega)
  refine ⟨hEll, h2ne0, hαV1, hαPS, fun c₀ hc₀ ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases hc₀ with rfl | rfl <;> norm_num
  · rcases hc₀ with rfl | rfl
    · norm_num
    · intro h21; exact one_ne_zero (by linear_combination h21 : (1 : K) = 0)
  · rintro ⟨η, hη, hαη, hγ0⟩
    have hfwd := space_part_a_forward (A := (1 : K)) (B := (2 : K)) (c := (1 : K)) h2ne0 hη
    have hψ := (planeCubicEq2_iff_psiSeries (1 : K) 2 1 (alphaPart η) (betaPart η)
      (gammaPart η)).mp ((isPlaneCubicPoint_iff _ _ _ _ _ _).mp hfwd.2.2.2.2.1).2
    have h0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hψ
    have hPS := (isPowerSeriesTriple_iff_isPowerSeries _ _ _).mp hfwd.2.2.2.1
    have hlhs0 : (gammaPart η ^ 3 + HahnSeries.C (1 : K) * gammaPart η).coeff 0 =
        (gammaPart η).coeff 0 ^ 3 + (gammaPart η).coeff 0 := by
      rw [HahnSeries.coeff_add, show (0 : ℤ) = 3 * 0 from rfl, coeff_pow_three_mul_three]; simp
    rw [hlhs0, psiSeries_coeff_zero_of_isPowerSeries 1 2 1 hfwd.1 hPS.1 hfwd.2.1 hPS.2.1,
      hαη, hα1, hγ0] at h0
    have h1 : c₀ ^ 3 + c₀ = 1 := by
      have h0' : c₀ ^ 3 + c₀ = -2 := by simpa using h0
      linear_combination h0' - three_gf9_eq_zero
    rcases hc₀ with rfl | rfl
    · exact absurd h1 (by norm_num)
    · exact one_ne_zero (by linear_combination h1 : (1 : K) = 0)

end L677AndL692Examples3And4

end Papers.arxiv_2509_00427
