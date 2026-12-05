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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2511_19696.KummerDivisors
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Kummer Differentials, Canonical Divisor, Genus Formula, and Non-Vacuity

This module formalizes the divisor of `dx`, Kähler differential regularity criteria, the
holomorphic differentials `ω_{μ,ν} = x^{ν-1} (g_μ(x) / y^μ) dx`, the Boseck–Kontogeorgis genus
formula `g = ∑_{μ=1}^{n-1} (t^(μ) - 1)`, and a concrete non-vacuity witness
`y^3 = (x - 1)(x - 2)(x - 3)` over `AlgebraicClosure (ZMod 5)` for `arXiv:2511.19696`
("On the de Rham cohomology of cyclic covers"). All theorems rely solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2511.19696».KummerCover.omegaDiff`: the differential
  `ω_{μ,ν} = x^{ν-1} (g_μ(x) / y^μ) dx`.
* `Papers.«arxiv-2511.19696».KummerCover.weilDifferentialOrder_D_x` and
  `weilDifferentialDivisor_D_x_eq`: valuation orders and explicit divisor of `dx`.
* `Papers.«arxiv-2511.19696».KummerCover.smul_D_x_mem_range_map_iff` and
  `omegaDiff_mem_range_kaehlerOfDiffSection_top`: local and global regularity of differentials.
* `Papers.«arxiv-2511.19696».KummerCover.genus_eq_sum_tCoeff_sub_one`: Boseck's genus formula.
* `Papers.«arxiv-2511.19696».CubicKummerBase`, `CubicKummerField`, `cubicKummerCover`, and
  `exists_kummerCover`: concrete witness and non-vacuity of `KummerCover`.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§2.2 L393–403).
-/

public section

open AlgebraicGeometry Polynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.twoChartModel
open scoped IntermediateField

namespace Papers.arxiv_2511_19696

section DifferentialsAndGenus

universe u

namespace KummerCover

variable {k F : Type u} [Field k] [Field F]
variable [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
variable (K : KummerCover k F)

/-- The holomorphic differential `ω_{μ,ν} = x^{ν-1} (g_μ(x) / y^μ) dx` (`eq:omegadef`). -/
noncomputable def omegaDiff (μ ν : ℕ) : Ω[F⁄k] :=
  (K.x ^ (ν - 1) * (K.extraEl μ)⁻¹) • KaehlerDifferential.D k F K.x

theorem omegaDiff_def (μ ν : ℕ) :
    K.omegaDiff μ ν = (K.x ^ (ν - 1) * (K.extraEl μ)⁻¹) • KaehlerDifferential.D k F K.x :=
  (rfl)

@[simp]
theorem omegaDiff_one (μ : ℕ) :
    K.omegaDiff μ 1 = (K.extraEl μ)⁻¹ • KaehlerDifferential.D k F K.x := by
  rw [omegaDiff_def, Nat.sub_self, pow_zero, one_mul]

private lemma algebraMap_ratFuncAlgebraOfTranscendental_poly (q : k[X]) :
    (@algebraMap (RatFunc k) F _ _ (ratFuncAlgebraOfTranscendental K.transcendental_x))
        (algebraMap k[X] (RatFunc k) q) =
      Polynomial.aeval K.x q := by
  have hcomm : ∀ c : k,
      (@algebraMap (RatFunc k) F _ _ (ratFuncAlgebraOfTranscendental K.transcendental_x))
          (algebraMap k (RatFunc k) c) = algebraMap k F c := by
    intro c
    have htr : Transcendental k K.x := K.transcendental_x
    let _ := ratFuncAlgebraOfTranscendental htr
    have _ := isScalarTower_ratFuncAlgebraOfTranscendental htr
    exact (IsScalarTower.algebraMap_apply k (RatFunc k) F c).symm
  let σ : RatFunc k →ₐ[k] F :=
    { toRingHom := @algebraMap (RatFunc k) F _ _
        (ratFuncAlgebraOfTranscendental K.transcendental_x)
      commutes' := hcomm }
  have hσ := Polynomial.aeval_algHom_apply σ (RatFunc.X : RatFunc k) q
  have hX : σ (RatFunc.X : RatFunc k) = K.x :=
    algebraMap_ratFuncAlgebraOfTranscendental_X K.transcendental_x
  change σ (algebraMap k[X] (RatFunc k) q) = Polynomial.aeval K.x q
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← hσ, hX]

private lemma ratFuncAlgebraOfTranscendental_eq :
    ratFuncAlgebraOfTranscendental K.transcendental_x =
      (inferInstance : Algebra (RatFunc k) F) := by
  refine Algebra.algebra_ext _ _ fun r ↦ ?_
  conv_lhs => rw [← RatFunc.num_div_denom r]
  conv_rhs => rw [← RatFunc.num_div_denom r]
  have hdiv₁ := map_div₀ (@algebraMap (RatFunc k) F _ _
      (ratFuncAlgebraOfTranscendental K.transcendental_x))
    (algebraMap k[X] (RatFunc k) r.num) (algebraMap k[X] (RatFunc k) r.denom)
  rw [hdiv₁, map_div₀, K.algebraMap_ratFuncAlgebraOfTranscendental_poly,
    K.algebraMap_ratFuncAlgebraOfTranscendental_poly,
    ← K.algebraMap_polynomial_eq_aeval_x, ← K.algebraMap_polynomial_eq_aeval_x]

omit [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
private lemma differentExponent_eq_of_algebra_eq
    (inst₁ inst₂ : Algebra (RatFunc k) F)
    (ht₁ : @IsScalarTower k (RatFunc k) F _ inst₁.toSMul _)
    (ht₂ : @IsScalarTower k (RatFunc k) F _ inst₂.toSMul _)
    (hfd₁ : @FiniteDimensional (RatFunc k) F _ _ inst₁.toModule)
    (hfd₂ : @FiniteDimensional (RatFunc k) F _ _ inst₂.toModule)
    (hs₁ : @Algebra.IsSeparable (RatFunc k) F _ _ inst₁)
    (hs₂ : @Algebra.IsSeparable (RatFunc k) F _ _ inst₂)
    (h : inst₁ = inst₂) (Q : Place k F) :
    (let _ := inst₁; let _ := ht₁; let _ := hfd₁; let _ := hs₁
     Place.differentExponent k (RatFunc k) Q) =
      (let _ := inst₂; let _ := ht₂; let _ := hfd₂; let _ := hs₂
       Place.differentExponent k (RatFunc k) Q) := by
  subst h
  rfl

section OrderAndRegularity

variable [IsAlgClosed k]

theorem weilDifferentialOrder_D_x [Algebra.IsSeparable k⟮K.x⟯ F] (Q : Place k F) :
    weilDifferentialOrder K.isFunctionField K.isIntegrallyClosedIn
        (weilDifferentialOfSeparating K.isFunctionField K.transcendental_x).2
        (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x) Q =
      -2 * ((-Q.ord K.x) ⊔ 0) + ((Place.ramificationIdx (RatFunc k) Q : ℤ) - 1) := by
  have _ := K.finiteDimensional_adjoin_x
  have _ := K.finiteDimensional
  have _ := K.isSeparable
  have hdiv := weilDifferentialDivisor_weilDifferentialOfSeparating
    K.isFunctionField K.isIntegrallyClosedIn K.transcendental_x
  have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff Q) hdiv
  rw [coeff_weilDifferentialDivisor, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    Divisor.coeff_poles, Units.val_mk0, Divisor.coeff_different] at hcoeff
  have hdiff := differentExponent_eq_of_algebra_eq
    (ratFuncAlgebraOfTranscendental K.transcendental_x) inferInstance
    (isScalarTower_ratFuncAlgebraOfTranscendental K.transcendental_x) inferInstance
    (finiteDimensional_ratFuncAlgebraOfTranscendental K.transcendental_x) inferInstance
    (isSeparable_ratFuncAlgebraOfTranscendental K.transcendental_x) inferInstance
    K.ratFuncAlgebraOfTranscendental_eq Q
  have hd := Place.differentExponent_add_one_eq_of_pow_eq k (RatFunc k) (P' := Q)
    K.hgen K.hy_u K.hn_char
  have he := Place.ramificationIdx_eq_of_pow_eq k (RatFunc k) (P' := Q)
    K.hgen K.hy_u K.hn_char
  have hde : (Place.differentExponent k (RatFunc k) Q : ℤ) =
      (Place.ramificationIdx (RatFunc k) Q : ℤ) - 1 := by
    omega
  rw [hcoeff, hdiff, hde]

theorem weilDifferentialOrder_D_x_above_infty [Algebra.IsIntegral (RatFunc k) F]
    [Algebra.IsSeparable k⟮K.x⟯ F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    weilDifferentialOrder K.isFunctionField K.isIntegrallyClosedIn
        (weilDifferentialOfSeparating K.isFunctionField K.transcendental_x).2
        (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x) Q =
      -2 := by
  rw [K.weilDifferentialOrder_D_x Q, K.ord_x_above_infty hQ, K.ramificationIdx_above_infty hQ]
  norm_num

theorem weilDifferentialOrder_D_x_above_branchPlace [Algebra.IsIntegral (RatFunc k) F]
    [Algebra.IsSeparable k⟮K.x⟯ F] {Q : Place k F} {i : Fin K.r}
    (hQ : Q.restrict k (RatFunc k) = K.branchPlace i) :
    weilDifferentialOrder K.isFunctionField K.isIntegrallyClosedIn
        (weilDifferentialOfSeparating K.isFunctionField K.transcendental_x).2
        (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x) Q =
      (K.eIdx i : ℤ) - 1 := by
  have hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k := hQ ▸ K.branchPlace_ne_infty i
  have hx0 : 0 ≤ Q.ord K.x :=
    Q.mem_integers_iff_ord_nonneg.mp ((K.x_mem_integers_iff Q).mpr hQinf)
  rw [K.weilDifferentialOrder_D_x Q, K.ramificationIdx_above_branchPlace hQ,
    max_eq_right (neg_nonpos.mpr hx0)]
  ring

theorem weilDifferentialOrder_D_x_of_ne [Algebra.IsIntegral (RatFunc k) F]
    [Algebra.IsSeparable k⟮K.x⟯ F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQ : ∀ i, Q.restrict k (RatFunc k) ≠ K.branchPlace i) :
    weilDifferentialOrder K.isFunctionField K.isIntegrallyClosedIn
        (weilDifferentialOfSeparating K.isFunctionField K.transcendental_x).2
        (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x)
        Q = 0 := by
  have hx0 : 0 ≤ Q.ord K.x :=
    Q.mem_integers_iff_ord_nonneg.mp ((K.x_mem_integers_iff Q).mpr hQinf)
  rw [K.weilDifferentialOrder_D_x Q, K.ramificationIdx_eq_one_of_ne hQ,
    max_eq_right (neg_nonpos.mpr hx0)]
  norm_num

theorem weilDifferentialDivisor_D_x_eq [Algebra.IsIntegral (RatFunc k) F]
    [Algebra.IsSeparable k⟮K.x⟯ F] :
    weilDifferentialDivisor K.isFunctionField K.isIntegrallyClosedIn
        (weilDifferentialOfSeparating K.isFunctionField K.transcendental_x).2
        (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x) =
      (-2 : ℤ) • (∑ P ∈ K.fiberFinset (Place.infty k), WeilDivisor.ofPoint P) +
        ∑ i : Fin K.r, ((K.eIdx i : ℤ) - 1) •
          ∑ P ∈ K.fiberFinset (K.branchPlace i), WeilDivisor.ofPoint P := by
  classical
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_weilDifferentialDivisor, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint]
  simp_rw [K.mem_fiberFinset_iff]
  by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
  · have hnbr : ∀ i : Fin K.r, Q.restrict k (RatFunc k) ≠ K.branchPlace i := fun i hi ↦
      K.branchPlace_ne_infty i (hi.symm.trans hQinf)
    rw [K.weilDifferentialOrder_D_x_above_infty hQinf, K.coeff_sum_branchFiber_of_ne _ hnbr]
    simp [hQinf]
  · by_cases hbr : ∃ i : Fin K.r, Q.restrict k (RatFunc k) = K.branchPlace i
    · obtain ⟨i, hi⟩ := hbr
      rw [K.weilDifferentialOrder_D_x_above_branchPlace hi, K.coeff_sum_branchFiber_above _ hi]
      simp [hQinf]
    · push Not at hbr
      rw [K.weilDifferentialOrder_D_x_of_ne hQinf hbr, K.coeff_sum_branchFiber_of_ne _ hbr]
      simp [hQinf]

theorem smul_D_x_mem_range_map_iff (Q : Place k F) {z : F} (hz : z ≠ 0) :
    z • KaehlerDifferential.D k F K.x ∈ (KaehlerDifferential.map k k Q.integers F).range ↔
      0 ≤ Q.ord z +
        (-2 * ((-Q.ord K.x) ⊔ 0) + ((Place.ramificationIdx (RatFunc k) Q : ℤ) - 1)) := by
  have _ := K.isSeparable_adjoin_x
  let _ := weilDifferentialSpaceModule K.isFunctionField
  let dx := weilDifferentialOfSeparating K.isFunctionField K.transcendental_x
  let e := kaehlerDifferentialEquivWeilDifferentialOfSeparating
    K.isFunctionField K.isIntegrallyClosedIn K.transcendental_x
  let ω : ↥(weilDifferentialSpace k F) := z • dx
  have hω_coe : (ω : Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualMul K.isFunctionField z (dx : Module.Dual k ↥(repartitionSpace k F)) :=
    coe_weilDifferentialSpaceModule_smul K.isFunctionField z dx
  have hω_ne : (ω : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 := by
    rw [hω_coe]
    exact repartitionDualMul_ne_zero K.isFunctionField hz
      (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x)
  have heq : e.symm ω = z • KaehlerDifferential.D k F K.x := by
    have hD : e (KaehlerDifferential.D k F K.x) = dx :=
      kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self
        K.isFunctionField K.isIntegrallyClosedIn K.transcendental_x
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hD]
  have hreg := Q.mem_range_map_iff_weilDifferentialOrder_nonneg
    K.isFunctionField K.isIntegrallyClosedIn K.transcendental_x ω hω_ne
  rw [heq] at hreg
  have hord : weilDifferentialOrder K.isFunctionField K.isIntegrallyClosedIn ω.2 hω_ne Q =
      Q.ord z + weilDifferentialOrder K.isFunctionField K.isIntegrallyClosedIn dx.2
        (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x) Q :=
    weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul
      K.isFunctionField K.isIntegrallyClosedIn ω.2 hω_ne dx.2
      (coe_weilDifferentialOfSeparating_ne_zero K.isFunctionField K.transcendental_x) hω_coe Q
  rw [hreg, hord, K.weilDifferentialOrder_D_x Q]

theorem smul_omegaDiff_one_mem_range_map_above_infty_iff [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} (hQ : Q.restrict k (RatFunc k) = Place.infty k)
    (μ : ℕ) {c : F} (hc : c ≠ 0) :
    c • K.omegaDiff μ 1 ∈ (KaehlerDifferential.map k k Q.integers F).range ↔
      0 ≤ Q.ord c + (K.tCoeff μ : ℤ) - 2 := by
  have hce : c * (K.extraEl μ)⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero (K.extraEl_ne_zero μ))
  rw [omegaDiff_one, smul_smul, K.smul_D_x_mem_range_map_iff Q hce,
    Q.ord_mul hc (inv_ne_zero (K.extraEl_ne_zero μ)), Place.ord_inv,
    K.ord_extraEl_above_infty hQ, K.ord_x_above_infty hQ, K.ramificationIdx_above_infty hQ]
  norm_num

theorem smul_omegaDiff_one_mem_range_map_of_ne_infty [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} (hQ : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (μ : ℕ) {c : F} (hc : c ∈ Q.integers) :
    c • K.omegaDiff μ 1 ∈ (KaehlerDifferential.map k k Q.integers F).range := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul]
    exact Submodule.zero_mem _
  · have hce : c * (K.extraEl μ)⁻¹ ≠ 0 := mul_ne_zero hc0 (inv_ne_zero (K.extraEl_ne_zero μ))
    have hc_ord : 0 ≤ Q.ord c := Q.mem_integers_iff_ord_nonneg.mp hc
    have hx_ord : 0 ≤ Q.ord K.x :=
      Q.mem_integers_iff_ord_nonneg.mp ((K.x_mem_integers_iff Q).mpr hQ)
    rw [omegaDiff_one, smul_smul, K.smul_D_x_mem_range_map_iff Q hce,
      Q.ord_mul hc0 (inv_ne_zero (K.extraEl_ne_zero μ)), Place.ord_inv,
      max_eq_right (neg_nonpos.mpr hx_ord), mul_zero, zero_add]
    by_cases hbr : ∃ i, Q.restrict k (RatFunc k) = K.branchPlace i
    · obtain ⟨i, hi⟩ := hbr
      rw [K.ord_extraEl_above_branchPlace hi, K.ramificationIdx_above_branchPlace hi]
      have hlt : (K.upsilonCoeff μ i : ℤ) + 1 ≤ K.eIdx i := by
        exact_mod_cast K.upsilonCoeff_lt_eIdx μ i
      linarith
    · push Not at hbr
      rw [K.ord_extraEl_eq_zero_of_ne hQ hbr, K.ramificationIdx_eq_one_of_ne hbr]
      norm_num
      linarith

theorem omegaDiff_mem_range_map (Q : Place k F) {μ ν : ℕ} (hν1 : 1 ≤ ν)
    (hν2 : ν < K.tCoeff μ) :
    K.omegaDiff μ ν ∈ (KaehlerDifferential.map k k Q.integers F).range := by
  have _ := K.isIntegral
  have hz : K.x ^ (ν - 1) * (K.extraEl μ)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ K.x_ne_zero) (inv_ne_zero (K.extraEl_ne_zero μ))
  rw [omegaDiff_def, K.smul_D_x_mem_range_map_iff Q hz,
    Q.ord_mul (pow_ne_zero _ K.x_ne_zero) (inv_ne_zero (K.extraEl_ne_zero μ)),
    Place.ord_pow, Place.ord_inv]
  by_cases hQinf : Q.restrict k (RatFunc k) = Place.infty k
  · rw [K.ord_x_above_infty hQinf, K.ord_extraEl_above_infty hQinf,
      K.ramificationIdx_above_infty hQinf]
    have h1 : (1 : ℤ) ≤ ν := by exact_mod_cast hν1
    have h2 : (ν : ℤ) + 1 ≤ K.tCoeff μ := by exact_mod_cast hν2
    rw [show ((ν - 1 : ℕ) : ℤ) = (ν : ℤ) - 1 by omega]
    norm_num
    linarith
  · have hxord : 0 ≤ Q.ord K.x :=
      Q.mem_integers_iff_ord_nonneg.mp ((K.x_mem_integers_iff Q).mpr hQinf)
    have hmul : 0 ≤ ((ν - 1 : ℕ) : ℤ) * Q.ord K.x := mul_nonneg (Nat.cast_nonneg _) hxord
    rw [max_eq_right (neg_nonpos.mpr hxord), mul_zero, zero_add]
    by_cases hbr : ∃ i, Q.restrict k (RatFunc k) = K.branchPlace i
    · obtain ⟨i, hi⟩ := hbr
      rw [K.ord_extraEl_above_branchPlace hi, K.ramificationIdx_above_branchPlace hi]
      have hlt : (K.upsilonCoeff μ i : ℤ) + 1 ≤ K.eIdx i := by
        exact_mod_cast K.upsilonCoeff_lt_eIdx μ i
      linarith
    · push Not at hbr
      rw [K.ord_extraEl_eq_zero_of_ne hQinf hbr, K.ramificationIdx_eq_one_of_ne hbr]
      norm_num
      linarith

theorem omegaDiff_mem_range_kaehlerOfDiffSection_top {μ ν : ℕ} (hν1 : 1 ≤ ν)
    (hν2 : ν < K.tCoeff μ) :
    have _ := nonempty_top_twoChartModel K.isFunctionField K.x_ne_zero
    K.omegaDiff μ ν ∈ Set.range
      (kaehlerOfDiffSection K.transcendental_x
        (⊤ : (twoChartModel K.isFunctionField K.x_ne_zero).Opens)) := by
  have _ := nonempty_top_twoChartModel K.isFunctionField K.x_ne_zero
  rw [mem_range_kaehlerOfDiffSection_top_iff]
  exact fun Q ↦ K.omegaDiff_mem_range_map Q hν1 hν2

end OrderAndRegularity

/-! ### Boseck–Kontogeorgis genus formula -/

theorem two_mul_genus_eq [IsAlgClosed k] :
    2 * (genus k F : ℤ) =
      (∑ i : Fin K.r, ((K.n : ℤ) - (K.gIdx i : ℤ))) - 2 * ((K.n : ℤ) - 1) := by
  classical
  have _ := K.finiteDimensional
  have _ := K.isSeparable
  let S : Finset (Place k (RatFunc k)) := Finset.univ.image K.branchPlace
  have hS : ∀ P ∉ S, (K.n : ℤ) ∣ P.ord K.u := fun P hP ↦
    K.n_dvd_ord_u_of_ne fun i heq ↦ hP (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
  have hg := TauCeti.genus_formula_of_pow_eq (k := k) (k' := k) (F := RatFunc k) (F' := F)
    (IsFunctionField.ratFunc k) K.hgen K.hy_u S hS K.isFunctionField
    isIntegrallyClosedIn_ratFunc K.isIntegrallyClosedIn K.finrank_eq
  rw [Module.finrank_self, Nat.cast_one, one_mul, TauCeti.genus_ratFunc, Nat.cast_zero,
    mul_zero, zero_sub] at hg
  have hsum : ∑ P ∈ S, ((K.n : ℤ) - Int.gcd K.n (P.ord K.u)) * P.degree =
      ∑ i : Fin K.r, ((K.n : ℤ) - (K.gIdx i : ℤ)) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ K.branchPlace_injective hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [K.ord_branchPlace_u, Int.gcd_natCast_natCast, ← gIdx_def, K.branchPlace_def,
      Place.degree_adicOfIrreducible_X_sub_C, Nat.cast_one, mul_one]
  rw [hsum] at hg
  linarith

private lemma card_filter_upsilonCoeff_eq_zero (i : Fin K.r) :
    ((Finset.Ico 1 K.n).filter fun μ ↦ K.upsilonCoeff μ i = 0).card = K.gIdx i - 1 := by
  have hfilt : (Finset.Ico 1 K.n).filter (fun μ ↦ K.upsilonCoeff μ i = 0) =
      (Finset.Ico 1 K.n).filter (K.eIdx i ∣ ·) := by
    ext μ
    simp only [Finset.mem_filter, upsilonCoeff_def, ← Nat.dvd_iff_mod_eq_zero,
      (K.coprime_eIdx_lambdaIdx i).dvd_mul_right]
  rw [hfilt]
  have hbij : ((Finset.Ico 1 K.n).filter (K.eIdx i ∣ ·)).card =
      (Finset.Ico 1 (K.gIdx i)).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ j * K.eIdx i) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
      (fun μ hμ ↦ ?_)
    · rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Ico, ← K.gIdx_mul_eIdx i]
      exact ⟨⟨Nat.mul_pos hj.1 (K.eIdx_pos i),
        Nat.mul_lt_mul_of_pos_right hj.2 (K.eIdx_pos i)⟩, dvd_mul_left _ _⟩
    · exact mul_right_cancel₀ (K.eIdx_pos i).ne' h
    · rw [Finset.mem_filter, Finset.mem_Ico] at hμ
      obtain ⟨⟨hμ1, hμn⟩, ⟨j, rfl⟩⟩ := hμ
      refine ⟨j, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hj0 ↦ by simp [hj0] at hμ1, ?_⟩,
        mul_comm j (K.eIdx i)⟩
      rw [← K.eIdx_mul_gIdx i] at hμn
      exact Nat.lt_of_mul_lt_mul_left hμn
  rw [hbij, Nat.card_Ico]

private lemma sum_upsilonCoeff_ne_zero_eq (i : Fin K.r) :
    (∑ μ ∈ Finset.Ico 1 K.n, if K.upsilonCoeff μ i ≠ 0 then (1 : ℤ) else 0) =
      (K.n : ℤ) - (K.gIdx i : ℤ) := by
  have hpart : (Finset.Ico 1 K.n).card =
      ((Finset.Ico 1 K.n).filter (fun μ ↦ K.upsilonCoeff μ i ≠ 0)).card +
        ((Finset.Ico 1 K.n).filter (fun μ ↦ K.upsilonCoeff μ i = 0)).card := by
    simpa [ne_eq, not_not] using (Finset.card_filter_add_card_filter_not
      (s := Finset.Ico 1 K.n) (fun μ ↦ K.upsilonCoeff μ i ≠ 0)).symm
  rw [Nat.card_Ico, K.card_filter_upsilonCoeff_eq_zero i] at hpart
  have hcard : ((Finset.Ico 1 K.n).filter (fun μ ↦ K.upsilonCoeff μ i ≠ 0)).card =
      K.n - K.gIdx i := by
    have := K.hn_pos
    have := K.gIdx_pos i
    omega
  have hsum : (∑ μ ∈ Finset.Ico 1 K.n, if K.upsilonCoeff μ i ≠ 0 then (1 : ℤ) else 0) =
      (((Finset.Ico 1 K.n).filter (fun μ ↦ K.upsilonCoeff μ i ≠ 0)).card : ℤ) := by
    simp [Finset.sum_ite]
  rw [hsum, hcard, Nat.cast_sub (Nat.le_of_dvd K.hn_pos (K.gIdx_dvd_n i))]

theorem two_mul_sum_tCoeff_sub_one_eq :
    2 * ∑ μ ∈ Finset.Ico 1 K.n, ((K.tCoeff μ : ℤ) - 1) =
      (∑ i : Fin K.r, ((K.n : ℤ) - (K.gIdx i : ℤ))) - 2 * ((K.n : ℤ) - 1) := by
  have hcomp_sum : ∑ μ ∈ Finset.Ico 1 K.n, ((K.tCoeff (K.n - μ) : ℤ) - 1) =
      ∑ μ ∈ Finset.Ico 1 K.n, ((K.tCoeff μ : ℤ) - 1) := by
    refine Finset.sum_bij (fun μ _ ↦ K.n - μ) (fun μ hμ ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Ico] at hμ ⊢; omega
    · rw [Finset.mem_Ico] at ha hb; omega
    · rw [Finset.mem_Ico] at hμ
      exact ⟨K.n - μ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  calc
    2 * ∑ μ ∈ Finset.Ico 1 K.n, ((K.tCoeff μ : ℤ) - 1)
      = (∑ μ ∈ Finset.Ico 1 K.n, ((K.tCoeff μ : ℤ) - 1)) +
          ∑ μ ∈ Finset.Ico 1 K.n, ((K.tCoeff (K.n - μ) : ℤ) - 1) := by
            rw [hcomp_sum, two_mul]
    _ = ∑ μ ∈ Finset.Ico 1 K.n, (((K.tCoeff μ + K.tCoeff (K.n - μ) : ℕ) : ℤ) - 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          push_cast; ring
    _ = ∑ μ ∈ Finset.Ico 1 K.n,
          ((∑ i : Fin K.r, if K.upsilonCoeff μ i ≠ 0 then (1 : ℤ) else 0) - 2) := by
          refine Finset.sum_congr rfl fun μ hμ ↦ ?_
          rw [K.tCoeff_add_comp (Finset.mem_Ico.mp hμ).2.le, branchSet_def]
          simp [Finset.sum_ite]
    _ = (∑ μ ∈ Finset.Ico 1 K.n, ∑ i : Fin K.r, if K.upsilonCoeff μ i ≠ 0 then (1 : ℤ) else 0) -
          ∑ _μ ∈ Finset.Ico 1 K.n, (2 : ℤ) := Finset.sum_sub_distrib _ _
    _ = (∑ i : Fin K.r, ∑ μ ∈ Finset.Ico 1 K.n, if K.upsilonCoeff μ i ≠ 0 then (1 : ℤ) else 0) -
          2 * ((K.n : ℤ) - 1) := by
          rw [Finset.sum_comm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            Nat.cast_sub K.hn_pos, Nat.cast_one, mul_comm]
    _ = (∑ i : Fin K.r, ((K.n : ℤ) - (K.gIdx i : ℤ))) - 2 * ((K.n : ℤ) - 1) := by
          simp_rw [K.sum_upsilonCoeff_ne_zero_eq]

theorem genus_eq_sum_tCoeff_sub_one [IsAlgClosed k] :
    genus k F = ∑ μ ∈ Finset.Ico 1 K.n, (K.tCoeff μ - 1) := by
  have h1 := K.two_mul_genus_eq
  have h2 := K.two_mul_sum_tCoeff_sub_one_eq
  have hcast : ∑ μ ∈ Finset.Ico 1 K.n, ((K.tCoeff μ : ℤ) - 1) =
      ((∑ μ ∈ Finset.Ico 1 K.n, (K.tCoeff μ - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.mem_Ico] at hμ
    have hpos := K.tCoeff_pos hμ.1 hμ.2
    omega
  rw [hcast] at h2
  omega

theorem genus_eq_sum_filter_tCoeff_sub_one [IsAlgClosed k] :
    genus k F = ∑ μ ∈ (Finset.Ico 1 K.n).filter (2 ≤ K.tCoeff ·), (K.tCoeff μ - 1) := by
  rw [K.genus_eq_sum_tCoeff_sub_one,
    ← Finset.sum_filter_add_sum_filter_not (p := (2 ≤ K.tCoeff ·))]
  have h0 : ∑ μ ∈ (Finset.Ico 1 K.n).filter (fun μ ↦ ¬ 2 ≤ K.tCoeff μ),
      (K.tCoeff μ - 1) = 0 := by
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    simp only [Finset.mem_filter, not_le] at hμ
    omega
  rw [h0, add_zero]

end KummerCover

end DifferentialsAndGenus

section NonVacuity

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete algebraically closed base field `AlgebraicClosure (ZMod 5)` for the cubic Kummer
witness `y^3 = (x - 1)(x - 2)(x - 3)`. -/
@[expose] noncomputable def CubicKummerBase : Type :=
  AlgebraicClosure (ZMod 5)

noncomputable instance : Field CubicKummerBase :=
  inferInstanceAs (Field (AlgebraicClosure (ZMod 5)))

instance : IsAlgClosed CubicKummerBase :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure (ZMod 5)))

noncomputable instance : Algebra (ZMod 5) CubicKummerBase :=
  inferInstanceAs (Algebra (ZMod 5) (AlgebraicClosure (ZMod 5)))

noncomputable instance : CharP CubicKummerBase 5 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 5) CubicKummerBase).injective 5

/-- Right-hand side `(x - 1)(x - 2)(x - 3)` of the cubic Kummer curve over `CubicKummerBase`. -/
@[expose] noncomputable def cubicKummerRHS : RatFunc CubicKummerBase :=
  algebraMap CubicKummerBase[X] (RatFunc CubicKummerBase)
    (∏ i : Fin 3, (X - C ((![1, 2, 3] : Fin 3 → CubicKummerBase) i)) ^
      ((![1, 1, 1] : Fin 3 → ℕ) i))

theorem cubicKummer_three_ne_zero : (3 : CubicKummerBase) ≠ 0 := by
  change ((3 : ℕ) : CubicKummerBase) ≠ 0
  rw [ne_eq, CharP.cast_eq_zero_iff CubicKummerBase 5 3]
  decide

theorem cubicKummer_rho_inj :
    Function.Injective (![1, 2, 3] : Fin 3 → CubicKummerBase) := by
  have h12 : (1 : CubicKummerBase) ≠ 2 := by
    intro h
    have h0 : ((1 : ℕ) : CubicKummerBase) = 0 := by
      calc
        ((1 : ℕ) : CubicKummerBase) = 2 - 1 := by norm_num
        _ = 1 - 1 := by rw [← h]
        _ = 0 := sub_self 1
    rw [CharP.cast_eq_zero_iff CubicKummerBase 5 1] at h0
    revert h0; decide
  have h13 : (1 : CubicKummerBase) ≠ 3 := by
    intro h
    have h0 : ((2 : ℕ) : CubicKummerBase) = 0 := by
      calc
        ((2 : ℕ) : CubicKummerBase) = 3 - 1 := by norm_num
        _ = 1 - 1 := by rw [← h]
        _ = 0 := sub_self 1
    rw [CharP.cast_eq_zero_iff CubicKummerBase 5 2] at h0
    revert h0; decide
  have h23 : (2 : CubicKummerBase) ≠ 3 := by
    intro h
    have h0 : ((1 : ℕ) : CubicKummerBase) = 0 := by
      calc
        ((1 : ℕ) : CubicKummerBase) = 3 - 2 := by norm_num
        _ = 2 - 2 := by rw [← h]
        _ = 0 := sub_self 2
    rw [CharP.cast_eq_zero_iff CubicKummerBase 5 1] at h0
    revert h0; decide
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Irreducibility of `Y^3 - (x - 1)(x - 2)(x - 3)` over `k(x)`. -/
theorem cubicKummer_poly_irreducible :
    Irreducible (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X]) := by
  have _ : NeZero (3 : CubicKummerBase) := ⟨cubicKummer_three_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_isPrimitiveRoot CubicKummerBase 3
  have hζ' : IsPrimitiveRoot (algebraMap CubicKummerBase (RatFunc CubicKummerBase) ζ) 3 :=
    hζ.map_of_injective (algebraMap CubicKummerBase (RatFunc CubicKummerBase)).injective
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ' fun p hp hpn c hc ↦ ?_
  have hp3 : p = 3 := (Nat.dvd_prime Nat.prime_three).mp hpn |>.resolve_left hp.ne_one
  subst hp3
  let P₀ : Place CubicKummerBase (RatFunc CubicKummerBase) :=
    Place.adicOfIrreducible (irreducible_X_sub_C (1 : CubicKummerBase))
  have hord_rhs : P₀.ord cubicKummerRHS = 1 := by
    rw [cubicKummerRHS, map_prod, Place.ord_prod _ _ fun j _ ↦
      RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))]
    have hterm : ∀ j : Fin 3,
        P₀.ord (algebraMap CubicKummerBase[X] (RatFunc CubicKummerBase)
          ((X - C ((![1, 2, 3] : Fin 3 → CubicKummerBase) j)) ^
            ((![1, 1, 1] : Fin 3 → ℕ) j))) = if j = 0 then (1 : ℤ) else 0 := by
      intro j
      rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      fin_cases j
      · change ((1 : ℕ) : ℤ) *
            (Place.adicOfIrreducible (irreducible_X_sub_C (1 : CubicKummerBase))).ord
              (RatFunc.X - RatFunc.C 1) = 1
        rw [Place.ord_adicOfIrreducible_X_sub_C_self]
        norm_num
      · have hne : ¬ Associated (X - C (1 : CubicKummerBase)) (X - C 2) := by
          intro hass
          have heq := eq_of_monic_of_associated (monic_X_sub_C 1) (monic_X_sub_C 2) hass
          have hev := congrArg (eval (2 : CubicKummerBase)) heq
          simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
          exact (by decide : (0 : Fin 3) ≠ 1) (cubicKummer_rho_inj hev.symm)
        change ((1 : ℕ) : ℤ) *
            (Place.adicOfIrreducible (irreducible_X_sub_C (1 : CubicKummerBase))).ord
              (RatFunc.X - RatFunc.C 2) = 0
        rw [Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _ hne]
        norm_num
      · have hne : ¬ Associated (X - C (1 : CubicKummerBase)) (X - C 3) := by
          intro hass
          have heq := eq_of_monic_of_associated (monic_X_sub_C 1) (monic_X_sub_C 3) hass
          have hev := congrArg (eval (3 : CubicKummerBase)) heq
          simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
          exact (by decide : (0 : Fin 3) ≠ 2) (cubicKummer_rho_inj hev.symm)
        change ((1 : ℕ) : ℤ) *
            (Place.adicOfIrreducible (irreducible_X_sub_C (1 : CubicKummerBase))).ord
              (RatFunc.X - RatFunc.C 3) = 0
        rw [Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _ hne]
        norm_num
    rw [Finset.sum_eq_single 0]
    · simpa using hterm 0
    · intro j _ hj0
      rw [hterm j]
      simp [hj0]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hord := congrArg P₀.ord hc
  rw [Place.ord_pow, hord_rhs] at hord
  omega

/-- Concrete function field `k(x)[y] / (y^3 - (x - 1)(x - 2)(x - 3))` over
`k = AlgebraicClosure (ZMod 5)`. -/
@[expose] noncomputable def CubicKummerField : Type :=
  AdjoinRoot (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])

noncomputable instance : Field CubicKummerField :=
  let _ : Fact (Irreducible (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])) :=
    ⟨cubicKummer_poly_irreducible⟩
  inferInstanceAs (Field (AdjoinRoot (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])))

noncomputable instance : Algebra CubicKummerBase CubicKummerField :=
  inferInstanceAs
    (Algebra CubicKummerBase
      (AdjoinRoot (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])))

noncomputable instance : Algebra (RatFunc CubicKummerBase) CubicKummerField :=
  inferInstanceAs (Algebra (RatFunc CubicKummerBase)
    (AdjoinRoot (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])))

instance : IsScalarTower CubicKummerBase (RatFunc CubicKummerBase) CubicKummerField :=
  inferInstanceAs (IsScalarTower CubicKummerBase (RatFunc CubicKummerBase)
    (AdjoinRoot (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])))

/-- Concrete `KummerCover` bundle for `y^3 = (x - 1)(x - 2)(x - 3)` over
`AlgebraicClosure (ZMod 5)`. -/
@[expose] noncomputable def cubicKummerCover : KummerCover CubicKummerBase CubicKummerField where
  n := 3
  r := 3
  ρ := ![1, 2, 3]
  l := ![1, 1, 1]
  y := AdjoinRoot.root (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])
  hn_pos := by decide
  hn_char := cubicKummer_three_ne_zero
  hρ_inj := cubicKummer_rho_inj
  hl_pos i := by fin_cases i <;> decide
  hl_dvd := by decide
  hirr p hp hpn := by
    have hp3 : p = 3 := (Nat.dvd_prime Nat.prime_three).mp hpn |>.resolve_left hp.ne_one
    subst hp3
    exact ⟨0, by decide⟩
  hgen := by
    let _ : Fact (Irreducible (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])) :=
      ⟨cubicKummer_poly_irreducible⟩
    exact IntermediateField.adjoin_root_eq_top _
  hy := by
    have hr := AdjoinRoot.eval₂_root (X ^ 3 - C cubicKummerRHS : (RatFunc CubicKummerBase)[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at hr
    exact sub_eq_zero.mp hr

@[simp]
theorem cubicKummerCover_n : cubicKummerCover.n = 3 := rfl

@[simp]
theorem cubicKummerCover_r : cubicKummerCover.r = 3 := rfl

@[simp]
theorem cubicKummerCover_ρ : cubicKummerCover.ρ = ![1, 2, 3] := rfl

@[simp]
theorem cubicKummerCover_l : cubicKummerCover.l = ![1, 1, 1] := rfl

/-- Non-vacuity of `KummerCover` over an algebraically closed field of characteristic `5`. -/
theorem exists_kummerCover :
    ∃ (k F : Type) (_ : Field k) (_ : Field F) (_ : Algebra k F)
      (_ : Algebra (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F) (_ : IsAlgClosed k),
      Nonempty (KummerCover k F) :=
  ⟨CubicKummerBase, CubicKummerField, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨cubicKummerCover⟩⟩

end NonVacuity

end Papers.arxiv_2511_19696
