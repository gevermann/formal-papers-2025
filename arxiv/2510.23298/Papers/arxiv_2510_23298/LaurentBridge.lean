module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23298.KummerTower
public import Papers.arxiv_2510_23298.SeriesRelations
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Laurent-Series Field Realization and Rational-Substitution Kummer Bridge

This module formalizes under standard Lean axioms the canonical embedding of modulo-`p` formal
power series into the Laurent-series field `(ZMod p)⸨X⸩` over `RatFunc (ZMod p)`, the Franel square
field `franelSqField p = 𝔽_p(x, h^2)`, the Laurent substitution `K`-algebra homomorphism induced by
a formal series `t_ps` with `constantCoeff t_ps = 0` and `coeff 1 t_ps ≠ 0`, and the intrinsic
Kummer Galois classification of `(RatFunc (ZMod p))⟮F_ps⟯ / RatFunc (ZMod p)` (`arXiv:2510.23298`).

## Main declarations

* `algebraRatFuncLaurent`: canonical `Algebra (RatFunc K) K⸨X⸩` structure.
* `franelLaurent`, `franelSqField`, `franelSqGen`, `franelSqGen_pow_div_two`,
  `HPoly_ratFunc_not_pow_prime`: canonical realization of `𝔽_p(x, h^2)` inside `(ZMod p)⸨X⸩`.
* `laurentSubstHom`, `ratFuncSubstHom`, `ratFuncSubstEquiv`: substitution homomorphisms and base
  isomorphism `RatFunc K ≃ₐ[K] K⟮t_rat⟯`.
* `aeval_trunc_eq_inv_pow_mul_HPoly_sq`: modulo-`p` truncation identity
  `A_P(t_rat) = ρ_rat⁻¹ ^ (p - 1) * H_p(X)^2` in `RatFunc (ZMod p)`.
* `finrank_adjoin_laurent_eq_param`: degree transfer
  `[𝔽_p(t)(F_ps) : 𝔽_p(t)] = [Ft⟮ρ_rat * h^2⟯ : Ft]`.
* `seriesLaurentAdjoin_finiteDimensional`, `seriesLaurentAdjoin_isGalois`,
  `seriesLaurentAdjoin_isCyclic`, `seriesLaurentKummer_range_eq_squaresSubgroup_iff`,
  `seriesLaurentKummer_range_eq_top_iff`: intrinsic Kummer Galois group and square-factorization
  characterization over `RatFunc (ZMod p)`.

## Source correspondence

`apery.tex`:
* Section 1 (L193–216) & Section 2 (L319–320, L456–485): intrinsic Kummer extension
  `𝔽_p(t, f) / 𝔽_p(t)`, truncation relation `A_p(t) = (1 + x)^{p - 1} H_p(x)^2` (up to `p - 1`
  sign/inversion), and Galois-group/degree correspondence with `Ft⟮f⟯ / Ft`.
-/

public section

namespace Papers.arxiv_2510_23298

open IntermediateField Polynomial
open scoped LaurentSeries PowerSeries

section LaurentFieldBridge

/-- Canonical `RatFunc K`-algebra structure on the Laurent-series field `K⸨X⸩`. -/
noncomputable instance algebraRatFuncLaurent {K : Type*} [Field K] : Algebra (RatFunc K) K⸨X⸩ :=
  RatFunc.liftAlgebra K K⸨X⸩

private theorem algebraMap_field_ratFunc_laurent {K : Type*} [Field K] (a : K) :
    algebraMap (RatFunc K) K⸨X⸩ (algebraMap K (RatFunc K) a) = algebraMap K K⸨X⸩ a := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C]
  rfl

/-- Canonical `K`-algebra structure on any `RatFunc K`-intermediate field of `K⸨X⸩`. -/
noncomputable instance algebraFieldIntermediateFieldRatFuncLaurent {K : Type*} [Field K]
    (E : IntermediateField (RatFunc K) K⸨X⸩) : Algebra K E :=
  ((algebraMap (RatFunc K) E).comp (algebraMap K (RatFunc K))).toAlgebra

/-- Scalar tower `K → RatFunc K → E` for any `E : IntermediateField (RatFunc K) K⸨X⸩`. -/
instance isScalarTowerFieldIntermediateFieldRatFuncLaurent {K : Type*} [Field K]
    (E : IntermediateField (RatFunc K) K⸨X⸩) : IsScalarTower K (RatFunc K) E :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The Franel generating series modulo `p` coerced into the Laurent-series field `(ZMod p)⸨X⸩`. -/
noncomputable def franelLaurent (p : ℕ) : (ZMod p)⸨X⸩ :=
  ((franelSeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)

/-- Definitional unfolding of `franelLaurent`. -/
theorem franelLaurent_def (p : ℕ) :
    franelLaurent p = ((franelSeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) := by rfl

/-- `franelLaurent p` is nonzero for any prime `p`. -/
theorem franelLaurent_ne_zero (p : ℕ) [Fact p.Prime] : franelLaurent p ≠ 0 := by
  intro h
  have h0 : HahnSeries.ofPowerSeries ℤ (ZMod p) (franelSeries p) =
      HahnSeries.ofPowerSeries ℤ (ZMod p) 0 := by
    simpa [franelLaurent_def] using h
  exact franelSeries_ne_zero (HahnSeries.ofPowerSeries_injective h0)

/-- Canonical realization of `𝔽_p(x, h^2)` as `(RatFunc (ZMod p))⟮franelLaurent p ^ 2⟯` inside
`(ZMod p)⸨X⸩`. -/
noncomputable abbrev franelSqField (p : ℕ) [Fact p.Prime] :
    IntermediateField (RatFunc (ZMod p)) ((ZMod p)⸨X⸩) :=
  (RatFunc (ZMod p))⟮franelLaurent p ^ 2⟯

/-- Canonical generator `h^2` of `franelSqField p` over `RatFunc (ZMod p)`. -/
noncomputable def franelSqGen (p : ℕ) [Fact p.Prime] : franelSqField p :=
  IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (franelLaurent p ^ 2)

/-- Definitional unfolding of `franelSqGen`. -/
theorem franelSqGen_def (p : ℕ) [Fact p.Prime] :
    franelSqGen p = IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (franelLaurent p ^ 2) :=
  by rfl

/-- `(RatFunc (ZMod p))⟮franelSqGen p⟯ = ⊤`. -/
theorem adjoin_franelSqGen_eq_top (p : ℕ) [Fact p.Prime] :
    (RatFunc (ZMod p))⟮franelSqGen p⟯ = ⊤ :=
  IntermediateField.adjoin_adjoinSimple_gen_eq_top (franelLaurent p ^ 2)

/-- `HPoly p` viewed in `RatFunc (ZMod p)` is nonzero for every prime `p`. -/
theorem HPoly_ratFunc_ne_zero (p : ℕ) [Fact p.Prime] :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) ≠ 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simpa [_root_.map_eq_zero] using HPoly_ne_zero (p := p)

/-- For an odd prime `p`, `(franelSqGen p) ^ ((p - 1) / 2) = H_p(x)⁻¹` in `franelSqField p`. -/
theorem franelSqGen_pow_div_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    franelSqGen p ^ ((p - 1) / 2) =
      algebraMap (RatFunc (ZMod p)) (franelSqField p)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p))⁻¹ := by
  have hp_odd := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hp_pos := (Fact.out : p.Prime).pos
  have he2 : 2 * ((p - 1) / 2) = p - 1 := by omega
  apply Subtype.ext
  change (franelLaurent p ^ 2) ^ ((p - 1) / 2) =
    algebraMap (RatFunc (ZMod p)) ((ZMod p)⸨X⸩)
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p))⁻¹
  rw [← pow_mul, he2, map_inv₀,
    ← IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) ((ZMod p)⸨X⸩),
    Polynomial.algebraMap_hahnSeries_apply]
  have hps := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod p)) (franelSeries_eq_HPoly_mul_pow p)
  rw [map_mul, map_pow] at hps
  change franelLaurent p = ((HPoly p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) * franelLaurent p ^ p at hps
  have hne : franelLaurent p ≠ 0 := franelLaurent_ne_zero p
  have hH_ne : ((HPoly p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) ≠ 0 := by
    rw [RatFunc.coe_coe]
    simpa [_root_.map_eq_zero] using HPoly_ratFunc_ne_zero p
  apply mul_left_cancel₀ hH_ne
  rw [mul_inv_cancel₀ hH_ne]
  apply mul_right_cancel₀ hne
  rw [one_mul, mul_assoc, ← pow_succ, show p - 1 + 1 = p by omega]
  exact hps.symm

/-- Prime-exponent specialization of `HPoly_ratFunc_not_eq_pow` for `p ≥ 5`. -/
theorem HPoly_ratFunc_not_pow_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 →
      ∀ b : RatFunc (ZMod p), b ^ q ≠ algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) :=
  fun _ hq _ b ↦ HPoly_ratFunc_not_eq_pow hp2 hp3 hq.two_le b

private theorem substAlgHom_injective_of_coeff_one_ne_zero {K : Type*} [Field K] {t : K⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t = 0) (ht1 : PowerSeries.coeff 1 t ≠ 0) :
    Function.Injective (PowerSeries.substAlgHom (R := K)
      (PowerSeries.HasSubst.of_constantCoeff_zero' ht0)) := by
  let ht := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  let tShift : K⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) t
  have ht_eq : t = PowerSeries.X * tShift := by
    ext n; rcases n with _ | k
    · simp [ht0]
    · simp [tShift, PowerSeries.coeff_succ_X_mul]
  have ht_pow_low : ∀ (d n : ℕ), n < d → PowerSeries.coeff n (t ^ d) = 0 := by
    intro d n hnd
    rw [ht_eq, mul_pow]
    induction d generalizing n with
    | zero => omega
    | succ d ih =>
      rcases n with _ | m
      · rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
      · rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
        have hX : ∀ (j m' : ℕ) (g : K⟦X⟧), m' < j →
            PowerSeries.coeff m' (PowerSeries.X ^ j * g) = 0 := by
          intro j
          induction j with
          | zero => intro m' _ hm; omega
          | succ j ihj =>
            intro m' g hm
            rcases m' with _ | m''
            · rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
            · rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
              exact ihj m'' g (by omega)
        exact hX d m (tShift ^ (d + 1)) (by omega)
  have ht_pow_diag : ∀ n : ℕ, PowerSeries.coeff n (t ^ n) = (PowerSeries.coeff 1 t) ^ n := by
    intro n
    rw [ht_eq, mul_pow]
    have hX_self : ∀ (j : ℕ) (g : K⟦X⟧),
        PowerSeries.coeff j (PowerSeries.X ^ j * g) = PowerSeries.constantCoeff g := by
      intro j
      induction j with
      | zero => intro g; simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ j ih => intro g; rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih]
    rw [hX_self, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [tShift]
  intro f₁ f₂ h12
  let f := f₁ - f₂
  have hf : f.subst t = 0 := by
    dsimp [f]
    rw [PowerSeries.subst_sub ht, ← PowerSeries.coe_substAlgHom ht, h12, sub_self]
  have hc : ∀ n : ℕ, PowerSeries.coeff n f = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hn := congrArg (PowerSeries.coeff n) hf
      rw [map_zero, PowerSeries.coeff_subst' ht, finsum_eq_single _ n] at hn
      · rw [smul_eq_mul, ht_pow_diag] at hn
        exact (mul_eq_zero.mp hn).resolve_right (pow_ne_zero n ht1)
      · intro d hd
        rcases lt_trichotomy d n with hlt | heq | hgt
        · rw [ih d hlt, zero_smul]
        · exact absurd heq hd
        · rw [ht_pow_low d n hgt, smul_zero]
  exact sub_eq_zero.mp (by ext n; exact hc n)

private noncomputable def powerSeriesSubstToLaurentRingHom {K : Type*} [Field K] {t_ps : K⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t_ps = 0) : K⟦X⟧ →+* K⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ K).comp
    (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' ht0)).toRingHom

/-- Canonical Laurent-series ring homomorphism extending formal substitution by `t_ps`
whenever `constantCoeff t_ps = 0` and `coeff 1 t_ps ≠ 0`. -/
noncomputable def laurentSubstHom {K : Type*} [Field K] {t_ps : K⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0) :
    K⸨X⸩ →+* K⸨X⸩ :=
  have hg : Function.Injective (powerSeriesSubstToLaurentRingHom ht0) :=
    HahnSeries.ofPowerSeries_injective.comp (substAlgHom_injective_of_coeff_one_ne_zero ht0 ht1)
  IsFractionRing.lift (A := K⟦X⟧) (K := K⸨X⸩) (L := K⸨X⸩) hg

/-- On formal power series coerced into `K⸨X⸩`, `laurentSubstHom` performs formal substitution by
`t_ps`. -/
theorem laurentSubstHom_coe {K : Type*} [Field K] {t_ps : K⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0) (f : K⟦X⟧) :
    laurentSubstHom ht0 ht1 ((f : K⟦X⟧) : K⸨X⸩) = ((f.subst t_ps : K⟦X⟧) : K⸨X⸩) := by
  have h := IsFractionRing.lift_algebraMap (A := K⟦X⟧) (K := K⸨X⸩) (L := K⸨X⸩)
    (g := powerSeriesSubstToLaurentRingHom ht0)
    (HahnSeries.ofPowerSeries_injective.comp (substAlgHom_injective_of_coeff_one_ne_zero ht0 ht1)) f
  simpa [laurentSubstHom, powerSeriesSubstToLaurentRingHom, PowerSeries.coe_substAlgHom] using h

private theorem coe_subst_eq_ratFunc {K : Type*} [Field K] {num_P den_P : K[X]}
    (hden : den_P ≠ 0) {t_ps : K⟦X⟧} (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧)) :
    ((t_ps : K⟦X⟧) : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩
        (algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P) := by
  have hc := congrArg (HahnSeries.ofPowerSeries ℤ K) hclear
  rw [map_mul] at hc
  change ((den_P : K⟦X⟧) : K⸨X⸩) * ((t_ps : K⟦X⟧) : K⸨X⸩) = ((num_P : K⟦X⟧) : K⸨X⸩) at hc
  rw [RatFunc.coe_coe, RatFunc.coe_coe] at hc
  have hden_L : ((den_P : RatFunc K) : K⸨X⸩) ≠ 0 := by
    simpa [_root_.map_eq_zero] using hden
  rw [map_div₀]
  exact eq_div_of_mul_eq hden_L (by rw [mul_comm]; exact hc)

private theorem aeval_ratFunc_injective {K : Type*} [Field K] {num_P den_P : K[X]}
    (hden : den_P ≠ 0) {t_ps : K⟦X⟧} (ht0 : PowerSeries.constantCoeff t_ps = 0)
    (ht1 : PowerSeries.coeff 1 t_ps ≠ 0) (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧)) :
    Function.Injective
      (Polynomial.aeval (algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P) :
        K[X] →ₐ[K] RatFunc K) := by
  let t_rat : RatFunc K := algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P
  let ht := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  intro P Q hPQ
  have hL : laurentSubstHom ht0 ht1 (((P : K⟦X⟧) : K⸨X⸩)) =
      laurentSubstHom ht0 ht1 (((Q : K⟦X⟧) : K⸨X⸩)) := by
    have hcomm : ∀ R : K[X], ((Polynomial.aeval t_ps R : K⟦X⟧) : K⸨X⸩) =
        Polynomial.aeval ((t_ps : K⟦X⟧) : K⸨X⸩) R := fun R ↦ by
      induction R using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
        rfl
    have hcomm2 : ∀ R : K[X], Polynomial.aeval (algebraMap (RatFunc K) K⸨X⸩ t_rat) R =
        algebraMap (RatFunc K) K⸨X⸩ (Polynomial.aeval t_rat R) := fun R ↦ by
      induction R using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
          algebraMap_field_ratFunc_laurent]
    have heval : ∀ R : K[X], laurentSubstHom ht0 ht1 (((R : K⟦X⟧) : K⸨X⸩)) =
        algebraMap (RatFunc K) K⸨X⸩ (Polynomial.aeval t_rat R) := fun R ↦ by
      rw [laurentSubstHom_coe, PowerSeries.subst_coe ht, hcomm R, coe_subst_eq_ratFunc hden hclear,
        hcomm2 R]
    rw [heval P, heval Q, hPQ]
  exact Polynomial.coe_inj.mp
    (HahnSeries.ofPowerSeries_injective ((laurentSubstHom ht0 ht1).injective hL))

/-- `K`-algebra endomorphism of `RatFunc K` sending `X ↦ t_rat = num_P / den_P`. -/
noncomputable def ratFuncSubstHom {K : Type*} [Field K] {num_P den_P : K[X]} (hden : den_P ≠ 0)
    {t_ps : K⟦X⟧} (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧)) :
    RatFunc K →ₐ[K] RatFunc K :=
  IsFractionRing.liftAlgHom (R := K) (A := K[X]) (K := RatFunc K) (L := RatFunc K)
    (aeval_ratFunc_injective hden ht0 ht1 hclear)

/-- On polynomials `P : K[X]`, `ratFuncSubstHom` agrees with `Polynomial.aeval t_rat P`. -/
theorem ratFuncSubstHom_algebraMap {K : Type*} [Field K] {num_P den_P : K[X]} (hden : den_P ≠ 0)
    {t_ps : K⟦X⟧} (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧)) (P : K[X]) :
    ratFuncSubstHom hden ht0 ht1 hclear (algebraMap K[X] (RatFunc K) P) =
      Polynomial.aeval (algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P) P :=
  IsLocalization.lift_eq _ P

/-- `K`-algebra isomorphism between `RatFunc K` and `K⟮t_rat⟯` induced by `X ↦ t_rat`. -/
noncomputable def ratFuncSubstEquiv {K : Type*} [Field K] {num_P den_P : K[X]} (hden : den_P ≠ 0)
    {t_ps : K⟦X⟧} (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧)) :
    RatFunc K ≃ₐ[K]
      (K⟮algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P⟯ :
        IntermediateField K (RatFunc K)) := by
  let t_rat : RatFunc K := algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P
  let Ft : IntermediateField K (RatFunc K) := K⟮t_rat⟯
  let ψ := ratFuncSubstHom hden ht0 ht1 hclear
  have hmem : ∀ r : RatFunc K, ψ r ∈ Ft := by
    intro r
    obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective K[X] r
    rw [map_div₀, ratFuncSubstHom_algebraMap, ratFuncSubstHom_algebraMap]
    have haev : ∀ R : K[X], Polynomial.aeval t_rat R ∈ Ft := fun R ↦ by
      induction R using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact Ft.add_mem hp hq
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact Ft.mul_mem (Ft.algebraMap_mem a)
          (Ft.pow_mem (IntermediateField.mem_adjoin_simple_self K t_rat) n)
    exact Ft.div_mem (haev P) (haev Q)
  let φ : RatFunc K →ₐ[K] Ft :=
    { toFun := fun r ↦ ⟨ψ r, hmem r⟩
      map_one' := Subtype.ext ψ.map_one
      map_mul' := fun x y ↦ Subtype.ext (ψ.map_mul x y)
      map_zero' := Subtype.ext ψ.map_zero
      map_add' := fun x y ↦ Subtype.ext (ψ.map_add x y)
      commutes' := fun c ↦ Subtype.ext (ψ.commutes c) }
  refine AlgEquiv.ofBijective φ ⟨fun x y hxy ↦ ψ.injective (congrArg Subtype.val hxy), fun y ↦ ?_⟩
  let Im : IntermediateField K (RatFunc K) :=
    { carrier := Set.range ψ
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, ψ.map_mul a b⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, ψ.map_add a b⟩
      zero_mem' := ⟨0, ψ.map_zero⟩
      one_mem' := ⟨1, ψ.map_one⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ ψ a⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap K (RatFunc K) c, ψ.commutes c⟩ }
  have ht_mem : t_rat ∈ Im :=
    ⟨RatFunc.X, by
      rw [← RatFunc.algebraMap_X]
      exact (ratFuncSubstHom_algebraMap hden ht0 ht1 hclear Polynomial.X).trans
        (Polynomial.aeval_X t_rat)⟩
  obtain ⟨x, hx⟩ := (IntermediateField.adjoin_simple_le_iff.mpr ht_mem : Ft ≤ Im) y.2
  exact ⟨x, Subtype.ext hx⟩

/-- Coercing `ratFuncSubstEquiv ... r` into `RatFunc K` equals `ratFuncSubstHom ... r`. -/
@[simp]
theorem coe_ratFuncSubstEquiv {K : Type*} [Field K] {num_P den_P : K[X]} (hden : den_P ≠ 0)
    {t_ps : K⟦X⟧} (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧)) (r : RatFunc K) :
    ((ratFuncSubstEquiv hden ht0 ht1 hclear r :
      (K⟮algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P⟯ :
        IntermediateField K (RatFunc K))) : RatFunc K) =
      ratFuncSubstHom hden ht0 ht1 hclear r := by rfl

/-- Compatibility between `laurentSubstHom` and `ratFuncSubstHom` on `RatFunc K`. -/
theorem laurentSubstHom_algebraMap_ratFunc {K : Type*} [Field K] {num_P den_P : K[X]}
    (hden : den_P ≠ 0) {t_ps : K⟦X⟧} (ht0 : PowerSeries.constantCoeff t_ps = 0)
    (ht1 : PowerSeries.coeff 1 t_ps ≠ 0) (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧))
    (r : RatFunc K) :
    laurentSubstHom ht0 ht1 (algebraMap (RatFunc K) K⸨X⸩ r) =
      algebraMap (RatFunc K) K⸨X⸩ (ratFuncSubstHom hden ht0 ht1 hclear r) := by
  let f1 : RatFunc K →+* K⸨X⸩ :=
    (laurentSubstHom ht0 ht1).comp (algebraMap (RatFunc K) K⸨X⸩)
  let f2 : RatFunc K →+* K⸨X⸩ :=
    (algebraMap (RatFunc K) K⸨X⸩).comp (ratFuncSubstHom hden ht0 ht1 hclear).toRingHom
  suffices hf : f1 = f2 from congr($hf r)
  apply IsFractionRing.ringHom_ext (A := K[X])
  intro P
  dsimp [f1, f2]
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
    Polynomial.algebraMap_hahnSeries_apply, laurentSubstHom_coe,
    PowerSeries.subst_coe (PowerSeries.HasSubst.of_constantCoeff_zero' ht0),
    ratFuncSubstHom_algebraMap]
  let t_rat : RatFunc K := algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
      map_mul, map_pow, coe_subst_eq_ratFunc hden hclear,
      algebraMap_field_ratFunc_laurent]
    rfl

/-- Modulo-`p` truncation identity in `RatFunc (ZMod p)`:
`A_P(t_rat) = ρ_rat⁻¹ ^ (p - 1) * H_p(X)^2`. -/
theorem aeval_trunc_eq_inv_pow_mul_HPoly_sq {p : ℕ} [Fact p.Prime] {F_ps : (ZMod p)⟦X⟧}
    {A_P : (ZMod p)[X]} (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p)
    {num_P den_P ρ_P : (ZMod p)[X]} (hden : den_P ≠ 0) (hρ0 : ρ_P ≠ 0) {t_ps : (ZMod p)⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : (ZMod p)⟦X⟧) * t_ps = (num_P : (ZMod p)⟦X⟧))
    (hsub : F_ps.subst t_ps = (ρ_P : (ZMod p)⟦X⟧) * franelSeries p ^ 2) :
    Polynomial.aeval
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) num_P /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) den_P) A_P =
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P)⁻¹ ^ (p - 1) *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) ^ 2 := by
  let ht := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  have hsub_luc : F_ps.subst t_ps =
      (A_P : (ZMod p)⟦X⟧).subst t_ps * (ρ_P : (ZMod p)⟦X⟧) ^ p * (franelSeries p ^ 2) ^ p := by
    conv_lhs => rw [hFluc]
    rw [PowerSeries.subst_mul ht, PowerSeries.subst_pow ht, hsub, mul_pow]
    ring
  have hH_sq : franelSeries p ^ 2 =
      ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) ^ 2 * (franelSeries p ^ 2) ^ p := by
    conv_lhs => rw [franelSeries_eq_HPoly_mul_pow p]
    ring
  have hunit_f : IsUnit (franelSeries p ^ 2) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [constantCoeff_franelSeries]; exact isUnit_one)).pow 2
  have heq_ps : (ρ_P : (ZMod p)⟦X⟧) * ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) ^ 2 =
      (A_P : (ZMod p)⟦X⟧).subst t_ps * (ρ_P : (ZMod p)⟦X⟧) ^ p := by
    apply (hunit_f.pow p).mul_right_cancel
    calc (ρ_P : (ZMod p)⟦X⟧) * ((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) ^ 2 *
          (franelSeries p ^ 2) ^ p
        = (ρ_P : (ZMod p)⟦X⟧) *
            (((HPoly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) ^ 2 * (franelSeries p ^ 2) ^ p) := by ring
      _ = F_ps.subst t_ps := by rw [← hH_sq, ← hsub]
      _ = (A_P : (ZMod p)⟦X⟧).subst t_ps * (ρ_P : (ZMod p)⟦X⟧) ^ p *
            (franelSeries p ^ 2) ^ p := hsub_luc
  have heq_L := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod p)) heq_ps
  have haev_L : (((A_P : (ZMod p)⟦X⟧).subst t_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) =
      algebraMap (RatFunc (ZMod p)) ((ZMod p)⸨X⸩)
        (Polynomial.aeval
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) num_P /
            algebraMap (ZMod p)[X] (RatFunc (ZMod p)) den_P) A_P) := by
    rw [← laurentSubstHom_coe ht0 ht1, ← Polynomial.algebraMap_hahnSeries_apply,
      IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) ((ZMod p)⸨X⸩),
      laurentSubstHom_algebraMap_ratFunc hden ht0 ht1 hclear, ratFuncSubstHom_algebraMap]
  simp only [map_mul, map_pow] at heq_L
  change ((ρ_P : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) * ((HPoly p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) ^ 2 =
    (((A_P : (ZMod p)⟦X⟧).subst t_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) *
      ((ρ_P : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) ^ p at heq_L
  rw [RatFunc.coe_coe, RatFunc.coe_coe, haev_L] at heq_L
  have heq_rf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P *
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) ^ 2 =
      Polynomial.aeval
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) num_P /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) den_P) A_P *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P) ^ p :=
    (algebraMap (RatFunc (ZMod p)) ((ZMod p)⸨X⸩)).injective
      (by simpa [map_mul, map_pow] using heq_L)
  have hρ_rf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P ≠ 0 := by
    simpa [_root_.map_eq_zero] using hρ0
  have hp_pos := (Fact.out : p.Prime).pos
  have hp_pow : (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P) ^ p =
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P) ^ (p - 1) *
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P := by
    rw [← pow_succ, show p - 1 + 1 = p by omega]
  apply mul_right_cancel₀ (pow_ne_zero p hρ_rf)
  rw [← heq_rf]
  symm
  calc (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P)⁻¹ ^ (p - 1) *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) ^ 2 *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P) ^ p
      = ((algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P)⁻¹ ^ (p - 1) *
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P) ^ (p - 1)) *
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) ^ 2 := by
        rw [hp_pow]; ring
    _ = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P *
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) ^ 2 := by
        rw [← mul_pow, inv_mul_cancel₀ hρ_rf, one_pow, one_mul]

/-- Degree equality `[𝔽_p(t)(F_ps) : 𝔽_p(t)] = [Ft⟮ρ_rat * h^2⟯ : Ft]` induced by
`laurentSubstHom`. -/
theorem finrank_adjoin_laurent_eq_param {p : ℕ} [Fact p.Prime] {F_ps : (ZMod p)⟦X⟧}
    {num_P den_P ρ_P : (ZMod p)[X]} (hden : den_P ≠ 0) {t_ps : (ZMod p)⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : (ZMod p)⟦X⟧) * t_ps = (num_P : (ZMod p)⟦X⟧))
    (hsub : F_ps.subst t_ps = (ρ_P : (ZMod p)⟦X⟧) * franelSeries p ^ 2) :
    let t_rat : RatFunc (ZMod p) :=
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) num_P /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) den_P
    let Ft : IntermediateField (ZMod p) (RatFunc (ZMod p)) := (ZMod p)⟮t_rat⟯
    let f_M : franelSqField p :=
      algebraMap (RatFunc (ZMod p)) (franelSqField p)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P) * franelSqGen p
    Module.finrank (RatFunc (ZMod p))
        ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) =
      Module.finrank Ft (Ft⟮f_M⟯) := by
  intro t_rat Ft f_M
  let K := ZMod p
  let Fx := RatFunc K
  let L := K⸨X⸩
  let M := franelSqField p
  let f_L : L := ((F_ps : K⟦X⟧) : L)
  let E_L : IntermediateField Fx L := Fx⟮f_L⟯
  let E_M : IntermediateField Ft M := Ft⟮f_M⟯
  let Φ := laurentSubstHom ht0 ht1
  let e_base : Fx ≃+* Ft := (ratFuncSubstEquiv hden ht0 ht1 hclear).toRingEquiv
  have hΦ_rf : ∀ r : Fx, Φ (algebraMap Fx L r) = algebraMap Ft L (e_base r) := fun r ↦ by
    change laurentSubstHom ht0 ht1 (algebraMap Fx L r) =
      algebraMap Fx L ((ratFuncSubstEquiv hden ht0 ht1 hclear r : Ft) : Fx)
    rw [coe_ratFuncSubstEquiv, laurentSubstHom_algebraMap_ratFunc hden ht0 ht1 hclear]
  have hΦ_f : Φ f_L = (f_M : L) := by
    dsimp [Φ, f_L, f_M]
    rw [laurentSubstHom_coe, hsub, PowerSeries.coe_mul, PowerSeries.coe_pow, RatFunc.coe_coe]
    rfl
  have hmem_EM : ∀ x : E_L, ∃ y : E_M, (y.1 : L) = Φ x.1 := by
    let I_EM : IntermediateField Fx L :=
      { carrier := { x : L | ∃ y : E_M, (y.1 : L) = Φ x }
        mul_mem' := fun {a b} ⟨ya, hya⟩ ⟨yb, hyb⟩ ↦
          ⟨ya * yb, by change (ya.1 : L) * (yb.1 : L) = Φ (a * b); rw [hya, hyb, map_mul]⟩
        add_mem' := fun {a b} ⟨ya, hya⟩ ⟨yb, hyb⟩ ↦
          ⟨ya + yb, by change (ya.1 : L) + (yb.1 : L) = Φ (a + b); rw [hya, hyb, map_add]⟩
        zero_mem' := ⟨0, by change (0 : L) = Φ 0; rw [map_zero]⟩
        one_mem' := ⟨1, by change (1 : L) = Φ 1; rw [map_one]⟩
        inv_mem' := fun {a} ⟨ya, hya⟩ ↦
          ⟨ya⁻¹, by change (ya.1 : L)⁻¹ = Φ a⁻¹; rw [hya, map_inv₀]⟩
        algebraMap_mem' := fun r ↦
          ⟨algebraMap Ft E_M (e_base r), (hΦ_rf r).symm⟩ }
    have hf_I : f_L ∈ I_EM :=
      ⟨⟨f_M, IntermediateField.mem_adjoin_simple_self Ft f_M⟩, hΦ_f.symm⟩
    exact fun x ↦ (IntermediateField.adjoin_simple_le_iff.mpr hf_I : E_L ≤ I_EM) x.2
  have hmem_M : ∀ x : E_L, Φ x.1 ∈ M := fun x ↦ by
    obtain ⟨y, hy⟩ := hmem_EM x
    rw [← hy]
    exact y.1.2
  have hmem_EM' : ∀ x : E_L, (⟨Φ x.1, hmem_M x⟩ : M) ∈ E_M := fun x ↦ by
    obtain ⟨y, hy⟩ := hmem_EM x
    have hmy : (⟨Φ x.1, hmem_M x⟩ : M) = y.1 := Subtype.ext hy.symm
    rw [hmy]
    exact y.2
  let j_hom : E_L →+* E_M :=
    { toFun := fun x ↦ ⟨⟨Φ x.1, hmem_M x⟩, hmem_EM' x⟩
      map_one' := Subtype.ext (Subtype.ext Φ.map_one)
      map_mul' := fun x y ↦ Subtype.ext (Subtype.ext (Φ.map_mul x.1 y.1))
      map_zero' := Subtype.ext (Subtype.ext Φ.map_zero)
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (Φ.map_add x.1 y.1)) }
  have hj_inj : Function.Injective j_hom := fun x y hxy ↦
    Subtype.ext (Φ.injective (congrArg (fun z : E_M ↦ (z.1 : L)) hxy))
  have hj_surj : Function.Surjective j_hom := by
    let J : IntermediateField Ft M :=
      { carrier := { m : M | ∃ x : E_L, (j_hom x).1 = m }
        mul_mem' := by
          rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
          exact ⟨x * y, by rw [map_mul]; rfl⟩
        add_mem' := by
          rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
          exact ⟨x + y, by rw [map_add]; rfl⟩
        zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
        one_mem' := ⟨1, by rw [map_one]; rfl⟩
        inv_mem' := by
          rintro _ ⟨x, rfl⟩
          exact ⟨x⁻¹, by rw [map_inv₀]; rfl⟩
        algebraMap_mem' := fun u ↦
          ⟨algebraMap Fx E_L (e_base.symm u), Subtype.ext (by
            change Φ (algebraMap Fx L (e_base.symm u)) = algebraMap Ft L u
            rw [hΦ_rf, e_base.apply_symm_apply])⟩ }
    have hf_J : f_M ∈ J :=
      ⟨⟨f_L, IntermediateField.mem_adjoin_simple_self Fx f_L⟩, Subtype.ext hΦ_f⟩
    intro y
    obtain ⟨x, hx⟩ := (IntermediateField.adjoin_simple_le_iff.mpr hf_J : E_M ≤ J) y.2
    exact ⟨x, Subtype.ext hx⟩
  let j_equiv : E_L ≃+* E_M := RingEquiv.ofBijective j_hom ⟨hj_inj, hj_surj⟩
  refine Algebra.finrank_eq_of_equiv_equiv e_base j_equiv ?_
  apply RingHom.ext
  intro r
  apply Subtype.ext
  apply Subtype.ext
  exact (hΦ_rf r).symm

section IntrinsicSeriesKummer

variable {p : ℕ} [Fact p.Prime] {F_ps : (ZMod p)⟦X⟧}

/-- Basic nonvanishing and `(p - 1)`-th power formula for the generator of
`(RatFunc (ZMod p))⟮(F_ps : (ZMod p)⸨X⸩)⟯` when `F_ps = A_P * F_ps ^ p`. -/
theorem seriesLaurentGen_pow_sub_one (hF0 : PowerSeries.constantCoeff F_ps = 1)
    {A_P : (ZMod p)[X]} (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p) :
    IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p))
        ((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) ≠ 0 ∧
      (IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p))
          ((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) ^ (p - 1) =
        algebraMap (RatFunc (ZMod p))
          ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯)
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A_P)⁻¹ := by
  let f_L : (ZMod p)⸨X⸩ := ((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)
  let E_L := (RatFunc (ZMod p))⟮f_L⟯
  let y_L : E_L := IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) f_L
  have hF_ne : F_ps ≠ 0 := fun h0 ↦ by
    have := congrArg PowerSeries.constantCoeff h0
    rw [hF0, map_zero] at this
    exact one_ne_zero this
  have hfL_ne : f_L ≠ 0 := by
    intro h
    have h0 : HahnSeries.ofPowerSeries ℤ (ZMod p) F_ps =
        HahnSeries.ofPowerSeries ℤ (ZMod p) 0 := by
      simpa [f_L] using h
    exact hF_ne (HahnSeries.ofPowerSeries_injective h0)
  have hy_ne : y_L ≠ 0 := fun h0 ↦ hfL_ne (congrArg Subtype.val h0)
  have hA_ne : A_P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coe_zero, zero_mul] at hFluc
    exact hF_ne hFluc
  have hL_luc := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod p)) hFluc
  rw [map_mul, map_pow] at hL_luc
  change f_L = ((A_P : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) * f_L ^ p at hL_luc
  rw [RatFunc.coe_coe] at hL_luc
  have hA_L_ne : ((algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A_P : RatFunc (ZMod p)) :
      (ZMod p)⸨X⸩) ≠ 0 := by
    simpa [_root_.map_eq_zero] using hA_ne
  have hp_pos := (Fact.out : p.Prime).pos
  refine ⟨hy_ne, Subtype.ext ?_⟩
  change f_L ^ (p - 1) =
    algebraMap (RatFunc (ZMod p)) ((ZMod p)⸨X⸩)
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A_P)⁻¹
  rw [map_inv₀]
  apply mul_left_cancel₀ hA_L_ne
  rw [mul_inv_cancel₀ hA_L_ne]
  apply mul_right_cancel₀ hfL_ne
  rw [one_mul, mul_assoc, ← pow_succ, show p - 1 + 1 = p by omega]
  exact hL_luc.symm

/-- `𝔽_p(t)(F_ps) / 𝔽_p(t)` is finite-dimensional. -/
theorem seriesLaurentAdjoin_finiteDimensional (hF0 : PowerSeries.constantCoeff F_ps = 1)
    {A_P : (ZMod p)[X]} (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p) :
    FiniteDimensional (RatFunc (ZMod p))
      ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have hroot := hasEnoughRootsOfUnity_of_algebra_zmod (dvd_refl (p - 1)) (RatFunc (ZMod p))
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (RatFunc (ZMod p)) (p - 1)
  have hpow := (seriesLaurentGen_pow_sub_one hF0 hFluc).2
  have := TauCeti.isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ hpow
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top _)
  exact Polynomial.IsSplittingField.finiteDimensional _
    (Polynomial.X ^ (p - 1) - Polynomial.C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A_P)⁻¹)

/-- `𝔽_p(t)(F_ps) / 𝔽_p(t)` is Galois. -/
theorem seriesLaurentAdjoin_isGalois (hF0 : PowerSeries.constantCoeff F_ps = 1)
    {A_P : (ZMod p)[X]} (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p) :
    IsGalois (RatFunc (ZMod p))
      ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have hroot := hasEnoughRootsOfUnity_of_algebra_zmod (dvd_refl (p - 1)) (RatFunc (ZMod p))
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (RatFunc (ZMod p)) (p - 1)
  exact TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ
    (seriesLaurentGen_pow_sub_one hF0 hFluc).2
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top _)

/-- `Gal(𝔽_p(t)(F_ps) / 𝔽_p(t))` is cyclic. -/
theorem seriesLaurentAdjoin_isCyclic (hF0 : PowerSeries.constantCoeff F_ps = 1)
    {A_P : (ZMod p)[X]} (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p) :
    IsCyclic
      (((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) ≃ₐ[RatFunc (ZMod p)]
        ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯)) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have hroot := hasEnoughRootsOfUnity_of_algebra_zmod (dvd_refl (p - 1)) (RatFunc (ZMod p))
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (RatFunc (ZMod p)) (p - 1)
  exact TauCeti.isCyclic_of_pow_eq_of_adjoin_eq_top hζ
    (seriesLaurentGen_pow_sub_one hF0 hFluc).2
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top _)

/-- For an odd prime `p`, when `[𝔽_p(t)(F_ps) : 𝔽_p(t)] ∈ {(p - 1) / 2, p - 1}`, the Kummer ratio
image of `Gal(𝔽_p(t)(F_ps) / 𝔽_p(t))` equals `squaresSubgroup p` if and only if `A_P` is a square
in `(ZMod p)[X]`. -/
theorem seriesLaurentKummer_range_eq_squaresSubgroup_iff (hp2 : p ≠ 2)
    (hF0 : PowerSeries.constantCoeff F_ps = 1) {A_P : (ZMod p)[X]}
    (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p)
    (hdeg :
      Module.finrank (RatFunc (ZMod p))
          ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) = (p - 1) / 2 ∨
        Module.finrank (RatFunc (ZMod p))
          ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) = p - 1) :
    (kummerRatioHom (RatFunc (ZMod p))
      ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) p
      (IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p))
        ((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩))
      (seriesLaurentGen_pow_sub_one hF0 hFluc).1
      ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A_P)⁻¹,
        (seriesLaurentGen_pow_sub_one hF0 hFluc).2.symm⟩).range =
      squaresSubgroup p ↔ IsSquare A_P := by
  have := seriesLaurentAdjoin_finiteDimensional hF0 hFluc
  have := seriesLaurentAdjoin_isGalois hF0 hFluc
  exact (kummerRatioHom_range_eq_squaresSubgroup_iff_isSquare_inv (RatFunc (ZMod p))
    ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) p _
    (seriesLaurentGen_pow_sub_one hF0 hFluc).1 _ hp2
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top _) hdeg
    (by rw [(seriesLaurentGen_pow_sub_one hF0 hFluc).2, ← map_inv₀, inv_inv])).trans
    (isSquare_algebraMap_ratFunc_iff A_P)

/-- Under the same hypotheses, the Kummer ratio image of `Gal(𝔽_p(t)(F_ps) / 𝔽_p(t))` equals `⊤`
if and only if `A_P` is not a square in `(ZMod p)[X]`. -/
theorem seriesLaurentKummer_range_eq_top_iff (hp2 : p ≠ 2)
    (hF0 : PowerSeries.constantCoeff F_ps = 1) {A_P : (ZMod p)[X]}
    (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p)
    (hdeg :
      Module.finrank (RatFunc (ZMod p))
          ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) = (p - 1) / 2 ∨
        Module.finrank (RatFunc (ZMod p))
          ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) = p - 1) :
    (kummerRatioHom (RatFunc (ZMod p))
      ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) p
      (IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p))
        ((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩))
      (seriesLaurentGen_pow_sub_one hF0 hFluc).1
      ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A_P)⁻¹,
        (seriesLaurentGen_pow_sub_one hF0 hFluc).2.symm⟩).range = ⊤ ↔ ¬ IsSquare A_P := by
  have := seriesLaurentAdjoin_finiteDimensional hF0 hFluc
  have := seriesLaurentAdjoin_isGalois hF0 hFluc
  exact (kummerRatioHom_range_eq_top_iff_not_isSquare_inv (RatFunc (ZMod p))
    ((RatFunc (ZMod p))⟮((F_ps : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)⟯) p _
    (seriesLaurentGen_pow_sub_one hF0 hFluc).1 _ hp2
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top _) hdeg
    (by rw [(seriesLaurentGen_pow_sub_one hF0 hFluc).2, ← map_inv₀, inv_inv])).trans
    (not_congr (isSquare_algebraMap_ratFunc_iff A_P))

end IntrinsicSeriesKummer

section ParameterizedTowerHelpers

/-- A squarefree polynomial of positive `natDegree` over a field is not a square. -/
theorem not_isSquare_of_squarefree_of_natDegree_pos {K : Type*} [Field K] {D : K[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) : ¬ IsSquare D := by
  rintro ⟨B, rfl⟩
  have hunitB : IsUnit B := hD B ⟨1, by ring⟩
  have h0 : (B * B).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (hunitB.mul hunitB)
  omega

/-- Under `ratFuncSubstEquiv`, a polynomial `P : K[X]` maps to a square in `Ft` if and only if `P`
is a square in `K[X]`. -/
theorem isSquare_ratFuncSubstEquiv_iff {K : Type*} [Field K] {num_P den_P : K[X]}
    (hden : den_P ≠ 0) {t_ps : K⟦X⟧} (ht0 : PowerSeries.constantCoeff t_ps = 0)
    (ht1 : PowerSeries.coeff 1 t_ps ≠ 0) (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧))
    (P : K[X]) :
    IsSquare (ratFuncSubstEquiv hden ht0 ht1 hclear (algebraMap K[X] (RatFunc K) P)) ↔
      IsSquare P := by
  let e := (ratFuncSubstEquiv hden ht0 ht1 hclear).toRingEquiv
  rw [← isSquare_algebraMap_ratFunc_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨e.symm u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨e u, ?_⟩⟩
  · apply e.injective
    change ratFuncSubstEquiv hden ht0 ht1 hclear (algebraMap K[X] (RatFunc K) P) = _
    rw [hu, map_mul, e.apply_symm_apply]
  · change e (algebraMap K[X] (RatFunc K) P) = _
    rw [hu, map_mul]

/-- If `Ft⟮s⟯ = ⊤` with `s ^ 2 = algebraMap Ft Fx Δ` and `¬ IsSquare Δ`, then `Fx / Ft` is a
quadratic extension. -/
theorem isQuadraticExtension_of_sq_eq_and_adjoin_eq_top {K Fx : Type*} [Field K] [Field Fx]
    [Algebra K Fx] {Ft : IntermediateField K Fx} {Δ : Ft} {s : Fx}
    (hs : s ^ 2 = algebraMap Ft Fx Δ) (hΔ_not : ¬ IsSquare Δ) (hFs : Ft⟮s⟯ = ⊤) :
    Algebra.IsQuadraticExtension Ft Fx := by
  refine ⟨?_⟩
  rw [← IntermediateField.finrank_top' (F := Ft), ← hFs]
  exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hs hΔ_not

private noncomputable def quadConjHom {K Fx : Type*} [Field K] [Field Fx] [Algebra K Fx]
    {Ft : IntermediateField K Fx} {Δ : Ft} {s : Fx}
    (hs : s ^ 2 = algebraMap Ft Fx Δ) (hΔ_not : ¬ IsSquare Δ) (hFs : Ft⟮s⟯ = ⊤) :
    Fx →ₐ[Ft] Fx :=
  let hs_int : IsIntegral Ft s :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [hs]; exact isIntegral_algebraMap)
  let pb := IntermediateField.adjoin.powerBasis hs_int
  have haeval : Polynomial.aeval (-s) (minpoly Ft pb.gen) = 0 := by
    have hfin2 : Module.finrank Ft (Ft⟮s⟯) = 2 :=
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hs hΔ_not
    have hdeg_min : (minpoly Ft s).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hs_int, hfin2]
    have hdvd : minpoly Ft s ∣ Polynomial.X ^ 2 - Polynomial.C Δ :=
      minpoly.dvd Ft s (by simp [hs])
    have hmin_eq : minpoly Ft s = Polynomial.X ^ 2 - Polynomial.C Δ :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic hs_int)
        (Polynomial.monic_X_pow_sub_C Δ (by decide : (2 : ℕ) ≠ 0)) hdvd
        (by rw [Polynomial.natDegree_X_pow_sub_C, hdeg_min])).symm
    have hmin_pb : minpoly Ft pb.gen = minpoly Ft s :=
      (minpoly.algebraMap_eq (algebraMap (Ft⟮s⟯) Fx).injective pb.gen).symm.trans
        (by simp [pb, IntermediateField.adjoin.powerBasis_gen])
    rw [hmin_pb, hmin_eq]
    simp [hs]
  (pb.lift (-s) haeval).comp
    ((IntermediateField.equivOfEq hFs).trans IntermediateField.topEquiv).symm.toAlgHom

private theorem quadConjHom_apply_s {K Fx : Type*} [Field K] [Field Fx] [Algebra K Fx]
    {Ft : IntermediateField K Fx} {Δ : Ft} {s : Fx}
    (hs : s ^ 2 = algebraMap Ft Fx Δ) (hΔ_not : ¬ IsSquare Δ) (hFs : Ft⟮s⟯ = ⊤) :
    quadConjHom hs hΔ_not hFs s = -s := by
  let hs_int : IsIntegral Ft s :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [hs]; exact isIntegral_algebraMap)
  let pb := IntermediateField.adjoin.powerBasis hs_int
  let toAdjoin : Fx →ₐ[Ft] Ft⟮s⟯ :=
    ((IntermediateField.equivOfEq hFs).trans IntermediateField.topEquiv).symm.toAlgHom
  have hts : toAdjoin s = pb.gen := by
    ext; simp [toAdjoin, pb, IntermediateField.adjoin.powerBasis_gen]
  dsimp [quadConjHom]
  exact (congrArg _ hts).trans (pb.lift_gen (-s) _)

/-- Explicit `Ft`-automorphism of `Fx` sending `s ↦ -s` when `Ft⟮s⟯ = ⊤`, `s ^ 2 = Δ`, and
`¬ IsSquare Δ`. -/
noncomputable def quadConjEquiv {K Fx : Type*} [Field K] [Field Fx] [Algebra K Fx]
    {Ft : IntermediateField K Fx} {Δ : Ft} {s : Fx}
    (hs : s ^ 2 = algebraMap Ft Fx Δ) (hΔ_not : ¬ IsSquare Δ) (hFs : Ft⟮s⟯ = ⊤) :
    Fx ≃ₐ[Ft] Fx :=
  let hs_int : IsIntegral Ft s :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [hs]; exact isIntegral_algebraMap)
  have htop_sub : Algebra.adjoin Ft ({s} : Set Fx) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hs_int.isAlgebraic,
      hFs, IntermediateField.top_toSubalgebra]
  have hcomp : (quadConjHom hs hΔ_not hFs).comp (quadConjHom hs hΔ_not hFs) = AlgHom.id Ft Fx :=
    AlgHom.ext_of_adjoin_eq_top htop_sub (Set.eqOn_singleton.mpr (by
      change quadConjHom hs hΔ_not hFs (quadConjHom hs hΔ_not hFs s) = s
      rw [quadConjHom_apply_s, map_neg, quadConjHom_apply_s, neg_neg]))
  AlgEquiv.ofAlgHom (quadConjHom hs hΔ_not hFs) (quadConjHom hs hΔ_not hFs) hcomp hcomp

/-- `quadConjEquiv` sends the quadratic generator `s` to `-s`. -/
@[simp]
theorem quadConjEquiv_apply_s {K Fx : Type*} [Field K] [Field Fx] [Algebra K Fx]
    {Ft : IntermediateField K Fx} {Δ : Ft} {s : Fx}
    (hs : s ^ 2 = algebraMap Ft Fx Δ) (hΔ_not : ¬ IsSquare Δ) (hFs : Ft⟮s⟯ = ⊤) :
    quadConjEquiv hs hΔ_not hFs s = -s :=
  quadConjHom_apply_s hs hΔ_not hFs

/-- Away from characteristic `2`, `quadConjEquiv` is nontrivial (`≠ 1`). -/
theorem quadConjEquiv_ne_one {K Fx : Type*} [Field K] [Field Fx] [Algebra K Fx] [NeZero (2 : Fx)]
    {Ft : IntermediateField K Fx} {Δ : Ft} {s : Fx}
    (hs : s ^ 2 = algebraMap Ft Fx Δ) (hΔ_not : ¬ IsSquare Δ) (hFs : Ft⟮s⟯ = ⊤) :
    quadConjEquiv hs hΔ_not hFs ≠ 1 := by
  intro h1
  have hss : quadConjEquiv hs hΔ_not hFs s = s := congrArg (fun φ : Fx ≃ₐ[Ft] Fx ↦ φ s) h1
  rw [quadConjEquiv_apply_s] at hss
  have hs0 : s = 0 :=
    (mul_eq_zero.mp (show (2 : Fx) * s = 0 by linear_combination -hss)).resolve_left two_ne_zero
  rw [hs0, zero_pow (by decide : 2 ≠ 0)] at hs
  exact hΔ_not ⟨0, (algebraMap Ft Fx).injective (by rw [← hs, mul_zero, map_zero])⟩

/-- Möbius homogenization identity in `RatFunc (ZMod p)`: if a `(ZMod p)`-algebra endomorphism `σ₀`
sends `RatFunc.X ↦ U / V` (`V ≠ 0`), then `σ₀(HPoly p) * V ^ (p - 1)` equals the homogenized
polynomial `∑ n < p, C (coeff n (HPoly p)) * U ^ n * V ^ (p - 1 - n)`. -/
theorem algHom_HPoly_mul_pow_eq_homog {p : ℕ} [Fact p.Prime]
    (σ₀ : RatFunc (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p)) {U V : (ZMod p)[X]} (hV : V ≠ 0)
    (hσX : σ₀ RatFunc.X =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) U / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) V) :
    σ₀ (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) V) ^ (p - 1) =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p))
        (∑ n ∈ Finset.range p, Polynomial.C ((HPoly p).coeff n) * U ^ n * V ^ (p - 1 - n)) := by
  have hp_pos := (Fact.out : p.Prime).pos
  have hH_sum : HPoly p =
      ∑ n ∈ Finset.range p, Polynomial.C ((HPoly p).coeff n) * Polynomial.X ^ n := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hkp : k < p
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [Ne.symm hnk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hkp) hnot
    · rw [coeff_HPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hkp, eq_comm]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have : k ≠ n := by have := Finset.mem_range.mp hn; omega
      simp [this]
  have hv_rf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) V ≠ 0 := by
    simpa [_root_.map_eq_zero] using hV
  conv_lhs => rw [hH_sum]
  simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    hσX, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnp : n < p := Finset.mem_range.mp hn
  have hC_fix : σ₀ (RatFunc.C ((HPoly p).coeff n)) = RatFunc.C ((HPoly p).coeff n) := by
    rw [← RatFunc.algebraMap_eq_C, σ₀.commutes, RatFunc.algebraMap_eq_C]
  have hv_split : (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) V) ^ (p - 1) =
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) V) ^ n *
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) V) ^ (p - 1 - n) := by
    rw [← pow_add, show n + (p - 1 - n) = p - 1 by omega]
  rw [hC_fix, div_pow, hv_split]
  field_simp [hv_rf]

/-- Connects `ratFuncSubstEquiv ... A_P` in `Ft` to `(f_M ^ (p - 1))⁻¹` in `franelSqField p`. -/
theorem algebraMap_ratFuncSubstEquiv_eq_inv_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F_ps : (ZMod p)⟦X⟧} {A_P : (ZMod p)[X]} (hFluc : F_ps = (A_P : (ZMod p)⟦X⟧) * F_ps ^ p)
    {num_P den_P ρ_P : (ZMod p)[X]} (hden : den_P ≠ 0) (hρ0 : ρ_P ≠ 0) {t_ps : (ZMod p)⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : (ZMod p)⟦X⟧) * t_ps = (num_P : (ZMod p)⟦X⟧))
    (hsub : F_ps.subst t_ps = (ρ_P : (ZMod p)⟦X⟧) * franelSeries p ^ 2) :
    let t_rat : RatFunc (ZMod p) :=
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) num_P /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) den_P
    let Ft : IntermediateField (ZMod p) (RatFunc (ZMod p)) := (ZMod p)⟮t_rat⟯
    let A_Ft : Ft :=
      ratFuncSubstEquiv hden ht0 ht1 hclear (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A_P)
    let f_M : franelSqField p :=
      algebraMap (RatFunc (ZMod p)) (franelSqField p)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ρ_P) * franelSqGen p
    algebraMap Ft (franelSqField p) A_Ft = (f_M ^ (p - 1))⁻¹ := by
  intro t_rat Ft A_Ft f_M
  have hp_odd := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hp_pos := (Fact.out : p.Prime).pos
  have he2 : ((p - 1) / 2) * 2 = p - 1 := by omega
  have hw_pow : (franelSqGen p) ^ (p - 1) =
      algebraMap (RatFunc (ZMod p)) (franelSqField p)
        ((algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p))⁻¹ ^ 2) := by
    rw [← he2, pow_mul, franelSqGen_pow_div_two hp2, map_pow]
  change algebraMap (RatFunc (ZMod p)) (franelSqField p) (A_Ft : RatFunc (ZMod p)) = _
  rw [coe_ratFuncSubstEquiv, ratFuncSubstHom_algebraMap,
    aeval_trunc_eq_inv_pow_mul_HPoly_sq hFluc hden hρ0 ht0 ht1 hclear hsub]
  dsimp [f_M]
  rw [mul_pow, hw_pow]
  simp only [map_mul, map_pow, map_inv₀, mul_inv, inv_pow, inv_inv]

/-- Squarefree-discriminant factorization from `¬ IsSquare A_P` when `A_Ft = Δ_Ft * v ^ 2` in
`Ft`. -/
theorem exists_eq_mul_sq_of_ratFuncSubstEquiv_eq_mul_sq {K : Type*} [Field K]
    {num_P den_P D_P A_P : K[X]} (hden : den_P ≠ 0) (hD_sqf : Squarefree D_P) {t_ps : K⟦X⟧}
    (ht0 : PowerSeries.constantCoeff t_ps = 0) (ht1 : PowerSeries.coeff 1 t_ps ≠ 0)
    (hclear : (den_P : K⟦X⟧) * t_ps = (num_P : K⟦X⟧))
    {v : (K⟮algebraMap K[X] (RatFunc K) num_P / algebraMap K[X] (RatFunc K) den_P⟯ :
      IntermediateField K (RatFunc K))}
    (hv : ratFuncSubstEquiv hden ht0 ht1 hclear (algebraMap K[X] (RatFunc K) A_P) =
      ratFuncSubstEquiv hden ht0 ht1 hclear (algebraMap K[X] (RatFunc K) D_P) * v ^ 2) :
    ∃ B : K[X], A_P = D_P * B ^ 2 := by
  let e := ratFuncSubstEquiv hden ht0 ht1 hclear
  have hrf : algebraMap K[X] (RatFunc K) A_P =
      algebraMap K[X] (RatFunc K) D_P * (e.symm v) ^ 2 := by
    apply e.injective
    rw [hv, map_mul, map_pow, e.apply_symm_apply]
  exact exists_eq_mul_sq_of_eq_mul_sq_ratFunc hD_sqf hrf

end ParameterizedTowerHelpers

end LaurentFieldBridge

end Papers.arxiv_2510_23298
