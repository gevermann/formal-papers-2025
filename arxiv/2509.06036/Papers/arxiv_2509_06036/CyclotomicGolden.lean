module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Cyclotomic, Golden-Ratio, Rational-Function, and Projective Matrix Algebra

Foundations for the quantization representations and equivariant modular maps of Topkara and Uludağ
(`arXiv:2509.06036v1`): the primitive sixth root of unity `ω = exp(2πi/6)` and Eisenstein subring
`ℤ[ω]`, non-squareness of `X ^ 2 - X + 1` in `RatFunc ℂ`, the golden ratio `φ` and its conjugate
`φ̄`, and `2 × 2` projective matrix / Möbius calculus over arbitrary fields.

## Main declarations

* `Complex.sixthRootOmega`, `Complex.eisensteinSubring`,
  `Complex.transcendental_adjoin_sixthRootOmega_of_transcendental`.
* `RatFunc.sq_sub_add_one_eq_zero_iff`, `RatFunc.not_isSquare_X_sq_sub_X_add_one`.
* `Real.goldenPhi`, `Real.goldenPhiConj`, `Real.sq_sub_three_mul_add_one_eq_zero_iff`,
  `Complex.sq_add_three_mul_add_one_eq_zero_iff`.
* `Matrix.GeneralLinearGroup.mkFinTwo`, `Matrix.ProjGenLinGroup.mkFinTwo`,
  `Matrix.ProjGenLinGroup.traceSqDivDet`, `Matrix.ProjGenLinGroup.mk_sq_eq_one_iff`,
  `Matrix.ProjGenLinGroup.mk_cube_eq_one_iff`, `Matrix.ProjGenLinGroup.eq_one_of_commute_U_K_S`.

## Source correspondence

* Sections 1.3 & 2 (lines 151, 258–270, 394, 506–508): `Complex.sixthRootOmega`,
  `RatFunc.sq_sub_add_one_eq_zero_iff`, `Matrix.ProjGenLinGroup.mk_sq_eq_one_iff`,
  `Matrix.ProjGenLinGroup.mk_cube_eq_one_iff`.
* Section 3 (lines 1007, 1106): `RatFunc.not_isSquare_X_sq_sub_X_add_one`.
* Section 4 (lines 1191–1204): `Complex.eq_zero_of_eval_eq_zero_of_coeff_mem_eisensteinSubring`.
* Section 5 (lines 1383–1612): `Real.goldenPhi`, `Real.goldenPhiConj`,
  `Real.sq_sub_three_mul_add_one_eq_zero_iff`, `Complex.sq_add_three_mul_add_one_eq_zero_iff`,
  `Matrix.ProjGenLinGroup.traceSqDivDet`, `Matrix.ProjGenLinGroup.eq_one_of_commute_U_K_S`.
-/

public section

namespace Papers.arxiv_2509_06036

open scoped MatrixGroups OnePoint

/-! ### Primitive sixth root of unity and Eisenstein subring -/

section
open Complex
namespace Complex

/-- The primitive sixth root of unity `ω = exp(2πi / 6)` in `ℂ`. -/
noncomputable def sixthRootOmega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)

/-- Defining formula for `Complex.sixthRootOmega`. -/
theorem sixthRootOmega_def : sixthRootOmega = Complex.exp (2 * Real.pi * Complex.I / 6) := by rfl

/-- Cartesian form `ω = 1 / 2 + i (√3 / 2)` of the primitive sixth root of unity. -/
theorem sixthRootOmega_eq_half_add :
    sixthRootOmega = 1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
  have harg : (2 * (Real.pi : ℂ) * Complex.I / 6 : ℂ) = ↑(Real.pi / 3) * Complex.I := by
    push_cast; ring
  rw [sixthRootOmega_def, harg, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

@[simp] theorem sixthRootOmega_re : sixthRootOmega.re = 1 / 2 := by
  rw [sixthRootOmega_eq_half_add]; norm_num

@[simp] theorem sixthRootOmega_im : sixthRootOmega.im = Real.sqrt 3 / 2 := by
  rw [sixthRootOmega_eq_half_add]; simp

/-- The imaginary part of `sixthRootOmega` is strictly positive. -/
theorem sixthRootOmega_im_pos : 0 < sixthRootOmega.im := by rw [sixthRootOmega_im]; positivity

/-- `sixthRootOmega` is nonzero. -/
@[simp] theorem sixthRootOmega_ne_zero : sixthRootOmega ≠ 0 := exp_ne_zero _

/-- Minimal-polynomial relation `ω ^ 2 - ω + 1 = 0` for `sixthRootOmega`. -/
theorem sixthRootOmega_sq_sub_add_one : sixthRootOmega ^ 2 - sixthRootOmega + 1 = 0 := by
  have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := mod_cast Real.sq_sqrt (by norm_num)
  have hIsq : (Complex.I * (Real.sqrt 3 / 2 : ℂ)) ^ 2 = -3 / 4 := by
    rw [mul_pow, I_sq, div_pow, hsq]; norm_num
  rw [sixthRootOmega_eq_half_add]; linear_combination hIsq

/-- Quadratic reduction `ω ^ 2 = ω - 1` for `sixthRootOmega`. -/
theorem sixthRootOmega_sq : sixthRootOmega ^ 2 = sixthRootOmega - 1 := by
  linear_combination sixthRootOmega_sq_sub_add_one

/-- Cube identity `ω ^ 3 = -1` for `sixthRootOmega`. -/
theorem sixthRootOmega_cube : sixthRootOmega ^ 3 = -1 := by
  linear_combination (sixthRootOmega + 1) * sixthRootOmega_sq_sub_add_one

/-- Sixth-power identity `ω ^ 6 = 1` for `sixthRootOmega`. -/
theorem sixthRootOmega_pow_six : sixthRootOmega ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, sixthRootOmega_cube]; norm_num

/-- `sixthRootOmega` is a primitive sixth root of unity in `ℂ`. -/
theorem isPrimitiveRoot_sixthRootOmega : IsPrimitiveRoot sixthRootOmega 6 := by
  simpa [sixthRootOmega_def] using Complex.isPrimitiveRoot_exp 6 (by norm_num)

/-- Inverse formula `ω⁻¹ = 1 - ω` for `sixthRootOmega`. -/
theorem sixthRootOmega_inv : sixthRootOmega⁻¹ = 1 - sixthRootOmega :=
  inv_eq_of_mul_eq_one_right (by linear_combination -sixthRootOmega_sq_sub_add_one)

/-- Complex-conjugate identity `ω⁻¹ = conj(ω)` for `sixthRootOmega`. -/
theorem sixthRootOmega_inv_eq_conj : sixthRootOmega⁻¹ = starRingEnd ℂ sixthRootOmega := by
  apply Complex.ext <;> simp [sixthRootOmega_inv]; norm_num

/-- Minimal-polynomial relation `(ω⁻¹) ^ 2 - ω⁻¹ + 1 = 0` for `sixthRootOmega⁻¹`. -/
theorem sixthRootOmega_inv_sq_sub_add_one : (sixthRootOmega⁻¹) ^ 2 - sixthRootOmega⁻¹ + 1 = 0 := by
  rw [sixthRootOmega_inv]; linear_combination sixthRootOmega_sq_sub_add_one

/-- The imaginary part of `sixthRootOmega⁻¹` is strictly negative. -/
theorem sixthRootOmega_inv_im_neg : (sixthRootOmega⁻¹).im < 0 := by
  rw [sixthRootOmega_inv]; simp

/-- `sixthRootOmega` and its inverse are distinct. -/
theorem sixthRootOmega_ne_inv : sixthRootOmega ≠ sixthRootOmega⁻¹ := fun h ↦ by
  linarith [congrArg Complex.im h, sixthRootOmega_im_pos, sixthRootOmega_inv_im_neg]

/-- `sixthRootOmega` does not lie in the image of `ℝ → ℂ`. -/
theorem sixthRootOmega_not_mem_range_ofReal : sixthRootOmega ∉ Set.range Complex.ofReal := by
  rintro ⟨x, hx⟩; linarith [show sixthRootOmega.im = 0 by simp [← hx], sixthRootOmega_im_pos]

/-- `sixthRootOmega⁻¹` does not lie in the image of `ℝ → ℂ`. -/
theorem sixthRootOmega_inv_not_mem_range_ofReal :
    sixthRootOmega⁻¹ ∉ Set.range Complex.ofReal := by
  rintro ⟨x, hx⟩
  linarith [show (sixthRootOmega⁻¹).im = 0 by simp [← hx], sixthRootOmega_inv_im_neg]

/-- The complex roots of `z ^ 2 - z + 1 = 0` are `sixthRootOmega` and `sixthRootOmega⁻¹`. -/
theorem sq_sub_add_one_eq_zero_iff {z : ℂ} :
    z ^ 2 - z + 1 = 0 ↔ z = sixthRootOmega ∨ z = sixthRootOmega⁻¹ := by
  have hmul : sixthRootOmega * sixthRootOmega⁻¹ = 1 := mul_inv_cancel₀ sixthRootOmega_ne_zero
  have hadd : sixthRootOmega + sixthRootOmega⁻¹ = 1 := by rw [sixthRootOmega_inv]; ring
  have hfac : z ^ 2 - z + 1 = (z - sixthRootOmega) * (z - sixthRootOmega⁻¹) := by
    linear_combination z * hadd - hmul
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The Eisenstein integer subring `ℤ[ω]` inside `ℂ`, defined via `Algebra.adjoin ℤ {ω}`. -/
noncomputable def eisensteinSubring : Subring ℂ :=
  (Algebra.adjoin ℤ ({sixthRootOmega} : Set ℂ)).toSubring

/-- Defining equation for `Complex.eisensteinSubring`. -/
theorem eisensteinSubring_def :
    eisensteinSubring = (Algebra.adjoin ℤ ({sixthRootOmega} : Set ℂ)).toSubring := by rfl

/-- Membership characterization for `Complex.eisensteinSubring`. -/
theorem mem_eisensteinSubring_iff {x : ℂ} :
    x ∈ eisensteinSubring ↔ x ∈ Algebra.adjoin ℤ ({sixthRootOmega} : Set ℂ) := by rfl

/-- The primitive sixth root of unity `ω` lies in `ℤ[ω]`. -/
@[simp] theorem sixthRootOmega_mem_eisensteinSubring : sixthRootOmega ∈ eisensteinSubring :=
  Algebra.self_mem_adjoin_singleton ℤ sixthRootOmega

/-- The conjugate sixth root of unity `ω⁻¹` lies in `ℤ[ω]`. -/
@[simp] theorem sixthRootOmega_inv_mem_eisensteinSubring :
    sixthRootOmega⁻¹ ∈ eisensteinSubring := by
  rw [sixthRootOmega_inv]
  exact eisensteinSubring.sub_mem eisensteinSubring.one_mem sixthRootOmega_mem_eisensteinSubring

/-- Every Eisenstein integer lies in the rational cyclotomic subalgebra `ℚ[ω] ⊆ ℂ`. -/
theorem eisensteinSubring_le_adjoin_rat ⦃x : ℂ⦄ (hx : x ∈ eisensteinSubring) :
    x ∈ Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ) :=
  Algebra.adjoin_le (S := (Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ)).restrictScalars ℤ)
    (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton ℚ sixthRootOmega)) hx

/-- `sixthRootOmega` is algebraic over `ℚ`. -/
theorem isAlgebraic_sixthRootOmega : IsAlgebraic ℚ sixthRootOmega :=
  ⟨Polynomial.X ^ 2 - Polynomial.X + 1,
    fun h0 ↦ by have hc := congrArg (Polynomial.eval 0) h0; norm_num at hc,
    by simp [sixthRootOmega_sq_sub_add_one]⟩

/-- Every element of `Algebra.adjoin ℚ {sixthRootOmega}` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_mem_adjoin_sixthRootOmega {x : ℂ}
    (hx : x ∈ Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ)) : IsAlgebraic ℚ x :=
  (Algebra.isAlgebraic_adjoin_singleton_iff.mpr isAlgebraic_sixthRootOmega) x hx

/-- Every element of `eisensteinSubring` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_mem_eisensteinSubring {x : ℂ} (hx : x ∈ eisensteinSubring) :
    IsAlgebraic ℚ x :=
  isAlgebraic_of_mem_adjoin_sixthRootOmega (eisensteinSubring_le_adjoin_rat hx)

/-- The subalgebra `ℚ[ω]` generated by `sixthRootOmega` is algebraic over `ℚ`. -/
instance instIsAlgebraicRatAdjoinSixthRootOmega :
    Algebra.IsAlgebraic ℚ (Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ)) :=
  (Subalgebra.isAlgebraic_iff _).mp
    (Algebra.isAlgebraic_adjoin_singleton_iff.mpr isAlgebraic_sixthRootOmega)

/-- If `r : ℂ` is transcendental over `ℚ`, then `r` remains transcendental over
`Algebra.adjoin ℚ {sixthRootOmega}`. -/
theorem transcendental_adjoin_sixthRootOmega_of_transcendental {r : ℂ}
    (hr : Transcendental ℚ r) :
    Transcendental (Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ)) r :=
  hr.extendScalars (Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ))

/-- Any polynomial `P : Polynomial ℂ` with coefficients in `Algebra.adjoin ℚ {sixthRootOmega}`
that vanishes at a `ℚ`-transcendental complex number `r` is identically zero. -/
theorem eq_zero_of_eval_eq_zero_of_coeff_mem_adjoin_sixthRootOmega {r : ℂ}
    (hr : ¬ IsAlgebraic ℚ r) {P : Polynomial ℂ}
    (hcoeff : ∀ n, P.coeff n ∈ Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ))
    (heval : Polynomial.eval r P = 0) : P = 0 := by
  let S := Algebra.adjoin ℚ ({sixthRootOmega} : Set ℂ)
  have htr : Transcendental S r := transcendental_adjoin_sixthRootOmega_of_transcendental hr
  let Q : Polynomial S := ∑ i ∈ P.support, Polynomial.monomial i ⟨P.coeff i, hcoeff i⟩
  have hmap : Q.map S.val = P := by
    simp_rw [Q, Polynomial.map_sum, Polynomial.map_monomial]; exact P.as_sum_support.symm
  have haeval : Polynomial.aeval r Q = 0 := by
    have heval' : Polynomial.eval r (Q.map S.val) = 0 := by rwa [hmap]
    rwa [Polynomial.eval_map] at heval'
  rw [← hmap, (transcendental_iff.mp htr) Q haeval, Polynomial.map_zero]

/-- Any polynomial `P : Polynomial ℂ` with Eisenstein-integer coefficients (`ℤ[ω]`) that vanishes
at a `ℚ`-transcendental complex number `r` is identically zero. -/
theorem eq_zero_of_eval_eq_zero_of_coeff_mem_eisensteinSubring {r : ℂ}
    (hr : ¬ IsAlgebraic ℚ r) {P : Polynomial ℂ}
    (hcoeff : ∀ n, P.coeff n ∈ eisensteinSubring) (heval : Polynomial.eval r P = 0) : P = 0 :=
  eq_zero_of_eval_eq_zero_of_coeff_mem_adjoin_sixthRootOmega hr
    (fun n ↦ eisensteinSubring_le_adjoin_rat (hcoeff n)) heval

/-- If `r : ℂ` is transcendental over `ℚ`, then `r` is transcendental over `eisensteinSubring`. -/
theorem transcendental_eisensteinSubring_of_transcendental {r : ℂ}
    (hr : Transcendental ℚ r) : Transcendental eisensteinSubring r := by
  rw [transcendental_iff]; intro P hP
  have hmap0 : P.map eisensteinSubring.subtype = 0 :=
    eq_zero_of_eval_eq_zero_of_coeff_mem_eisensteinSubring hr
      (fun n ↦ by rw [Polynomial.coeff_map]; exact (P.coeff n).2) (by rwa [Polynomial.eval_map])
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using hmap0)

end Complex
end

/-! ### Quadratic roots and non-squareness in `RatFunc ℂ` -/

section
open RatFunc
namespace RatFunc

/-- In `RatFunc ℂ`, the solutions of `u ^ 2 - u + 1 = 0` are `C sixthRootOmega` and
`C sixthRootOmega⁻¹`. -/
theorem sq_sub_add_one_eq_zero_iff {u : RatFunc ℂ} :
    u ^ 2 - u + 1 = 0 ↔
      u = RatFunc.C Complex.sixthRootOmega ∨ u = RatFunc.C Complex.sixthRootOmega⁻¹ := by
  have hmul : RatFunc.C Complex.sixthRootOmega * RatFunc.C Complex.sixthRootOmega⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ Complex.sixthRootOmega_ne_zero, map_one]
  have hadd : RatFunc.C Complex.sixthRootOmega + RatFunc.C Complex.sixthRootOmega⁻¹ = 1 := by
    rw [← map_add, Complex.sixthRootOmega_inv]; simp
  have hfac : u ^ 2 - u + 1 =
      (u - RatFunc.C Complex.sixthRootOmega) * (u - RatFunc.C Complex.sixthRootOmega⁻¹) := by
    linear_combination u * hadd - hmul
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The cyclotomic quadratic `(X : RatFunc ℂ) ^ 2 - X + 1` is nonzero in `RatFunc ℂ`. -/
theorem X_sq_sub_X_add_one_ne_zero : (RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1 ≠ 0 := by
  have hmap : (RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1 =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 - Polynomial.X + 1) := by
    simp [algebraMap_X]
  rw [hmap, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)]
  exact fun h0 ↦ by have hc := congrArg (Polynomial.eval 0) h0; norm_num at hc

/-- The rational function `X ^ 2 - X + 1` is not a square in `RatFunc ℂ`. -/
theorem not_isSquare_X_sq_sub_X_add_one :
    ¬ IsSquare ((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1) := by
  rintro ⟨f, hf⟩
  set p : Polynomial ℂ := f.num
  set q : Polynomial ℂ := f.denom
  have hq : q ≠ 0 := f.denom_ne_zero
  have hq_map : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hf_eq : f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q := (RatFunc.num_div_denom f).symm
  have hclear : ((RatFunc.X : RatFunc ℂ) ^ 2 - RatFunc.X + 1) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) q * algebraMap (Polynomial ℂ) (RatFunc ℂ) q) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p * algebraMap (Polynomial ℂ) (RatFunc ℂ) p := by
    rw [hf, hf_eq]; field_simp
  have hpoly : (Polynomial.X ^ 2 - Polynomial.X + 1) * (q * q) = p * p :=
    RatFunc.algebraMap_injective ℂ (by simpa [algebraMap_X] using hclear)
  let ω : ℂ := Complex.sixthRootOmega
  have hfac : (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω⁻¹) := by
    have hmul : Polynomial.C ω * Polynomial.C ω⁻¹ = (1 : Polynomial ℂ) := by
      rw [← map_mul, mul_inv_cancel₀ Complex.sixthRootOmega_ne_zero, map_one]
    have hadd : Polynomial.C ω + Polynomial.C ω⁻¹ = (1 : Polynomial ℂ) := by
      rw [← map_add, show ω = Complex.sixthRootOmega from rfl, Complex.sixthRootOmega_inv]; simp
    linear_combination Polynomial.X * hadd - hmul
  have hw1 : (Polynomial.X - Polynomial.C ω : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero ω
  have hw2 : (Polynomial.X - Polynomial.C ω⁻¹ : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero ω⁻¹
  have hqq : q * q ≠ 0 := mul_ne_zero hq hq
  have hlhs_ne : ((Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C ω⁻¹)) *
      (q * q) ≠ 0 := mul_ne_zero (mul_ne_zero hw1 hw2) hqq
  rw [hfac] at hpoly
  have hpp : p * p ≠ 0 := hpoly ▸ hlhs_ne
  have hmult := congrArg (Polynomial.rootMultiplicity ω) hpoly
  classical
  rw [Polynomial.rootMultiplicity_mul hlhs_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hw1 hw2),
    Polynomial.rootMultiplicity_mul hqq, Polynomial.rootMultiplicity_mul hpp,
    Polynomial.rootMultiplicity_X_sub_C_self] at hmult
  have hmult_inv : Polynomial.rootMultiplicity ω (Polynomial.X - Polynomial.C ω⁻¹) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr Complex.sixthRootOmega_ne_inv)
  rw [hmult_inv] at hmult; omega

end RatFunc
end

/-! ### Golden ratio and Galois conjugate -/

section
open Real
namespace Real

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- The Galois conjugate `φ̄ = (1 - √5) / 2` of the golden ratio. -/
noncomputable def goldenPhiConj : ℝ := (1 - Real.sqrt 5) / 2

/-- Defining formula for `Real.goldenPhi`. -/
theorem goldenPhi_def : goldenPhi = (1 + Real.sqrt 5) / 2 := by rfl

/-- Defining formula for `Real.goldenPhiConj`. -/
theorem goldenPhiConj_def : goldenPhiConj = (1 - Real.sqrt 5) / 2 := by rfl

/-- Bridge identifying `Real.goldenPhi` with Mathlib's `Real.goldenRatio`. -/
theorem goldenPhi_eq_goldenRatio : goldenPhi = Real.goldenRatio := by rfl

/-- Bridge identifying `Real.goldenPhiConj` with Mathlib's `Real.goldenConj`. -/
theorem goldenPhiConj_eq_goldenConj : goldenPhiConj = Real.goldenConj := by rfl

/-- The golden ratio is strictly positive. -/
theorem goldenPhi_pos : 0 < goldenPhi := goldenRatio_pos

/-- The Galois conjugate of the golden ratio is strictly negative. -/
theorem goldenPhiConj_neg : goldenPhiConj < 0 := goldenConj_neg

@[simp] theorem goldenPhi_ne_zero : goldenPhi ≠ 0 := goldenRatio_ne_zero

@[simp] theorem goldenPhiConj_ne_zero : goldenPhiConj ≠ 0 := goldenConj_ne_zero

/-- Trace identity `φ + φ̄ = 1` for the golden ratio and its conjugate. -/
theorem goldenPhi_add_conj : goldenPhi + goldenPhiConj = 1 := goldenRatio_add_goldenConj

/-- Norm identity `φ * φ̄ = -1` for the golden ratio and its conjugate. -/
theorem goldenPhi_mul_conj : goldenPhi * goldenPhiConj = -1 := goldenRatio_mul_goldenConj

/-- Reciprocal relation `φ̄ = -φ⁻¹`. -/
theorem goldenPhiConj_eq_neg_inv : goldenPhiConj = -goldenPhi⁻¹ := by
  rw [goldenPhi_eq_goldenRatio, goldenPhiConj_eq_goldenConj, inv_goldenRatio, neg_neg]

/-- Fundamental quadratic identity `φ ^ 2 = φ + 1`. -/
theorem goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := goldenRatio_sq

/-- Explicit radical formula `φ ^ 2 = (3 + √5) / 2`. -/
theorem goldenPhi_sq_eq : goldenPhi ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [goldenPhi_sq, goldenPhi_def]; ring

/-- Fundamental quadratic identity `φ̄ ^ 2 = φ̄ + 1`. -/
theorem goldenPhiConj_sq : goldenPhiConj ^ 2 = goldenPhiConj + 1 := goldenConj_sq

/-- Explicit radical formula `φ̄ ^ 2 = (3 - √5) / 2`. -/
theorem goldenPhiConj_sq_eq : goldenPhiConj ^ 2 = (3 - Real.sqrt 5) / 2 := by
  rw [goldenPhiConj_sq, goldenPhiConj_def]; ring

/-- `φ ^ 2` is strictly positive. -/
theorem goldenPhi_sq_pos : 0 < goldenPhi ^ 2 := sq_pos_of_pos goldenPhi_pos

/-- `φ̄ ^ 2` is strictly positive. -/
theorem goldenPhiConj_sq_pos : 0 < goldenPhiConj ^ 2 := sq_pos_of_neg goldenPhiConj_neg

/-- `1 < φ ^ 2`. -/
theorem one_lt_goldenPhi_sq : 1 < goldenPhi ^ 2 := by linarith [goldenPhi_sq, goldenPhi_pos]

/-- Product identity `φ ^ 2 * φ̄ ^ 2 = 1`. -/
theorem goldenPhi_sq_mul_conj_sq : goldenPhi ^ 2 * goldenPhiConj ^ 2 = 1 := by
  rw [← mul_pow, goldenPhi_mul_conj]; norm_num

/-- Sum identity `φ ^ 2 + φ̄ ^ 2 = 3`. -/
theorem goldenPhi_sq_add_conj_sq : goldenPhi ^ 2 + goldenPhiConj ^ 2 = 3 := by
  rw [goldenPhi_sq, goldenPhiConj_sq]; linarith [goldenPhi_add_conj]

/-- `goldenPhi` and `goldenPhiConj` are distinct. -/
theorem goldenPhi_ne_conj : goldenPhi ≠ goldenPhiConj := by
  linarith [goldenPhi_pos, goldenPhiConj_neg]

/-- `goldenPhi ^ 2` and `goldenPhiConj ^ 2` are distinct. -/
theorem goldenPhi_sq_ne_conj_sq : goldenPhi ^ 2 ≠ goldenPhiConj ^ 2 := by
  linarith [one_lt_goldenPhi_sq, goldenPhiConj_sq, goldenPhiConj_neg]

/-- In `ℝ`, the roots of `x ^ 2 - 3 * x + 1 = 0` are `goldenPhi ^ 2` and `goldenPhiConj ^ 2`. -/
theorem sq_sub_three_mul_add_one_eq_zero_iff {x : ℝ} :
    x ^ 2 - 3 * x + 1 = 0 ↔ x = goldenPhi ^ 2 ∨ x = goldenPhiConj ^ 2 := by
  have hfac : x ^ 2 - 3 * x + 1 = (x - goldenPhi ^ 2) * (x - goldenPhiConj ^ 2) := by
    linear_combination x * goldenPhi_sq_add_conj_sq - goldenPhi_sq_mul_conj_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In `ℝ`, the roots of `r ^ 2 + 3 * r + 1 = 0` are `-goldenPhi ^ 2` and `-goldenPhiConj ^ 2`. -/
theorem sq_add_three_mul_add_one_eq_zero_iff {r : ℝ} :
    r ^ 2 + 3 * r + 1 = 0 ↔ r = -(goldenPhi ^ 2) ∨ r = -(goldenPhiConj ^ 2) := by
  have hfac : r ^ 2 + 3 * r + 1 = (r + goldenPhi ^ 2) * (r + goldenPhiConj ^ 2) := by
    linear_combination -r * goldenPhi_sq_add_conj_sq - goldenPhi_sq_mul_conj_sq
  rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]

end Real
end

namespace Complex

/-- In `ℂ`, the roots of `z ^ 2 - 3 * z + 1 = 0` are `(Real.goldenPhi : ℂ) ^ 2` and
`(Real.goldenPhiConj : ℂ) ^ 2`. -/
theorem sq_sub_three_mul_add_one_eq_zero_iff {z : ℂ} :
    z ^ 2 - 3 * z + 1 = 0 ↔
      z = (Real.goldenPhi : ℂ) ^ 2 ∨ z = (Real.goldenPhiConj : ℂ) ^ 2 := by
  have hfac : z ^ 2 - 3 * z + 1 =
      (z - (Real.goldenPhi : ℂ) ^ 2) * (z - (Real.goldenPhiConj : ℂ) ^ 2) := by
    linear_combination z * (mod_cast Real.goldenPhi_sq_add_conj_sq :
      (Real.goldenPhi : ℂ) ^ 2 + (Real.goldenPhiConj : ℂ) ^ 2 = 3) -
      (mod_cast Real.goldenPhi_sq_mul_conj_sq :
        (Real.goldenPhi : ℂ) ^ 2 * (Real.goldenPhiConj : ℂ) ^ 2 = 1)
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In `ℂ`, the roots of `r ^ 2 + 3 * r + 1 = 0` are `-((Real.goldenPhi : ℂ) ^ 2)` and
`-((Real.goldenPhiConj : ℂ) ^ 2)`. -/
theorem sq_add_three_mul_add_one_eq_zero_iff {r : ℂ} :
    r ^ 2 + 3 * r + 1 = 0 ↔
      r = -((Real.goldenPhi : ℂ) ^ 2) ∨ r = -((Real.goldenPhiConj : ℂ) ^ 2) := by
  have hfac : r ^ 2 + 3 * r + 1 =
      (r + (Real.goldenPhi : ℂ) ^ 2) * (r + (Real.goldenPhiConj : ℂ) ^ 2) := by
    linear_combination -r * (mod_cast Real.goldenPhi_sq_add_conj_sq :
      (Real.goldenPhi : ℂ) ^ 2 + (Real.goldenPhiConj : ℂ) ^ 2 = 3) -
      (mod_cast Real.goldenPhi_sq_mul_conj_sq :
        (Real.goldenPhi : ℂ) ^ 2 * (Real.goldenPhiConj : ℂ) ^ 2 = 1)
  rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]

/-- `-((Real.goldenPhi : ℂ) ^ 2)` is nonzero. -/
theorem neg_goldenPhi_sq_ne_zero : -((Real.goldenPhi : ℂ) ^ 2) ≠ 0 :=
  neg_ne_zero.mpr (pow_ne_zero 2 (mod_cast Real.goldenPhi_ne_zero))

/-- `-((Real.goldenPhiConj : ℂ) ^ 2)` is nonzero. -/
theorem neg_goldenPhiConj_sq_ne_zero : -((Real.goldenPhiConj : ℂ) ^ 2) ≠ 0 :=
  neg_ne_zero.mpr (pow_ne_zero 2 (mod_cast Real.goldenPhiConj_ne_zero))

/-- `-((Real.goldenPhi : ℂ) ^ 2)` and `-((Real.goldenPhiConj : ℂ) ^ 2)` are distinct. -/
theorem neg_goldenPhi_sq_ne_conj_sq :
    -((Real.goldenPhi : ℂ) ^ 2) ≠ -((Real.goldenPhiConj : ℂ) ^ 2) := by
  rw [ne_eq, neg_inj]; exact_mod_cast Real.goldenPhi_sq_ne_conj_sq

/-- Neither `-φ ^ 2` nor `-φ̄ ^ 2` is a root of the cyclotomic polynomial `r ^ 2 - r + 1`. -/
theorem sq_sub_add_one_ne_zero_of_eq_neg_goldenPhi_sq {r : ℂ}
    (hr : r = -((Real.goldenPhi : ℂ) ^ 2) ∨ r = -((Real.goldenPhiConj : ℂ) ^ 2)) :
    r ^ 2 - r + 1 ≠ 0 := by
  have hquad : r ^ 2 + 3 * r + 1 = 0 := sq_add_three_mul_add_one_eq_zero_iff.mpr hr
  have hr0 : r ≠ 0 := hr.elim (fun h ↦ h ▸ neg_goldenPhi_sq_ne_zero)
    (fun h ↦ h ▸ neg_goldenPhiConj_sq_ne_zero)
  exact fun hcyc ↦ mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hr0 (by linear_combination hquad - hcyc)

/-- `r ^ 2 - r + 1 ≠ 0` at `r = -((Real.goldenPhi : ℂ) ^ 2)`. -/
theorem neg_goldenPhi_sq_sq_sub_add_one_ne_zero :
    (-((Real.goldenPhi : ℂ) ^ 2)) ^ 2 - (-((Real.goldenPhi : ℂ) ^ 2)) + 1 ≠ 0 :=
  sq_sub_add_one_ne_zero_of_eq_neg_goldenPhi_sq (Or.inl rfl)

/-- `r ^ 2 - r + 1 ≠ 0` at `r = -((Real.goldenPhiConj : ℂ) ^ 2)`. -/
theorem neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero :
    (-((Real.goldenPhiConj : ℂ) ^ 2)) ^ 2 - (-((Real.goldenPhiConj : ℂ) ^ 2)) + 1 ≠ 0 :=
  sq_sub_add_one_ne_zero_of_eq_neg_goldenPhi_sq (Or.inr rfl)

end Complex

/-! ### `2 × 2` general and projective linear matrices and Möbius algebra -/

section
open Matrix Matrix.GeneralLinearGroup
namespace Matrix.GeneralLinearGroup

section CommRing

variable {R : Type*} [CommRing R]

/-- Construct an element of `GL (Fin 2) R` from four entries `a, b, c, d : R` whose determinant
`a * d - b * c` is a unit. -/
noncomputable def mkFinTwo (a b c d : R) (h : IsUnit (a * d - b * c)) : GL (Fin 2) R :=
  Matrix.nonsingInvUnit (Matrix.of ![![a, b], ![c, d]]) (by simpa [Matrix.det_fin_two] using h)

/-- Defining equation for `Matrix.GeneralLinearGroup.mkFinTwo`. -/
theorem mkFinTwo_def (a b c d : R) (h : IsUnit (a * d - b * c)) :
    mkFinTwo a b c d h = Matrix.nonsingInvUnit (Matrix.of ![![a, b], ![c, d]])
      (by simpa [Matrix.det_fin_two] using h) := by rfl

@[simp] theorem coe_mkFinTwo (a b c d : R) (h : IsUnit (a * d - b * c)) :
    (mkFinTwo a b c d h : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![a, b], ![c, d]] := by rfl

/-- Every element of `GL (Fin 2) R` is represented by `mkFinTwo` of its four entries. -/
theorem eq_mkFinTwo (g : GL (Fin 2) R) :
    g = mkFinTwo (g 0 0) (g 0 1) (g 1 0) (g 1 1)
      (by simpa [Matrix.det_fin_two] using g.det.isUnit) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Product of two `2 × 2` general linear matrices given by `mkFinTwo`. -/
theorem mkFinTwo_mul (a₁ b₁ c₁ d₁ : R) (h₁ : IsUnit (a₁ * d₁ - b₁ * c₁))
    (a₂ b₂ c₂ d₂ : R) (h₂ : IsUnit (a₂ * d₂ - b₂ * c₂)) :
    mkFinTwo a₁ b₁ c₁ d₁ h₁ * mkFinTwo a₂ b₂ c₂ d₂ h₂ =
      mkFinTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) (by convert h₁.mul h₂ using 1; ring) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem map_mkFinTwo {S : Type*} [CommRing S] (f : R →+* S)
    (a b c d : R) (h : IsUnit (a * d - b * c)) :
    GeneralLinearGroup.map f (mkFinTwo a b c d h) =
      mkFinTwo (f a) (f b) (f c) (f d) (by simpa [map_sub, map_mul] using h.map f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end CommRing

section OnePoint

variable {F : Type*} [Field F] [DecidableEq F]

@[simp] theorem mkFinTwo_smul_coe (a b c d : F) (h : IsUnit (a * d - b * c)) (x : F) :
    mkFinTwo a b c d h • (x : OnePoint F) =
      if c * x + d = 0 then ∞ else ↑((a * x + b) / (c * x + d)) := by
  rw [OnePoint.smul_some_eq_ite]; rfl

@[simp] theorem mkFinTwo_smul_infty (a b c d : F) (h : IsUnit (a * d - b * c)) :
    mkFinTwo a b c d h • (∞ : OnePoint F) = if c = 0 then ∞ else ↑(a / c) := by
  rw [OnePoint.smul_infty_eq_ite]; rfl

end OnePoint

end Matrix.GeneralLinearGroup
end

namespace Matrix.ProjGenLinGroup

open _root_.Matrix _root_.Matrix.ProjGenLinGroup

section CommRing

variable {R : Type*} [CommRing R]

/-- Construct an element of `PGL(2, R)` from four entries `a, b, c, d : R` whose determinant
`a * d - b * c` is a unit. -/
noncomputable def mkFinTwo (a b c d : R) (h : IsUnit (a * d - b * c)) : PGL(2, R) :=
  mk (GeneralLinearGroup.mkFinTwo a b c d h)

/-- Defining equation for `Matrix.ProjGenLinGroup.mkFinTwo`. -/
theorem mkFinTwo_def (a b c d : R) (h : IsUnit (a * d - b * c)) :
    mkFinTwo a b c d h = mk (GeneralLinearGroup.mkFinTwo a b c d h) := by rfl

/-- Every class `mk g` in `PGL(2, R)` equals `mkFinTwo` of the four entries of `g`. -/
theorem mk_eq_mkFinTwo (g : GL (Fin 2) R) :
    mk g = mkFinTwo (g 0 0) (g 0 1) (g 1 0) (g 1 1)
      (by simpa [Matrix.det_fin_two] using g.det.isUnit) := by
  rw [mkFinTwo_def, ← GeneralLinearGroup.eq_mkFinTwo g]

/-- Product formula for `mkFinTwo` in `PGL(2, R)`. -/
theorem mkFinTwo_mul (a₁ b₁ c₁ d₁ : R) (h₁ : IsUnit (a₁ * d₁ - b₁ * c₁))
    (a₂ b₂ c₂ d₂ : R) (h₂ : IsUnit (a₂ * d₂ - b₂ * c₂)) :
    mkFinTwo a₁ b₁ c₁ d₁ h₁ * mkFinTwo a₂ b₂ c₂ d₂ h₂ =
      mkFinTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) (by convert h₁.mul h₂ using 1; ring) := by
  rw [mkFinTwo_def, mkFinTwo_def, ← map_mul, GeneralLinearGroup.mkFinTwo_mul, mkFinTwo_def]

/-- Adjugate inverse formula in `PGL(2, R)`:
`(mkFinTwo a b c d h)⁻¹ = mkFinTwo d (-b) (-c) a h'`. -/
theorem mkFinTwo_inv (a b c d : R) (h : IsUnit (a * d - b * c)) :
    (mkFinTwo a b c d h)⁻¹ = mkFinTwo d (-b) (-c) a (by convert h using 1; ring) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mkFinTwo_mul, mkFinTwo_def, mk_eq_one, GeneralLinearGroup.mem_center_iff_entries]
  simp only [GeneralLinearGroup.coe_mkFinTwo, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by ring, by ring, by ring⟩

@[simp] theorem map_mkFinTwo {S : Type*} [CommRing S] (f : R →+* S)
    (a b c d : R) (h : IsUnit (a * d - b * c)) :
    map f (mkFinTwo a b c d h) =
      mkFinTwo (f a) (f b) (f c) (f d) (by simpa [map_sub, map_mul] using h.map f) := by
  rw [mkFinTwo_def, map_mk, GeneralLinearGroup.map_mkFinTwo, mkFinTwo_def]

/-- Two `mkFinTwo` elements in `PGL(2, R)` agree iff their coefficients differ by a unit scalar. -/
theorem mkFinTwo_eq_mkFinTwo_iff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R}
    (h₁ : IsUnit (a₁ * d₁ - b₁ * c₁)) (h₂ : IsUnit (a₂ * d₂ - b₂ * c₂)) :
    mkFinTwo a₁ b₁ c₁ d₁ h₁ = mkFinTwo a₂ b₂ c₂ d₂ h₂ ↔
      ∃ u : Rˣ, a₁ * (u : R) = a₂ ∧ b₁ * (u : R) = b₂ ∧
        c₁ * (u : R) = c₂ ∧ d₁ * (u : R) = d₂ := by
  rw [mkFinTwo_def, mkFinTwo_def, mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, ha, hb, hc, hd⟩ ↦ ⟨u, ?_⟩⟩
  · have hm := congrArg Units.val hu
    exact ⟨by simpa [Matrix.scalar_apply] using congrFun (congrFun hm 0) 0,
      by simpa [Matrix.scalar_apply] using congrFun (congrFun hm 0) 1,
      by simpa [Matrix.scalar_apply] using congrFun (congrFun hm 1) 0,
      by simpa [Matrix.scalar_apply] using congrFun (congrFun hm 1) 1⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, ha, hb, hc, hd]

end CommRing

section OnePoint

variable {F : Type*} [Field F] [DecidableEq F]

@[simp] theorem mkFinTwo_smul_coe (a b c d : F) (h : IsUnit (a * d - b * c)) (x : F) :
    mkFinTwo a b c d h • (x : OnePoint F) =
      if c * x + d = 0 then ∞ else ↑((a * x + b) / (c * x + d)) := by
  rw [mkFinTwo_def, OnePoint.pglMk_smul, GeneralLinearGroup.mkFinTwo_smul_coe]

@[simp] theorem mkFinTwo_smul_infty (a b c d : F) (h : IsUnit (a * d - b * c)) :
    mkFinTwo a b c d h • (∞ : OnePoint F) = if c = 0 then ∞ else ↑(a / c) := by
  rw [mkFinTwo_def, OnePoint.pglMk_smul, GeneralLinearGroup.mkFinTwo_smul_infty]

/-- Möbius action of `mkFinTwo` at an affine point `x : F` where `c * x + d ≠ 0`. -/
theorem mkFinTwo_smul_coe_of_ne_zero {a b c d x : F} (h : IsUnit (a * d - b * c))
    (hden : c * x + d ≠ 0) :
    mkFinTwo a b c d h • (x : OnePoint F) = ↑((a * x + b) / (c * x + d)) := by simp [hden]

/-- Möbius action of `mkFinTwo` at `∞` when `c ≠ 0`. -/
theorem mkFinTwo_smul_infty_of_ne_zero {a b c d : F} (h : IsUnit (a * d - b * c)) (hc : c ≠ 0) :
    mkFinTwo a b c d h • (∞ : OnePoint F) = ↑(a / c) := by simp [hc]

end OnePoint

section Field

variable {F : Type*} [Field F]

/-- The projective conjugacy invariant `tr(g) ^ 2 / det(g)` on `PGL(2, F)`, well-defined because
rescaling a `2 × 2` matrix by a nonzero scalar multiplies both `tr(g) ^ 2` and `det(g)` by its
square. -/
noncomputable def traceSqDivDet (m : PGL(2, F)) : F :=
  Quotient.liftOn' m
    (fun g : GL (Fin 2) F ↦
      (g : Matrix (Fin 2) (Fin 2) F).trace ^ 2 / (g : Matrix (Fin 2) (Fin 2) F).det)
    fun g₁ g₂ hrel ↦ by
      obtain ⟨u, rfl⟩ := mk_eq_mk_iff.mp (Quotient.sound' hrel)
      have hmat : ((g₁ * GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) = (u : F) • (g₁ : Matrix (Fin 2) (Fin 2) F) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
      rw [hmat, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, smul_eq_mul, mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero 2 u.ne_zero)]

@[simp] theorem traceSqDivDet_mk (g : GL (Fin 2) F) :
    traceSqDivDet (mk g) =
      (g : Matrix (Fin 2) (Fin 2) F).trace ^ 2 / (g : Matrix (Fin 2) (Fin 2) F).det := by rfl

@[simp] theorem traceSqDivDet_mkFinTwo (a b c d : F) (h : IsUnit (a * d - b * c)) :
    traceSqDivDet (mkFinTwo a b c d h) = (a + d) ^ 2 / (a * d - b * c) := by
  rw [mkFinTwo_def, traceSqDivDet_mk, GeneralLinearGroup.coe_mkFinTwo,
    Matrix.trace_fin_two, Matrix.det_fin_two]; rfl

@[simp] theorem traceSqDivDet_one : traceSqDivDet (1 : PGL(2, F)) = 4 := by
  rw [← mk_one, traceSqDivDet_mk, Units.val_one, Matrix.trace_one, Fintype.card_fin,
    Matrix.det_one]; norm_num

/-- `traceSqDivDet` is invariant under conjugation in `PGL(2, F)`. -/
theorem traceSqDivDet_conj (m g : PGL(2, F)) :
    traceSqDivDet (m * g * m⁻¹) = traceSqDivDet g := by
  induction m using ProjGenLinGroup.induction_on with | mk M =>
  induction g using ProjGenLinGroup.induction_on with | mk G =>
  rw [← map_inv, ← map_mul, ← map_mul, traceSqDivDet_mk, traceSqDivDet_mk]
  have htr : ((M * G * M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace =
      (G : Matrix (Fin 2) (Fin 2) F).trace := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul]
  have hdet : ((M * G * M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
      (G : Matrix (Fin 2) (Fin 2) F).det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, M.mul_inv, Matrix.det_one, one_mul]
  rw [htr, hdet]

/-- `traceSqDivDet` commutes with ring homomorphisms between fields. -/
theorem traceSqDivDet_map {E : Type*} [Field E] (f : F →+* E) (m : PGL(2, F)) :
    traceSqDivDet (map f m) = f (traceSqDivDet m) := by
  induction m using ProjGenLinGroup.induction_on with | mk g =>
  rw [map_mk, traceSqDivDet_mk, traceSqDivDet_mk]
  have hcoe : ((GeneralLinearGroup.map f g : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      (g : Matrix (Fin 2) (Fin 2) F).map f := rfl
  have htr : ((g : Matrix (Fin 2) (Fin 2) F).map f).trace =
      f ((g : Matrix (Fin 2) (Fin 2) F).trace) := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, map_add]
  have hdet : ((g : Matrix (Fin 2) (Fin 2) F).map f).det =
      f ((g : Matrix (Fin 2) (Fin 2) F).det) := by rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp
  rw [hcoe, htr, hdet, map_div₀, map_pow]

private lemma exists_val_eq_smul_one_of_mem_center {g : GL (Fin 2) F}
    (hg : g ∈ Subgroup.center (GL (Fin 2) F)) :
    ∃ u : F, (g : Matrix (Fin 2) (Fin 2) F) = u • (1 : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨u, hu⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨u, by rw [← hu]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]⟩

private lemma mem_center_of_smul_eq_smul_one {g : GL (Fin 2) F} {a b : F} (ha : a ≠ 0)
    (h : a • (g : Matrix (Fin 2) (Fin 2) F) = b • (1 : Matrix (Fin 2) (Fin 2) F)) :
    g ∈ Subgroup.center (GL (Fin 2) F) := by
  have hg : (g : Matrix (Fin 2) (Fin 2) F) = (a⁻¹ * b) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [← one_smul F (g : Matrix (Fin 2) (Fin 2) F), ← inv_mul_cancel₀ ha, ← smul_smul, h,
      smul_smul]
  rw [GeneralLinearGroup.mem_center_iff_entries, hg]; simp

/-- Projective order-2 criterion: for `g : GL (Fin 2) F`, `(mk g) ^ 2 = 1` in `PGL(2, F)` if and
only if `mk g = 1` or `(g : Matrix (Fin 2) (Fin 2) F).trace = 0`. -/
theorem mk_sq_eq_one_iff {g : GL (Fin 2) F} :
    (mk g) ^ 2 = 1 ↔ mk g = 1 ∨ (g : Matrix (Fin 2) (Fin 2) F).trace = 0 := by
  set M : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
  have hCH := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M
  constructor
  · intro hsq
    by_cases htr : M.trace = 0
    · exact Or.inr htr
    · left
      obtain ⟨u, hu⟩ := exists_val_eq_smul_one_of_mem_center (mk_eq_one.mp (map_pow mk g 2 ▸ hsq))
      rw [Units.val_pow_eq_pow_val, show M ^ 2 = M.trace • M - M.det • 1 from hCH,
        sub_eq_iff_eq_add, ← add_smul] at hu
      exact mk_eq_one.mpr (mem_center_of_smul_eq_smul_one htr hu)
  · rintro (h1 | htr)
    · rw [h1, one_pow]
    · rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_entries, Units.val_pow_eq_pow_val]
      have hM2 : M ^ 2 = (-M.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [hCH, htr, zero_smul, zero_sub, neg_smul]
      change (M ^ 2) 0 1 = 0 ∧ (M ^ 2) 1 0 = 0 ∧ (M ^ 2) 0 0 = (M ^ 2) 1 1
      rw [hM2]; simp

/-- Projective order-2 criterion directly on `m : PGL(2, F)` via `traceSqDivDet`. -/
theorem sq_eq_one_iff {m : PGL(2, F)} :
    m ^ 2 = 1 ↔ m = 1 ∨ traceSqDivDet m = 0 := by
  induction m using ProjGenLinGroup.induction_on with | mk g =>
  rw [mk_sq_eq_one_iff, traceSqDivDet_mk, div_eq_zero_iff, sq_eq_zero_iff]
  exact or_congr_right ⟨Or.inl, fun h ↦ h.elim id fun hd ↦ (g.det_ne_zero hd).elim⟩

/-- Projective order-3 criterion: for `g : GL (Fin 2) F` with `mk g ≠ 1`, `(mk g) ^ 3 = 1` in
`PGL(2, F)` if and only if `tr(g) ^ 2 = det(g)`. -/
theorem mk_cube_eq_one_iff {g : GL (Fin 2) F} (hg : mk g ≠ 1) :
    (mk g) ^ 3 = 1 ↔
      (g : Matrix (Fin 2) (Fin 2) F).trace ^ 2 = (g : Matrix (Fin 2) (Fin 2) F).det := by
  set M : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
  have hM3 : M ^ 3 = (M.trace ^ 2 - M.det) • M - (M.trace * M.det) • 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Matrix.pow_add_two_fin_two, pow_one,
      Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, smul_sub, smul_smul, smul_smul, ← sq]
    module
  constructor
  · intro hcube
    by_contra hne
    obtain ⟨u, hu⟩ := exists_val_eq_smul_one_of_mem_center (mk_eq_one.mp (map_pow mk g 3 ▸ hcube))
    rw [Units.val_pow_eq_pow_val,
      show M ^ 3 = (M.trace ^ 2 - M.det) • M - (M.trace * M.det) • 1 from hM3,
      sub_eq_iff_eq_add, ← add_smul] at hu
    exact hg (mk_eq_one.mpr (mem_center_of_smul_eq_smul_one (sub_ne_zero.mpr hne) hu))
  · intro heq
    have hscalar : M ^ 3 = (-(M.trace * M.det)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [hM3, sub_eq_zero.mpr heq, zero_smul, zero_sub, neg_smul]
    rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_entries, Units.val_pow_eq_pow_val]
    change (M ^ 3) 0 1 = 0 ∧ (M ^ 3) 1 0 = 0 ∧ (M ^ 3) 0 0 = (M ^ 3) 1 1
    rw [hscalar]; simp

/-- Projective order-3 criterion directly on `m : PGL(2, F)` with `m ≠ 1` via `traceSqDivDet`. -/
theorem cube_eq_one_iff {m : PGL(2, F)} (hm : m ≠ 1) :
    m ^ 3 = 1 ↔ traceSqDivDet m = 1 := by
  induction m using ProjGenLinGroup.induction_on with | mk g =>
  rw [mk_cube_eq_one_iff hm, traceSqDivDet_mk, div_eq_one_iff_eq g.det_ne_zero]

private lemma eq_one_of_commute_T_of_smul_infty_eq_zero [DecidableEq F] {m g : PGL(2, F)}
    (hT : Commute m (mkFinTwo (1 : F) 1 0 1 (by norm_num))) (hg : Commute m g)
    (hg_inf : g • (∞ : OnePoint F) = ((0 : F) : OnePoint F)) : m = 1 := by
  set pT : PGL(2, F) := mkFinTwo (1 : F) 1 0 1 (by norm_num)
  have hT_fix (p : OnePoint F) : pT • p = p → p = ∞ := by
    cases p with
    | infty => exact fun _ ↦ rfl
    | coe x =>
      simp only [pT, mkFinTwo_smul_coe, zero_mul, zero_add, one_ne_zero, ↓reduceIte, one_mul,
        div_one, OnePoint.coe_eq_coe]
      exact fun hx ↦ (one_ne_zero (by linear_combination hx : (1 : F) = 0)).elim
  have hinf : m • (∞ : OnePoint F) = ∞ := hT_fix _ <| by
    rw [← mul_smul, ← hT.eq, mul_smul]; simp [pT]
  have h0 : m • ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) := by
    rw [← hg_inf, ← mul_smul, hg.eq, mul_smul, hinf]
  have hT_0 : pT • ((0 : F) : OnePoint F) = ((1 : F) : OnePoint F) := by simp [pT]
  have h1 : m • ((1 : F) : OnePoint F) = ((1 : F) : OnePoint F) := by
    rw [← hT_0, ← mul_smul, hT.eq, mul_smul, h0]
  induction m using ProjGenLinGroup.induction_on with | mk A =>
  rw [OnePoint.pglMk_smul] at h0 h1 hinf
  exact mk_eq_one.mpr (TauCeti.mem_center_of_smul_zero_one_infty_eq_self h0 h1 hinf)

/-- Over any field `F`, an element `m : PGL(2, F)` that commutes with both `T : x ↦ x + 1`
(`mkFinTwo 1 1 0 1`) and `U : x ↦ 1 / x` (`mkFinTwo 0 1 1 0`) is trivial. -/
theorem eq_one_of_commute_T_and_U {m : PGL(2, F)}
    (hT : Commute m (mkFinTwo (1 : F) 1 0 1 (by norm_num)))
    (hU : Commute m (mkFinTwo (0 : F) 1 1 0 (by norm_num))) : m = 1 := by
  classical exact eq_one_of_commute_T_of_smul_infty_eq_zero hT hU (by simp)

/-- Over any field `F`, an element `m : PGL(2, F)` that commutes with both `T : x ↦ x + 1`
(`mkFinTwo 1 1 0 1`) and `S : x ↦ -1 / x` (`mkFinTwo 0 (-1) 1 0`) is trivial. -/
theorem eq_one_of_commute_T_and_S {m : PGL(2, F)}
    (hT : Commute m (mkFinTwo (1 : F) 1 0 1 (by norm_num)))
    (hS : Commute m (mkFinTwo (0 : F) (-1) 1 0 (by norm_num))) : m = 1 := by
  classical exact eq_one_of_commute_T_of_smul_infty_eq_zero hT hS (by simp)

/-- Over any field `F`, the centralizer of `{U, V, K}` (`![![0, 1], ![1, 0]]`,
`![![-1, 0], ![0, 1]]`, `![![-1, 1], ![0, 1]]`) in `PGL(2, F)` is trivial, since `K * V = T`. -/
theorem eq_one_of_commute_U_V_K {m : PGL(2, F)}
    (hU : Commute m (mkFinTwo (0 : F) 1 1 0 (by norm_num)))
    (hV : Commute m (mkFinTwo (-1 : F) 0 0 1 (by norm_num)))
    (hK : Commute m (mkFinTwo (-1 : F) 1 0 1 (by norm_num))) : m = 1 := by
  have hKV : mkFinTwo (-1 : F) 1 0 1 (by norm_num) * mkFinTwo (-1 : F) 0 0 1 (by norm_num) =
      mkFinTwo (1 : F) 1 0 1 (by norm_num) := by
    rw [mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
    exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact eq_one_of_commute_T_and_U (hKV ▸ hK.mul_right hV) hU

/-- Over any field `F`, the centralizer of `{U, K, S}` (`![![0, 1], ![1, 0]]`,
`![![-1, 1], ![0, 1]]`, `![![0, -1], ![1, 0]]`) in `PGL(2, F)` is trivial, since
`K * (U * S) = T`. -/
theorem eq_one_of_commute_U_K_S {m : PGL(2, F)}
    (hU : Commute m (mkFinTwo (0 : F) 1 1 0 (by norm_num)))
    (hK : Commute m (mkFinTwo (-1 : F) 1 0 1 (by norm_num)))
    (hS : Commute m (mkFinTwo (0 : F) (-1) 1 0 (by norm_num))) : m = 1 := by
  have hKUS : mkFinTwo (-1 : F) 1 0 1 (by norm_num) *
      (mkFinTwo (0 : F) 1 1 0 (by norm_num) * mkFinTwo (0 : F) (-1) 1 0 (by norm_num)) =
      mkFinTwo (1 : F) 1 0 1 (by norm_num) := by
    rw [mkFinTwo_mul, mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
    exact ⟨-1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact eq_one_of_commute_T_and_U (hKUS ▸ hK.mul_right (hU.mul_right hS)) hU

/-- Scalar-extension form of `eq_one_of_commute_U_K_S` for integral generators mapped into
`PGL(2, F)` via `Int.castRingHom F`. -/
theorem eq_one_of_commute_map_U_K_S {m : PGL(2, F)}
    (hU : Commute m (map (Int.castRingHom F) (mkFinTwo (0 : ℤ) 1 1 0 isUnit_neg_one)))
    (hK : Commute m (map (Int.castRingHom F) (mkFinTwo (-1 : ℤ) 1 0 1 isUnit_neg_one)))
    (hS : Commute m (map (Int.castRingHom F) (mkFinTwo (0 : ℤ) (-1) 1 0 isUnit_one))) : m = 1 :=
  eq_one_of_commute_U_K_S (by simpa using hU) (by simpa using hK) (by simpa using hS)

open ProjectiveSpecialLinearGroup in
/-- If two elements `M₁, M₂ : PSL(2, F)` have identical conjugation actions on `u, k, s` mapping to
`U, K, S` in `PGL(2, F)`, then `M₁ = M₂`. -/
theorem eq_of_toPGL_conj_eq_on_U_K_S {M₁ M₂ : PSL(2, F)} {u k s : PGL(2, F)}
    (hU₁ : MulAut.conj (toPGL M₁) u = mkFinTwo (0 : F) 1 1 0 (by norm_num))
    (hK₁ : MulAut.conj (toPGL M₁) k = mkFinTwo (-1 : F) 1 0 1 (by norm_num))
    (hS₁ : MulAut.conj (toPGL M₁) s = mkFinTwo (0 : F) (-1) 1 0 (by norm_num))
    (hU₂ : MulAut.conj (toPGL M₂) u = mkFinTwo (0 : F) 1 1 0 (by norm_num))
    (hK₂ : MulAut.conj (toPGL M₂) k = mkFinTwo (-1 : F) 1 0 1 (by norm_num))
    (hS₂ : MulAut.conj (toPGL M₂) s = mkFinTwo (0 : F) (-1) 1 0 (by norm_num)) : M₁ = M₂ := by
  have hcomm {x y : PGL(2, F)} (h₁ : MulAut.conj (toPGL M₁) x = y)
      (h₂ : MulAut.conj (toPGL M₂) x = y) : Commute (toPGL M₁ * (toPGL M₂)⁻¹) y := by
    rw [Commute, SemiconjBy]
    conv_lhs => rw [← h₂]
    rw [← h₁, MulAut.conj_apply, MulAut.conj_apply]; group
  exact toPGL_injective <| mul_inv_eq_one.mp <|
    eq_one_of_commute_U_K_S (hcomm hU₁ hU₂) (hcomm hK₁ hK₂) (hcomm hS₁ hS₂)

end Field

end Matrix.ProjGenLinGroup

end Papers.arxiv_2509_06036
