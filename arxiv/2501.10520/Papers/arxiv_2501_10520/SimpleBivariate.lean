module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Angelo Bianchi, Adriana Freitas, and Marcelo
Veloso, "On the tame isotropy group of a derivation", arXiv:2501.10520v2 (2025-12-16 revision),
https://arxiv.org/abs/2501.10520v2. Original paper copyright (c) 2025 Angelo Bianchi, Adriana
Freitas, and Marcelo Veloso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2501.10520/README.md. -/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import PaperLib.RingTheory.Derivation.BivariateSimple.Lemmas
public import Papers.arxiv_2501_10520.TameIsotropy

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.Triangular
import PaperLib.RingTheory.Derivation.BivariateSimple
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Derivative
import Papers.arxiv_2501_10520.PolynomialLemmas

/-!
# Simple Derivations on a Polynomial Ring in Two Variables

This module formalizes Section 4 of Angelo Bianchi, Adriana Freitas, and Marcelo Veloso, *On the
tame isotropy group of a derivation* (`arXiv:2501.10520`), covering structural properties of
simple `K`-derivations on `MvPolynomial (Fin 2) K` over a characteristic-zero field `K`,
triviality of their tame isotropy subgroup, and the two boundary examples distinguishing
simplicity, local nilpotency, full isotropy, and tame isotropy.

## Main declarations

- `derivation_fin_two_eq`, `derivation_fin_two_apply`: every `R`-derivation `D` on
  `MvPolynomial (Fin 2) R` decomposes as `D (X 0) • pderiv 0 + D (X 1) • pderiv 1`.
- `not_mem_range_C_apply_X_one_of_mem_range_C`, `not_mem_range_C_apply_X_zero_of_mem_range_C`,
  `mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero`,
  `mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero`,
  `not_mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero`,
  `not_mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero`,
  `one_le_degreeOf_zero_add`, `one_le_degreeOf_one_add`, `simple_bivariate_properties`:
  all four parts of Lemma `\label{simplification}` for simple derivations on `K[X, Y]` (with the
  part (3) helpers stated in the stronger form without the redundant non-constancy premise).
- `tameIsotropySubgroup_eq_bot_of_isSimpleDifferentialRing_fin_two`: Theorem `\label{generaln=2}`,
  proving `tameIsotropySubgroup D = ⊥` for every simple `K`-derivation `D` on
  `MvPolynomial (Fin 2) K` in characteristic zero, together with the concrete rational witness
  `bivariateShuklaDerivation_rat_simple_and_tameIsotropy_eq_bot`.
- `rotationalDeriv`, `rotationalDeriv_apply_sum_sq`,
  `not_isSimpleDifferentialRing_rotationalDeriv`,
  `tameIsotropySubgroup_rotationalDeriv`, `rotationalAut`, `rotationalAut_mem_isotropySubgroup`,
  `rotationalAut_ne_one`, `rotElem1`, `rotElem2`, `rotElem3`, `rotationalAut_eq_mul_elementary`,
  `rotationalAut_mem_tameSubgroup`, `rotationalAut_mem_elementarySubgroup`,
  `rotElem1_not_mem_tameIsotropySubgroup`, `rotElem2_not_mem_tameIsotropySubgroup`,
  `rotElem3_not_mem_tameIsotropySubgroup`,
  `isotropySubgroup_ne_tameIsotropySubgroup_rotationalDeriv`: complete verification of Example 4.3
  (`D = -Y ∂_X + X ∂_Y`), establishing membership of `rotationalAut K` in
  `(rotationalDeriv K).isotropySubgroup` and `elementarySubgroup (Fin 2) K` while
  `tameIsotropySubgroup (rotationalDeriv K) = ⊥`.
- `scalingDerivY`, `not_isSimpleDifferentialRing_scalingDerivY`, `iterate_scalingDerivY_X_one`,
  `not_isLocallyNilpotent_scalingDerivY`, `tameIsotropySubgroup_scalingDerivY`,
  `tameIsotropySubgroup_scalingDerivY_ne_bot`: complete verification of Example 4.4
  (`D = b Y ∂_Y`, `b ≠ 0`).

## Source correspondence

- Section 4, Lemma `\label{simplification}` (items `\label{spart1}`–`\label{spart4}`):
  `not_mem_range_C_apply_X_one_of_mem_range_C`, `not_mem_range_C_apply_X_zero_of_mem_range_C`,
  `mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero`,
  `mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero`,
  `not_mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero`,
  `not_mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero`,
  `one_le_degreeOf_zero_add`, `one_le_degreeOf_one_add`, `simple_bivariate_properties`.
- Section 4, Theorem `\label{generaln=2}`:
  `tameIsotropySubgroup_eq_bot_of_isSimpleDifferentialRing_fin_two`,
  `bivariateShuklaDerivation_rat_simple_and_tameIsotropy_eq_bot`.
- Section 4, Example 4.3 (lines 485–504): `rotationalDeriv`, `rotationalDeriv_apply_sum_sq`,
  `not_isSimpleDifferentialRing_rotationalDeriv`, `tameIsotropySubgroup_rotationalDeriv`,
  `rotationalAut`, `rotationalAut_mem_isotropySubgroup`, `rotationalAut_ne_one`,
  `rotElem1`, `rotElem2`, `rotElem3`, `rotationalAut_eq_mul_elementary`,
  `rotationalAut_mem_tameSubgroup`, `rotationalAut_mem_elementarySubgroup`,
  `rotElem1_not_mem_tameIsotropySubgroup`, `rotElem2_not_mem_tameIsotropySubgroup`,
  `rotElem3_not_mem_tameIsotropySubgroup`,
  `isotropySubgroup_ne_tameIsotropySubgroup_rotationalDeriv`.
- Section 4, Example 4.4 (lines 510–521): `scalingDerivY`,
  `not_isSimpleDifferentialRing_scalingDerivY`, `iterate_scalingDerivY_X_one`,
  `not_isLocallyNilpotent_scalingDerivY`, `tameIsotropySubgroup_scalingDerivY`,
  `tameIsotropySubgroup_scalingDerivY_ne_bot`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_10520

open MvPolynomial

/-! ### 1. Bivariate derivation decomposition and polynomial helpers -/

section BivariateHelpers

/-- Every `R`-derivation `D` on `MvPolynomial (Fin 2) R` equals
`D (X 0) • pderiv 0 + D (X 1) • pderiv 1`. -/
theorem derivation_fin_two_eq {R : Type*} [CommSemiring R]
    (D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R)) :
    D = D (X 0) • pderiv 0 + D (X 1) • pderiv 1 := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp

/-- Applying an `R`-derivation `D` on `MvPolynomial (Fin 2) R` expands into partial
derivatives. -/
theorem derivation_fin_two_apply {R : Type*} [CommSemiring R]
    (D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
    (p : MvPolynomial (Fin 2) R) :
    D p = D (X 0) * pderiv 0 p + D (X 1) * pderiv 1 p := by
  conv_lhs => rw [derivation_fin_two_eq D]
  simp [smul_eq_mul]

/-- A single-variable monomial `monomial (Finsupp.single i n) a` equals `C a * X i ^ n`. -/
private lemma monomial_single_eq {R ι : Type*} [CommSemiring R] (i : ι) (n : ℕ) (a : R) :
    (monomial (Finsupp.single i n) a : MvPolynomial ι R) = C a * X i ^ n := by
  simp [monomial_eq]

/-- A polynomial `p ∈ MvPolynomial (Fin 2) R` with `p.degreeOf j = 0` (`j ≠ i`) lies in the image
of `Polynomial.aeval (X i)`. -/
private lemma exists_aeval_X_of_degreeOf_eq_zero {R : Type*} [CommSemiring R] {i j : Fin 2}
    (hij : i ≠ j) {p : MvPolynomial (Fin 2) R} (hj : p.degreeOf j = 0) :
    ∃ q : Polynomial R, Polynomial.aeval (X i : MvPolynomial (Fin 2) R) q = p := by
  refine ⟨∑ d ∈ p.support, Polynomial.monomial (d i) (p.coeff d), ?_⟩
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hj_not : j ∉ p.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    simp [hj]
  have hdj : d j = 0 := mem_support_notMem_vars_zero hd hj_not
  have hd_eq : d = Finsupp.single i (d i) := by
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rw [Polynomial.aeval_monomial, algebraMap_eq, ← monomial_single_eq, ← hd_eq]

/-- Partial derivative of `Polynomial.aeval (X i) q` with respect to `i`. -/
private lemma pderiv_aeval_X_self {R ι : Type*} [CommSemiring R] (i : ι) (q : Polynomial R) :
    pderiv i (Polynomial.aeval (X i : MvPolynomial ι R) q) =
      Polynomial.aeval (X i : MvPolynomial ι R) q.derivative := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      algebraMap_eq, pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_self,
      smul_eq_mul, mul_one, nsmul_eq_mul, ← map_natCast C, ← mul_assoc, ← C_mul, mul_comm a]

/-- Partial derivative of `Polynomial.aeval (X j) q` with respect to `i ≠ j` vanishes. -/
private lemma pderiv_aeval_X_of_ne {R ι : Type*} [CommSemiring R] {i j : ι} (hij : j ≠ i)
    (q : Polynomial R) :
    pderiv i (Polynomial.aeval (X j : MvPolynomial ι R) q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, pderiv_C_mul, Derivation.leibniz_pow,
      pderiv_X_of_ne hij]
    simp

/-- In characteristic zero over a field `K`, every univariate polynomial `q ∈ K[X]` admits a
polynomial antiderivative `h ∈ K[X]` with `h.derivative = q`. -/
private lemma exists_derivative_eq {K : Type*} [Field K] [CharZero K] (q : Polynomial K) :
    ∃ h : Polynomial K, h.derivative = q := by
  refine ⟨∑ k ∈ q.support, Polynomial.monomial (k + 1) (((k + 1 : ℕ) : K)⁻¹ * q.coeff k), ?_⟩
  rw [map_sum]
  conv_rhs => rw [q.as_sum_support]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_monomial]
  have hk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hmul : ((k + 1 : ℕ) : K)⁻¹ * q.coeff k * ((k + 1 : ℕ) : K) = q.coeff k := by
    rw [mul_comm _ ((k + 1 : ℕ) : K), ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  rw [hmul, Nat.add_sub_cancel]

/-- A polynomial `p ∈ MvPolynomial (Fin 2) K` with a nonzero coefficient at a nonzero exponent `d`
is neither `0` nor a constant polynomial. -/
private lemma ne_zero_and_not_mem_range_C_of_coeff_ne_zero {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} {d : Fin 2 →₀ ℕ} (hd : d ≠ 0) (hcoeff : p.coeff d ≠ 0) :
    p ≠ 0 ∧ p ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  refine ⟨fun h0 ↦ hcoeff (by simp [h0]), fun ⟨c, hc⟩ ↦ hcoeff ?_⟩
  have := congrArg (fun q : MvPolynomial (Fin 2) K ↦ q.coeff d) hc
  simpa [coeff_C, hd.symm] using this.symm

/-- A nonzero non-constant polynomial `p ∈ MvPolynomial (Fin 2) K` with `D p = 0` contradicts
simplicity of `D`. -/
private lemma not_isSimpleDifferentialRing_of_apply_eq_zero {K : Type*} [Field K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    {p : MvPolynomial (Fin 2) K} (hp0 : p ≠ 0)
    (hpC : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K)) (hDp : D p = 0) :
    ¬ D.IsSimpleDifferentialRing := by
  intro hD
  have hdiff : (Ideal.span {p}).IsDifferential D :=
    Ideal.isDifferential_span_singleton_of_mem (by rw [hDp]; exact Ideal.zero_mem _)
  rcases hD.eq_bot_or_eq_top hdiff with hbot | htop
  · exact hp0 (Ideal.span_singleton_eq_bot.mp hbot)
  · obtain ⟨c, _, rfl⟩ :=
      MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (Ideal.span_singleton_eq_top.mp htop)
    exact hpC ⟨c, rfl⟩

/-- `Finsupp.single i k` is nonzero whenever `k ≠ 0`. -/
private lemma single_ne_zero_fin_two (i : Fin 2) {k : ℕ} (hk : k ≠ 0) :
    (Finsupp.single i k : Fin 2 →₀ ℕ) ≠ 0 := by
  intro h0
  have hi := DFunLike.congr_fun h0 i
  simp [hk] at hi

/-- `Finsupp.single i 1 ≠ Finsupp.single j 1` for distinct `i, j : Fin 2`. -/
private lemma single_one_ne_of_ne {i j : Fin 2} (hij : i ≠ j) :
    (Finsupp.single i 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single j 1 := by
  intro h
  have hi := DFunLike.congr_fun h i
  simp [hij] at hi

/-- A polynomial of the form `Polynomial.aeval (X i) r - X j` (`i ≠ j`) is neither `0` nor a
constant. -/
private lemma aeval_X_sub_X_ne_zero_and_not_mem_range_C {K : Type*} [Field K] {i j : Fin 2}
    (hij : i ≠ j) (r : Polynomial K) :
    (Polynomial.aeval (X i : MvPolynomial (Fin 2) K) r - X j) ≠ 0 ∧
      (Polynomial.aeval (X i : MvPolynomial (Fin 2) K) r - X j) ∉
        Set.range (C : K → MvPolynomial (Fin 2) K) := by
  have hr_coeff :
      (Polynomial.aeval (X i : MvPolynomial (Fin 2) K) r).coeff (Finsupp.single j 1) = 0 := by
    induction r using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, algebraMap_eq, ← monomial_single_eq, coeff_monomial]
      split_ifs with h
      · exfalso
        have hj := DFunLike.congr_fun h j
        simp [hij] at hj
      · rfl
  refine ne_zero_and_not_mem_range_C_of_coeff_ne_zero (single_ne_zero_fin_two j one_ne_zero) ?_
  simp [hr_coeff]

end BivariateHelpers

/-! ### 2. Structural properties of simple bivariate derivations (Lemma 4.1) -/

section SimpleBivariateProperties

variable {K : Type*} [Field K]
variable {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K`, if `D (X 0)` is a constant
polynomial, then `D (X 1)` is not a constant polynomial. -/
theorem not_mem_range_C_apply_X_one_of_mem_range_C (hD : D.IsSimpleDifferentialRing)
    (hf : D (X 0) ∈ Set.range (C : K → MvPolynomial (Fin 2) K)) :
    D (X 1) ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  rintro ⟨b, hb⟩
  rcases hf with ⟨a, ha⟩
  by_cases hab : a = 0 ∧ b = 0
  · have hDX0 : D (X 0) = 0 := by rw [← ha, hab.1, map_zero]
    have hX0 := ne_zero_and_not_mem_range_C_of_coeff_ne_zero
      (p := (X 0 : MvPolynomial (Fin 2) K)) (single_ne_zero_fin_two 0 one_ne_zero) (by simp)
    exact not_isSimpleDifferentialRing_of_apply_eq_zero hX0.1 hX0.2 hDX0 hD
  · have hab' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      exact hab h
    have hH : (C b * X 0 - C a * X 1 : MvPolynomial (Fin 2) K) ≠ 0 ∧
        (C b * X 0 - C a * X 1 : MvPolynomial (Fin 2) K) ∉
          Set.range (C : K → MvPolynomial (Fin 2) K) := by
      rcases hab' with ha0 | hb0
      · refine ne_zero_and_not_mem_range_C_of_coeff_ne_zero (single_ne_zero_fin_two 1 one_ne_zero)
          ?_
        simp [coeff_C_mul, coeff_X, single_one_ne_of_ne (by decide : (0 : Fin 2) ≠ 1), ha0]
      · refine ne_zero_and_not_mem_range_C_of_coeff_ne_zero (single_ne_zero_fin_two 0 one_ne_zero)
          ?_
        simp [coeff_C_mul, coeff_X, single_one_ne_of_ne (by decide : (1 : Fin 2) ≠ 0), hb0]
    have hDH : D (C b * X 0 - C a * X 1) = 0 := by
      rw [derivation_fin_two_apply, ← ha, ← hb]
      simp only [map_sub, pderiv_C_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    exact not_isSimpleDifferentialRing_of_apply_eq_zero hH.1 hH.2 hDH hD

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K`, if `D (X 1)` is a constant
polynomial, then `D (X 0)` is not a constant polynomial. -/
theorem not_mem_range_C_apply_X_zero_of_mem_range_C (hD : D.IsSimpleDifferentialRing)
    (hg : D (X 1) ∈ Set.range (C : K → MvPolynomial (Fin 2) K)) :
    D (X 0) ∉ Set.range (C : K → MvPolynomial (Fin 2) K) :=
  fun hf ↦ not_mem_range_C_apply_X_one_of_mem_range_C hD hf hg

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K`, if `(D (X 1)).degreeOf 0 = 0`,
then `D (X 1)` is a constant polynomial. -/
theorem mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero (hD : D.IsSimpleDifferentialRing)
    (hg : (D (X 1)).degreeOf 0 = 0) :
    D (X 1) ∈ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  have hnot0 : (0 : Fin 2) ∉ (D (X 1)).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    simp [hg]
  have hDg : D (D (X 1)) = D (X 1) * pderiv 1 (D (X 1)) := by
    rw [derivation_fin_two_apply, pderiv_eq_zero_of_notMem_vars hnot0, mul_zero, zero_add]
  have hdiff : (Ideal.span {D (X 1)}).IsDifferential D :=
    Ideal.isDifferential_span_singleton_of_mem
      (Ideal.mem_span_singleton.mpr ⟨pderiv 1 (D (X 1)), hDg⟩)
  rcases hD.eq_bot_or_eq_top hdiff with hbot | htop
  · exact ⟨0, by rw [Ideal.span_singleton_eq_bot.mp hbot, map_zero]⟩
  · obtain ⟨c, _, hc⟩ :=
      MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (Ideal.span_singleton_eq_top.mp htop)
    exact ⟨c, hc.symm⟩

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K`, if `(D (X 0)).degreeOf 1 = 0`,
then `D (X 0)` is a constant polynomial. -/
theorem mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero (hD : D.IsSimpleDifferentialRing)
    (hf : (D (X 0)).degreeOf 1 = 0) :
    D (X 0) ∈ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  have hnot1 : (1 : Fin 2) ∉ (D (X 0)).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    simp [hf]
  have hDf : D (D (X 0)) = D (X 0) * pderiv 0 (D (X 0)) := by
    rw [derivation_fin_two_apply, pderiv_eq_zero_of_notMem_vars hnot1, mul_zero, add_zero]
  have hdiff : (Ideal.span {D (X 0)}).IsDifferential D :=
    Ideal.isDifferential_span_singleton_of_mem
      (Ideal.mem_span_singleton.mpr ⟨pderiv 0 (D (X 0)), hDf⟩)
  rcases hD.eq_bot_or_eq_top hdiff with hbot | htop
  · exact ⟨0, by rw [Ideal.span_singleton_eq_bot.mp hbot, map_zero]⟩
  · obtain ⟨c, _, hc⟩ :=
      MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (Ideal.span_singleton_eq_top.mp htop)
    exact ⟨c, hc.symm⟩

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K` in characteristic zero, if
`(D (X 1)).degreeOf 1 = 0`, then `D (X 0)` is not a constant polynomial. -/
theorem not_mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero [CharZero K]
    (hD : D.IsSimpleDifferentialRing) (hg1 : (D (X 1)).degreeOf 1 = 0) :
    D (X 0) ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  rintro ⟨c, hc⟩
  by_cases hc0 : c = 0
  · have hDX0 : D (X 0) = 0 := by rw [← hc, hc0, map_zero]
    have hX0 := ne_zero_and_not_mem_range_C_of_coeff_ne_zero
      (p := (X 0 : MvPolynomial (Fin 2) K)) (single_ne_zero_fin_two 0 one_ne_zero) (by simp)
    exact not_isSimpleDifferentialRing_of_apply_eq_zero hX0.1 hX0.2 hDX0 hD
  · obtain ⟨q, hq⟩ := exists_aeval_X_of_degreeOf_eq_zero (by decide : (0 : Fin 2) ≠ 1) hg1
    obtain ⟨h, hh⟩ := exists_derivative_eq q
    let r : Polynomial K := Polynomial.C c⁻¹ * h
    have hH := aeval_X_sub_X_ne_zero_and_not_mem_range_C (K := K) (by decide : (0 : Fin 2) ≠ 1) r
    have hDH : D (Polynomial.aeval (X 0) r - X 1) = 0 := by
      rw [derivation_fin_two_apply, ← hc, ← hq, map_sub, map_sub, pderiv_aeval_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero,
        pderiv_aeval_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_self, zero_sub]
      have hr' : r.derivative = Polynomial.C c⁻¹ * q := by simp [r, hh]
      rw [hr', map_mul, Polynomial.aeval_C, algebraMap_eq, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hc0, map_one, one_mul, mul_neg, mul_one, add_neg_cancel]
    exact not_isSimpleDifferentialRing_of_apply_eq_zero hH.1 hH.2 hDH hD

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K` in characteristic zero, if
`(D (X 0)).degreeOf 0 = 0`, then `D (X 1)` is not a constant polynomial. -/
theorem not_mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero [CharZero K]
    (hD : D.IsSimpleDifferentialRing) (hf0 : (D (X 0)).degreeOf 0 = 0) :
    D (X 1) ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  rintro ⟨c, hc⟩
  by_cases hc0 : c = 0
  · have hDX1 : D (X 1) = 0 := by rw [← hc, hc0, map_zero]
    have hX1 := ne_zero_and_not_mem_range_C_of_coeff_ne_zero
      (p := (X 1 : MvPolynomial (Fin 2) K)) (single_ne_zero_fin_two 1 one_ne_zero) (by simp)
    exact not_isSimpleDifferentialRing_of_apply_eq_zero hX1.1 hX1.2 hDX1 hD
  · obtain ⟨q, hq⟩ := exists_aeval_X_of_degreeOf_eq_zero (by decide : (1 : Fin 2) ≠ 0) hf0
    obtain ⟨h, hh⟩ := exists_derivative_eq q
    let r : Polynomial K := Polynomial.C c⁻¹ * h
    have hH := aeval_X_sub_X_ne_zero_and_not_mem_range_C (K := K) (by decide : (1 : Fin 2) ≠ 0) r
    have hDH : D (Polynomial.aeval (X 1) r - X 0) = 0 := by
      rw [derivation_fin_two_apply, ← hc, ← hq, map_sub, map_sub,
        pderiv_aeval_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_X_self, zero_sub,
        pderiv_aeval_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), sub_zero]
      have hr' : r.derivative = Polynomial.C c⁻¹ * q := by simp [r, hh]
      rw [hr', map_mul, Polynomial.aeval_C, algebraMap_eq, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hc0, map_one, one_mul, mul_neg, mul_one, neg_add_cancel]
    exact not_isSimpleDifferentialRing_of_apply_eq_zero hH.1 hH.2 hDH hD

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K` in characteristic zero,
`1 ≤ (D (X 0)).degreeOf 0 + (D (X 1)).degreeOf 0`. -/
theorem one_le_degreeOf_zero_add [CharZero K] (hD : D.IsSimpleDifferentialRing) :
    1 ≤ (D (X 0)).degreeOf 0 + (D (X 1)).degreeOf 0 := by
  by_contra hlt
  have hf0 : (D (X 0)).degreeOf 0 = 0 := by omega
  have hg0 : (D (X 1)).degreeOf 0 = 0 := by omega
  have hgC : D (X 1) ∈ Set.range (C : K → MvPolynomial (Fin 2) K) :=
    mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero hD hg0
  exact not_mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero hD hf0 hgC

/-- For a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K` in characteristic zero,
`1 ≤ (D (X 0)).degreeOf 1 + (D (X 1)).degreeOf 1`. -/
theorem one_le_degreeOf_one_add [CharZero K] (hD : D.IsSimpleDifferentialRing) :
    1 ≤ (D (X 0)).degreeOf 1 + (D (X 1)).degreeOf 1 := by
  by_contra hlt
  have hf1 : (D (X 0)).degreeOf 1 = 0 := by omega
  have hg1 : (D (X 1)).degreeOf 1 = 0 := by omega
  have hfC : D (X 0) ∈ Set.range (C : K → MvPolynomial (Fin 2) K) :=
    mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero hD hf1
  exact not_mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero hD hg1 hfC

/-- Combined structural properties of a simple `K`-derivation `D` on `MvPolynomial (Fin 2) K` over
a characteristic-zero field `K`: constancy exclusions and positive variable-degree bounds on
`D (X 0)` and `D (X 1)`. -/
theorem simple_bivariate_properties [CharZero K] (hD : D.IsSimpleDifferentialRing) :
    ((D (X 0) ∈ Set.range (C : K → MvPolynomial (Fin 2) K) →
        D (X 1) ∉ Set.range (C : K → MvPolynomial (Fin 2) K)) ∧
      (D (X 1) ∈ Set.range (C : K → MvPolynomial (Fin 2) K) →
        D (X 0) ∉ Set.range (C : K → MvPolynomial (Fin 2) K))) ∧
    (((D (X 1)).degreeOf 0 = 0 → D (X 1) ∈ Set.range (C : K → MvPolynomial (Fin 2) K)) ∧
      ((D (X 0)).degreeOf 1 = 0 → D (X 0) ∈ Set.range (C : K → MvPolynomial (Fin 2) K))) ∧
    (((D (X 1)).degreeOf 1 = 0 → D (X 1) ∉ Set.range (C : K → MvPolynomial (Fin 2) K) →
        D (X 0) ∉ Set.range (C : K → MvPolynomial (Fin 2) K)) ∧
      ((D (X 0)).degreeOf 0 = 0 → D (X 0) ∉ Set.range (C : K → MvPolynomial (Fin 2) K) →
        D (X 1) ∉ Set.range (C : K → MvPolynomial (Fin 2) K))) ∧
    (1 ≤ (D (X 0)).degreeOf 0 + (D (X 1)).degreeOf 0 ∧
      1 ≤ (D (X 0)).degreeOf 1 + (D (X 1)).degreeOf 1) :=
  ⟨⟨not_mem_range_C_apply_X_one_of_mem_range_C hD,
      not_mem_range_C_apply_X_zero_of_mem_range_C hD⟩,
    ⟨mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero hD,
      mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero hD⟩,
    ⟨fun hg1 _ ↦ not_mem_range_C_apply_X_zero_of_degreeOf_one_eq_zero hD hg1,
      fun hf0 _ ↦ not_mem_range_C_apply_X_one_of_degreeOf_zero_eq_zero hD hf0⟩,
    ⟨one_le_degreeOf_zero_add hD, one_le_degreeOf_one_add hD⟩⟩

end SimpleBivariateProperties

/-! ### 3. Main theorem for simple bivariate derivations (Theorem 4.2) -/

section MainTheorem

/-- Over a field `K` of characteristic zero, every simple `K`-derivation `D` on
`MvPolynomial (Fin 2) K` has trivial tame isotropy subgroup `tameIsotropySubgroup D = ⊥`. -/
theorem tameIsotropySubgroup_eq_bot_of_isSimpleDifferentialRing_fin_two
    {K : Type*} [Field K] [CharZero K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hD : D.IsSimpleDifferentialRing) :
    tameIsotropySubgroup D = ⊥ := by
  refine tameIsotropySubgroup_eq_bot_of_forall_exists_degreeOf_pos hD fun j ↦ ?_
  fin_cases j
  · have hsum := one_le_degreeOf_zero_add hD
    by_cases h0 : 1 ≤ (D (X 0)).degreeOf 0
    · exact ⟨0, h0⟩
    · exact ⟨1, by dsimp; omega⟩
  · have hsum := one_le_degreeOf_one_add hD
    by_cases h0 : 1 ≤ (D (X 0)).degreeOf 1
    · exact ⟨0, h0⟩
    · exact ⟨1, by dsimp; omega⟩

/-- Concrete positive witness over `ℚ`: `D = (1 + X₀ * X₁) ∂₀ + X₀ ∂₁` on
`MvPolynomial (Fin 2) ℚ` is a simple differential ring, has positive variable degrees in both
coordinates, and has trivial tame isotropy subgroup `tameIsotropySubgroup D = ⊥`. -/
theorem bivariateShuklaDerivation_rat_simple_and_tameIsotropy_eq_bot :
    let D := MvPolynomial.bivariateShuklaDerivation ℚ 1 1 1 1
    D.IsSimpleDifferentialRing ∧
      (∀ j : Fin 2, ∃ i : Fin 2, 1 ≤ (D (X i)).degreeOf j) ∧
      tameIsotropySubgroup D = ⊥ := by
  intro D
  have hsim : D.IsSimpleDifferentialRing :=
    MvPolynomial.isSimpleDifferentialRing_bivariateShukla_rat
  refine ⟨hsim, fun j ↦ ?_,
    tameIsotropySubgroup_eq_bot_of_isSimpleDifferentialRing_fin_two hsim⟩
  fin_cases j
  · refine ⟨1, ?_⟩
    rw [bivariateShuklaDerivation_X_one, pow_one, degreeOf_eq_sup]
    have hsupp : (Finsupp.single (0 : Fin 2) 1) ∈
        (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).support := by
      rw [mem_support_iff, coeff_X]
      simp
    simpa using Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 0) hsupp
  · refine ⟨0, ?_⟩
    rw [bivariateShuklaDerivation_X_zero, map_one, one_mul, pow_one, pow_one, degreeOf_eq_sup]
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hd0 : d ≠ 0 := by
      intro h
      have h1 := DFunLike.congr_fun h 1
      simp [d] at h1
    have hX01 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ) = monomial d 1 := by
      change monomial (Finsupp.single 0 1) (1 : ℚ) *
        monomial (Finsupp.single 1 1) 1 = monomial d 1
      rw [monomial_mul_monomial, one_mul]
    have hsupp : d ∈ (1 + X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ).support := by
      rw [mem_support_iff, hX01]
      simp [coeff_one, coeff_monomial, hd0.symm]
    simpa [d] using Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) hsupp

end MainTheorem

/-! ### 4. Example 4.3: rotational derivation `D = -Y ∂_X + X ∂_Y` -/

section ExampleRotational

/-- The bivariate rotational derivation `D = -Y ∂_X + X ∂_Y` on `MvPolynomial (Fin 2) K`. -/
noncomputable def rotationalDeriv (K : Type*) [CommRing K] :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (-X 1 : MvPolynomial (Fin 2) K) • pderiv 0 + (X 0 : MvPolynomial (Fin 2) K) • pderiv 1

/-- Definitional unfolding of `rotationalDeriv`. -/
theorem rotationalDeriv_def (K : Type*) [CommRing K] :
    rotationalDeriv K =
      (-X 1 : MvPolynomial (Fin 2) K) • pderiv 0 + (X 0 : MvPolynomial (Fin 2) K) • pderiv 1 := by
  rfl

@[simp, grind =]
theorem rotationalDeriv_apply_X_zero (K : Type*) [CommRing K] :
    rotationalDeriv K (X 0) = -X 1 := by
  rw [rotationalDeriv_def]
  simp

@[simp, grind =]
theorem rotationalDeriv_apply_X_one (K : Type*) [CommRing K] :
    rotationalDeriv K (X 1) = X 0 := by
  rw [rotationalDeriv_def]
  simp

/-- The quadratic invariant `X^2 + Y^2` lies in the kernel of `rotationalDeriv K`. -/
theorem rotationalDeriv_apply_sum_sq (K : Type*) [CommRing K] :
    rotationalDeriv K (X 0 ^ 2 + X 1 ^ 2) = 0 := by
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, rotationalDeriv_apply_X_zero,
    rotationalDeriv_apply_X_one]
  ring

/-- `rotationalDeriv K` is not a simple derivation on `MvPolynomial (Fin 2) K`. -/
theorem not_isSimpleDifferentialRing_rotationalDeriv (K : Type*) [Field K] :
    ¬ (rotationalDeriv K).IsSimpleDifferentialRing := by
  have h10 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hcoeff : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 2) ≠ 0 := by
    have heq : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 2) = 1 := by
      have hX0 : (X 0 ^ 2 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 0 2) 1 := by
        rw [monomial_single_eq, map_one, one_mul]
      have hX1 : (X 1 ^ 2 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 2) 1 := by
        rw [monomial_single_eq, map_one, one_mul]
      rw [hX0, hX1]
      simp [coeff_monomial, h10]
    rw [heq]
    exact one_ne_zero
  have hp := ne_zero_and_not_mem_range_C_of_coeff_ne_zero
    (single_ne_zero_fin_two 0 (by decide : (2 : ℕ) ≠ 0)) hcoeff
  exact not_isSimpleDifferentialRing_of_apply_eq_zero hp.1 hp.2 (rotationalDeriv_apply_sum_sq K)

/-- `rotationalDeriv K` has trivial tame isotropy subgroup over any field `K`. -/
theorem tameIsotropySubgroup_rotationalDeriv (K : Type*) [Field K] :
    tameIsotropySubgroup (rotationalDeriv K) = ⊥ := by
  rw [tameIsotropySubgroup_eq_bot_iff]
  intro φ hφ hiso
  rw [isElementaryAut_iff_exists_apply_X] at hφ
  rcases hφ with ⟨i, _, _, _, hXi, hXj⟩
  have hcomm := (Derivation.mem_isotropySubgroup_iff_commute _ _).mp hiso
  fin_cases i
  · have h1 : φ (X 0) = X 0 := by
      have := hcomm (X 1)
      simpa [hXj 1 (by decide)] using this
    refine AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ ?_)
    fin_cases j
    · simpa using h1
    · simpa using hXj 1 (by decide)
  · have h0 : φ (X 1) = X 1 := by
      have := hcomm (X 0)
      have hneg : -φ (X 1) = -X 1 := by simpa [hXj 0 (by decide)] using this
      exact neg_inj.mp hneg
    refine AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ ?_)
    fin_cases j
    · simpa using hXj 0 (by decide)
    · simpa using h0

/-- The automorphism `ρ = (X - Y, X + Y)` of `MvPolynomial (Fin 2) K` commuting with
`rotationalDeriv K`. -/
noncomputable def rotationalAut (K : Type*) [Field K] [CharZero K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (aeval (fun i : Fin 2 ↦ if i = 0 then (X 0 - X 1 : MvPolynomial (Fin 2) K) else X 0 + X 1))
    (aeval (fun i : Fin 2 ↦
      if i = 0 then (C (2⁻¹ : K) * (X 0 + X 1) : MvPolynomial (Fin 2) K)
      else C (2⁻¹ : K) * (X 1 - X 0)))
    (algHom_ext fun i ↦ by
      have h2 : (2 : MvPolynomial (Fin 2) K) * C (2⁻¹ : K) = 1 := by
        rw [← map_ofNat (C : K →+* MvPolynomial (Fin 2) K) 2, ← C_mul,
          mul_inv_cancel₀ two_ne_zero, map_one]
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          aeval_X, ↓reduceIte, map_mul, aeval_C, algebraMap_eq, map_add, one_ne_zero]
        conv_rhs => rw [← one_mul (X 0), ← h2]
        ring
      · simp only [Fin.mk_one, AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          aeval_X, one_ne_zero, ↓reduceIte, map_mul, aeval_C, algebraMap_eq, map_sub]
        conv_rhs => rw [← one_mul (X 1), ← h2]
        ring)
    (algHom_ext fun i ↦ by
      have h2 : (2 : MvPolynomial (Fin 2) K) * C (2⁻¹ : K) = 1 := by
        rw [← map_ofNat (C : K →+* MvPolynomial (Fin 2) K) 2, ← C_mul,
          mul_inv_cancel₀ two_ne_zero, map_one]
      fin_cases i
      · simp only [Fin.zero_eta, AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          aeval_X, ↓reduceIte, map_sub, one_ne_zero]
        conv_rhs => rw [← one_mul (X 0), ← h2]
        ring
      · simp only [Fin.mk_one, AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          aeval_X, one_ne_zero, ↓reduceIte, map_add]
        conv_rhs => rw [← one_mul (X 1), ← h2]
        ring)

/-- Action of `rotationalAut K` on `X 0`. -/
@[simp, grind =]
theorem rotationalAut_apply_X_zero (K : Type*) [Field K] [CharZero K] :
    rotationalAut K (X 0) = X 0 - X 1 := by
  change aeval _ (X 0) = _
  simp

/-- Action of `rotationalAut K` on `X 1`. -/
@[simp, grind =]
theorem rotationalAut_apply_X_one (K : Type*) [Field K] [CharZero K] :
    rotationalAut K (X 1) = X 0 + X 1 := by
  change aeval _ (X 1) = _
  simp

/-- `rotationalAut K` commutes with `rotationalDeriv K`. -/
theorem rotationalAut_mem_isotropySubgroup (K : Type*) [Field K] [CharZero K] :
    rotationalAut K ∈ (rotationalDeriv K).isotropySubgroup := by
  rw [mem_isotropySubgroup_mvPolynomial_iff]
  intro i
  fin_cases i
  · change rotationalAut K (rotationalDeriv K (X 0)) = rotationalDeriv K (rotationalAut K (X 0))
    rw [rotationalDeriv_apply_X_zero, map_neg, rotationalAut_apply_X_one,
      rotationalAut_apply_X_zero, map_sub, rotationalDeriv_apply_X_zero,
      rotationalDeriv_apply_X_one]
    ring
  · change rotationalAut K (rotationalDeriv K (X 1)) = rotationalDeriv K (rotationalAut K (X 1))
    rw [rotationalDeriv_apply_X_one, rotationalAut_apply_X_zero, rotationalAut_apply_X_one,
      map_add, rotationalDeriv_apply_X_zero, rotationalDeriv_apply_X_one]
    ring

/-- `rotationalAut K` is distinct from the identity automorphism. -/
theorem rotationalAut_ne_one (K : Type*) [Field K] [CharZero K] :
    rotationalAut K ≠ 1 := by
  intro h
  have hX := congrArg (fun φ ↦ φ (X 0)) h
  rw [rotationalAut_apply_X_zero, AlgEquiv.one_apply] at hX
  exact X_ne_zero (1 : Fin 2) (sub_eq_self.mp hX)

/-- First elementary factor `(X - Y, Y)` of `rotationalAut K`. -/
noncomputable def rotElem1 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  elementaryAut 0 1 (-X 1) (Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨1, by decide, rfl⟩))

/-- Second elementary factor `(2 X, Y)` of `rotationalAut K`. -/
noncomputable def rotElem2 (K : Type*) [Field K] [CharZero K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  elementaryAut 0 (Units.mk0 (2 : K) two_ne_zero) 0 (Subalgebra.zero_mem _)

/-- Third elementary factor `(X, X + Y)` of `rotationalAut K`. -/
noncomputable def rotElem3 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  elementaryAut 1 1 (X 0) (Algebra.subset_adjoin ⟨0, by decide, rfl⟩)

/-- Definitional unfolding of `rotElem1`. -/
theorem rotElem1_def (K : Type*) [CommRing K] :
    rotElem1 K =
      elementaryAut 0 1 (-X 1)
        (Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨1, by decide, rfl⟩)) := by
  rfl

/-- Definitional unfolding of `rotElem2`. -/
theorem rotElem2_def (K : Type*) [Field K] [CharZero K] :
    rotElem2 K = elementaryAut 0 (Units.mk0 (2 : K) two_ne_zero) 0 (Subalgebra.zero_mem _) := by
  rfl

/-- Definitional unfolding of `rotElem3`. -/
theorem rotElem3_def (K : Type*) [CommRing K] :
    rotElem3 K = elementaryAut 1 1 (X 0) (Algebra.subset_adjoin ⟨0, by decide, rfl⟩) := by
  rfl

@[simp, grind =]
theorem rotElem1_apply_X_zero (K : Type*) [CommRing K] :
    rotElem1 K (X 0) = X 0 - X 1 := by
  rw [rotElem1_def, elementaryAut_apply_X_self, Units.val_one, map_one, one_mul, sub_eq_add_neg]

@[simp, grind =]
theorem rotElem1_apply_X_one (K : Type*) [CommRing K] :
    rotElem1 K (X 1) = X 1 := by
  rw [rotElem1_def, elementaryAut_apply_X_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]

@[simp, grind =]
theorem rotElem2_apply_X_zero (K : Type*) [Field K] [CharZero K] :
    rotElem2 K (X 0) = C (2 : K) * X 0 := by
  rw [rotElem2_def, elementaryAut_apply_X_self, Units.val_mk0, add_zero]

@[simp, grind =]
theorem rotElem2_apply_X_one (K : Type*) [Field K] [CharZero K] :
    rotElem2 K (X 1) = X 1 := by
  rw [rotElem2_def, elementaryAut_apply_X_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]

@[simp, grind =]
theorem rotElem3_apply_X_zero (K : Type*) [CommRing K] :
    rotElem3 K (X 0) = X 0 := by
  rw [rotElem3_def, elementaryAut_apply_X_of_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)]

@[simp, grind =]
theorem rotElem3_apply_X_one (K : Type*) [CommRing K] :
    rotElem3 K (X 1) = X 1 + X 0 := by
  rw [rotElem3_def, elementaryAut_apply_X_self, Units.val_one, map_one, one_mul]

/-- Explicit elementary factorization `ρ = (X - Y, Y) ∘ (2 X, Y) ∘ (X, X + Y)` in
`AlgEquiv` composition order (`rotElem3 * rotElem2 * rotElem1`). -/
theorem rotationalAut_eq_mul_elementary (K : Type*) [Field K] [CharZero K] :
    rotationalAut K = rotElem3 K * rotElem2 K * rotElem1 K := by
  refine AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i ↦ ?_)
  have hC2 : (C (2 : K) : MvPolynomial (Fin 2) K) = 2 := by
    simpa using (map_ofNat (C : K →+* MvPolynomial (Fin 2) K) 2)
  fin_cases i
  · change rotationalAut K (X 0) = rotElem3 K (rotElem2 K (rotElem1 K (X 0)))
    rw [rotationalAut_apply_X_zero, rotElem1_apply_X_zero, map_sub, rotElem2_apply_X_zero,
      rotElem2_apply_X_one, map_sub, map_mul, show rotElem3 K (C (2 : K)) = C (2 : K) by
        rw [← algebraMap_eq, (rotElem3 K).commutes],
      rotElem3_apply_X_zero, rotElem3_apply_X_one, hC2]
    ring
  · change rotationalAut K (X 1) = rotElem3 K (rotElem2 K (rotElem1 K (X 1)))
    rw [rotationalAut_apply_X_one, rotElem1_apply_X_one, rotElem2_apply_X_one,
      rotElem3_apply_X_one, add_comm]

/-- `rotationalAut K` is a tame automorphism of `MvPolynomial (Fin 2) K`. -/
theorem rotationalAut_mem_tameSubgroup (K : Type*) [Field K] [CharZero K] :
    rotationalAut K ∈ tameSubgroup (Fin 2) K := by
  rw [rotationalAut_eq_mul_elementary]
  have h3 : rotElem3 K ∈ tameSubgroup (Fin 2) K := by
    rw [rotElem3_def]
    exact (isElementaryAut_elementaryAut 1 1 (X 0) _).mem_tameSubgroup
  have h2 : rotElem2 K ∈ tameSubgroup (Fin 2) K := by
    rw [rotElem2_def]
    exact (isElementaryAut_elementaryAut 0 (Units.mk0 (2 : K) two_ne_zero) 0 _).mem_tameSubgroup
  have h1 : rotElem1 K ∈ tameSubgroup (Fin 2) K := by
    rw [rotElem1_def]
    exact (isElementaryAut_elementaryAut 0 1 (-X 1) _).mem_tameSubgroup
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h3 h2) h1

/-- `rotationalAut K` belongs to `MvPolynomial.elementarySubgroup (Fin 2) K`. -/
theorem rotationalAut_mem_elementarySubgroup (K : Type*) [Field K] [CharZero K] :
    rotationalAut K ∈ elementarySubgroup (Fin 2) K := by
  rw [rotationalAut_eq_mul_elementary]
  have h3 : rotElem3 K ∈ elementarySubgroup (Fin 2) K := by
    rw [rotElem3_def]
    exact (isElementaryAut_elementaryAut 1 1 (X 0) _).mem_elementarySubgroup
  have h2 : rotElem2 K ∈ elementarySubgroup (Fin 2) K := by
    rw [rotElem2_def]
    exact (isElementaryAut_elementaryAut 0
      (Units.mk0 (2 : K) two_ne_zero) 0 _).mem_elementarySubgroup
  have h1 : rotElem1 K ∈ elementarySubgroup (Fin 2) K := by
    rw [rotElem1_def]
    exact (isElementaryAut_elementaryAut 0 1 (-X 1) _).mem_elementarySubgroup
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h3 h2) h1

/-- The first elementary factor `rotElem1 K` does not lie in
`tameIsotropySubgroup (rotationalDeriv K)`. -/
theorem rotElem1_not_mem_tameIsotropySubgroup (K : Type*) [Field K] :
    rotElem1 K ∉ tameIsotropySubgroup (rotationalDeriv K) := by
  rw [tameIsotropySubgroup_rotationalDeriv, Subgroup.mem_bot]
  intro h
  have hX := congrArg (fun φ ↦ φ (X 0)) h
  rw [rotElem1_apply_X_zero, AlgEquiv.one_apply] at hX
  exact X_ne_zero (1 : Fin 2) (sub_eq_self.mp hX)

/-- The second elementary factor `rotElem2 K` does not lie in
`tameIsotropySubgroup (rotationalDeriv K)`. -/
theorem rotElem2_not_mem_tameIsotropySubgroup (K : Type*) [Field K] [CharZero K] :
    rotElem2 K ∉ tameIsotropySubgroup (rotationalDeriv K) := by
  rw [tameIsotropySubgroup_rotationalDeriv, Subgroup.mem_bot]
  intro h
  have hX := congrArg (fun φ ↦ φ (X 0)) h
  rw [rotElem2_apply_X_zero, AlgEquiv.one_apply] at hX
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 0 1)) hX
  simp [coeff_C_mul, coeff_X] at hcoeff

/-- The third elementary factor `rotElem3 K` does not lie in
`tameIsotropySubgroup (rotationalDeriv K)`. -/
theorem rotElem3_not_mem_tameIsotropySubgroup (K : Type*) [Field K] :
    rotElem3 K ∉ tameIsotropySubgroup (rotationalDeriv K) := by
  rw [tameIsotropySubgroup_rotationalDeriv, Subgroup.mem_bot]
  intro h
  have hX := congrArg (fun φ ↦ φ (X 1)) h
  rw [rotElem3_apply_X_one, AlgEquiv.one_apply] at hX
  exact X_ne_zero (0 : Fin 2) (add_eq_left.mp hX)

/-- For `rotationalDeriv K`, the full isotropy subgroup strictly contains the tame isotropy
subgroup. -/
theorem isotropySubgroup_ne_tameIsotropySubgroup_rotationalDeriv (K : Type*) [Field K]
    [CharZero K] :
    (rotationalDeriv K).isotropySubgroup ≠ tameIsotropySubgroup (rotationalDeriv K) := by
  intro heq
  have hmem : rotationalAut K ∈ tameIsotropySubgroup (rotationalDeriv K) :=
    heq ▸ rotationalAut_mem_isotropySubgroup K
  rw [tameIsotropySubgroup_rotationalDeriv, Subgroup.mem_bot] at hmem
  exact rotationalAut_ne_one K hmem

end ExampleRotational

/-! ### 5. Example 4.4: scaling derivation `D = b Y ∂_Y` -/

section ExampleScalingY

/-- The bivariate scaling derivation `D = b Y ∂_Y` on `MvPolynomial (Fin 2) K`. -/
noncomputable def scalingDerivY {K : Type*} [CommRing K] (b : K) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (C b * X 1 : MvPolynomial (Fin 2) K) • pderiv 1

/-- Definitional unfolding of `scalingDerivY`. -/
theorem scalingDerivY_def {K : Type*} [CommRing K] (b : K) :
    scalingDerivY b = (C b * X 1 : MvPolynomial (Fin 2) K) • pderiv 1 := by
  rfl

@[simp, grind =]
theorem scalingDerivY_apply_X_zero {K : Type*} [CommRing K] (b : K) :
    scalingDerivY b (X 0) = 0 := by
  rw [scalingDerivY_def]
  simp

@[simp, grind =]
theorem scalingDerivY_apply_X_one {K : Type*} [CommRing K] (b : K) :
    scalingDerivY b (X 1) = C b * X 1 := by
  rw [scalingDerivY_def]
  simp

/-- For any `b : K`, `scalingDerivY b` is not a simple derivation on `MvPolynomial (Fin 2) K`,
since `Ideal.span {X 0}` is a proper nonzero differential ideal. -/
theorem not_isSimpleDifferentialRing_scalingDerivY {K : Type*} [Field K] (b : K) :
    ¬ (scalingDerivY b).IsSimpleDifferentialRing := by
  have hX0 := ne_zero_and_not_mem_range_C_of_coeff_ne_zero
    (p := (X 0 : MvPolynomial (Fin 2) K)) (single_ne_zero_fin_two 0 one_ne_zero) (by simp)
  exact not_isSimpleDifferentialRing_of_apply_eq_zero hX0.1 hX0.2 (scalingDerivY_apply_X_zero b)

/-- Iterating `scalingDerivY b` `n` times on `X 1` gives `C (b ^ n) * X 1`. -/
theorem iterate_scalingDerivY_X_one {K : Type*} [CommRing K] (b : K) (n : ℕ) :
    (⇑(scalingDerivY b))^[n] (X 1) = C (b ^ n) * X 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_mul_of_mem_kerSubalgebra_left]
    · rw [scalingDerivY_apply_X_one, ← mul_assoc, ← C_mul, pow_succ]
    · rw [Derivation.mem_kerSubalgebra_iff, ← algebraMap_eq, (scalingDerivY b).map_algebraMap]

/-- For `b ≠ 0`, `scalingDerivY b` is not locally nilpotent. -/
theorem not_isLocallyNilpotent_scalingDerivY {K : Type*} [Field K] {b : K} (hb : b ≠ 0) :
    ¬ (scalingDerivY b).IsLocallyNilpotent := by
  intro hln
  obtain ⟨n, hn⟩ := (Derivation.isLocallyNilpotent_iff _).mp hln (X 1)
  rw [iterate_scalingDerivY_X_one] at hn
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 1 1)) hn
  rw [coeff_C_mul, coeff_X] at hcoeff
  simp [hb] at hcoeff

/-- Applying `scalingDerivY b` to `C c * p` pulls out the constant factor `C c`. -/
private lemma scalingDerivY_C_mul {K : Type*} [CommRing K] (b c : K)
    (p : MvPolynomial (Fin 2) K) :
    scalingDerivY b (C c * p) = C c * scalingDerivY b p := by
  rw [Derivation.map_mul_of_mem_kerSubalgebra_left]
  rw [Derivation.mem_kerSubalgebra_iff, ← algebraMap_eq, (scalingDerivY b).map_algebraMap]

/-- A polynomial `h ∈ K[X]` (i.e. `h ∈ adjoin K {X 0}`) satisfying
`C b * (C u * X 1 + h) = scalingDerivY b (C u * X 1 + h)` with `b ≠ 0` must vanish. -/
private lemma eq_zero_of_scalingDerivY_comm {K : Type*} [Field K] {b : K} (hb : b ≠ 0)
    (u : Kˣ) {h : MvPolynomial (Fin 2) K}
    (hh : h ∈ Algebra.adjoin K (X '' ({(1 : Fin 2)}ᶜ : Set (Fin 2))))
    (hcomm : C b * (C (u : K) * X 1 + h) = scalingDerivY b (C (u : K) * X 1 + h)) :
    h = 0 := by
  have hnot1 : (1 : Fin 2) ∉ h.vars := by
    intro hmem
    rw [mem_vars_iff_mem_support] at hmem
    rcases hmem with ⟨d, hd, h1d⟩
    exact ((mem_adjoin_image_X_iff ({(1 : Fin 2)}ᶜ : Set (Fin 2)) h).mp hh d hd 1 h1d) rfl
  have hDh : scalingDerivY b h = 0 := by
    rw [scalingDerivY_def]
    simp [pderiv_eq_zero_of_notMem_vars hnot1]
  rw [map_add, hDh, add_zero, scalingDerivY_C_mul, scalingDerivY_apply_X_one] at hcomm
  have hbh : C b * h = 0 := by
    have h1 : C b * (C (u : K) * X 1) + C b * h = C b * (C (u : K) * X 1) := by
      calc
        C b * (C (u : K) * X 1) + C b * h = C b * (C (u : K) * X 1 + h) := by ring
        _ = C (u : K) * (C b * X 1) := hcomm
        _ = C b * (C (u : K) * X 1) := by ring
    exact add_left_cancel (a := C b * (C (u : K) * X 1)) (by simpa [add_zero] using h1)
  have hCb : (C b : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h0
    exact hb (C_injective (Fin 2) K (h0.trans (map_zero C).symm))
  exact (mul_eq_zero.mp hbh).resolve_left hCb

/-- In characteristic zero, a polynomial `h ∈ K[Y]` satisfying `scalingDerivY b h = 0` with
`b ≠ 0` is a constant polynomial. -/
private lemma mem_range_C_of_scalingDerivY_eq_zero_of_mem_adjoin {K : Type*} [Field K]
    [CharZero K] {b : K} (hb : b ≠ 0) {h : MvPolynomial (Fin 2) K}
    (hh : h ∈ Algebra.adjoin K (X '' ({(0 : Fin 2)}ᶜ : Set (Fin 2))))
    (hDh : scalingDerivY b h = 0) :
    h ∈ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  have hnot0 : (0 : Fin 2) ∉ h.vars := by
    intro hmem
    rw [mem_vars_iff_mem_support] at hmem
    rcases hmem with ⟨d, hd, h0d⟩
    exact ((mem_adjoin_image_X_iff ({(0 : Fin 2)}ᶜ : Set (Fin 2)) h).mp hh d hd 0 h0d) rfl
  have hdeg0 : h.degreeOf 0 = 0 := by
    by_contra hne
    exact hnot0 ((mem_vars_iff_degreeOf_ne_zero).mpr hne)
  obtain ⟨q, rfl⟩ := exists_aeval_X_of_degreeOf_eq_zero (by decide : (1 : Fin 2) ≠ 0) hdeg0
  have hmul : C b * X 1 * Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) q.derivative = 0 := by
    rw [scalingDerivY_def] at hDh
    simpa [smul_eq_mul, pderiv_aeval_X_self] using hDh
  have hbX1 : (C b * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
    refine mul_ne_zero ?_ (X_ne_zero 1)
    intro h0
    exact hb (C_injective (Fin 2) K (h0.trans (map_zero C).symm))
  have hq'0 : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) q.derivative = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hbX1
  have hq' : q.derivative = 0 := by
    have hinj := aeval_injective_of_isCoordinate (isCoordinate_X (R := K) (1 : Fin 2))
    exact hinj (hq'0.trans (map_zero _).symm)
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hq'
  refine ⟨q.coeff 0, ?_⟩
  conv_rhs => rw [hqC]
  rw [Polynomial.aeval_C, algebraMap_eq]

/-- Exact characterization of the tame isotropy subgroup of `scalingDerivY b` (`b ≠ 0`): it is
generated by the affine `X`-automorphisms `(α X + γ, Y)` (`α ∈ Kˣ`, `γ ∈ K`) and the
`Y`-scalings `(X, β Y)` (`β ∈ Kˣ`). -/
theorem tameIsotropySubgroup_scalingDerivY {K : Type*} [Field K] [CharZero K] {b : K}
    (hb : b ≠ 0) :
    tameIsotropySubgroup (scalingDerivY b) =
      Subgroup.closure
        ({φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K |
            ∃ (α : Kˣ) (γ : K), φ (X 0) = C (α : K) * X 0 + C γ ∧ φ (X 1) = X 1} ∪
         {φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K |
            ∃ β : Kˣ, φ (X 0) = X 0 ∧ φ (X 1) = C (β : K) * X 1}) := by
  apply le_antisymm
  · rw [tameIsotropySubgroup_def, Subgroup.closure_le]
    rintro φ ⟨hφ, hiso⟩
    rw [isElementaryAut_iff_exists_apply_X] at hφ
    rcases hφ with ⟨i, u, h, hh, hXi, hXj⟩
    have hcomm := (Derivation.mem_isotropySubgroup_iff_commute _ _).mp hiso
    fin_cases i
    · have hX0 : φ (X 0) = C (u : K) * X 0 + h := hXi
      have h0 := hcomm (X 0)
      rw [scalingDerivY_apply_X_zero, map_zero, hX0, map_add, scalingDerivY_C_mul,
        scalingDerivY_apply_X_zero, mul_zero, zero_add] at h0
      obtain ⟨γ, hγ⟩ := mem_range_C_of_scalingDerivY_eq_zero_of_mem_adjoin hb hh h0.symm
      exact Subgroup.subset_closure (Or.inl ⟨u, γ, by rw [hX0, ← hγ], hXj 1 (by decide)⟩)
    · have hX1 : φ (X 1) = C (u : K) * X 1 + h := hXi
      have h1 := hcomm (X 1)
      rw [scalingDerivY_apply_X_one, map_mul, show φ (C b) = C b by
          rw [← algebraMap_eq, φ.commutes],
        hX1] at h1
      have hh0 : h = 0 := eq_zero_of_scalingDerivY_comm hb u hh h1
      exact Subgroup.subset_closure
        (Or.inr ⟨u, hXj 0 (by decide), by rw [hX1, hh0, add_zero]⟩)
  · rw [Subgroup.closure_le]
    rintro φ (⟨α, γ, h0, h1⟩ | ⟨β, h0, h1⟩)
    · have hφ : IsElementaryAut φ := by
        rw [isElementaryAut_iff_exists_apply_X]
        refine ⟨0, α, C γ, ?_, h0, fun j hj ↦ ?_⟩
        · rw [← algebraMap_eq]
          exact Subalgebra.algebraMap_mem _ γ
        · fin_cases j
          · exact absurd rfl hj
          · exact h1
      have hiso : φ ∈ (scalingDerivY b).isotropySubgroup := by
        rw [mem_isotropySubgroup_mvPolynomial_iff]
        intro i
        fin_cases i
        · change φ (scalingDerivY b (X 0)) = scalingDerivY b (φ (X 0))
          rw [scalingDerivY_apply_X_zero, map_zero, h0, map_add, scalingDerivY_C_mul,
            scalingDerivY_apply_X_zero, mul_zero, zero_add, ← algebraMap_eq,
            (scalingDerivY b).map_algebraMap]
        · change φ (scalingDerivY b (X 1)) = scalingDerivY b (φ (X 1))
          rw [scalingDerivY_apply_X_one, map_mul, show φ (C b) = C b by
                rw [← algebraMap_eq, φ.commutes],
            h1, scalingDerivY_apply_X_one]
      exact mem_tameIsotropySubgroup_of_isElementaryAut hφ hiso
    · have hφ : IsElementaryAut φ := by
        rw [isElementaryAut_iff_exists_apply_X]
        refine ⟨1, β, 0, Subalgebra.zero_mem _, by simpa using h1, fun j hj ↦ ?_⟩
        fin_cases j
        · exact h0
        · exact absurd rfl hj
      have hiso : φ ∈ (scalingDerivY b).isotropySubgroup := by
        rw [mem_isotropySubgroup_mvPolynomial_iff]
        intro i
        fin_cases i
        · change φ (scalingDerivY b (X 0)) = scalingDerivY b (φ (X 0))
          rw [scalingDerivY_apply_X_zero, map_zero, h0, scalingDerivY_apply_X_zero]
        · change φ (scalingDerivY b (X 1)) = scalingDerivY b (φ (X 1))
          rw [scalingDerivY_apply_X_one, map_mul, show φ (C b) = C b by
                rw [← algebraMap_eq, φ.commutes],
            h1, scalingDerivY_C_mul, scalingDerivY_apply_X_one]
          ring
      exact mem_tameIsotropySubgroup_of_isElementaryAut hφ hiso

/-- For `b ≠ 0`, `scalingDerivY b` has a nontrivial tame isotropy subgroup (for instance, it
contains the `X`-translation `coordShift 0 1`). -/
theorem tameIsotropySubgroup_scalingDerivY_ne_bot {K : Type*} [Field K] [CharZero K] {b : K}
    (hb : b ≠ 0) :
    tameIsotropySubgroup (scalingDerivY b) ≠ ⊥ := by
  intro hbot
  have hmem : coordShift (R := K) (0 : Fin 2) 1 ∈ tameIsotropySubgroup (scalingDerivY b) := by
    rw [tameIsotropySubgroup_scalingDerivY hb]
    refine Subgroup.subset_closure (Or.inl ⟨1, 1, ?_, ?_⟩)
    · rw [coordShift_apply_X_self, Units.val_one, map_one, one_mul]
    · exact coordShift_apply_X_of_ne (by decide : (1 : Fin 2) ≠ 0)
  rw [hbot, Subgroup.mem_bot, coordShift_eq_one_iff] at hmem
  exact one_ne_zero hmem

end ExampleScalingY

end Papers.arxiv_2501_10520
