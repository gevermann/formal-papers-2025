module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Díaz-Elbal, Andrei
   Martínez-Finkelshtein, Darío Ramos-López, "Sampling patterns for Zernike-like bases in
   non-standard geometries", arXiv:2504.04442, https://arxiv.org/abs/2504.04442v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Single-Indexed Zernike Circle Polynomials and Bivariate Polynomial Basis

Develops the explicit factorial expansion of radial Zernike polynomials, the normalized form of
the Zernike normalization constants, the canonical bijection between valid double indices `(n, m)`
with `|m| ≤ n` and `2 ∣ (n - |m|)` and single indices `j = (n(n + 2) + m) / 2`, the mode count
`N = (n + 1)(n + 2) / 2`, unit-disk `L²` orthonormality on both the open and closed unit disk,
linear independence, and the resulting Zernike basis of bivariate polynomials of total degree
`≤ n`.

## Main declarations

* **Radial & normalization formulas**: `zernikeRadial_eq_sum`, `zernikeNormConst_eq_sqrt_div`.
* **Index equivalence & mode count**: `IsValidZernikeIndex`, `zernikeSingleIndex`,
  `zernikeDoubleIndex`, `isValidZernikeIndex_zernikeDoubleIndex`,
  `zernikeSingleIndex_zernikeDoubleIndex`, `zernikeDoubleIndex_zernikeSingleIndex`,
  `zernikeIndexEquiv`, `zernikeCount`, `zernikeDoubleIndex_fst_le_iff`,
  `card_validZernikeIndex_le`.
* **Single-indexed modes, `L²` orthonormality & polynomial basis**: `zernikePolarSingle`,
  `zernikeDiskSingle`, `continuous_zernikeDiskSingle`,
  `zernikeDiskSingle_zero`..`zernikeDiskSingle_five`, `integral_zernikeDiskSingle_mul`,
  `integral_closedBall_zernikeDiskSingle_mul`, `linearIndependent_zernikeDiskSingle`,
  `zernikeMvPoly`, `eval_zernikeMvPoly`, `totalDegree_zernikeMvPoly_le`,
  `finrank_restrictTotalDegree_fin_two`, `zernikeMvPolyBasis`.

## Source correspondence

* `template.tex` (`arXiv:2504.04442v1`, Section 2):
  - Radial polynomial expansion and normalization constant (`\eqref{eq:zernike_def}`):
    `zernikeRadial_eq_sum`, `zernikeNormConst_eq_sqrt_div`.
  - Double-to-single index bijection and dimension count: `IsValidZernikeIndex`,
    `zernikeSingleIndex`, `zernikeDoubleIndex`, `zernikeIndexEquiv`, `zernikeCount`,
    `card_validZernikeIndex_le`.
  - Single-indexed unit-disk modes, `L²` orthonormality (`\eqref{orthogonality}`), and
    bivariate polynomial basis: `zernikePolarSingle`, `zernikeDiskSingle`,
    `integral_zernikeDiskSingle_mul`, `integral_closedBall_zernikeDiskSingle_mul`,
    `linearIndependent_zernikeDiskSingle`, `zernikeMvPoly`,
    `finrank_restrictTotalDegree_fin_two`, `zernikeMvPolyBasis`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Polynomial
open scoped Nat Real

namespace Papers.arxiv_2504_04442

/-! ### 1. Explicit Radial Polynomial Formula and Normalization Constant -/

section RadialAndNorm

private lemma radial_factorial_coeff_eq {m n k i : ℕ} (hk : 2 * k = n - m) (hmn : m ≤ n)
    (hik : i ≤ k) :
    Ring.choose ((m : ℝ) + k) i * Ring.choose ((n - i : ℕ) : ℝ) (k - i) =
      ((n - i)! : ℝ) /
        ((i ! : ℝ) * (((n + m) / 2 - i)! : ℝ) * (((n - m) / 2 - i)! : ℝ)) := by
  have hmk_eq : m + k = (n + m) / 2 := by omega
  have hk_eq : k = (n - m) / 2 := by omega
  have himk : i ≤ m + k := hik.trans (Nat.le_add_left k m)
  have hkin : k - i ≤ n - i := by omega
  have hsub_eq : (n - i) - (k - i) = m + k := by omega
  have hch1 : ((m + k).choose i : ℝ) * (i ! : ℝ) * ((m + k - i)! : ℝ) = ((m + k)! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial himk
  have hch2 : ((n - i).choose (k - i) : ℝ) * ((k - i)! : ℝ) * ((m + k)! : ℝ) =
      ((n - i)! : ℝ) := by
    exact_mod_cast (hsub_eq ▸ Nat.choose_mul_factorial_mul_factorial hkin)
  have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hmki_ne : ((m + k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + k - i).factorial_ne_zero
  have hki_ne : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
  have hmk_ne : ((m + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + k).factorial_ne_zero
  rw [show (m : ℝ) + k = ((m + k : ℕ) : ℝ) by push_cast; rfl,
    Ring.choose_natCast, Ring.choose_natCast, ← hmk_eq, ← hk_eq]
  field_simp [hi_ne, hmki_ne, hki_ne, hmk_ne]
  calc
    _ = (((m + k).choose i : ℝ) * (i ! : ℝ) * ((m + k - i)! : ℝ)) *
          ((n - i).choose (k - i) : ℝ) * ((k - i)! : ℝ) := by ring
    _ = ((n - i).choose (k - i) : ℝ) * ((k - i)! : ℝ) * ((m + k)! : ℝ) := by
        rw [hch1]; ring
    _ = ((n - i)! : ℝ) := hch2

/-- Explicit factorial sum expansion of the radial Zernike polynomial `R_n^m(X)` for
`m ≤ n` with `n - m` even. -/
theorem zernikeRadial_eq_sum {m n : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0) :
    Polynomial.zernikeRadial n m =
      ∑ i ∈ Finset.range ((n - m) / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ i * ((n - i).factorial : ℝ) /
          ((i.factorial : ℝ) * (((n + m) / 2 - i).factorial : ℝ) *
            (((n - m) / 2 - i).factorial : ℝ))) * Polynomial.X ^ (n - 2 * i) := by
  set k := (n - m) / 2
  have hk : 2 * k = n - m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)
  have hcomp_neg := Polynomial.jacobiPoly_comp_neg_X ℝ (m : ℝ) 0 k
  have hjac : Polynomial.jacobiPoly ℝ 0 (m : ℝ) k =
      Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.jacobiPoly ℝ (m : ℝ) 0 k).comp (-Polynomial.X) := by
    have hmul := congrArg (Polynomial.C ((-1 : ℝ) ^ k) * ·) hcomp_neg
    have h1 : Polynomial.C ((-1 : ℝ) ^ k) * Polynomial.C ((-1 : ℝ) ^ k) = (1 : ℝ[X]) := by
      rw [← Polynomial.C_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, Polynomial.C_1]
    rw [← mul_assoc, h1, one_mul] at hmul
    exact hmul.symm
  have harg : (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X - 1)).comp
      ((-Polynomial.X).comp (2 * Polynomial.X ^ 2 - 1)) = -Polynomial.X ^ 2 := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.neg_comp]
    have h2 : (Polynomial.C (2 : ℝ)⁻¹ * 2 : ℝ[X]) = 1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, inv_mul_cancel₀ two_ne_zero, Polynomial.C_1]
    rw [show (Polynomial.C (2 : ℝ)⁻¹ * (-(2 * Polynomial.X ^ 2 - 1) - 1) : ℝ[X]) =
        -(Polynomial.C (2 : ℝ)⁻¹ * (2 : ℝ[X])) * Polynomial.X ^ 2 by ring, h2, neg_one_mul]
  rw [Polynomial.zernikeRadial_eq_jacobiPoly hm heven, hjac, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.jacobiPoly_eq_sum_sub_one ℝ (m : ℝ) 0 k,
    Polynomial.sum_comp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect _ (k + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hki_eq : k + 1 - 1 - i = k - i := by omega
  have hpow_neg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ i := by
    rw [← pow_add, show k + (k - i) = i + 2 * (k - i) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  have hX_pow : (Polynomial.X : Polynomial ℝ) ^ m * Polynomial.X ^ (2 * (k - i)) =
      Polynomial.X ^ (n - 2 * i) := by
    rw [← pow_add, show m + 2 * (k - i) = n - 2 * i by omega]
  have hcoef : Ring.choose ((m : ℝ) + k) (k - (k - i)) *
      Ring.choose (k + (m : ℝ) + 0 + (k - i)) (k - i) =
      ((n - i)! : ℝ) /
        ((i ! : ℝ) * (((n + m) / 2 - i)! : ℝ) * (((n - m) / 2 - i)! : ℝ)) := by
    have hsub_cast : (k : ℝ) + (m : ℝ) + ((k : ℝ) - i) = ((n - i : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hik]
      exact_mod_cast (by omega : k + m + (k - i) = n - i)
    rw [show k - (k - i) = i by omega, add_zero, hsub_cast]
    exact radial_factorial_coeff_eq hk hm hik
  simp_rw [hki_eq]
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, harg,
    neg_pow (Polynomial.X ^ 2 : Polynomial ℝ) (k - i), ← pow_mul, ← Polynomial.C_1,
    ← Polynomial.C_neg, ← Polynomial.C_pow]
  rw [← Nat.cast_sub hik] at hcoef
  calc
    _ = Polynomial.C (((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - i)) *
          (Ring.choose ((m : ℝ) + k) (k - (k - i)) *
            Ring.choose (k + (m : ℝ) + 0 + ((k - i : ℕ) : ℝ)) (k - i))) *
          ((Polynomial.X : Polynomial ℝ) ^ m * Polynomial.X ^ (2 * (k - i))) := by
        simp only [Polynomial.C_mul]
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [hpow_neg, hcoef, hX_pow, mul_div_assoc]

/-- Normalization constant `N_n^m` written as `√(2(n + 1) / (1 + δ_{m, 0}))`. -/
theorem zernikeNormConst_eq_sqrt_div (n : ℕ) (m : ℤ) :
    Polynomial.zernikeNormConst n m =
      Real.sqrt (2 * ((n : ℝ) + 1) / (1 + if m = 0 then (1 : ℝ) else 0)) := by
  rw [Polynomial.zernikeNormConst_def]
  split_ifs <;> ring_nf

end RadialAndNorm

/-! ### 2. Double-to-Single Zernike Index Equivalence and Mode Count -/

section IndexEquivalence

/-- Validity predicate for a double Zernike index `(n, m)`: `|m| ≤ n` and `n - |m|` is even. -/
@[expose] def IsValidZernikeIndex (n : ℕ) (m : ℤ) : Prop :=
  m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0

instance (n : ℕ) (m : ℤ) : Decidable (IsValidZernikeIndex n m) :=
  inferInstanceAs (Decidable (m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0))

/-- Characterization of `IsValidZernikeIndex`. -/
@[simp, grind =]
theorem isValidZernikeIndex_iff (n : ℕ) (m : ℤ) :
    IsValidZernikeIndex n m ↔ m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 :=
  Iff.rfl

/-- Single Zernike index `j = (n(n + 2) + m) / 2` associated with `(n, m)`. -/
@[expose] def zernikeSingleIndex (n : ℕ) (m : ℤ) : ℕ :=
  (n * (n + 2) + m).toNat / 2

/-- Definitional formula for `zernikeSingleIndex`. -/
theorem zernikeSingleIndex_def (n : ℕ) (m : ℤ) :
    zernikeSingleIndex n m = (n * (n + 2) + m).toNat / 2 :=
  rfl

/-- Inverse double Zernike index `(n, m)` recovered from a single index `j : ℕ`. -/
@[expose] def zernikeDoubleIndex (j : ℕ) : ℕ × ℤ :=
  let n := (Nat.sqrt (8 * j + 1) - 1) / 2
  (n, 2 * (j : ℤ) - (n : ℤ) * (n + 2))

/-- Definitional formula for `zernikeDoubleIndex`. -/
theorem zernikeDoubleIndex_def (j : ℕ) :
    zernikeDoubleIndex j =
      let n := (Nat.sqrt (8 * j + 1) - 1) / 2
      (n, 2 * (j : ℤ) - (n : ℤ) * (n + 2)) :=
  rfl

private lemma zernikeDoubleIndex_bounds (j : ℕ) :
    let n := (zernikeDoubleIndex j).1
    n * (n + 1) ≤ 2 * j ∧ 2 * j < (n + 1) * (n + 2) := by
  dsimp only [zernikeDoubleIndex]
  set s := Nat.sqrt (8 * j + 1)
  set n := (s - 1) / 2
  have hs_pos : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hs_le : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs_lt : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have h1 : 2 * n + 1 ≤ s := by omega
  have h2 : s + 1 ≤ 2 * n + 3 := by omega
  have hsq1 : (2 * n + 1) * (2 * n + 1) ≤ 8 * j + 1 :=
    (Nat.mul_le_mul h1 h1).trans hs_le
  have hsq2 : 8 * j + 1 < (2 * n + 3) * (2 * n + 3) :=
    lt_of_lt_of_le hs_lt (Nat.mul_le_mul h2 h2)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every single index `j : ℕ` maps to a valid double Zernike index `(n, m)`. -/
theorem isValidZernikeIndex_zernikeDoubleIndex (j : ℕ) :
    IsValidZernikeIndex (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2 := by
  obtain ⟨hlo, hhi⟩ := zernikeDoubleIndex_bounds j
  have hm_eq : (zernikeDoubleIndex j).2 =
      2 * (j : ℤ) - ((zernikeDoubleIndex j).1 : ℤ) * ((zernikeDoubleIndex j).1 + 2) := rfl
  have hlo' : ((zernikeDoubleIndex j).1 : ℤ) * ((zernikeDoubleIndex j).1 + 1) ≤ 2 * (j : ℤ) := by
    exact_mod_cast hlo
  have hhi' : 2 * (j : ℤ) <
      (((zernikeDoubleIndex j).1 : ℤ) + 1) * (((zernikeDoubleIndex j).1 : ℤ) + 2) := by
    exact_mod_cast hhi
  have h1 : ((zernikeDoubleIndex j).1 : ℤ) * ((zernikeDoubleIndex j).1 + 1) =
      ((zernikeDoubleIndex j).1 : ℤ) * ((zernikeDoubleIndex j).1 + 2) -
        ((zernikeDoubleIndex j).1 : ℤ) := by ring
  have h2 : (((zernikeDoubleIndex j).1 : ℤ) + 1) * (((zernikeDoubleIndex j).1 : ℤ) + 2) =
      ((zernikeDoubleIndex j).1 : ℤ) * ((zernikeDoubleIndex j).1 + 2) +
        ((zernikeDoubleIndex j).1 : ℤ) + 2 := by ring
  obtain ⟨p, hp⟩ := Nat.even_mul_succ_self ((zernikeDoubleIndex j).1 + 1)
  have hp' : ((zernikeDoubleIndex j).1 : ℤ) * ((zernikeDoubleIndex j).1 + 2) +
      ((zernikeDoubleIndex j).1 : ℤ) + 2 = 2 * (p : ℤ) := by
    have hnat : ((zernikeDoubleIndex j).1 + 1) * ((zernikeDoubleIndex j).1 + 2) = 2 * p := by
      rw [hp, ← two_mul]
    have hint : (((zernikeDoubleIndex j).1 : ℤ) + 1) * (((zernikeDoubleIndex j).1 : ℤ) + 2) =
        2 * (p : ℤ) := by exact_mod_cast hnat
    linear_combination hint
  rw [h1] at hlo'
  rw [h2, hp'] at hhi'
  have hm_ge : -((zernikeDoubleIndex j).1 : ℤ) ≤ (zernikeDoubleIndex j).2 := by rw [hm_eq]; omega
  have hm_le : (zernikeDoubleIndex j).2 ≤ (zernikeDoubleIndex j).1 := by
    rw [hm_eq]
    omega
  have habs : (zernikeDoubleIndex j).2.natAbs ≤ (zernikeDoubleIndex j).1 := by omega
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self (zernikeDoubleIndex j).1
  have hq' : ((zernikeDoubleIndex j).1 : ℤ) * ((zernikeDoubleIndex j).1 + 1) = 2 * (q : ℤ) := by
    exact_mod_cast (by omega : (zernikeDoubleIndex j).1 * ((zernikeDoubleIndex j).1 + 1) = 2 * q)
  have hnm : ((zernikeDoubleIndex j).1 : ℤ) + (zernikeDoubleIndex j).2 =
      2 * ((j : ℤ) - (q : ℤ)) := by
    rw [hm_eq]
    linear_combination -hq'
  generalize (zernikeDoubleIndex j).1 = n at habs hnm ⊢
  generalize (zernikeDoubleIndex j).2 = m at habs hnm ⊢
  exact ⟨habs, by omega⟩

/-- `zernikeSingleIndex` is a left inverse to `zernikeDoubleIndex`. -/
theorem zernikeSingleIndex_zernikeDoubleIndex (j : ℕ) :
    zernikeSingleIndex (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2 = j := by
  rw [zernikeSingleIndex_def, zernikeDoubleIndex_def]
  dsimp only
  set n := (Nat.sqrt (8 * j + 1) - 1) / 2
  rw [show (n : ℤ) * ((n : ℤ) + 2) + (2 * (j : ℤ) - (n : ℤ) * (n + 2)) = ((2 * j : ℕ) : ℤ) by
    push_cast; ring, Int.toNat_natCast]
  omega

private lemma exists_two_mul_of_isValid {n : ℕ} {m : ℤ} (h : IsValidZernikeIndex n m) :
    ∃ k : ℕ, (n : ℤ) * (n + 2) + m = 2 * (k : ℤ) := by
  rcases h with ⟨habs, heven⟩
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self n
  have hnm : ∃ r : ℤ, (n : ℤ) + m = 2 * r := by
    rcases le_or_gt 0 m with hm0 | hm0
    · refine ⟨(m.natAbs : ℤ) + ((n - m.natAbs) / 2 : ℕ), ?_⟩
      omega
    · refine ⟨((n - m.natAbs) / 2 : ℕ), ?_⟩
      omega
  rcases hnm with ⟨r, hr⟩
  have hnn : (n : ℤ) * (n + 2) + m = (n : ℤ) * (n + 1) + ((n : ℤ) + m) := by ring
  have hq' : (n : ℤ) * (n + 1) = 2 * (q : ℤ) := by exact_mod_cast (by omega : n * (n + 1) = 2 * q)
  have hnonneg : 0 ≤ (q : ℤ) + r := by
    have : -(n : ℤ) ≤ m := by omega
    nlinarith
  refine ⟨((q : ℤ) + r).toNat, ?_⟩
  rw [hnn, hq', hr, Int.toNat_of_nonneg hnonneg]
  ring

/-- `zernikeDoubleIndex` is a left inverse to `zernikeSingleIndex` on valid Zernike indices. -/
theorem zernikeDoubleIndex_zernikeSingleIndex {n : ℕ} {m : ℤ} (h : IsValidZernikeIndex n m) :
    zernikeDoubleIndex (zernikeSingleIndex n m) = (n, m) := by
  obtain ⟨k, hk⟩ := exists_two_mul_of_isValid h
  have habs := h.1
  have hj_eq_k : zernikeSingleIndex n m = k := by
    rw [zernikeSingleIndex_def, hk, show 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      Int.toNat_natCast]
    omega
  set j := zernikeSingleIndex n m
  have hj_eq : 2 * (j : ℤ) = (n : ℤ) * (n + 2) + m := by
    rw [hj_eq_k, hk]
  have hlo : n * (n + 1) ≤ 2 * j := by
    zify
    have : -(n : ℤ) ≤ m := by omega
    nlinarith
  have hhi : 2 * j < (n + 1) * (n + 2) := by
    zify
    have : m ≤ n := by omega
    nlinarith
  have hsq1 : (2 * n + 1) * (2 * n + 1) ≤ 8 * j + 1 := by nlinarith
  have hsq2 : 8 * j + 1 < (2 * n + 3) * (2 * n + 3) := by nlinarith
  have hs1 : 2 * n + 1 ≤ Nat.sqrt (8 * j + 1) := Nat.le_sqrt.mpr hsq1
  have hs2 : Nat.sqrt (8 * j + 1) < 2 * n + 3 := Nat.sqrt_lt.mpr hsq2
  have hn_eq : (Nat.sqrt (8 * j + 1) - 1) / 2 = n := by omega
  ext
  · simpa [zernikeDoubleIndex] using hn_eq
  · dsimp only [zernikeDoubleIndex]
    rw [hn_eq, hj_eq]
    ring

/-- Equivalence between valid double Zernike indices `(n, m)` and single indices `j : ℕ`. -/
@[expose] def zernikeIndexEquiv : { p : ℕ × ℤ // IsValidZernikeIndex p.1 p.2 } ≃ ℕ where
  toFun p := zernikeSingleIndex p.1.1 p.1.2
  invFun j := ⟨zernikeDoubleIndex j, isValidZernikeIndex_zernikeDoubleIndex j⟩
  left_inv p := by exact Subtype.ext (zernikeDoubleIndex_zernikeSingleIndex p.2)
  right_inv j := by exact zernikeSingleIndex_zernikeDoubleIndex j

/-- Forward evaluation of `zernikeIndexEquiv`. -/
@[simp, grind =]
theorem zernikeIndexEquiv_apply (p : { p : ℕ × ℤ // IsValidZernikeIndex p.1 p.2 }) :
    zernikeIndexEquiv p = zernikeSingleIndex p.1.1 p.1.2 :=
  rfl

/-- Inverse evaluation of `zernikeIndexEquiv`. -/
@[simp, grind =]
theorem zernikeIndexEquiv_symm_apply (j : ℕ) :
    zernikeIndexEquiv.symm j = ⟨zernikeDoubleIndex j, isValidZernikeIndex_zernikeDoubleIndex j⟩ :=
  rfl

/-- Injectivity of `zernikeDoubleIndex`. -/
theorem zernikeDoubleIndex_injective : Function.Injective zernikeDoubleIndex :=
  fun _ _ h ↦ zernikeIndexEquiv.symm.injective (Subtype.ext h)

/-- Total number `N = (n + 1)(n + 2) / 2` of Zernike polynomials of radial order `≤ n`. -/
@[expose] def zernikeCount (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) / 2

/-- Definitional formula for `zernikeCount`. -/
theorem zernikeCount_def (n : ℕ) : zernikeCount n = (n + 1) * (n + 2) / 2 :=
  rfl

/-- Positivity of `zernikeCount n` for all `n : ℕ`. -/
theorem zernikeCount_pos (n : ℕ) : 0 < zernikeCount n := by
  rw [zernikeCount_def]
  exact Nat.div_pos (by nlinarith) two_pos

instance (n : ℕ) : Nonempty (Fin (zernikeCount n)) :=
  Fin.pos_iff_nonempty.mp (zernikeCount_pos n)

private lemma two_mul_zernikeCount (n : ℕ) : 2 * zernikeCount n = (n + 1) * (n + 2) := by
  rw [zernikeCount_def]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd

/-- A single-indexed Zernike mode `j` has radial order `≤ n` if and only if
`j < zernikeCount n`. -/
theorem zernikeDoubleIndex_fst_le_iff (n j : ℕ) :
    (zernikeDoubleIndex j).1 ≤ n ↔ j < zernikeCount n := by
  obtain ⟨hlo, hhi⟩ := zernikeDoubleIndex_bounds j
  set k := (zernikeDoubleIndex j).1
  have hcnt := two_mul_zernikeCount n
  constructor
  · intro hkn
    have hprod : (k + 1) * (k + 2) ≤ (n + 1) * (n + 2) :=
      Nat.mul_le_mul (Nat.add_le_add_right hkn 1) (Nat.add_le_add_right hkn 2)
    omega
  · intro hj
    by_contra hnk
    have hnk' : n + 1 ≤ k := Nat.lt_of_not_ge hnk
    have hprod : (n + 1) * (n + 2) ≤ k * (k + 1) :=
      Nat.mul_le_mul hnk' (Nat.add_le_add_right hnk' 1)
    omega

/-- Equivalence between valid double Zernike indices of radial order `≤ n` and
`Fin (zernikeCount n)`. -/
@[expose] def validZernikeIndexLeEquiv (n : ℕ) :
    { p : ℕ × ℤ // IsValidZernikeIndex p.1 p.2 ∧ p.1 ≤ n } ≃ Fin (zernikeCount n) where
  toFun p := ⟨zernikeSingleIndex p.1.1 p.1.2, by
    rw [← zernikeDoubleIndex_fst_le_iff, zernikeDoubleIndex_zernikeSingleIndex p.2.1]
    exact p.2.2⟩
  invFun j := ⟨zernikeDoubleIndex j.1, isValidZernikeIndex_zernikeDoubleIndex j.1,
    (zernikeDoubleIndex_fst_le_iff n j.1).mpr j.2⟩
  left_inv p := by exact Subtype.ext (zernikeDoubleIndex_zernikeSingleIndex p.2.1)
  right_inv j := by exact Fin.ext (zernikeSingleIndex_zernikeDoubleIndex j.1)

/-- `Fintype` instance for valid double Zernike indices of radial order `≤ n`. -/
instance instFintypeValidZernikeIndexLe (n : ℕ) :
    Fintype { p : ℕ × ℤ // IsValidZernikeIndex p.1 p.2 ∧ p.1 ≤ n } :=
  Fintype.ofEquiv (Fin (zernikeCount n)) (validZernikeIndexLeEquiv n).symm

/-- The number of valid Zernike indices `(n', m)` with `n' ≤ n` equals `zernikeCount n`. -/
theorem card_validZernikeIndex_le (n : ℕ) :
    Fintype.card { p : ℕ × ℤ // IsValidZernikeIndex p.1 p.2 ∧ p.1 ≤ n } = zernikeCount n :=
  (Fintype.card_congr (validZernikeIndexLeEquiv n)).trans (Fintype.card_fin (zernikeCount n))

end IndexEquivalence

/-! ### 3. Single-Indexed Zernike Modes, Orthonormality, and Bivariate Polynomial Basis -/

section SingleModesAndBasis

/-- Single-indexed real polar Zernike mode `Z_j(ρ, θ)`. -/
@[expose] noncomputable def zernikePolarSingle (j : ℕ) (ρ θ : ℝ) : ℝ :=
  Polynomial.zernikePolar (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2 ρ θ

/-- Definitional formula for `zernikePolarSingle`. -/
theorem zernikePolarSingle_def (j : ℕ) (ρ θ : ℝ) :
    zernikePolarSingle j ρ θ =
      Polynomial.zernikePolar (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2 ρ θ :=
  rfl

/-- Joint continuity of `zernikePolarSingle j`. -/
@[fun_prop]
theorem continuous_zernikePolarSingle (j : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ zernikePolarSingle j p.1 p.2) :=
  Polynomial.continuous_zernikePolar (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2

/-- Single-indexed Cartesian Zernike mode `Z_j(x)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def zernikeDiskSingle (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Polynomial.zernikeDisk (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2 x

/-- Definitional formula for `zernikeDiskSingle`. -/
theorem zernikeDiskSingle_def (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskSingle j x =
      Polynomial.zernikeDisk (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2 x :=
  rfl

/-- Global continuity of `zernikeDiskSingle j` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem continuous_zernikeDiskSingle (j : ℕ) : Continuous (zernikeDiskSingle j) :=
  Polynomial.continuous_zernikeDisk (zernikeDoubleIndex j).1 (zernikeDoubleIndex j).2

/-- Piston mode `Z_0(x) = 1`. -/
theorem zernikeDiskSingle_zero (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskSingle 0 x = 1 := by
  have h : zernikeDoubleIndex 0 = (0, 0) :=
    zernikeDoubleIndex_zernikeSingleIndex (n := 0) (m := 0) (by decide)
  rw [zernikeDiskSingle_def, h]
  exact Polynomial.zernikeDisk_zero_zero x

/-- Vertical tilt mode `Z_1(x) = 2 x_1`. -/
theorem zernikeDiskSingle_one (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskSingle 1 x = 2 * x 1 := by
  have h1 : zernikeSingleIndex 1 (-1) = 1 := by decide
  have h : zernikeDoubleIndex 1 = (1, -1) :=
    h1 ▸ zernikeDoubleIndex_zernikeSingleIndex (n := 1) (m := -1) (by decide)
  rw [zernikeDiskSingle_def, h]
  exact Polynomial.zernikeDisk_one_neg_one x

/-- Horizontal tilt mode `Z_2(x) = 2 x_0`. -/
theorem zernikeDiskSingle_two (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskSingle 2 x = 2 * x 0 := by
  have h : zernikeDoubleIndex 2 = (1, 1) :=
    zernikeDoubleIndex_zernikeSingleIndex (n := 1) (m := 1) (by decide)
  rw [zernikeDiskSingle_def, h]
  exact Polynomial.zernikeDisk_one_one x

/-- `45°` astigmatism mode `Z_3(x) = √6 (2 x_0 x_1)`. -/
theorem zernikeDiskSingle_three (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskSingle 3 x = Real.sqrt 6 * (2 * x 0 * x 1) := by
  have h3 : zernikeSingleIndex 2 (-2) = 3 := by decide
  have h : zernikeDoubleIndex 3 = (2, -2) :=
    h3 ▸ zernikeDoubleIndex_zernikeSingleIndex (n := 2) (m := -2) (by decide)
  rw [zernikeDiskSingle_def, h]
  exact Polynomial.zernikeDisk_two_neg_two x

/-- Defocus mode `Z_4(x) = √3 (2 (x_0^2 + x_1^2) - 1)`. -/
theorem zernikeDiskSingle_four (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskSingle 4 x = Real.sqrt 3 * (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) := by
  have h : zernikeDoubleIndex 4 = (2, 0) :=
    zernikeDoubleIndex_zernikeSingleIndex (n := 2) (m := 0) (by decide)
  rw [zernikeDiskSingle_def, h]
  exact Polynomial.zernikeDisk_two_zero x

/-- `0°/90°` astigmatism mode `Z_5(x) = √6 (x_0^2 - x_1^2)`. -/
theorem zernikeDiskSingle_five (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeDiskSingle 5 x = Real.sqrt 6 * (x 0 ^ 2 - x 1 ^ 2) := by
  have h : zernikeDoubleIndex 5 = (2, 2) :=
    zernikeDoubleIndex_zernikeSingleIndex (n := 2) (m := 2) (by decide)
  rw [zernikeDiskSingle_def, h]
  exact Polynomial.zernikeDisk_two_two x

/-- Unit-disk `L²` orthonormality of single-indexed Zernike modes on `Metric.ball 0 1`. -/
theorem integral_zernikeDiskSingle_mul (j k : ℕ) :
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeDiskSingle j x * zernikeDiskSingle k x =
      if j = k then 1 else 0 := by
  have hj := isValidZernikeIndex_zernikeDoubleIndex j
  have hk := isValidZernikeIndex_zernikeDoubleIndex k
  simp_rw [zernikeDiskSingle_def]
  rw [Polynomial.integral_zernikeDisk_mul hj.1 hj.2 hk.1 hk.2]
  simp only [zernikeDoubleIndex_injective.eq_iff]

/-- Unit-disk `L²` orthonormality of single-indexed Zernike modes on `Metric.closedBall 0 1`. -/
theorem integral_closedBall_zernikeDiskSingle_mul (j k : ℕ) :
    (1 / Real.pi) * ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeDiskSingle j x * zernikeDiskSingle k x =
      if j = k then 1 else 0 := by
  have h0 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 1) = 0 := by
    rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume 0 one_ne_zero
  have h1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 1) = 0 := by
    rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  rw [setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr ⟨h0, h1⟩)]
  exact integral_zernikeDiskSingle_mul j k

/-- Linear independence over `ℝ` of the single-indexed Zernike functions on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem linearIndependent_zernikeDiskSingle : LinearIndependent ℝ zernikeDiskSingle := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  have hzero : (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∑ j ∈ s, c j * zernikeDiskSingle j x) * zernikeDiskSingle k x = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (∑ j ∈ s, c j * zernikeDiskSingle j x) * zernikeDiskSingle k x) = 0 := by
      ext x
      have hx := congrArg (fun f : EuclideanSpace ℝ (Fin 2) → ℝ ↦ f x) hsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      rw [hx, zero_mul]
    simp [hfun]
  have hint : ∀ j ∈ s, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      c j * (zernikeDiskSingle j x * zernikeDiskSingle k x)) (Metric.ball 0 1) volume :=
    fun j _ ↦ (Polynomial.integrableOn_zernikeDisk_mul
      (zernikeDoubleIndex j).1 (zernikeDoubleIndex k).1
      (zernikeDoubleIndex j).2 (zernikeDoubleIndex k).2).const_mul (c j)
  have hexp : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (∑ j ∈ s, c j * zernikeDiskSingle j x) * zernikeDiskSingle k x) =
      fun x ↦ ∑ j ∈ s, c j * (zernikeDiskSingle j x * zernikeDiskSingle k x) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_finsetSum s hint, Finset.mul_sum] at hzero
  have hdiag : ∑ j ∈ s, (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      c j * (zernikeDiskSingle j x * zernikeDiskSingle k x) =
      ∑ j ∈ s, c j * (if j = k then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, mul_left_comm, integral_zernikeDiskSingle_mul]
  rw [hdiag, Finset.sum_eq_single k] at hzero
  · simpa using hzero
  · intro j _ hjk
    simp [hjk]
  · intro hnk
    exact absurd hk hnk

private noncomputable def harmonicReImPoly :
    ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ :=
  Nat.rec (1, 0) fun _ p ↦
    (MvPolynomial.X 0 * p.1 - MvPolynomial.X 1 * p.2,
     MvPolynomial.X 0 * p.2 + MvPolynomial.X 1 * p.1)

private lemma eval_harmonicReImPoly (x : Fin 2 → ℝ) (k : ℕ) :
    MvPolynomial.eval x (harmonicReImPoly k).1 = ((⟨x 0, x 1⟩ : ℂ) ^ k).re ∧
      MvPolynomial.eval x (harmonicReImPoly k).2 = ((⟨x 0, x 1⟩ : ℂ) ^ k).im := by
  induction k with
  | zero => simp [harmonicReImPoly]
  | succ k ih =>
    rw [pow_succ, Complex.mul_re, Complex.mul_im]
    change MvPolynomial.eval x
        (MvPolynomial.X 0 * (harmonicReImPoly k).1 - MvPolynomial.X 1 * (harmonicReImPoly k).2) =
        _ ∧
      MvPolynomial.eval x
        (MvPolynomial.X 0 * (harmonicReImPoly k).2 + MvPolynomial.X 1 * (harmonicReImPoly k).1) =
        _
    simp only [map_sub, map_add, map_mul, MvPolynomial.eval_X, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

private lemma totalDegree_neg_le (p : MvPolynomial (Fin 2) ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  refine MvPolynomial.totalDegree_le_of_support_subset ?_
  intro s hs
  simpa using hs

private lemma totalDegree_sub_le (p q : MvPolynomial (Fin 2) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl (totalDegree_neg_le q))

private lemma totalDegree_harmonicReImPoly (k : ℕ) :
    (harmonicReImPoly k).1.totalDegree ≤ k ∧ (harmonicReImPoly k).2.totalDegree ≤ k := by
  induction k with
  | zero => simp [harmonicReImPoly]
  | succ k ih =>
    change (MvPolynomial.X 0 * (harmonicReImPoly k).1 -
        MvPolynomial.X 1 * (harmonicReImPoly k).2).totalDegree ≤ k + 1 ∧
      (MvPolynomial.X 0 * (harmonicReImPoly k).2 +
        MvPolynomial.X 1 * (harmonicReImPoly k).1).totalDegree ≤ k + 1
    have h1 : (MvPolynomial.X 0 * (harmonicReImPoly k).1).totalDegree ≤ k + 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      omega
    have h2 : (MvPolynomial.X 1 * (harmonicReImPoly k).2).totalDegree ≤ k + 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      omega
    have h3 : (MvPolynomial.X 0 * (harmonicReImPoly k).2).totalDegree ≤ k + 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      omega
    have h4 : (MvPolynomial.X 1 * (harmonicReImPoly k).1).totalDegree ≤ k + 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      omega
    exact ⟨(totalDegree_sub_le _ _).trans (max_le h1 h2),
      (MvPolynomial.totalDegree_add _ _).trans (max_le h3 h4)⟩

/-- Explicit bivariate polynomial `Z_j(X_0, X_1) ∈ ℝ[X_0, X_1]` representing the `j`-th
Zernike circle polynomial on `ℝ^2`. -/
@[expose] noncomputable def zernikeMvPoly (j : ℕ) : MvPolynomial (Fin 2) ℝ :=
  let n := (zernikeDoubleIndex j).1
  let m := (zernikeDoubleIndex j).2
  let radPoly : MvPolynomial (Fin 2) ℝ :=
    Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - 1)
      (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2))
  let harm : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ :=
    Nat.rec (1, 0) fun _ p ↦
      (MvPolynomial.X 0 * p.1 - MvPolynomial.X 1 * p.2,
       MvPolynomial.X 0 * p.2 + MvPolynomial.X 1 * p.1)
  let angPoly : MvPolynomial (Fin 2) ℝ :=
    if 0 ≤ m then (harm m.natAbs).1 else (harm m.natAbs).2
  MvPolynomial.C (Polynomial.zernikeNormConst n m) * radPoly * angPoly

/-- Definitional formula for `zernikeMvPoly`. -/
theorem zernikeMvPoly_def (j : ℕ) :
    zernikeMvPoly j =
      let n := (zernikeDoubleIndex j).1
      let m := (zernikeDoubleIndex j).2
      let radPoly : MvPolynomial (Fin 2) ℝ :=
        Polynomial.eval₂ MvPolynomial.C
          (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - 1)
          (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2))
      let harm : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ :=
        Nat.rec (1, 0) fun _ p ↦
          (MvPolynomial.X 0 * p.1 - MvPolynomial.X 1 * p.2,
           MvPolynomial.X 0 * p.2 + MvPolynomial.X 1 * p.1)
      let angPoly : MvPolynomial (Fin 2) ℝ :=
        if 0 ≤ m then (harm m.natAbs).1 else (harm m.natAbs).2
      MvPolynomial.C (Polynomial.zernikeNormConst n m) * radPoly * angPoly :=
  rfl

/-- Pointwise agreement between `zernikeMvPoly j` and `zernikeDiskSingle j` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem eval_zernikeMvPoly (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i ↦ x i) (zernikeMvPoly j) = zernikeDiskSingle j x := by
  have hvalid := isValidZernikeIndex_zernikeDoubleIndex j
  rw [zernikeMvPoly_def, zernikeDiskSingle_def,
    Polynomial.zernikeDisk_eq_complex hvalid.1 hvalid.2 x]
  dsimp only
  have hrad : MvPolynomial.eval (fun i ↦ x i)
      (Polynomial.eval₂ MvPolynomial.C
        (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - 1)
        (Polynomial.jacobiPoly ℝ 0 ((zernikeDoubleIndex j).2.natAbs : ℝ)
          (((zernikeDoubleIndex j).1 - (zernikeDoubleIndex j).2.natAbs) / 2))) =
      (Polynomial.jacobiPoly ℝ 0 ((zernikeDoubleIndex j).2.natAbs : ℝ)
        (((zernikeDoubleIndex j).1 - (zernikeDoubleIndex j).2.natAbs) / 2)).eval
        (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) := by
    rw [Polynomial.hom_eval₂]
    have hring : (MvPolynomial.eval (fun i ↦ x i)).comp MvPolynomial.C = RingHom.id ℝ := by
      ext r
      simp
    rw [hring, Polynomial.eval₂_id]
    simp
  have hang : MvPolynomial.eval (fun i ↦ x i)
      (if 0 ≤ (zernikeDoubleIndex j).2
       then (harmonicReImPoly (zernikeDoubleIndex j).2.natAbs).1
       else (harmonicReImPoly (zernikeDoubleIndex j).2.natAbs).2) =
      if 0 ≤ (zernikeDoubleIndex j).2
      then ((⟨x 0, x 1⟩ : ℂ) ^ (zernikeDoubleIndex j).2.natAbs).re
      else ((⟨x 0, x 1⟩ : ℂ) ^ (zernikeDoubleIndex j).2.natAbs).im := by
    split_ifs
    · exact (eval_harmonicReImPoly (fun i ↦ x i) (zernikeDoubleIndex j).2.natAbs).1
    · exact (eval_harmonicReImPoly (fun i ↦ x i) (zernikeDoubleIndex j).2.natAbs).2
  change MvPolynomial.eval (fun i ↦ x i)
      (MvPolynomial.C (Polynomial.zernikeNormConst (zernikeDoubleIndex j).1
          (zernikeDoubleIndex j).2) *
        Polynomial.eval₂ MvPolynomial.C
          (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - 1)
          (Polynomial.jacobiPoly ℝ 0 ((zernikeDoubleIndex j).2.natAbs : ℝ)
            (((zernikeDoubleIndex j).1 - (zernikeDoubleIndex j).2.natAbs) / 2)) *
        (if 0 ≤ (zernikeDoubleIndex j).2
         then (harmonicReImPoly (zernikeDoubleIndex j).2.natAbs).1
         else (harmonicReImPoly (zernikeDoubleIndex j).2.natAbs).2)) = _
  rw [map_mul, map_mul, MvPolynomial.eval_C, hrad, hang]

private lemma totalDegree_eval₂_C_le (Q : MvPolynomial (Fin 2) ℝ) (P : ℝ[X]) :
    (Polynomial.eval₂ MvPolynomial.C Q P).totalDegree ≤ P.natDegree * Q.totalDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow Q i).trans (Nat.mul_le_mul_right Q.totalDegree hi')

/-- Total degree bound `(zernikeMvPoly j).totalDegree ≤ (zernikeDoubleIndex j).1`. -/
theorem totalDegree_zernikeMvPoly_le (j : ℕ) :
    (zernikeMvPoly j).totalDegree ≤ (zernikeDoubleIndex j).1 := by
  have hvalid := isValidZernikeIndex_zernikeDoubleIndex j
  rw [zernikeMvPoly_def]
  dsimp only
  set n := (zernikeDoubleIndex j).1
  set m := (zernikeDoubleIndex j).2
  set Q : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - 1
  have hQ : Q.totalDegree ≤ 2 := by
    refine (totalDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  have hP : (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).natDegree ≤
      (n - m.natAbs) / 2 :=
    Polynomial.natDegree_jacobiPoly_le ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)
  have hrad : (Polynomial.eval₂ MvPolynomial.C Q
      (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2))).totalDegree ≤
      n - m.natAbs := by
    refine (totalDegree_eval₂_C_le Q _).trans ?_
    calc
      (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)).natDegree * Q.totalDegree
        ≤ ((n - m.natAbs) / 2) * 2 := Nat.mul_le_mul hP hQ
      _ ≤ n - m.natAbs := by omega
  have hang : (if 0 ≤ m then (harmonicReImPoly m.natAbs).1
      else (harmonicReImPoly m.natAbs).2).totalDegree ≤ m.natAbs := by
    split_ifs
    · exact (totalDegree_harmonicReImPoly m.natAbs).1
    · exact (totalDegree_harmonicReImPoly m.natAbs).2
  have hm_le : m.natAbs ≤ n := hvalid.1
  calc
    (MvPolynomial.C (Polynomial.zernikeNormConst n m) *
        Polynomial.eval₂ MvPolynomial.C Q
          (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2)) *
        (if 0 ≤ m then (harmonicReImPoly m.natAbs).1
         else (harmonicReImPoly m.natAbs).2)).totalDegree
      ≤ (MvPolynomial.C (Polynomial.zernikeNormConst n m) *
          Polynomial.eval₂ MvPolynomial.C Q
            (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2))).totalDegree +
          (if 0 ≤ m then (harmonicReImPoly m.natAbs).1
           else (harmonicReImPoly m.natAbs).2).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ ((MvPolynomial.C (Polynomial.zernikeNormConst n m)).totalDegree +
          (Polynomial.eval₂ MvPolynomial.C Q
            (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) ((n - m.natAbs) / 2))).totalDegree) +
          m.natAbs :=
        add_le_add (MvPolynomial.totalDegree_mul _ _) hang
    _ ≤ (0 + (n - m.natAbs)) + m.natAbs := by
        rw [MvPolynomial.totalDegree_C]
        exact add_le_add (add_le_add le_rfl hrad) le_rfl
    _ = n := by omega

/-- Membership of `zernikeMvPoly j` in `MvPolynomial.restrictTotalDegree (Fin 2) ℝ n`
for `j < zernikeCount n`. -/
theorem mem_restrictTotalDegree_zernikeMvPoly {n j : ℕ} (hj : j < zernikeCount n) :
    zernikeMvPoly j ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n :=
  (MvPolynomial.mem_restrictTotalDegree (Fin 2) n (zernikeMvPoly j)).mpr
    ((totalDegree_zernikeMvPoly_le j).trans ((zernikeDoubleIndex_fst_le_iff n j).mpr hj))

private lemma valid_halves_eq {n' : ℕ} {m' : ℤ} (h : IsValidZernikeIndex n' m') :
    (if 0 ≤ m' then (n' + m'.natAbs) / 2 else (n' - m'.natAbs) / 2) +
      (if 0 ≤ m' then (n' - m'.natAbs) / 2 else (n' + m'.natAbs) / 2) = n' ∧
    ((if 0 ≤ m' then (n' + m'.natAbs) / 2 else (n' - m'.natAbs) / 2 : ℕ) : ℤ) -
      ((if 0 ≤ m' then (n' - m'.natAbs) / 2 else (n' + m'.natAbs) / 2 : ℕ) : ℤ) = m' := by
  rcases h with ⟨habs, heven⟩
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero heven
  have hn' : n' = m'.natAbs + 2 * q := by omega
  rw [hn']
  have h1 : (m'.natAbs + 2 * q + m'.natAbs) / 2 = m'.natAbs + q := by omega
  have h2 : (m'.natAbs + 2 * q - m'.natAbs) / 2 = q := by omega
  split_ifs <;> rw [h1, h2] <;> omega

private noncomputable def restrictTotalDegreeIndexEquiv (n : ℕ) :
    { s : Fin 2 →₀ ℕ | (s.sum fun _ e ↦ e) ≤ n } ≃
      { p : ℕ × ℤ // IsValidZernikeIndex p.1 p.2 ∧ p.1 ≤ n } where
  toFun s :=
    have hsum : s.1.sum (fun _ e ↦ e) = s.1 0 + s.1 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    have hvalid : IsValidZernikeIndex (s.1 0 + s.1 1) ((s.1 0 : ℤ) - (s.1 1 : ℤ)) := by
      rw [isValidZernikeIndex_iff]
      rcases le_total (s.1 1) (s.1 0) with h10 | h01 <;> omega
    ⟨(s.1 0 + s.1 1, (s.1 0 : ℤ) - (s.1 1 : ℤ)), hvalid, hsum ▸ s.2⟩
  invFun p :=
    let n' := p.1.1
    let m' := p.1.2
    let a := if 0 ≤ m' then (n' + m'.natAbs) / 2 else (n' - m'.natAbs) / 2
    let b := if 0 ≤ m' then (n' - m'.natAbs) / 2 else (n' + m'.natAbs) / 2
    have hab : a + b ≤ n := by
      dsimp only [n', m', a, b]
      have hsum := (valid_halves_eq p.2.1).1
      have hle := p.2.2
      omega
    ⟨Finsupp.single 0 a + Finsupp.single 1 b, by
      rw [Set.mem_ofPred_eq, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      simpa using hab⟩
  left_inv s := by
    ext i
    fin_cases i <;> dsimp only <;> split_ifs <;> simp <;> omega
  right_inv p := by
    have h := valid_halves_eq p.2.1
    ext
    · simpa using h.1
    · simpa using h.2

/-- The dimension over `ℝ` of bivariate polynomials of total degree `≤ n` equals
`zernikeCount n = (n + 1)(n + 2) / 2`. -/
theorem finrank_restrictTotalDegree_fin_two (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) = zernikeCount n := by
  let e := (restrictTotalDegreeIndexEquiv n).trans (validZernikeIndexLeEquiv n)
  let b : Module.Basis (Fin (zernikeCount n)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) :=
    (MvPolynomial.basisRestrictSupport ℝ _).reindex e
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private noncomputable def zernikeMvPolySubmoduleFun (n : ℕ) :
    Fin (zernikeCount n) → MvPolynomial.restrictTotalDegree (Fin 2) ℝ n :=
  fun k ↦ ⟨zernikeMvPoly k.1, mem_restrictTotalDegree_zernikeMvPoly k.2⟩

private lemma linearIndependent_zernikeMvPolySubmoduleFun (n : ℕ) :
    LinearIndependent ℝ (zernikeMvPolySubmoduleFun n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum k
  have hpoly : ∑ j : Fin (zernikeCount n), c j • zernikeMvPoly j.1 = 0 := by
    have hval := congrArg Subtype.val hsum
    simpa [zernikeMvPolySubmoduleFun] using hval
  have hdisk : ∑ j : Fin (zernikeCount n), c j • zernikeDiskSingle j.1 = 0 := by
    ext x
    have hx := congrArg (MvPolynomial.eval (fun i ↦ x i)) hpoly
    simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      eval_zernikeMvPoly, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hx ⊢
    exact hx
  have hli : LinearIndependent ℝ (fun j : Fin (zernikeCount n) ↦ zernikeDiskSingle j.1) :=
    linearIndependent_zernikeDiskSingle.comp Fin.val Fin.val_injective
  exact (Fintype.linearIndependent_iff.mp hli) c hdisk k

/-- Basis of `MvPolynomial.restrictTotalDegree (Fin 2) ℝ n` formed by the first
`N = (n + 1)(n + 2) / 2` single-indexed Zernike polynomials. -/
noncomputable def zernikeMvPolyBasis (n : ℕ) :
    Module.Basis (Fin (zernikeCount n)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_zernikeMvPolySubmoduleFun n)
    (by rw [Fintype.card_fin, finrank_restrictTotalDegree_fin_two n])

/-- Coercion of `zernikeMvPolyBasis n k` to `MvPolynomial (Fin 2) ℝ` equals
`zernikeMvPoly k.1`. -/
@[simp, grind =]
theorem coe_zernikeMvPolyBasis (n : ℕ) (k : Fin (zernikeCount n)) :
    ((zernikeMvPolyBasis n k : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) :
        MvPolynomial (Fin 2) ℝ) =
      zernikeMvPoly k.1 := by
  rw [zernikeMvPolyBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

end SingleModesAndBasis

end Papers.arxiv_2504_04442
