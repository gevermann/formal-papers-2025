module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Roots of Unity, Cyclotomic Factorization, and Character $\chi_m$

This module formalizes the primitive roots of unity $\zeta_m$ and $\omega = \zeta_3$, character
$\chi_m(n)$, orthogonality relations, and cyclotomic factorizations over $\mathbb{C}$ and
$\mathbb{C}\llbracket X \rrbracket$ from George E. Andrews and Aritram Dhar, *On Glaisher's
Partition Theorem* (`arXiv:2512.12346v3`, 2026).

## Main declarations

* `zeta`, `zeta_def`, `zeta_ne_zero`, `isPrimitiveRoot_zeta`, `zeta_pow_self`, `zeta_pow_ne_one`.
* `omega`, `omega_def`, `omega_ne_zero`, `omega_pow_three`.
* `sum_zeta_zpow`, `sum_zeta_pow`, `chi`, `chi_def`, `chi_eq_ite`, `chi_three_eq_omega_add`,
  `sum_chi_eq_zero`, `prod_one_sub_zeta_mul_complex`, `prod_one_sub_zeta_mul`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset
open scoped PowerSeries

/-! ### 1. Roots of unity, cyclotomic factorization, and character χ_m -/

/-- Primitive `m`-th root of unity $\zeta_m = \exp(2 \pi i / m)$. -/
noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / m)

/-- Definitional unfolding of `zeta`. -/
theorem zeta_def (m : ℕ) : zeta m = Complex.exp (2 * Real.pi * Complex.I / m) := by
  rw [zeta]

/-- `zeta m` is nonzero for every `m`. -/
@[simp]
theorem zeta_ne_zero (m : ℕ) : zeta m ≠ 0 := by
  rw [zeta_def]
  exact Complex.exp_ne_zero _

/-- For $m \ge 1$, `zeta m` is a primitive `m`-th root of unity. -/
theorem isPrimitiveRoot_zeta {m : ℕ} (hm : 1 ≤ m) : IsPrimitiveRoot (zeta m) m := by
  rw [zeta_def]
  exact Complex.isPrimitiveRoot_exp m (by omega)

/-- For $m \ge 1$, `zeta m ^ m = 1`. -/
@[simp]
theorem zeta_pow_self {m : ℕ} (hm : 1 ≤ m) : zeta m ^ m = 1 :=
  (isPrimitiveRoot_zeta hm).pow_eq_one

/-- For $1 \le j < m$, `zeta m ^ j ≠ 1`. -/
theorem zeta_pow_ne_one {m j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) : zeta m ^ j ≠ 1 :=
  (isPrimitiveRoot_zeta (by omega)).pow_ne_one_of_pos_of_lt (by omega) hj₂

/-- Primitive cubic root of unity $\omega = \zeta_3$. -/
noncomputable def omega : ℂ := zeta 3

/-- Definitional unfolding of `omega`. -/
theorem omega_def : omega = zeta 3 := by
  rw [omega]

/-- `omega` is nonzero. -/
@[simp]
theorem omega_ne_zero : omega ≠ 0 := by
  rw [omega_def]
  exact zeta_ne_zero 3

/-- `omega ^ 3 = 1`. -/
@[simp]
theorem omega_pow_three : omega ^ 3 = 1 := by
  rw [omega_def]
  exact zeta_pow_self (by omega)

/-- Orthogonality of `m`-th roots of unity on integer exponents. -/
theorem sum_zeta_zpow {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    (∑ k ∈ Finset.range m, zeta m ^ ((k : ℤ) * n)) = if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hprim := isPrimitiveRoot_zeta hm
  have hrew : ∀ k : ℕ, zeta m ^ ((k : ℤ) * n) = (zeta m ^ n) ^ k := fun k ↦ by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  simp_rw [hrew]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have hz : zeta m ^ ((m : ℤ) * t) = 1 := by
      rw [zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow]
    simp [hz]
  · have hne : zeta m ^ n ≠ 1 := fun h1 ↦ hdvd ((hprim.zpow_eq_one_iff_dvd n).mp h1)
    rw [geom_sum_eq hne]
    have hpow : (zeta m ^ n) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow]
    rw [hpow, sub_self, zero_div]

/-- Orthogonality of `m`-th roots of unity on natural exponents. -/
theorem sum_zeta_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ k ∈ Finset.range m, zeta m ^ (k * n)) = if m ∣ n then (m : ℂ) else 0 := by
  have h := sum_zeta_zpow hm (n : ℤ)
  have hcast : ∀ k : ℕ, zeta m ^ ((k : ℤ) * (n : ℤ)) = zeta m ^ (k * n) := fun k ↦ by
    rw [← Nat.cast_mul, zpow_natCast]
  simp_rw [hcast, Int.ofNat_dvd] at h
  exact h

/-- Character $\chi_m(n) = \sum_{j=1}^{m-1} \zeta_m^{j n}$ for $n \in \mathbb{Z}$. -/
noncomputable def chi (m : ℕ) (n : ℤ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 (m - 1), zeta m ^ ((j : ℤ) * n)

/-- Definitional unfolding of `chi`. -/
theorem chi_def (m : ℕ) (n : ℤ) :
    chi m n = ∑ j ∈ Finset.Icc 1 (m - 1), zeta m ^ ((j : ℤ) * n) := by
  rw [chi]

/-- Explicit piecewise formula for $\chi_m(n)$ when $m \ge 2$. -/
theorem chi_eq_ite {m : ℕ} (hm : 2 ≤ m) (n : ℤ) :
    chi m n = if (m : ℤ) ∣ n then (m - 1 : ℂ) else -1 := by
  have hsplit : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum := sum_zeta_zpow (by omega : 1 ≤ m) n
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zpow_zero, ← chi_def] at hsum
  by_cases hdvd : (m : ℤ) ∣ n
  · simp only [hdvd, ↓reduceIte] at hsum ⊢
    linear_combination hsum
  · simp only [hdvd, ↓reduceIte] at hsum ⊢
    linear_combination hsum

/-- At $m = 3$, $\chi_3(n) = \omega^n + \omega^{-n}$. -/
theorem chi_three_eq_omega_add (n : ℤ) : chi 3 n = omega ^ n + omega ^ (-n) := by
  rw [chi_def, show (3 : ℕ) - 1 = 2 from rfl,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide), Nat.cast_one, one_mul, Nat.cast_ofNat, ← omega_def]
  have h3 : omega ^ (3 : ℤ) = 1 := by exact_mod_cast omega_pow_three
  have h2 : omega ^ (2 * n) = omega ^ (-n) := by
    have hmul : (2 : ℤ) * n = -n + (3 : ℤ) * n := by ring
    rw [hmul, zpow_add₀ omega_ne_zero, zpow_mul, h3, one_zpow, mul_one]
  rw [h2]

/-- Complete-residue sum of $\chi_m$ vanishes: $\sum_{j=0}^{m-1} \chi_m(k - j) = 0$ for
$m \ge 2$. -/
theorem sum_chi_eq_zero {m : ℕ} (hm : 2 ≤ m) (k : ℤ) :
    ∑ j ∈ Finset.range m, chi m (k - j) = 0 := by
  simp_rw [chi_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr₁ : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hr₂ : r < m := by
    have hrm := (Finset.mem_Icc.mp hr).2
    omega
  have hrew : ∀ j : ℕ, zeta m ^ ((r : ℤ) * (k - j)) =
      zeta m ^ ((r : ℤ) * k) * zeta m ^ ((j : ℤ) * (-(r : ℤ))) := fun j ↦ by
    rw [← zpow_add₀ (zeta_ne_zero m)]
    congr 1
    ring
  simp_rw [hrew, ← Finset.mul_sum, sum_zeta_zpow (by omega : 1 ≤ m)]
  have hndvd : ¬ (m : ℤ) ∣ -(r : ℤ) := by
    rw [dvd_neg, Int.ofNat_dvd]
    exact Nat.not_dvd_of_pos_of_lt hr₁ hr₂
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndvd, mul_zero]

private theorem poly_X_pow_sub_one_eq_prod_zeta {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X ^ m - 1 : Polynomial ℂ) =
      ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (zeta m ^ k)) := by
  have hprim := isPrimitiveRoot_zeta hm
  have : NeZero m := ⟨by omega⟩
  rw [Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < m) hprim]
  have himg : Polynomial.nthRootsFinset m (1 : ℂ) =
      (Finset.range m).image (fun k ↦ zeta m ^ k) := by
    ext z
    simp only [Polynomial.mem_nthRootsFinset (by omega : 0 < m), Finset.mem_image, Finset.mem_range]
    constructor
    · intro hz
      obtain ⟨k, hk, rfl⟩ := hprim.eq_pow_of_pow_eq_one hz
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  rw [himg, Finset.prod_image]
  intro a ha b hb hab
  exact hprim.injOn_pow (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab

/-- Complex cyclotomic product identity: $\prod_{k=0}^{m-1} (1 - \zeta_m^k x) = 1 - x^m$. -/
theorem prod_one_sub_zeta_mul_complex {m : ℕ} (hm : 1 ≤ m) (x : ℂ) :
    ∏ k ∈ Finset.range m, (1 - zeta m ^ k * x) = 1 - x ^ m := by
  by_cases hx : x = 0
  · subst hx
    simp [zero_pow (by omega : m ≠ 0)]
  · have heval := congrArg (Polynomial.eval x⁻¹) (poly_X_pow_sub_one_eq_prod_zeta hm)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul : ∏ k ∈ Finset.range m, (1 - zeta m ^ k * x) =
        x ^ m * ∏ k ∈ Finset.range m, (x⁻¹ - zeta m ^ k) := by
      have hcard : x ^ m = ∏ _k ∈ Finset.range m, x := by simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      field_simp
    rw [hmul, ← heval, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hx, one_pow]

/-- Formal power series cyclotomic product identity:
$\prod_{k=0}^{m-1} (1 - C(\zeta_m^k) y) = 1 - y^m$. -/
theorem prod_one_sub_zeta_mul {m : ℕ} (hm : 1 ≤ m) (y : ℂ⟦X⟧) :
    ∏ k ∈ Finset.range m, (1 - PowerSeries.C (zeta m ^ k) * y) = 1 - y ^ m := by
  have hpoly : (∏ k ∈ Finset.range m, (1 - Polynomial.C (zeta m ^ k) * Polynomial.X) :
      Polynomial ℂ) = 1 - Polynomial.X ^ m := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    exact prod_one_sub_zeta_mul_complex hm x
  simpa [map_prod, PowerSeries.algebraMap_eq] using congrArg (Polynomial.aeval y) hpoly


end Papers.arxiv_2512_12346
