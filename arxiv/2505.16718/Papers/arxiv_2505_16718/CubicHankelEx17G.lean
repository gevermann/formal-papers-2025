module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16718.CubicHankelEx17A

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Quasi-Periodic Hankel Transform and Generating Function for the `4`-Banded `1`-Entry Inverse

This module proves the period-`6` quasi-polynomial formula and rational generating-function
identity for the Hankel transform of `ex17GSeq` (`1, -1, 0, -1, 1, -3, 4, -10, ...`) of
`(f(X)/X, X(1 + f(X)))⁻¹` in Section 9 of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan
matrices and lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_16718.hankelTransform_ex17GSeq`: exact period-`6` formula
  `1, -1, -2, 3, 0, -3, 4, -1, -5, 6, 0, -6, 7, -1, -8, 9, ...`.
- `Papers.arxiv_2505_16718.hankelTransform_ex17GSeq_initial_coeffs`: verification of the first
  `16` terms.
- `Papers.arxiv_2505_16718.hankelTransform_ex17GSeq_gf`,
  `Papers.arxiv_2505_16718.hankelTransform_ex17GSeq_series_eq`: rational generating-function
  identities `((1 - X + X²) * (1 + X + X²)²) * H(X) = 1 - X²` and
  `H(X) = (1 - X²) / ((1 - X + X²) * (1 + X + X²)²)`.

## Source correspondence

- Section 9, Example 20 (lines 1265–1268): `hankelTransform_ex17GSeq`,
  `hankelTransform_ex17GSeq_initial_coeffs`, `hankelTransform_ex17GSeq_gf`,
  `hankelTransform_ex17GSeq_series_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

private def M17_5 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∨ j = 0 then 0
    else if i = j then if i = 1 then -1 else -2
    else if i + 1 = j ∨ j + 1 = i then if i = 1 ∨ j = 1 then -2 else -3
    else if i + 2 = j ∨ j + 2 = i then -1
    else if i + 3 = j ∨ j + 3 = i then -1
    else 0

private theorem M17_5_symm (i j : ℕ) : M17_5 i j = M17_5 j i := by
  dsimp [M17_5]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem M17_5_eq_congr :
    riordanHankelCongr ex17RiordanProd (fun m ↦ (ex17GSeq m : ℚ)) = M17_5 := by
  have hmk : PowerSeries.mk (fun m ↦ (ex17GSeq m : ℚ)) = ex17InvGSeries ℚ := by
    ext m
    rw [PowerSeries.coeff_mk, ex17GSeq_def, ← map_ex17InvGSeries (Int.castRingHom ℚ),
      PowerSeries.coeff_map]
    rfl
  have hEf : ex17RiordanProd.f = PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) 1 := by
    change PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1 = _
    simp
  have hP₁ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * ex17RiordanProd.g =
        (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) ^ 2 := by
    change (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) *
        ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) = _
    simp only [map_zero, zero_mul, add_zero]
    ring
  have hP₂ :
      (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) *
        (ex17RiordanProd.g * ex17RiordanProd.f *
          (PowerSeries.mk fun m ↦ (ex17GSeq m : ℚ)).subst ex17RiordanProd.f) =
        PowerSeries.X := by
    have h1 : (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) =
        1 + PowerSeries.X ^ 2 := by simp
    have hf : ex17RiordanProd.f = ex17RiordanBase.f := rfl
    have hf0 : PowerSeries.constantCoeff ex17RiordanBase.f = 0 := ex17RiordanBase.constantCoeff_f
    have hfs : PowerSeries.HasSubst ex17RiordanBase.f := .of_constantCoeff_zero' hf0
    rw [h1, hmk, hf, ex17InvGSeries_def, PowerSeries.subst_sub hfs, PowerSeries.subst_mul hfs,
      PowerSeries.subst_add hfs, PowerSeries.subst_one, PowerSeries.subst_X hfs]
    calc
      (1 + PowerSeries.X ^ 2) *
          (((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) * ex17RiordanBase.f *
            ((1 + ex17RiordanBase.f) * (ex17ASeries ℚ).subst ex17RiordanBase.f -
              ex17RiordanBase.f))
          = (1 + PowerSeries.X ^ 2) * ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) *
              ((1 + ex17RiordanBase.f) *
                ((1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f) -
                (1 + PowerSeries.X) * ex17RiordanBase.f) := by ring
      _ = (1 + PowerSeries.X ^ 2) * PowerSeries.X *
            ((1 + ex17RiordanBase.f) * 1 - (1 + PowerSeries.X) * ex17RiordanBase.f) := by
            rw [ex17RiordanBase_qf, ex17ASeries_subst_fE]
      _ = PowerSeries.X * ((1 + PowerSeries.X ^ 2) -
            PowerSeries.X * ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f)) := by ring
      _ = PowerSeries.X * ((1 + PowerSeries.X ^ 2) - PowerSeries.X * PowerSeries.X) := by
            rw [ex17RiordanBase_qf]
      _ = PowerSeries.X := by ring
  refine riordanHankelCongr_eq_of_diagDiff_zero 0 ex17RiordanProd hEf _
    ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) ^ 2) PowerSeries.X hP₁ hP₂ M17_5 5 ?_ ?_
  · intro i j hij
    have hrow : ∀ a b, 5 ≤ a → diagDiff M17_5 a b = 0 := by
      intro a b ha
      rw [diagDiff_apply]
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [M17_5, show a ≠ 0 by omega]
      · rw [ite_eq_right (by omega)]
        rcases eq_or_ne b 1 with rfl | hb1
        · have h1 : M17_5 a 1 = 0 := by
            dsimp [M17_5]; split_ifs <;> first | rfl | (exfalso; omega)
          have h2 : M17_5 (a - 1) 0 = 0 := by
            dsimp [M17_5]; split_ifs <;> first | rfl | (exfalso; omega)
          rw [h1, h2, sub_self]
        · have hev : ∀ u v : ℕ, 4 ≤ u → 1 ≤ v →
              M17_5 u v =
                if u = v then -2
                else if u + 1 = v ∨ v + 1 = u then -3
                else if u + 2 = v ∨ v + 2 = u ∨ u + 3 = v ∨ v + 3 = u then -1
                else 0 := by
            intro u v hu hv
            dsimp [M17_5]
            split_ifs <;> first | rfl | (exfalso; omega)
          rw [hev a b (by omega) (by omega), hev (a - 1) (b - 1) (by omega) (by omega)]
          split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    rcases hij with hi | hj
    · exact hrow i j hi
    · have hsym : diagDiff M17_5 i j = diagDiff M17_5 j i := by
        rw [diagDiff_apply, diagDiff_apply, M17_5_symm i j]
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rw [M17_5_symm (i - 1) (j - 1)]
      rw [hsym]
      exact hrow j i hj
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, diagDiff_apply, M17_5,
      Matrix.of_apply]
    norm_num
    simp only [map_ofNat]
    ring

private def U17_5 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun i k ↦
    if i = k then 1
    else if i < 2 then 0
    else if i = 2 then if k = 1 then 2 else 0
    else if i = 3 then if k = 1 then 1 else if k = 2 then -1 / 2 else 0
    else if i = 4 then if k = 1 then 1 else if k = 2 then 1 / 2 else if k = 3 then 1 else 0
    else if i = 5 then if k = 2 then -1 / 2 else if k = 3 then 1 else 0
    else if i % 6 = 0 then
      if k + 3 = i then ((3 * ((i / 6 : ℕ) : ℚ) - 1) / (3 * ((i / 6 : ℕ) : ℚ)))
      else if k + 2 = i then 2
      else 0
    else if i % 6 = 1 then
      if k + 2 = i then 1
      else if k + 1 = i then ((3 * ((i / 6 : ℕ) : ℚ)) / (3 * ((i / 6 : ℕ) : ℚ) + 1))
      else 0
    else if i % 6 = 2 then
      if k + 4 = i then 1
      else if k + 2 = i then ((3 * ((i / 6 : ℕ) : ℚ)) / (3 * ((i / 6 : ℕ) : ℚ) + 1))
      else if k + 1 = i then (3 * ((i / 6 : ℕ) : ℚ) + 2)
      else 0
    else if i % 6 = 3 then
      if k + 3 = i then ((3 * ((i / 6 : ℕ) : ℚ)) / (3 * ((i / 6 : ℕ) : ℚ) + 1))
      else if k + 2 = i then 1
      else if k + 1 = i then (-(1 : ℚ) / (3 * ((i / 6 : ℕ) : ℚ) + 2))
      else 0
    else if i % 6 = 4 then
      if k + 3 = i then (3 * ((i / 6 : ℕ) : ℚ) + 1)
      else if k + 2 = i then ((3 * ((i / 6 : ℕ) : ℚ) + 1) / (3 * ((i / 6 : ℕ) : ℚ) + 2))
      else if k + 1 = i then 1
      else 0
    else
      if k + 3 = i then (-(1 : ℚ) / (3 * ((i / 6 : ℕ) : ℚ) + 2))
      else if k + 2 = i then 1
      else 0

private def J17_5 : Matrix ℕ ℕ ℚ :=
  Matrix.of fun k l ↦
    if k = 0 ∧ l = 0 then 1
    else if k = 1 ∧ l = 1 then -1
    else if k = 2 ∧ l = 2 then 2
    else if k = 3 ∧ l = 3 then -3 / 2
    else if k < 4 ∨ l < 4 then 0
    else if k % 6 = 0 ∧ k = l then -(3 * ((k / 6 : ℕ) : ℚ) + 1) / (3 * ((k / 6 : ℕ) : ℚ))
    else if k % 6 = 1 ∧ k = l then -(1 : ℚ) / (3 * ((k / 6 : ℕ) : ℚ) + 1)
    else if k % 6 = 2 ∧ k = l then (3 * ((k / 6 : ℕ) : ℚ) + 2)
    else if k % 6 = 3 ∧ k = l then -(3 * ((k / 6 : ℕ) : ℚ) + 3) / (3 * ((k / 6 : ℕ) : ℚ) + 2)
    else if k % 6 = 4 ∧ l = k + 1 then -1
    else if k % 6 = 5 ∧ (k = l + 1 ∨ k = l) then -1
    else 0

private theorem U17_5_sub_eval {i d : ℕ} (hi : 6 ≤ i) :
    U17_5 i (i - d) =
      if d = 0 then 1
      else if i % 6 = 0 then
        if d = 2 then 2
        else if d = 3 then (3 * ((i / 6 : ℕ) : ℚ) - 1) / (3 * ((i / 6 : ℕ) : ℚ))
        else 0
      else if i % 6 = 1 then
        if d = 1 then (3 * ((i / 6 : ℕ) : ℚ)) / (3 * ((i / 6 : ℕ) : ℚ) + 1)
        else if d = 2 then 1 else 0
      else if i % 6 = 2 then
        if d = 1 then 3 * ((i / 6 : ℕ) : ℚ) + 2
        else if d = 2 then (3 * ((i / 6 : ℕ) : ℚ)) / (3 * ((i / 6 : ℕ) : ℚ) + 1)
        else if d = 4 then 1 else 0
      else if i % 6 = 3 then
        if d = 1 then -(1 : ℚ) / (3 * ((i / 6 : ℕ) : ℚ) + 2)
        else if d = 2 then 1
        else if d = 3 then (3 * ((i / 6 : ℕ) : ℚ)) / (3 * ((i / 6 : ℕ) : ℚ) + 1)
        else 0
      else if i % 6 = 4 then
        if d = 1 then 1
        else if d = 2 then (3 * ((i / 6 : ℕ) : ℚ) + 1) / (3 * ((i / 6 : ℕ) : ℚ) + 2)
        else if d = 3 then 3 * ((i / 6 : ℕ) : ℚ) + 1
        else 0
      else
        if d = 2 then 1
        else if d = 3 then -(1 : ℚ) / (3 * ((i / 6 : ℕ) : ℚ) + 2)
        else 0 := by
  dsimp [U17_5]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp only [show i ≠ i - d by omega, hd0, show ¬ i < 2 by omega, show i ≠ 2 by omega,
      show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, ↓reduceIte]
    have h1 : i - d + 1 = i ↔ d = 1 := by omega
    have h2 : i - d + 2 = i ↔ d = 2 := by omega
    have h3 : i - d + 3 = i ↔ d = 3 := by omega
    have h4 : i - d + 4 = i ↔ d = 4 := by omega
    simp only [h1, h2, h3, h4]
    by_cases hm0 : i % 6 = 0
    · simp only [hm0, ↓reduceIte]
      rcases eq_or_ne d 2 with rfl | hd2 <;> simp_all
    · simp only [hm0, ↓reduceIte]
      by_cases hm1 : i % 6 = 1
      · simp only [hm1, ↓reduceIte]
        rcases eq_or_ne d 1 with rfl | hd1 <;> simp_all
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : i % 6 = 2
        · simp only [hm2, ↓reduceIte]
          rcases eq_or_ne d 1 with rfl | hd1
          · simp
          · rcases eq_or_ne d 2 with rfl | hd2 <;> simp_all
        · simp only [hm2, ↓reduceIte]
          by_cases hm3 : i % 6 = 3
          · simp only [hm3, ↓reduceIte]
            rcases eq_or_ne d 1 with rfl | hd1
            · simp
            · rcases eq_or_ne d 2 with rfl | hd2 <;> simp_all
          · simp only [hm3, ↓reduceIte]
            by_cases hm4 : i % 6 = 4
            · simp only [hm4, ↓reduceIte]
              rcases eq_or_ne d 1 with rfl | hd1
              · simp
              · rcases eq_or_ne d 2 with rfl | hd2 <;> simp_all
            · simp only [hm4, ↓reduceIte]
              rcases eq_or_ne d 2 with rfl | hd2 <;> simp_all

private theorem J17_5_eval_of_ge {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    J17_5 a b =
      if a / 6 = b / 6 then
        if a % 6 = 0 ∧ b % 6 = 0 then -(3 * ((a / 6 : ℕ) : ℚ) + 1) / (3 * ((a / 6 : ℕ) : ℚ))
        else if a % 6 = 1 ∧ b % 6 = 1 then -(1 : ℚ) / (3 * ((a / 6 : ℕ) : ℚ) + 1)
        else if a % 6 = 2 ∧ b % 6 = 2 then 3 * ((a / 6 : ℕ) : ℚ) + 2
        else if a % 6 = 3 ∧ b % 6 = 3 then
          -(3 * ((a / 6 : ℕ) : ℚ) + 3) / (3 * ((a / 6 : ℕ) : ℚ) + 2)
        else if a % 6 = 4 ∧ b % 6 = 5 then -1
        else if a % 6 = 5 ∧ (b % 6 = 4 ∨ b % 6 = 5) then -1
        else 0
      else 0 := by
  dsimp [J17_5]
  simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega,
    show ¬ a < 4 by omega, show ¬ b < 4 by omega, false_and, or_self, ↓reduceIte]
  by_cases hdiv : a / 6 = b / 6
  · rw [ite_eq_left hdiv]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [ite_eq_right hdiv]
    split_ifs <;> first | rfl | (exfalso; omega)

private theorem M17_5_eq_ltCongr_small_a {i j : ℕ} (hi : i < 6) (hj : j ≤ i) :
    (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
      if d₁ ≤ i ∧ d₂ ≤ j then U17_5 i (i - d₁) * J17_5 (i - d₁) (j - d₂) * U17_5 j (j - d₂)
      else 0) = M17_5 i j := by
  interval_cases i <;> interval_cases j <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      U17_5, J17_5, M17_5, Matrix.of_apply]; norm_num)

private theorem M17_5_eq_ltCongr_row (i : ℕ) (hi6 : 6 ≤ i) (hi13 : i < 13) :
    ∀ j ≤ i,
      (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
        if d₁ ≤ i ∧ d₂ ≤ j then U17_5 i (i - d₁) * J17_5 (i - d₁) (j - d₂) * U17_5 j (j - d₂)
        else 0) = M17_5 i j := by
  have hrow : ∀ r ∈ ({6, 7, 8, 9, 10, 11, 12} : Finset ℕ), ∀ j ≤ r,
      (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
        if d₁ ≤ r ∧ d₂ ≤ j then U17_5 r (r - d₁) * J17_5 (r - d₁) (j - d₂) * U17_5 j (j - d₂)
        else 0) = M17_5 r j := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro j hj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add];
       interval_cases j <;> (dsimp only [U17_5, J17_5, M17_5, Matrix.of_apply]; norm_num))
  exact hrow i (by simp; omega)

private def m17_5Term (q : ℚ) (r d d₁ d₂ : ℕ) : ℚ :=
  let qv (s : ℕ) : ℚ := q - 2 + (((12 + r - s) / 6 : ℕ) : ℚ)
  (if d₁ = 0 then 1
   else if r = 0 then
     if d₁ = 2 then 2
     else if d₁ = 3 then (3 * q - 1) / (3 * q)
     else 0
   else if r = 1 then
     if d₁ = 1 then (3 * q) / (3 * q + 1)
     else if d₁ = 2 then 1 else 0
   else if r = 2 then
     if d₁ = 1 then 3 * q + 2
     else if d₁ = 2 then (3 * q) / (3 * q + 1)
     else if d₁ = 4 then 1 else 0
   else if r = 3 then
     if d₁ = 1 then -(1 : ℚ) / (3 * q + 2)
     else if d₁ = 2 then 1
     else if d₁ = 3 then (3 * q) / (3 * q + 1)
     else 0
   else if r = 4 then
     if d₁ = 1 then 1
     else if d₁ = 2 then (3 * q + 1) / (3 * q + 2)
     else if d₁ = 3 then 3 * q + 1
     else 0
   else
     if d₁ = 2 then 1
     else if d₁ = 3 then -(1 : ℚ) / (3 * q + 2)
     else 0) *
  (if (12 + r - d₁) / 6 = (12 + r - (d + d₂)) / 6 then
     if (12 + r - d₁) % 6 = 0 ∧ (12 + r - (d + d₂)) % 6 = 0 then
       -(3 * qv d₁ + 1) / (3 * qv d₁)
     else if (12 + r - d₁) % 6 = 1 ∧ (12 + r - (d + d₂)) % 6 = 1 then
       -(1 : ℚ) / (3 * qv d₁ + 1)
     else if (12 + r - d₁) % 6 = 2 ∧ (12 + r - (d + d₂)) % 6 = 2 then
       3 * qv d₁ + 2
     else if (12 + r - d₁) % 6 = 3 ∧ (12 + r - (d + d₂)) % 6 = 3 then
       -(3 * qv d₁ + 3) / (3 * qv d₁ + 2)
     else if (12 + r - d₁) % 6 = 4 ∧ (12 + r - (d + d₂)) % 6 = 5 then -1
     else if (12 + r - d₁) % 6 = 5 ∧
         ((12 + r - (d + d₂)) % 6 = 4 ∨ (12 + r - (d + d₂)) % 6 = 5) then -1
     else 0
   else 0) *
  (if d₂ = 0 then 1
   else if (12 + r - d) % 6 = 0 then
     if d₂ = 2 then 2
     else if d₂ = 3 then (3 * qv d - 1) / (3 * qv d)
     else 0
   else if (12 + r - d) % 6 = 1 then
     if d₂ = 1 then (3 * qv d) / (3 * qv d + 1)
     else if d₂ = 2 then 1 else 0
   else if (12 + r - d) % 6 = 2 then
     if d₂ = 1 then 3 * qv d + 2
     else if d₂ = 2 then (3 * qv d) / (3 * qv d + 1)
     else if d₂ = 4 then 1 else 0
   else if (12 + r - d) % 6 = 3 then
     if d₂ = 1 then -(1 : ℚ) / (3 * qv d + 2)
     else if d₂ = 2 then 1
     else if d₂ = 3 then (3 * qv d) / (3 * qv d + 1)
     else 0
   else if (12 + r - d) % 6 = 4 then
     if d₂ = 1 then 1
     else if d₂ = 2 then (3 * qv d + 1) / (3 * qv d + 2)
     else if d₂ = 3 then 3 * qv d + 1
     else 0
   else
     if d₂ = 2 then 1
     else if d₂ = 3 then -(1 : ℚ) / (3 * qv d + 2)
     else 0)

private theorem m17_5_denoms {q : ℚ} (hq : 2 ≤ q) :
    3 * q ≠ 0 ∧ 3 * q + 1 ≠ 0 ∧ 3 * q + 2 ≠ 0 ∧
      3 * (q - 2 + 1) ≠ 0 ∧ 3 * (q - 2 + 1) + 1 ≠ 0 ∧ 3 * (q - 2 + 1) + 2 ≠ 0 ∧
      3 * (q - 2 + 2) ≠ 0 ∧ 3 * (q - 2 + 2) + 1 ≠ 0 ∧ 3 * (q - 2 + 2) + 2 ≠ 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
   by linarith, by linarith, by linarith⟩

private theorem m17_5Term_sum_a {q : ℚ} (hq : 2 ≤ q) {r d : ℕ} (hr : r < 2) (hd : d < 6) :
    (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1), m17_5Term q r d d₁ d₂) =
      if d = 0 then -2 else if d = 1 then -3 else if d = 2 ∨ d = 3 then -1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := m17_5_denoms hq
  interval_cases r <;> interval_cases d <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add];
     dsimp only [m17_5Term];
     first | (norm_num; done) | (norm_num; field_simp; ring))

private theorem m17_5Term_sum_b {q : ℚ} (hq : 2 ≤ q) {r d : ℕ} (hr2 : 2 ≤ r) (hr4 : r < 4)
    (hd : d < 6) :
    (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1), m17_5Term q r d d₁ d₂) =
      if d = 0 then -2 else if d = 1 then -3 else if d = 2 ∨ d = 3 then -1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := m17_5_denoms hq
  interval_cases r <;> interval_cases d <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add];
     dsimp only [m17_5Term];
     first | (norm_num; done) | (norm_num; field_simp; ring))

private theorem m17_5Term_sum_c {q : ℚ} (hq : 2 ≤ q) {r d : ℕ} (hr4 : 4 ≤ r) (hr6 : r < 6)
    (hd : d < 6) :
    (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1), m17_5Term q r d d₁ d₂) =
      if d = 0 then -2 else if d = 1 then -3 else if d = 2 ∨ d = 3 then -1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := m17_5_denoms hq
  interval_cases r <;> interval_cases d <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add];
     dsimp only [m17_5Term];
     first | (norm_num; done) | (norm_num; field_simp; done) | (norm_num; field_simp; ring))

private theorem M17_5_eq_ltCongr : ltCongr U17_5 J17_5 = M17_5 := by
  have hU : ∀ i k, 4 < i - k → U17_5 i k = 0 := by
    intro i k hik
    rcases Nat.lt_or_ge i 6 with hi6 | hi6
    · have hi5 : i = 5 := by omega
      have hk0 : k = 0 := by omega
      subst hi5 hk0; simp [U17_5]
    · rw [show k = i - (i - k) by omega, U17_5_sub_eval hi6]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hJ_lt4 : ∀ a b, a < 4 → 4 ≤ b → J17_5 a b = 0 := by
    intro a b ha hb
    dsimp [J17_5]
    simp [show ¬ (a = 0 ∧ b = 0) by omega, show ¬ (a = 1 ∧ b = 1) by omega,
      show ¬ (a = 2 ∧ b = 2) by omega, show ¬ (a = 3 ∧ b = 3) by omega, ha]
  have hJ_gt4 : ∀ a b, 4 ≤ a → b < 4 → J17_5 a b = 0 := by
    intro a b ha hb
    dsimp [J17_5]
    simp [show ¬ (a = 0 ∧ b = 0) by omega, show ¬ (a = 1 ∧ b = 1) by omega,
      show ¬ (a = 2 ∧ b = 2) by omega, show ¬ (a = 3 ∧ b = 3) by omega, hb]
  have hJsym : ∀ k l, J17_5 k l = J17_5 l k := by
    intro k l
    by_cases hk4 : k < 4
    · by_cases hl4 : l < 4
      · interval_cases k <;> interval_cases l <;> simp [J17_5]
      · rw [hJ_lt4 k l hk4 (by omega), hJ_gt4 l k (by omega) hk4]
    · by_cases hl4 : l < 4
      · rw [hJ_gt4 k l (by omega) hl4, hJ_lt4 l k hl4 (by omega)]
      · rw [J17_5_eval_of_ge (by omega) (by omega), J17_5_eval_of_ge (by omega) (by omega)]
        by_cases hq : k / 6 = l / 6
        · rw [ite_eq_left hq, ite_eq_left hq.symm, hq]
          have hk6 : k % 6 < 6 := Nat.mod_lt k (by omega)
          have hl6 : l % 6 < 6 := Nat.mod_lt l (by omega)
          interval_cases (k % 6) <;> interval_cases (l % 6) <;> simp
        · rw [ite_eq_right hq, ite_eq_right (Ne.symm hq)]
  suffices hle : ∀ i j, j ≤ i → ltCongr U17_5 J17_5 i j = M17_5 i j by
    ext i j
    rcases le_or_gt j i with h | h
    · exact hle i j h
    · rw [ltCongr_symm hJsym i j, hle j i h.le, M17_5_symm i j]
  intro i j hji
  rw [ltCongr_apply_of_bandwidth 4 hU i j]
  by_cases hi13 : i < 13
  · by_cases hi6 : i < 6
    · exact M17_5_eq_ltCongr_small_a hi6 hji
    · exact M17_5_eq_ltCongr_row i (by omega) hi13 j hji
  · by_cases hij6 : 6 ≤ i - j
    · have h0 : ∀ d₁ ∈ Finset.range 5, ∀ d₂ ∈ Finset.range 5,
          (if d₁ ≤ i ∧ d₂ ≤ j then U17_5 i (i - d₁) * J17_5 (i - d₁) (j - d₂) * U17_5 j (j - d₂)
          else 0) = 0 := by
        intro d₁ hd₁ d₂ hd₂
        rw [Finset.mem_range] at hd₁ hd₂
        split_ifs with h
        · have hJ0 : J17_5 (i - d₁) (j - d₂) = 0 := by
            rcases Nat.lt_or_ge (j - d₂) 4 with hj4 | hj4
            · exact hJ_gt4 _ _ (by omega) hj4
            · rw [J17_5_eval_of_ge (by omega) hj4]
              split_ifs <;> first | rfl | (exfalso; omega)
          rw [hJ0, mul_zero, zero_mul]
        · rfl
      have hM0 : M17_5 i j = 0 := by
        dsimp [M17_5]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [hM0]
      exact Finset.sum_eq_zero fun d₁ hd₁ ↦ Finset.sum_eq_zero fun d₂ hd₂ ↦ h0 d₁ hd₁ d₂ hd₂
    · let q := i / 6
      let r := i % 6
      let d := i - j
      have hq_def : i / 6 = q := rfl
      have hr_def : i % 6 = r := rfl
      have hd_def : i - j = d := rfl
      have hr6 : r < 6 := Nat.mod_lt i (by omega)
      have hq2 : 2 ≤ q := by omega
      have hq_ge : (2 : ℚ) ≤ q := by exact_mod_cast hq2
      have hd6 : d < 6 := by omega
      have hMval : M17_5 i j =
          if d = 0 then -2 else if d = 1 then -3 else if d = 2 ∨ d = 3 then -1 else 0 := by
        have hij : i = j + d := by omega
        dsimp [M17_5]
        simp only [show i ≠ 0 by omega, show j ≠ 0 by omega, show i ≠ 1 by omega,
          show j ≠ 1 by omega, false_and, or_self, ↓reduceIte]
        rw [hij]
        interval_cases d
        · simp
        · simp
        · simp [add_assoc]
        · simp [add_assoc]
        · simp [add_assoc]
        · simp [add_assoc]
      rw [hMval]
      have heval : ∀ d₁ d₂, d₁ ≤ 4 → d₂ ≤ 4 →
          (if d₁ ≤ i ∧ d₂ ≤ j then U17_5 i (i - d₁) * J17_5 (i - d₁) (j - d₂) * U17_5 j (j - d₂)
          else 0) = m17_5Term (q : ℚ) r d d₁ d₂ := by
        intro d₁ d₂ hd₁ hd₂
        dsimp only [m17_5Term]
        rw [ite_eq_left (by omega), U17_5_sub_eval (by omega), U17_5_sub_eval (by omega),
          J17_5_eval_of_ge (by omega) (by omega)]
        have hid₁ : i - d₁ = 6 * q + r - d₁ := by omega
        have hj_eq : j = 6 * q + r - d := by omega
        have hjd₂ : j - d₂ = 6 * q + r - (d + d₂) := by omega
        have hmod : ∀ s ≤ 12, (6 * q + r - s) % 6 = (12 + r - s) % 6 := fun _ _ ↦ by omega
        have hdiv_eq : ((i - d₁) / 6 = (j - d₂) / 6) ↔
            ((12 + r - d₁) / 6 = (12 + r - (d + d₂)) / 6) := by omega
        have hdiv_cast : ∀ s ≤ 12,
            (((6 * q + r - s) / 6 : ℕ) : ℚ) =
              (q : ℚ) - 2 + (((12 + r - s) / 6 : ℕ) : ℚ) := by
          intro s hs
          rw [show (6 * q + r - s) / 6 = q - 2 + (12 + r - s) / 6 by omega,
            Nat.cast_add, Nat.cast_sub hq2]
          norm_num
        simp only [hdiv_eq]
        rw [hr_def, hq_def, hid₁, hjd₂, hj_eq,
          hmod d₁ (by omega), hmod (d + d₂) (by omega), hmod d (by omega),
          hdiv_cast d₁ (by omega), hdiv_cast d (by omega)]
      have hsum :
          (∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
            if d₁ ≤ i ∧ d₂ ≤ j then U17_5 i (i - d₁) * J17_5 (i - d₁) (j - d₂) * U17_5 j (j - d₂)
            else 0) =
          ∑ d₁ ∈ Finset.range (4 + 1), ∑ d₂ ∈ Finset.range (4 + 1),
            m17_5Term (q : ℚ) r d d₁ d₂ :=
        Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦
          heval d₁ d₂ (by rw [Finset.mem_range] at hd₁; omega)
            (by rw [Finset.mem_range] at hd₂; omega)
      rw [hsum]
      by_cases hr2 : r < 2
      · exact m17_5Term_sum_a hq_ge hr2 hd6
      · by_cases hr4 : r < 4
        · exact m17_5Term_sum_b hq_ge (by omega) hr4 hd6
        · exact m17_5Term_sum_c hq_ge (by omega) hr6 hd6

private theorem det_J17_5_leadPrincipal (n : ℕ) :
    (J17_5.leadPrincipal n).det =
      match n % 6 with
      | 0 => 3 * ((n / 6 : ℕ) : ℚ) + 1
      | 1 => -1
      | 2 => -(3 * ((n / 6 : ℕ) : ℚ) + 2)
      | 3 => 3 * ((n / 6 : ℕ) : ℚ) + 3
      | 4 => 0
      | _ => -(3 * ((n / 6 : ℕ) : ℚ) + 3) := by
  let S : ℕ → ℚ := fun m ↦
    match m % 6 with
    | 0 => 3 * ((m / 6 : ℕ) : ℚ) + 1
    | 1 => -1
    | 2 => -(3 * ((m / 6 : ℕ) : ℚ) + 2)
    | 3 => 3 * ((m / 6 : ℕ) : ℚ) + 3
    | 4 => 0
    | _ => -(3 * ((m / 6 : ℕ) : ℚ) + 3)
  change (J17_5.leadPrincipal n).det = S n
  have hprefix : ∀ (m b : ℕ) (p : Fin (m + 1) → Prop) [DecidablePred p],
      (∀ i : Fin (m + 1), p i ↔ i.1 < b + 1) → b ≤ m →
      (Matrix.toSquareBlockProp (J17_5.leadPrincipal m) p).det =
        (J17_5.leadPrincipal b).det := by
    intro m b p _ hp hbm
    let e : {i : Fin (m + 1) // p i} ≃ Fin (b + 1) :=
      { toFun := fun i ↦ ⟨i.1.1, (hp i.1).mp i.2⟩
        invFun := fun j ↦ ⟨⟨j.1, by omega⟩, (hp ⟨j.1, by omega⟩).mpr j.2⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    rw [← Matrix.det_reindex_self e]; congr 1
  have hsplit1 : ∀ (m b : ℕ), b + 1 = m →
      (∀ i j, i < m → j = m → J17_5 i j = 0) →
      (J17_5.leadPrincipal m).det = (J17_5.leadPrincipal b).det * J17_5 m m := by
    intro m b hbm hdec
    have hs : (J17_5.leadPrincipal m).det =
        (Matrix.toSquareBlockProp (J17_5.leadPrincipal m) fun i : Fin (m + 1) ↦ i.1 < m).det *
          (Matrix.toSquareBlockProp (J17_5.leadPrincipal m)
            fun i : Fin (m + 1) ↦ ¬ i.1 < m).det := by
      refine Matrix.twoBlockTriangular_det' _ (fun i : Fin (m + 1) ↦ i.1 < m) ?_
      intro i hi j hj
      rw [Matrix.leadPrincipal_apply]
      exact hdec i.1 j.1 hi (by omega)
    have ht := hprefix m b (fun i : Fin (m + 1) ↦ i.1 < m)
      (fun i ↦ by rw [hbm]) (by omega)
    have hb : (Matrix.toSquareBlockProp (J17_5.leadPrincipal m)
        fun i : Fin (m + 1) ↦ ¬ i.1 < m).det = J17_5 m m := by
      let e : {i : Fin (m + 1) // ¬ i.1 < m} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨⟨m, by omega⟩, by dsimp; omega⟩
          left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
          right_inv := fun x ↦ (Fin.eq_zero x).symm }
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]; rfl
    rw [hs, ht, hb]
  have hJ_upper : ∀ i j, i < j → (j < 5 ∨ j % 6 ≠ 5) → J17_5 i j = 0 := by
    intro i j hij hj5
    dsimp [J17_5]
    simp only [show ¬ (i = 0 ∧ j = 0) by omega, show ¬ (i = 1 ∧ j = 1) by omega,
      show ¬ (i = 2 ∧ j = 2) by omega, show ¬ (i = 3 ∧ j = 3) by omega,
      show i ≠ j by omega, and_false, ↓reduceIte]
    rcases Nat.lt_or_ge i 4 with hi4 | hi4
    · simp [hi4]
    · simp [show ¬ (i < 4 ∨ j < 4) by omega, show ¬ (i % 6 = 4 ∧ j = i + 1) by omega]
      omega
  have hJ_block4 : ∀ q i j, i < 6 * q + 4 → 6 * q + 4 ≤ j → J17_5 i j = 0 := by
    intro q i j hi hj
    dsimp [J17_5]
    simp only [show ¬ (i = 0 ∧ j = 0) by omega, show ¬ (i = 1 ∧ j = 1) by omega,
      show ¬ (i = 2 ∧ j = 2) by omega, show ¬ (i = 3 ∧ j = 3) by omega,
      show i ≠ j by omega, and_false, ↓reduceIte]
    rcases Nat.lt_or_ge i 4 with hi4 | hi4
    · simp [hi4]
    · simp [show ¬ (i < 4 ∨ j < 4) by omega, show ¬ (i % 6 = 4 ∧ j = i + 1) by omega]
      omega
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases Nat.lt_or_ge n 6 with hn6 | hn6
  · interval_cases n
    · simp [J17_5, S]
    · simp only [S]; rw [Matrix.det_fin_two]; simp [J17_5]
    · have h2 : (J17_5.leadPrincipal 2).det = -2 := by
        rw [Matrix.det_fin_three]; simp [J17_5]
      simpa [S] using h2
    · rw [hsplit1 3 2 rfl (fun i j hi hj ↦ hJ_upper i j (by omega) (by omega)), ih 2 (by omega)]
      simp [J17_5, S]; norm_num
    · rw [hsplit1 4 3 rfl (fun i j hi hj ↦ hJ_upper i j (by omega) (by omega))]
      simp [J17_5, S]
    · have hs : (J17_5.leadPrincipal 5).det =
          (Matrix.toSquareBlockProp (J17_5.leadPrincipal 5) fun i : Fin 6 ↦ i.1 < 4).det *
            (Matrix.toSquareBlockProp (J17_5.leadPrincipal 5) fun i : Fin 6 ↦ ¬ i.1 < 4).det := by
        refine Matrix.twoBlockTriangular_det' _ (fun i : Fin 6 ↦ i.1 < 4) ?_
        intro i hi j hj
        rw [Matrix.leadPrincipal_apply]
        exact hJ_block4 0 i.1 j.1 hi (by omega)
      have ht := hprefix 5 3 (fun i : Fin 6 ↦ i.1 < 4) (fun _ ↦ Iff.rfl) (by omega)
      have hb : (Matrix.toSquareBlockProp (J17_5.leadPrincipal 5)
          fun i : Fin 6 ↦ ¬ i.1 < 4).det =
          J17_5 4 4 * J17_5 5 5 - J17_5 4 5 * J17_5 5 4 := by
        let e : {i : Fin 6 // ¬ i.1 < 4} ≃ Fin 2 :=
          { toFun := fun i ↦ ⟨i.1.1 - 4, by omega⟩
            invFun := fun x ↦ ⟨⟨4 + x.1, by omega⟩, by dsimp; omega⟩
            left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
            right_inv := fun x ↦ by ext; simp }
        rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]; rfl
      rw [hs, ht, hb, ih 3 (by omega)]
      simp [J17_5, S]
  · let q := n / 6
    let r := n % 6
    have hnr : n = 6 * q + r := (Nat.div_add_mod n 6).symm
    have hr6 : r < 6 := Nat.mod_lt n (by omega)
    have hq1 : 1 ≤ q := by omega
    have hq_ge : (1 : ℚ) ≤ q := by exact_mod_cast hq1
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqm1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    interval_cases r
    · have hne : n = 6 * q := by omega
      rw [hsplit1 n (6 * q - 1) (by omega) (fun i j hi hj ↦ hJ_upper i j (by omega) (by omega)),
        ih (6 * q - 1) (by omega)]
      have hSp : S (6 * q - 1) = -(3 * (q : ℚ)) := by
        dsimp [S]
        rw [show (6 * q - 1) % 6 = 5 by omega, show (6 * q - 1) / 6 = q - 1 by omega]
        change -(3 * (((q - 1 : ℕ) : ℚ)) + 3) = -(3 * (q : ℚ))
        rw [hqm1]; ring
      have hJ : J17_5 n n = -(3 * (q : ℚ) + 1) / (3 * (q : ℚ)) := by
        rw [hne, J17_5_eval_of_ge (by omega) (by omega)]
        simp [show (6 * q) / 6 = q by omega, show (6 * q) % 6 = 0 by omega]
      have hSn : S n = 3 * (q : ℚ) + 1 := by
        dsimp [S]; rw [hne, show (6 * q) % 6 = 0 by omega, show (6 * q) / 6 = q by omega]; rfl
      rw [hSp, hJ, hSn]
      have : 3 * (q : ℚ) ≠ 0 := by linarith
      field_simp
    · have hne : n = 6 * q + 1 := by omega
      rw [hsplit1 n (6 * q) (by omega) (fun i j hi hj ↦ hJ_upper i j (by omega) (by omega)),
        ih (6 * q) (by omega)]
      have hSp : S (6 * q) = 3 * (q : ℚ) + 1 := by
        dsimp [S]; rw [show (6 * q) % 6 = 0 by omega, show (6 * q) / 6 = q by omega]; rfl
      have hJ : J17_5 n n = -1 / (3 * (q : ℚ) + 1) := by
        rw [hne, J17_5_eval_of_ge (by omega) (by omega)]
        simp [show (6 * q + 1) / 6 = q by omega, show (6 * q + 1) % 6 = 1 by omega]
      have hSn : S n = -1 := by
        dsimp [S]; rw [hne, show (6 * q + 1) % 6 = 1 by omega]; rfl
      rw [hSp, hJ, hSn]
      have : 3 * (q : ℚ) + 1 ≠ 0 := by linarith
      field_simp
    · have hne : n = 6 * q + 2 := by omega
      rw [hsplit1 n (6 * q + 1) (by omega) (fun i j hi hj ↦ hJ_upper i j (by omega) (by omega)),
        ih (6 * q + 1) (by omega)]
      have hSp : S (6 * q + 1) = -1 := by
        dsimp [S]; rw [show (6 * q + 1) % 6 = 1 by omega]; rfl
      have hJ : J17_5 n n = 3 * (q : ℚ) + 2 := by
        rw [hne, J17_5_eval_of_ge (by omega) (by omega)]
        simp [show (6 * q + 2) / 6 = q by omega, show (6 * q + 2) % 6 = 2 by omega]
      have hSn : S n = -(3 * (q : ℚ) + 2) := by
        dsimp [S]; rw [hne, show (6 * q + 2) % 6 = 2 by omega, show (6 * q + 2) / 6 = q by omega]
        rfl
      rw [hSp, hJ, hSn]; ring
    · have hne : n = 6 * q + 3 := by omega
      rw [hsplit1 n (6 * q + 2) (by omega) (fun i j hi hj ↦ hJ_upper i j (by omega) (by omega)),
        ih (6 * q + 2) (by omega)]
      have hSp : S (6 * q + 2) = -(3 * (q : ℚ) + 2) := by
        dsimp [S]; rw [show (6 * q + 2) % 6 = 2 by omega, show (6 * q + 2) / 6 = q by omega]; rfl
      have hJ : J17_5 n n = -(3 * (q : ℚ) + 3) / (3 * (q : ℚ) + 2) := by
        rw [hne, J17_5_eval_of_ge (by omega) (by omega)]
        simp [show (6 * q + 3) / 6 = q by omega, show (6 * q + 3) % 6 = 3 by omega]
      have hSn : S n = 3 * (q : ℚ) + 3 := by
        dsimp [S]; rw [hne, show (6 * q + 3) % 6 = 3 by omega, show (6 * q + 3) / 6 = q by omega]
        rfl
      rw [hSp, hJ, hSn]
      have : 3 * (q : ℚ) + 2 ≠ 0 := by linarith
      field_simp
    · have hne : n = 6 * q + 4 := by omega
      rw [hsplit1 n (6 * q + 3) (by omega) (fun i j hi hj ↦ hJ_upper i j (by omega) (by omega))]
      have hJ : J17_5 n n = 0 := by
        rw [hne, J17_5_eval_of_ge (by omega) (by omega)]
        simp [show (6 * q + 4) % 6 = 4 by omega]
      have hSn : S n = 0 := by
        dsimp [S]; rw [hne, show (6 * q + 4) % 6 = 4 by omega]; rfl
      rw [hJ, mul_zero, hSn]
    · have hne : n = 6 * q + 5 := by omega
      have hs : (J17_5.leadPrincipal n).det =
          (Matrix.toSquareBlockProp (J17_5.leadPrincipal n)
            fun i : Fin (n + 1) ↦ i.1 < 6 * q + 4).det *
          (Matrix.toSquareBlockProp (J17_5.leadPrincipal n)
            fun i : Fin (n + 1) ↦ ¬ i.1 < 6 * q + 4).det := by
        refine Matrix.twoBlockTriangular_det' _ (fun i : Fin (n + 1) ↦ i.1 < 6 * q + 4) ?_
        intro i hi j hj
        rw [Matrix.leadPrincipal_apply]
        exact hJ_block4 q i.1 j.1 hi (by omega)
      have ht := hprefix n (6 * q + 3) (fun i : Fin (n + 1) ↦ i.1 < 6 * q + 4)
        (fun _ ↦ Iff.rfl) (by omega)
      have hb : (Matrix.toSquareBlockProp (J17_5.leadPrincipal n)
          fun i : Fin (n + 1) ↦ ¬ i.1 < 6 * q + 4).det =
          J17_5 (6 * q + 4) (6 * q + 4) * J17_5 (6 * q + 5) (6 * q + 5) -
            J17_5 (6 * q + 4) (6 * q + 5) * J17_5 (6 * q + 5) (6 * q + 4) := by
        let e : {i : Fin (n + 1) // ¬ i.1 < 6 * q + 4} ≃ Fin 2 :=
          { toFun := fun i ↦ ⟨i.1.1 - (6 * q + 4), by omega⟩
            invFun := fun x ↦ ⟨⟨6 * q + 4 + x.1, by omega⟩, by dsimp; omega⟩
            left_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; omega
            right_inv := fun x ↦ by ext; simp }
        rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]; rfl
      have hih := ih (6 * q + 3) (by omega)
      have hSp : S (6 * q + 3) = 3 * (q : ℚ) + 3 := by
        dsimp [S]; rw [show (6 * q + 3) % 6 = 3 by omega, show (6 * q + 3) / 6 = q by omega]; rfl
      have h44 : J17_5 (6 * q + 4) (6 * q + 4) = 0 := by
        rw [J17_5_eval_of_ge (by omega) (by omega)]; simp [show (6 * q + 4) % 6 = 4 by omega]
      have h55 : J17_5 (6 * q + 5) (6 * q + 5) = -1 := by
        rw [J17_5_eval_of_ge (by omega) (by omega)]; simp [show (6 * q + 5) % 6 = 5 by omega]
      have h45 : J17_5 (6 * q + 4) (6 * q + 5) = -1 := by
        rw [J17_5_eval_of_ge (by omega) (by omega)]
        simp [show (6 * q + 4) / 6 = q by omega, show (6 * q + 5) / 6 = q by omega,
          show (6 * q + 4) % 6 = 4 by omega, show (6 * q + 5) % 6 = 5 by omega]
      have h54 : J17_5 (6 * q + 5) (6 * q + 4) = -1 := by
        rw [J17_5_eval_of_ge (by omega) (by omega)]
        simp [show (6 * q + 4) / 6 = q by omega, show (6 * q + 5) / 6 = q by omega,
          show (6 * q + 4) % 6 = 4 by omega, show (6 * q + 5) % 6 = 5 by omega]
      have hSn : S n = -(3 * (q : ℚ) + 3) := by
        dsimp [S]; rw [hne, show (6 * q + 5) % 6 = 5 by omega, show (6 * q + 5) / 6 = q by omega]
        rfl
      rw [hs, ht, hb, hih, hSp, h44, h55, h45, h54, hSn]
      ring

/-- **Period-`6` Hankel transform of `ex17GSeq`**:
the Hankel transform of `ex17GSeq` (`1, -1, 0, -1, 1, -3, 4, -10, 15, -35, 56, ...`) is the
period-`6` quasi-polynomial sequence whose values modulo `6` are `3q + 1, -1, -(3q + 2), 3q + 3,
0, -(3q + 3)` for `q = n / 6`, beginning `1, -1, -2, 3, 0, -3, 4, -1, -5, 6, 0, -6, 7, -1`. -/
theorem hankelTransform_ex17GSeq (n : ℕ) :
    hankelTransform ex17GSeq n =
      match n % 6 with
      | 0 => 3 * ((n / 6 : ℕ) : ℤ) + 1
      | 1 => -1
      | 2 => -(3 * ((n / 6 : ℕ) : ℤ) + 2)
      | 3 => 3 * ((n / 6 : ℕ) : ℤ) + 3
      | 4 => 0
      | _ => -(3 * ((n / 6 : ℕ) : ℤ) + 3) := by
  apply Int.cast_injective (α := ℚ)
  have hmap := map_hankelTransform (Int.castRingHom ℚ) ex17GSeq n
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  have hE₀ : ex17RiordanProd.IsNormalized := by
    rw [Combinatorics.RiordanArray.isNormalized_iff]
    change PowerSeries.constantCoeff ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) : ℚ⟦X⟧) = 1
    simp
  have hE₁ : PowerSeries.coeff 1 ex17RiordanProd.f = 1 := by
    change PowerSeries.coeff 1
      (PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) 1) = 1
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  rw [hankelTransform_eq_det_riordanHankelCongr ex17RiordanProd hE₀ hE₁, M17_5_eq_congr,
    ← M17_5_eq_ltCongr, det_leadPrincipal_ltCongr _ _ n, det_J17_5_leadPrincipal n]
  · rcases Nat.mod_lt n (by omega : 0 < 6) with hn6
    interval_cases hmod : n % 6 <;> push_cast <;> rfl
  · intro i k hik
    rcases Nat.lt_or_ge i 6 with hi6 | hi6
    · interval_cases i <;>
        (dsimp [U17_5]; split_ifs <;> first | rfl | (exfalso; omega))
    · dsimp [U17_5]
      simp only [show i ≠ k by omega, show ¬ i < 2 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega,
        show ¬ k + 4 = i by omega, show ¬ k + 3 = i by omega,
        show ¬ k + 2 = i by omega, show ¬ k + 1 = i by omega, ↓reduceIte]
      split_ifs <;> rfl
  · intro i
    dsimp [U17_5]
    simp

/-- First `16` terms of `hankelTransform ex17GSeq`:
`[1, -1, -2, 3, 0, -3, 4, -1, -5, 6, 0, -6, 7, -1, -8, 9]`. -/
theorem hankelTransform_ex17GSeq_initial_coeffs :
    List.map (hankelTransform ex17GSeq) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] =
      [1, -1, -2, 3, 0, -3, 4, -1, -5, 6, 0, -6, 7, -1, -8, 9] := by
  simp only [List.map, hankelTransform_ex17GSeq]
  decide

/-- **Generating Function of `hankelTransform ex17GSeq` (cleared-denominator form)**:
`((1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2) * ∑ n, hankelTransform ex17GSeq n * Xⁿ = 1 - X ^ 2`
over any commutative ring `R`. -/
theorem hankelTransform_ex17GSeq_gf (R : Type*) [CommRing R] :
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 *
        PowerSeries.mk (fun n ↦ ((hankelTransform ex17GSeq n : ℤ) : R)) =
      1 - PowerSeries.X ^ 2 := by
  have hZ :
      (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 *
          PowerSeries.mk (fun n ↦ hankelTransform ex17GSeq n) =
        1 - PowerSeries.X ^ 2 := by
    have hden :
        (1 - (PowerSeries.X : ℤ⟦X⟧) + PowerSeries.X ^ 2) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 =
          1 + PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
            PowerSeries.C 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6 := by
      simp [map_ofNat]
      ring
    let D : ℤ⟦X⟧ := (1 - PowerSeries.X + PowerSeries.X ^ 2) *
      (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2
    let H : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ hankelTransform ex17GSeq n
    ext n
    change PowerSeries.coeff n (D * H) = PowerSeries.coeff n (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧)
    let a : ℕ → ℤ := fun m ↦ hankelTransform ex17GSeq m
    have ha : ∀ m : ℕ, PowerSeries.coeff m H = a m := fun m ↦ PowerSeries.coeff_mk m _
    have hc2 : ∀ (φ : ℤ⟦X⟧) (m : ℕ),
        PowerSeries.coeff m (PowerSeries.C 2 * φ) = 2 * PowerSeries.coeff m φ :=
      fun φ m ↦ PowerSeries.coeff_C_mul m φ 2
    have hD_apply : ∀ m : ℕ,
        PowerSeries.coeff (m + 6) (D * H) =
          a (m + 6) + a (m + 5) + 2 * a (m + 4) + a (m + 3) +
            2 * a (m + 2) + a (m + 1) + a m := by
      intro m
      rw [show D = 1 + PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
          PowerSeries.C 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6 from hden]
      simp only [add_mul, one_mul, map_add, mul_assoc, hc2, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_X_pow_mul', ha]
      simp [show 2 ≤ m + 6 by omega, show 3 ≤ m + 6 by omega, show 4 ≤ m + 6 by omega,
        show 5 ≤ m + 6 by omega, show 6 ≤ m + 6 by omega, show m + 6 - 2 = m + 4 by omega,
        show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
        show m + 6 - 5 = m + 1 by omega]
    rcases Nat.lt_or_ge n 6 with hn6 | hn6
    · interval_cases n
      all_goals
        rw [show D = 1 + PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
            PowerSeries.C 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6 from hden]
        simp only [add_mul, one_mul, map_add, map_sub, mul_assoc, hc2,
          PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_X_pow_mul', ha, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        simp [a, hankelTransform_ex17GSeq]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [hD_apply m, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      let q := m / 6
      let r := m % 6
      have hmq : m = 6 * q + r := (Nat.div_add_mod m 6).symm
      have hr6 : r < 6 := Nat.mod_lt m (by omega)
      have ha_eval : ∀ t : ℕ, a t =
          match t % 6 with
          | 0 => 3 * ((t / 6 : ℕ) : ℤ) + 1
          | 1 => -1
          | 2 => -(3 * ((t / 6 : ℕ) : ℤ) + 2)
          | 3 => 3 * ((t / 6 : ℕ) : ℤ) + 3
          | 4 => 0
          | _ => -(3 * ((t / 6 : ℕ) : ℤ) + 3) := fun t ↦ hankelTransform_ex17GSeq t
      interval_cases r
      · have hm_eq : m = 6 * q := by omega
        rw [hm_eq]; simp only [ha_eval]
        simp [show (6 * q + 6) % 6 = 0 by omega, show (6 * q + 6) / 6 = q + 1 by omega,
          show (6 * q + 5) % 6 = 5 by omega, show (6 * q + 5) / 6 = q by omega,
          show (6 * q + 4) % 6 = 4 by omega,
          show (6 * q + 3) % 6 = 3 by omega, show (6 * q + 3) / 6 = q by omega,
          show (6 * q + 2) % 6 = 2 by omega, show (6 * q + 2) / 6 = q by omega,
          show (6 * q + 1) % 6 = 1 by omega,
          show (6 * q) % 6 = 0 by omega, show (6 * q) / 6 = q by omega]
        ring
      · have hm_eq : m = 6 * q + 1 := by omega
        rw [hm_eq]; simp only [ha_eval]
        simp [show (6 * q + 1 + 6) % 6 = 1 by omega,
          show (6 * q + 1 + 5) % 6 = 0 by omega, show (6 * q + 1 + 5) / 6 = q + 1 by omega,
          show (6 * q + 1 + 4) % 6 = 5 by omega, show (6 * q + 1 + 4) / 6 = q by omega,
          show (6 * q + 1 + 3) % 6 = 4 by omega,
          show (6 * q + 1 + 2) % 6 = 3 by omega, show (6 * q + 1 + 2) / 6 = q by omega,
          show (6 * q + 1 + 1) % 6 = 2 by omega, show (6 * q + 1 + 1) / 6 = q by omega,
          show (6 * q + 1) % 6 = 1 by omega]
        ring
      · have hm_eq : m = 6 * q + 2 := by omega
        rw [hm_eq]; simp only [ha_eval]
        simp [show (6 * q + 2 + 6) % 6 = 2 by omega, show (6 * q + 2 + 6) / 6 = q + 1 by omega,
          show (6 * q + 2 + 5) % 6 = 1 by omega,
          show (6 * q + 2 + 4) % 6 = 0 by omega, show (6 * q + 2 + 4) / 6 = q + 1 by omega,
          show (6 * q + 2 + 3) % 6 = 5 by omega, show (6 * q + 2 + 3) / 6 = q by omega,
          show (6 * q + 2 + 2) % 6 = 4 by omega,
          show (6 * q + 2 + 1) % 6 = 3 by omega, show (6 * q + 2 + 1) / 6 = q by omega,
          show (6 * q + 2) % 6 = 2 by omega, show (6 * q + 2) / 6 = q by omega]
        ring
      · have hm_eq : m = 6 * q + 3 := by omega
        rw [hm_eq]; simp only [ha_eval]
        simp [show (6 * q + 3 + 6) % 6 = 3 by omega, show (6 * q + 3 + 6) / 6 = q + 1 by omega,
          show (6 * q + 3 + 5) % 6 = 2 by omega, show (6 * q + 3 + 5) / 6 = q + 1 by omega,
          show (6 * q + 3 + 4) % 6 = 1 by omega,
          show (6 * q + 3 + 3) % 6 = 0 by omega, show (6 * q + 3 + 3) / 6 = q + 1 by omega,
          show (6 * q + 3 + 2) % 6 = 5 by omega, show (6 * q + 3 + 2) / 6 = q by omega,
          show (6 * q + 3 + 1) % 6 = 4 by omega,
          show (6 * q + 3) % 6 = 3 by omega, show (6 * q + 3) / 6 = q by omega]
        ring
      · have hm_eq : m = 6 * q + 4 := by omega
        rw [hm_eq]; simp only [ha_eval]
        simp [show (6 * q + 4 + 6) % 6 = 4 by omega,
          show (6 * q + 4 + 5) % 6 = 3 by omega, show (6 * q + 4 + 5) / 6 = q + 1 by omega,
          show (6 * q + 4 + 4) % 6 = 2 by omega, show (6 * q + 4 + 4) / 6 = q + 1 by omega,
          show (6 * q + 4 + 3) % 6 = 1 by omega,
          show (6 * q + 4 + 2) % 6 = 0 by omega, show (6 * q + 4 + 2) / 6 = q + 1 by omega,
          show (6 * q + 4 + 1) % 6 = 5 by omega, show (6 * q + 4 + 1) / 6 = q by omega,
          show (6 * q + 4) % 6 = 4 by omega]
        ring
      · have hm_eq : m = 6 * q + 5 := by omega
        rw [hm_eq]; simp only [ha_eval]
        simp [show (6 * q + 5 + 6) % 6 = 5 by omega, show (6 * q + 5 + 6) / 6 = q + 1 by omega,
          show (6 * q + 5 + 5) % 6 = 4 by omega,
          show (6 * q + 5 + 4) % 6 = 3 by omega, show (6 * q + 5 + 4) / 6 = q + 1 by omega,
          show (6 * q + 5 + 3) % 6 = 2 by omega, show (6 * q + 5 + 3) / 6 = q + 1 by omega,
          show (6 * q + 5 + 2) % 6 = 1 by omega,
          show (6 * q + 5 + 1) % 6 = 0 by omega, show (6 * q + 5 + 1) / 6 = q + 1 by omega,
          show (6 * q + 5) % 6 = 5 by omega, show (6 * q + 5) / 6 = q by omega]
        ring
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hmap_mk :
      (PowerSeries.mk fun n ↦ hankelTransform ex17GSeq n).map (Int.castRingHom R) =
        PowerSeries.mk fun n ↦ ((hankelTransform ex17GSeq n : ℤ) : R) := by
    ext n; simp
  simpa only [map_mul, map_add, map_sub, map_pow, map_one, PowerSeries.map_X, hmap_mk] using hm

/-- **Rational Generating Function of `hankelTransform ex17GSeq`**:
`∑ n, hankelTransform ex17GSeq n * Xⁿ = (1 - X²) / ((1 - X + X²) * (1 + X + X²)²)` over any
commutative ring `R`. -/
theorem hankelTransform_ex17GSeq_series_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ ((hankelTransform ex17GSeq n : ℤ) : R)) =
      (1 - PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2)
          1 := by
  let D : R⟦X⟧ :=
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2
  have hD : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [D])
  refine hD.mul_left_cancel ?_
  calc
    D * PowerSeries.mk (fun n ↦ ((hankelTransform ex17GSeq n : ℤ) : R))
        = 1 - PowerSeries.X ^ 2 := hankelTransform_ex17GSeq_gf R
    _ = (1 - PowerSeries.X ^ 2) * (D * PowerSeries.invOfUnit D 1) := by
          rw [PowerSeries.mul_invOfUnit D 1 (by simp [D]), mul_one]
    _ = D * ((1 - PowerSeries.X ^ 2) * PowerSeries.invOfUnit D 1) := by ring

end Papers.arxiv_2505_16718
