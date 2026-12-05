/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "On Euler's magic matrices
   of sizes $3$ and $8$", arXiv:2504.16260, https://arxiv.org/abs/2504.16260, DOI:
   https://doi.org/10.4064/aa250422-2-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16260.Cayley
public import Papers.arxiv_2504_16260.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-Existence of $3 \times 3$ Rational Euler's Magic Matrices

This module formalizes Theorem 1.2 (`t:3x3`) and both proofs in Section 2 of Peter Müller,
*On Euler's magic matrices of sizes $3$ and $8$* (`arXiv:2504.16260v2`).

## Main declarations

- `skew3` and `cayley3Num`: the $3 \times 3$ skew-symmetric matrix $S(a, b, c)$ and the unscaled
  Cayley transform matrix $\Delta (I_3 - S)(I_3 + S)^{-1}$ with $\Delta = a^2 + b^2 + c^2 + 1$.
- `polyD` and `polyE`: the diagonal and anti-diagonal constraint polynomials $D(a, b, c)$ and
  $E(a, b, c)$.
- `polyD_add_polyE`: the identity
  $(D + E) / 2 = (a^2 - 2b^2 + c^2 - 2)^2 - 3(b^2 + 1)^2$.
- `no_eulerMagicMatrix_three`: there is no Euler's magic matrix in $\mathbb{Q}^{3 \times 3}$
  (`t:3x3`).
- `no_solution_polyD_polyE_via_symm`: the alternative symmetric-polynomial elimination proof
  of $D = E = 0$ having no rational solution (Remark 2.4).

## Source correspondence

- `t:3x3` (`euler_magic_matrices_v2.tex`, lines 116–118 and 281–321):
  `skew3`, `cayley3Num`, `cayleyTransform_skew3`, `polyD`, `polyE`, `polyD_add_polyE`,
  `no_eulerMagicMatrix_three`.
- Remark 2.4 (`euler_magic_matrices_v2.tex`, lines 322–354):
  `no_solution_polyD_polyE_via_symm`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16260

open Matrix

/-- General $3 \times 3$ skew-symmetric matrix parametrized by $(a, b, c)$. -/
def skew3 {R : Type*} [Ring R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 0  | 0, 1 => a  | 0, 2 => b
    | 1, 0 => -a | 1, 1 => 0  | 1, 2 => c
    | 2, 0 => -b | 2, 1 => -c | 2, 2 => 0
    | _, _ => 0

/-- Every $3 \times 3$ skew-symmetric matrix over a field of characteristic $\neq 2$ has the form
`skew3 (S 0 1) (S 0 2) (S 1 2)`. -/
theorem eq_skew3_of_transpose_eq_neg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {S : Matrix (Fin 3) (Fin 3) K} (hS : Sᵀ = -S) :
    S = skew3 (S 0 1) (S 0 2) (S 1 2) := by
  have hdiag : ∀ i : Fin 3, S i i = 0 := by
    intro i
    have hii := congr_fun (congr_fun hS i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
    have h2s : (2 : K) * S i i = 0 := by
      linear_combination hii
    exact (mul_eq_zero.mp h2s).resolve_left h2
  have h10 : S 1 0 = -S 0 1 := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hS 0) 1
  have h20 : S 2 0 = -S 0 2 := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hS 0) 2
  have h21 : S 2 1 = -S 1 2 := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hS 1) 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3, hdiag, h10, h20, h21]

/-- Numerator matrix $\Delta (I_3 - S(a,b,c))(I_3 + S(a,b,c))^{-1}$ where
$\Delta = a^2 + b^2 + c^2 + 1$. -/
def cayley3Num {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -a ^ 2 - b ^ 2 + c ^ 2 + 1
    | 0, 1 => -2 * b * c - 2 * a
    | 0, 2 => 2 * a * c - 2 * b
    | 1, 0 => -2 * b * c + 2 * a
    | 1, 1 => -a ^ 2 + b ^ 2 - c ^ 2 + 1
    | 1, 2 => -2 * a * b - 2 * c
    | 2, 0 => 2 * a * c + 2 * b
    | 2, 1 => -2 * a * b + 2 * c
    | 2, 2 => a ^ 2 - b ^ 2 - c ^ 2 + 1
    | _, _ => 0

/-- Polynomial identity $(I_3 + S(a,b,c)) \cdot \mathrm{cayley3Num}(a,b,c) =
(a^2 + b^2 + c^2 + 1)(I_3 - S(a,b,c))$. -/
theorem one_add_skew3_mul_cayley3Num {R : Type*} [CommRing R] (a b c : R) :
    (1 + skew3 a b c) * cayley3Num a b c =
      (a ^ 2 + b ^ 2 + c ^ 2 + 1) • (1 - skew3 a b c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew3, cayley3Num, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Orthogonality identity $\mathrm{cayley3Num}(a,b,c) \cdot \mathrm{cayley3Num}(a,b,c)^T =
(a^2 + b^2 + c^2 + 1)^2 I_3$. -/
theorem cayley3Num_mul_transpose {R : Type*} [CommRing R] (a b c : R) :
    cayley3Num a b c * (cayley3Num a b c)ᵀ =
      (a ^ 2 + b ^ 2 + c ^ 2 + 1) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayley3Num, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> ring

/-- Explicit formula $\mathrm{cayleyTransform}(S(a,b,c)) =
\Delta^{-1} \cdot \mathrm{cayley3Num}(a,b,c)$ when $\Delta = a^2 + b^2 + c^2 + 1 \neq 0$. -/
theorem cayleyTransform_skew3 {K : Type*} [Field K] (a b c : K)
    (hΔ : a ^ 2 + b ^ 2 + c ^ 2 + 1 ≠ 0) :
    cayleyTransform (skew3 a b c) = (a ^ 2 + b ^ 2 + c ^ 2 + 1)⁻¹ • cayley3Num a b c := by
  set Δ := a ^ 2 + b ^ 2 + c ^ 2 + 1
  have hinv : (1 + skew3 a b c) * (Δ⁻¹ • cayley3Num a b c) = 1 - skew3 a b c := by
    rw [Matrix.mul_smul, one_add_skew3_mul_cayley3Num, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  have hunit : IsUnit (1 + skew3 a b c) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (1 + skew3 a b c).det = Δ := by
      simp [skew3, Δ, Matrix.det_fin_three]
      ring
    rw [hdet]
    exact Ne.isUnit hΔ
  let _ : Invertible (1 + skew3 a b c) := hunit.invertible
  rw [cayleyTransform_def, ← invOf_eq_nonsing_inv]
  calc
    (1 - skew3 a b c) * ⅟(1 + skew3 a b c)
      = ⅟(1 + skew3 a b c) * (1 - skew3 a b c) := by
          have hc := one_sub_mul_one_add_inv_comm hunit
          rw [← invOf_eq_nonsing_inv] at hc
          exact hc
    _ = ⅟(1 + skew3 a b c) * ((1 + skew3 a b c) * (Δ⁻¹ • cayley3Num a b c)) := by rw [hinv]
    _ = Δ⁻¹ • cayley3Num a b c := by
          rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]

/-- The diagonal condition polynomial $D(a,b,c)$ for $3 \times 3$ orthogonal matrices. -/
def polyD {R : Type*} [CommRing R] (a b c : R) : R :=
  2 * (a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4 - 2 * a ^ 2 * c ^ 2 - 2 * b ^ 2 * c ^ 2 + c ^ 4 -
    2 * a ^ 2 - 2 * b ^ 2 - 2 * c ^ 2 + 1)

/-- The anti-diagonal condition polynomial $E(a,b,c)$ for $3 \times 3$ orthogonal matrices. -/
def polyE {R : Type*} [CommRing R] (a b c : R) : R :=
  4 * (-a ^ 2 * b ^ 2 + 2 * a ^ 2 * c ^ 2 - b ^ 2 * c ^ 2 - a ^ 2 + 2 * b ^ 2 - c ^ 2)

/-- Diagonal sum of squares of `cayley3Num a b c` minus $\Delta^2$ equals $D(a,b,c)$. -/
theorem diag_sum_sq_cayley3Num_sub {R : Type*} [CommRing R] (a b c : R) :
    (∑ i : Fin 3, cayley3Num a b c i i ^ 2) - (a ^ 2 + b ^ 2 + c ^ 2 + 1) ^ 2 = polyD a b c := by
  simp [cayley3Num, polyD, Fin.sum_univ_three]
  ring

/-- Anti-diagonal sum of squares of `cayley3Num a b c` minus $\Delta^2$ equals $E(a,b,c)$. -/
theorem antiDiag_sum_sq_cayley3Num_sub {R : Type*} [CommRing R] (a b c : R) :
    (∑ i : Fin 3, cayley3Num a b c i (Fin.rev i) ^ 2) - (a ^ 2 + b ^ 2 + c ^ 2 + 1) ^ 2 =
      polyE a b c := by
  simp [cayley3Num, polyE, Fin.sum_univ_three, Fin.rev]
  ring

/-- The key identity
$D(a,b,c) + E(a,b,c) = 2\bigl((a^2 - 2b^2 + c^2 - 2)^2 - 3(b^2 + 1)^2\bigr)$. -/
theorem polyD_add_polyE {R : Type*} [CommRing R] (a b c : R) :
    polyD a b c + polyE a b c =
      2 * ((a ^ 2 - 2 * b ^ 2 + c ^ 2 - 2) ^ 2 - 3 * (b ^ 2 + 1) ^ 2) := by
  dsimp [polyD, polyE]
  ring

/-- An integer $a$ with $3 \mid a^2$ satisfies $3 \mid a$. -/
private lemma three_dvd_of_three_dvd_sq {a : ℤ} (h : 3 ∣ a ^ 2) : 3 ∣ a := by
  rcases h with ⟨k, hk⟩
  have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · omega
  · exfalso
    have hq : a = 3 * (a / 3) + 1 := by omega
    have hsq : (3 * (a / 3) + 1) ^ 2 = 3 * (3 * (a / 3) ^ 2 + 2 * (a / 3)) + 1 := by ring
    rw [hq, hsq] at hk
    omega
  · exfalso
    have hq : a = 3 * (a / 3) + 2 := by omega
    have hsq : (3 * (a / 3) + 2) ^ 2 = 3 * (3 * (a / 3) ^ 2 + 4 * (a / 3) + 1) + 1 := by ring
    rw [hq, hsq] at hk
    omega

/-- There are no rational numbers $x, y$ with $y \neq 0$ and $x^2 = 3 y^2$ (since $3$ is not a
square in $\mathbb{Q}$). -/
theorem not_sq_eq_three_mul_sq_rat {x y : ℚ} (hy : y ≠ 0) : x ^ 2 ≠ 3 * y ^ 2 := by
  intro hsq
  set q : ℚ := x / y
  have hq : q ^ 2 = 3 := by
    dsimp [q]
    rw [div_pow, hsq]
    field_simp
  have hnum : (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by
    have hqeq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [← hqeq, div_pow] at hq
    field_simp at hq
    linarith
  have hint : q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hnum
  have h3a : 3 ∣ q.num := three_dvd_of_three_dvd_sq ⟨(q.den : ℤ) ^ 2, hint⟩
  obtain ⟨m, hm⟩ := h3a
  have hint2 : (q.den : ℤ) ^ 2 = 3 * m ^ 2 := by
    rw [hm] at hint
    linarith
  have h3b : 3 ∣ (q.den : ℤ) := three_dvd_of_three_dvd_sq ⟨m ^ 2, hint2⟩
  have h3nat_a : 3 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨m, hm⟩
  have h3nat_b : 3 ∣ q.den := Int.natCast_dvd_natCast.mp h3b
  have hgcd : 3 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h3nat_a h3nat_b
  rw [q.reduced] at hgcd
  omega

/-- **Theorem 1.2 (`t:3x3`)**: There is no Euler's magic matrix in $\mathbb{Q}^{3 \times 3}$. -/
theorem no_eulerMagicMatrix_three (M : Matrix (Fin 3) (Fin 3) ℚ) :
    ¬ IsEulerMagicMatrix M := by
  intro hM
  rcases hM with ⟨γ, hγ, hmul, hdiag, hanti⟩
  have hodd : Odd 3 := ⟨1, rfl⟩
  rcases exists_sq_and_orthogonal_of_mul_transpose_self hodd hγ hmul with ⟨lam, hlam, _, horth⟩
  rcases exists_sign_diagonal_skew_cayley_rat horth with ⟨d, S, hd, hS, hDM⟩
  have hU : IsEulerMagicMatrix (lam⁻¹ • M) :=
    IsEulerMagicMatrix.smul ⟨γ, hγ, hmul, hdiag, hanti⟩ (inv_ne_zero hlam)
  have hDU : IsEulerMagicMatrix (diagonal d * (lam⁻¹ • M)) :=
    hU.diagonal_sign_mul hd
  rw [hDM] at hDU
  have hSeq : S = skew3 (S 0 1) (S 0 2) (S 1 2) :=
    eq_skew3_of_transpose_eq_neg (two_ne_zero (α := ℚ)) hS
  set a := S 0 1
  set b := S 0 2
  set c := S 1 2
  set Δ := a ^ 2 + b ^ 2 + c ^ 2 + 1
  have hΔpos : 0 < Δ := by
    dsimp [Δ]
    positivity
  have hΔ : Δ ≠ 0 := hΔpos.ne'
  rw [hSeq, cayleyTransform_skew3 a b c hΔ] at hDU
  have hnumEMM : IsEulerMagicMatrix (cayley3Num a b c) := by
    have hsm := hDU.smul hΔ
    rwa [smul_smul, mul_inv_cancel₀ hΔ, one_smul] at hsm
  rcases hnumEMM with ⟨γ', _, hmul', hdiag', hanti'⟩
  have hγ' : γ' = Δ ^ 2 := by
    have horth' := cayley3Num_mul_transpose a b c
    rw [hmul'] at horth'
    have h00 := congr_fun (congr_fun horth' 0) 0
    simpa [Matrix.smul_apply, Matrix.one_apply] using h00
  have hD0 : polyD a b c = 0 := by
    rw [← diag_sum_sq_cayley3Num_sub, hdiag', hγ', sub_self]
  have hE0 : polyE a b c = 0 := by
    rw [← antiDiag_sum_sq_cayley3Num_sub, hanti', hγ', sub_self]
  have hsum := polyD_add_polyE a b c
  rw [hD0, hE0, add_zero] at hsum
  have hsq : (a ^ 2 - 2 * b ^ 2 + c ^ 2 - 2) ^ 2 = 3 * (b ^ 2 + 1) ^ 2 := by
    linarith
  have hb1 : b ^ 2 + 1 ≠ 0 := by positivity
  exact not_sq_eq_three_mul_sq_rat hb1 hsq

/-- **Remark 2.4**: Alternative symmetric-polynomial elimination proof that $D(a,b,c) = 0$ and
$E(a,b,c) = 0$ have no solution $(a,b,c) \in \mathbb{Q}^3$, via $\beta = b^2$, $s = a^2 + c^2$,
and $p = a^2 c^2$. -/
theorem no_solution_polyD_polyE_via_symm (a b c : ℚ) :
    ¬ (polyD a b c = 0 ∧ polyE a b c = 0) := by
  rintro ⟨hD, hE⟩
  set β : ℚ := b ^ 2
  set s : ℚ := a ^ 2 + c ^ 2
  set p : ℚ := a ^ 2 * c ^ 2
  have hD' : β ^ 2 - 2 * (1 + s) * β + (1 - s) ^ 2 - 4 * p = 0 := by
    have h1 : polyD a b c =
        2 * (β ^ 2 - 2 * (1 + s) * β + (1 - s) ^ 2 - 4 * p) := by
      dsimp [polyD, β, s, p]
      ring
    linarith
  have hE' : (2 - s) * β - s + 2 * p = 0 := by
    have h1 : polyE a b c = 4 * ((2 - s) * β - s + 2 * p) := by
      dsimp [polyE, β, s, p]
      ring
    linarith
  have helim : (2 * (p - (s - 1) ^ 2)) ^ 2 = 3 * ((s - 2) * s) ^ 2 := by
    have hβ : (2 - s) * β = s - 2 * p := by linarith
    have hDmul : (2 - s) ^ 2 * (β ^ 2 - 2 * (1 + s) * β + (1 - s) ^ 2 - 4 * p) = 0 := by
      rw [hD', mul_zero]
    have hexp :
        (2 - s) ^ 2 * (β ^ 2 - 2 * (1 + s) * β + (1 - s) ^ 2 - 4 * p) =
          ((2 - s) * β) ^ 2 - 2 * (1 + s) * (2 - s) * ((2 - s) * β) +
            (2 - s) ^ 2 * ((1 - s) ^ 2 - 4 * p) := by ring
    rw [hexp, hβ] at hDmul
    have hid :
        (2 * (p - (s - 1) ^ 2)) ^ 2 - 3 * ((s - 2) * s) ^ 2 =
          ((s - 2 * p) ^ 2 - 2 * (1 + s) * (2 - s) * (s - 2 * p) +
            (2 - s) ^ 2 * ((1 - s) ^ 2 - 4 * p)) := by ring
    linarith
  have hs0 : (s - 2) * s = 0 := by
    by_contra hne
    exact not_sq_eq_three_mul_sq_rat hne helim
  have hp : p = (s - 1) ^ 2 := by
    rw [hs0] at helim
    have hsq0 : (2 * (p - (s - 1) ^ 2)) ^ 2 = 0 := by linarith
    have hlin0 : 2 * (p - (s - 1) ^ 2) = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  rcases mul_eq_zero.mp hs0 with hs2 | hs_zero
  · have hs : s = 2 := sub_eq_zero.mp hs2
    have hp1 : p = 1 := by rw [hp, hs]; norm_num
    have hac1 : (a ^ 2 - 1) ^ 2 + (c ^ 2 - 1) ^ 2 = 0 := by
      have hid : (a ^ 2 - 1) ^ 2 + (c ^ 2 - 1) ^ 2 = s ^ 2 - 2 * s + 2 - 2 * p := by
        dsimp [s, p]; ring
      rw [hid, hs, hp1]; norm_num
    have ha1 : a ^ 2 = 1 := by
      have h0 : (a ^ 2 - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (c ^ 2 - 1)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hc1 : c ^ 2 = 1 := by
      have h0 : (c ^ 2 - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (c ^ 2 - 1)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hb12 : (b ^ 2 - 3) ^ 2 = 3 * 2 ^ 2 := by
      have hid : polyD a b c =
          2 * ((b ^ 2 - 3) ^ 2 - 12) +
            2 * (a ^ 2 - 1) * (a ^ 2 - 2 * c ^ 2 - 2 * b ^ 2 - 1) +
            2 * (c ^ 2 - 1) * (c ^ 2 - 2 * b ^ 2 - 3) := by
        dsimp [polyD]; ring
      rw [hD, ha1, hc1] at hid
      linarith
    exact not_sq_eq_three_mul_sq_rat (by norm_num) hb12
  · have hp1 : p = 1 := by rw [hp, hs_zero]; norm_num
    have ha0 : a = 0 := by
      have h0 : a ^ 2 = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg c, show a ^ 2 + c ^ 2 = 0 from hs_zero]
      exact sq_eq_zero_iff.mp h0
    have hp0 : p = 0 := by dsimp [p]; rw [ha0]; ring
    linarith

end Papers.arxiv_2504_16260
