module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Selime Beyza Özçevik and Abdullah Dertli, "Cartan Horadam Spinors", arXiv:2512.07837 (v1),
   https://arxiv.org/abs/2512.07837v1. Original paper copyright (c) 2025 Selime Beyza Özçevik and
   Abdullah Dertli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2512_07837.CartanAlgebra
public import Papers.arxiv_2512_07837.Sequences

import Papers.arxiv_2512_07837.SequenceAnalysis

/-!
# Cartan Horadam Numbers, Specializations, Binet Formulas, and Generating Functions

This module formalizes the Cartan--Horadam number sequence
`CW_n = w_n + w_{n+1} i + w_{n+2} j + w_{n+3} k` over a commutative ring `R`, its named
specializations (Cartan Fibonacci, Cartan Lucas, Cartan Pell, Cartan Pell--Lucas, modified Cartan
Pell, companion Cartan Pell--Lucas, Cartan Jacobsthal, and Cartan Jacobsthal--Lucas numbers),
linear relations, conjugations, `2 × 2` matrix representations, quadratic-root Binet formulas,
and convergent generating functions.

## Main declarations

- `cartanHoradam`: the `n`-th Cartan--Horadam number `⟨w_n, w_{n+1}, w_{n+2}, w_{n+3}⟩`.
- `cartanHoradam_add_two`, `cartanHoradam_succ_eq`, `cartanHoradam_zero`, `cartanHoradam_one`:
  second-order recurrence and polynomial initial conditions.
- `cartanFib`, `cartanLucas`, `cartanPell`, `cartanPellLucas`, `cartanModifiedPell`,
  `cartanPellCompanion`, `cartanJacobsthal`, `cartanJacobsthalLucas`: named Cartan sequences,
  sample evaluations, and `1 ≤ n` recurrences (`cartanPell_succ_eq`, `cartanPellLucas_succ_eq`,
  `cartanJacobsthal_succ_eq`, `cartanJacobsthalLucas_succ_eq`).
- `two_smul_cartanPell_add_succ`, `two_smul_cartanPell_succ_sub_three_smul`,
  `cartanPell_add_succ`, `cartanPell_succ_sub`, `cartanPell_pred_add_succ`,
  `two_smul_cartanPell_add_cartanModifiedPell`: linear identities for Cartan Pell sequences.
- `cartanJacobsthal_add_cartanJacobsthalLucas`,
  `three_smul_cartanJacobsthal_add_cartanJacobsthalLucas`,
  `three_smul_cartanJacobsthal_succ_add_cartanJacobsthalLucas`,
  `cartanJacobsthalLucas_succ_add_two_smul_pred`: linear identities for Cartan Jacobsthal
  sequences.
- `star_cartanHoradam`, `star_cartanPell`, `star_cartanJacobsthal`, `star_cartanPellLucas`,
  `star_cartanJacobsthalLucas`, `toMatrixField_cartanHoradam`, `toMatrixField_cartanPell`,
  `toMatrixField_cartanJacobsthal`, `toMatrixField_cartanPellLucas`,
  `toMatrixField_cartanJacobsthalLucas`, `det_toMatrixField_cartanHoradam`: Cartan conjugation
  and `2 × 2` matrix representations.
- `cartanHoradam_real_eq_binet`, `cartanHoradam_complex_eq_binet`,
  `cartanPell_real_eq_binet`, `cartanJacobsthal_real_eq_binet`,
  `cartanPellLucas_real_eq_binet`, `cartanPellCompanion_real_eq_binet`,
  `cartanJacobsthalLucas_real_eq_binet`: Binet formulas.
- `denom_mul_mk_cartanHoradam`, `mul_tsum_cartanHoradam_mul_pow`,
  `tsum_cartanHoradam_mul_pow`, `tsum_cartanPell_mul_pow`, `tsum_cartanPell_mul_pow_complex`,
  `tsum_cartanJacobsthal_mul_pow`, `tsum_cartanJacobsthal_mul_pow_complex`,
  `tsum_cartanPellLucas_mul_pow`, `tsum_cartanPellLucas_mul_pow_complex`,
  `tsum_cartanJacobsthalLucas_mul_pow`, `tsum_cartanJacobsthalLucas_mul_pow_complex`:
  formal `PowerSeries` and convergent generating functions.

## Source correspondence

- Section 2, Definition 2.1 & Table (`cartan_horadam.tex`, lines 233–250): `cartanHoradam`,
  `cartanFib`, `cartanLucas`, `cartanPell`, `cartanJacobsthal`, `cartanPellLucas`,
  `cartanJacobsthalLucas`.
- Section 2, Definitions 2.2–2.3 & Theorem 2.4 (`cartan_horadam.tex`, lines 255–332):
  `cartanPell_zero`..`cartanPell_three`, `cartanPellLucas_zero`..`cartanPellLucas_three`,
  `two_smul_cartanPell_add_succ`, `two_smul_cartanPell_succ_sub_three_smul`,
  `cartanPell_add_succ`, `cartanPell_succ_sub`, `cartanPell_pred_add_succ`,
  `two_smul_cartanPell_add_cartanModifiedPell`.
- Section 2, Definitions 2.5–2.6 & Theorem 2.7 (`cartan_horadam.tex`, lines 334–408):
  `cartanJacobsthal_zero`..`cartanJacobsthal_three`,
  `cartanJacobsthalLucas_zero`..`cartanJacobsthalLucas_three`,
  `cartanJacobsthal_add_cartanJacobsthalLucas`,
  `three_smul_cartanJacobsthal_add_cartanJacobsthalLucas`,
  `three_smul_cartanJacobsthal_succ_add_cartanJacobsthalLucas`,
  `cartanJacobsthalLucas_succ_add_two_smul_pred`.
- Section 2, Definitions 2.8–2.10 (`cartan_horadam.tex`, lines 411–570): `star_cartanHoradam`,
  `star_cartanPell`, `star_cartanJacobsthal`, `star_cartanPellLucas`,
  `star_cartanJacobsthalLucas`, `toMatrixField_cartanHoradam`, `toMatrixField_cartanPell`,
  `toMatrixField_cartanJacobsthal`, `toMatrixField_cartanPellLucas`,
  `toMatrixField_cartanJacobsthalLucas`, `cartanHoradam_succ_eq`, `cartanHoradam_zero`,
  `cartanHoradam_one`, `cartanPell_succ_eq`, `cartanJacobsthal_succ_eq`,
  `cartanPellLucas_succ_eq`, `cartanJacobsthalLucas_succ_eq`.
- Section 2, Theorem 2.11 (`cartan_horadam.tex`, lines 574–643): `cartanHoradam_real_eq_binet`,
  `cartanHoradam_complex_eq_binet`, `cartanPell_real_eq_binet`, `cartanJacobsthal_real_eq_binet`,
  `cartanPellLucas_real_eq_binet`, `cartanPellCompanion_real_eq_binet`,
  `cartanJacobsthalLucas_real_eq_binet`.
- Section 2, Theorem 2.12 (`cartan_horadam.tex`, lines 645–693): `denom_mul_mk_cartanHoradam`,
  `mul_tsum_cartanHoradam_mul_pow`, `tsum_cartanHoradam_mul_pow`,
  `tsum_cartanPell_mul_pow`, `tsum_cartanPell_mul_pow_complex`,
  `tsum_cartanJacobsthal_mul_pow`, `tsum_cartanJacobsthal_mul_pow_complex`,
  `tsum_cartanPellLucas_mul_pow`, `tsum_cartanPellLucas_mul_pow_complex`,
  `tsum_cartanJacobsthalLucas_mul_pow`, `tsum_cartanJacobsthalLucas_mul_pow_complex`.

## Formalization notes

- Theorem 2.4 (`cartan_horadam.tex`, lines 295–332): for Definition 2.3 `(2, 1, 2, 1)`
  (`cartanPellLucas`), the linear relations are `2 • CP_n + CP_{n+1} = Cp_{n+1}` and
  `2 • CP_{n+1} - 3 • CP_n = Cp_n`; the unscaled relations `CP_n + CP_{n+1} = Cp_{n+1}`,
  `CP_{n+1} - CP_n = Cp_n`, and `2 • CP_n + Cp_n = Cp_{n+1}` hold for `cartanModifiedPell`
  `(1, 1, 2, 1)`, while `CP_{n-1} + CP_{n+1} = Cp_n` holds for `cartanPellCompanion` `(2, 2, 2, 1)`.
- Definition 2.6 (`cartan_horadam.tex`, line 368): `Cj_3` has coefficients `(7, 17, 31, 65)` rather
  than `(7, 31, 65, 127)`.
- Theorem 2.7 (`cartan_horadam.tex`, lines 376–377): the first identity is
  `CJ_n + Cj_n = 2 • CJ_{n+1}` (`cartanJacobsthal_add_cartanJacobsthalLucas`); for the second
  display, `3 • CJ_n + Cj_n = 2^{n+1} • ⟨1, 2, 4, 8⟩`
  (`three_smul_cartanJacobsthal_add_cartanJacobsthalLucas`), while the shifted display on line 377
  evaluates to `(3 * 2^n) • ⟨1, 2, 4, 8⟩ + (2 * (-1)^n) • ⟨1, -1, 1, -1⟩`
  (`three_smul_cartanJacobsthal_succ_add_cartanJacobsthalLucas`).
- Definition 2.10 (`cartan_horadam.tex`, lines 509–510): the `k`-coefficient of `CW_0` and
  `j`-coefficient of `CW_1` have `q * b` rather than `p * b`, and the `k`-coefficient of `CW_1` has
  `2 * p * q * b` rather than `2 * p * b * q * a`.
- Theorem 2.11 (`cartan_horadam.tex`, lines 599–642): `CP_n` uses `3 ± 2√2` in the `j`-component;
  `CJ_n` carries factor `1 / 3` with `⟨1, 2, 4, 8⟩` and `⟨-1, 1, -1, 1⟩`; `Cp_n` (`(2, 1, 2, 1)`)
  carries `1 / (2√2)` with `⟨-1 + 2√2, 3 + √2, 5 + 4√2, 13 + 9√2⟩` and
  `⟨1 + 2√2, -3 + √2, -5 + 4√2, -13 + 9√2⟩` (while the source's `A^*, B^*` give the companion
  sequence `cartanPellCompanion` `(2, 2, 2, 1)`, formalized in `cartanPellCompanion_real_eq_binet`);
  and `Cj_n` uses `⟨1, 2, 4, 8⟩` and `⟨1, -1, 1, -1⟩` rather than `-1 + 4i + 2j + 10k` and
  `3 - 3i + 3j - 3k` (`cartanJacobsthalLucas_real_eq_binet`).
- Theorem 2.12 (`cartan_horadam.tex`, lines 647, 671, 677, 682): the general numerator is
  `CW_0 + x • (CW_1 - p • CW_0)`, `C_P(x)` has `x • (1 + j + 2k)`, and `C_J(x)` has denominator
  `1 - x - 2x^2`.
-/

public section

namespace Papers.arxiv_2512_07837

open LinearRecurrence

/-! ### Cartan Horadam numbers and recurrence -/

section CartanHoradamCore

/-- The `n`-th Cartan--Horadam number `w_n + w_{n+1} i + w_{n+2} j + w_{n+3} k` over a semiring
`R`, where `w_n = horadam a b p q n`. -/
def cartanHoradam {R : Type*} [Semiring R] (a b p q : R) (n : ℕ) : CartanNumber R :=
  ⟨horadam a b p q n, horadam a b p q (n + 1), horadam a b p q (n + 2), horadam a b p q (n + 3)⟩

theorem cartanHoradam_def {R : Type*} [Semiring R] (a b p q : R) (n : ℕ) :
    cartanHoradam a b p q n =
      ⟨horadam a b p q n, horadam a b p q (n + 1),
        horadam a b p q (n + 2), horadam a b p q (n + 3)⟩ := by rfl

@[simp, grind =] theorem re_cartanHoradam {R : Type*} [Semiring R] (a b p q : R) (n : ℕ) :
    (cartanHoradam a b p q n).re = horadam a b p q n := by rfl

@[simp, grind =] theorem imI_cartanHoradam {R : Type*} [Semiring R] (a b p q : R) (n : ℕ) :
    (cartanHoradam a b p q n).imI = horadam a b p q (n + 1) := by rfl

@[simp, grind =] theorem imJ_cartanHoradam {R : Type*} [Semiring R] (a b p q : R) (n : ℕ) :
    (cartanHoradam a b p q n).imJ = horadam a b p q (n + 2) := by rfl

@[simp, grind =] theorem imK_cartanHoradam {R : Type*} [Semiring R] (a b p q : R) (n : ℕ) :
    (cartanHoradam a b p q n).imK = horadam a b p q (n + 3) := by rfl

/-- Functoriality of `cartanHoradam` under commutative ring homomorphisms. -/
theorem cartanHoradam_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b p q : R) (n : ℕ) :
    CartanNumber.map f (cartanHoradam a b p q n) =
      cartanHoradam (f a) (f b) (f p) (f q) n := by
  ext <;> simp [horadam_map]

/-- Embedding `cartanHoradam` from `ℝ` to `ℂ` via `CartanNumber.ofReal`. -/
theorem cartanHoradam_ofReal (a b p q : ℝ) (n : ℕ) :
    CartanNumber.ofReal (cartanHoradam a b p q n) =
      cartanHoradam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) n :=
  cartanHoradam_map Complex.ofRealHom a b p q n

/-- Second-order linear recurrence `CW_{n+2} = p • CW_{n+1} + q • CW_n` for Cartan--Horadam
numbers over a commutative ring `R`. -/
theorem cartanHoradam_add_two {R : Type*} [CommRing R] (a b p q : R) (n : ℕ) :
    cartanHoradam a b p q (n + 2) =
      p • cartanHoradam a b p q (n + 1) + q • cartanHoradam a b p q n := by
  ext <;> simp [QuaternionAlgebra.CartanNumber.cartan_smul_def, horadam_add_two]

/-- Recurrence `CW_{n+1} = p • CW_n + q • CW_{n-1}` for `1 ≤ n`. -/
theorem cartanHoradam_succ_eq {R : Type*} [CommRing R] (a b p q : R) {n : ℕ} (hn : 1 ≤ n) :
    cartanHoradam a b p q (n + 1) =
      p • cartanHoradam a b p q n + q • cartanHoradam a b p q (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.add_sub_cancel]
  exact cartanHoradam_add_two a b p q m

/-- Polynomial expansion of the initial Cartan--Horadam number `CW_0` in `(a, b, p, q)`. -/
theorem cartanHoradam_zero {R : Type*} [CommRing R] (a b p q : R) :
    cartanHoradam a b p q 0 =
      ⟨a, b, p * b + q * a, p ^ 2 * b + p * q * a + q * b⟩ := by
  (ext <;> simp); ring

/-- Polynomial expansion of the first Cartan--Horadam number `CW_1` in `(a, b, p, q)`. -/
theorem cartanHoradam_one {R : Type*} [CommRing R] (a b p q : R) :
    cartanHoradam a b p q 1 =
      ⟨b, p * b + q * a, p ^ 2 * b + p * q * a + q * b,
        p ^ 3 * b + p ^ 2 * q * a + 2 * p * q * b + q ^ 2 * a⟩ := by
  ext <;> simp <;> ring

end CartanHoradamCore

/-! ### Named Cartan sequence specializations and sample evaluations -/

section NamedCartanSequences

/-- The `n`-th Cartan Fibonacci number `cartanHoradam 0 1 1 1 n`. -/
def cartanFib (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R := cartanHoradam 0 1 1 1 n

theorem cartanFib_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanFib R n = cartanHoradam 0 1 1 1 n := by rfl

/-- The `n`-th Cartan Lucas number `cartanHoradam 2 1 1 1 n`. -/
def cartanLucas (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R := cartanHoradam 2 1 1 1 n

theorem cartanLucas_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanLucas R n = cartanHoradam 2 1 1 1 n := by rfl

/-- The `n`-th Cartan Pell number `CP_n = cartanHoradam 0 1 2 1 n`. -/
def cartanPell (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R := cartanHoradam 0 1 2 1 n

theorem cartanPell_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanPell R n = cartanHoradam 0 1 2 1 n := by rfl

@[simp, grind =] theorem cartanPell_zero (R : Type*) [Semiring R] :
    cartanPell R 0 = ⟨0, 1, 2, 5⟩ := by
  rw [cartanPell_def]; (ext <;> simp); norm_num

@[simp, grind =] theorem cartanPell_one (R : Type*) [Semiring R] :
    cartanPell R 1 = ⟨1, 2, 5, 12⟩ := by
  rw [cartanPell_def]; ext <;> simp <;> norm_num

theorem cartanPell_two (R : Type*) [Semiring R] :
    cartanPell R 2 = ⟨2, 5, 12, 29⟩ := by
  rw [cartanPell_def]; ext <;> simp <;> norm_num

theorem cartanPell_three (R : Type*) [Semiring R] :
    cartanPell R 3 = ⟨5, 12, 29, 70⟩ := by
  rw [cartanPell_def]; ext <;> simp <;> norm_num

/-- Second-order recurrence `CP_{n+1} = 2 • CP_n + CP_{n-1}` for `1 ≤ n`. -/
theorem cartanPell_succ_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    cartanPell R (n + 1) = (2 : R) • cartanPell R n + cartanPell R (n - 1) := by
  simpa only [cartanPell_def, one_smul] using cartanHoradam_succ_eq (0 : R) 1 2 1 hn

/-- The `n`-th Cartan Pell--Lucas number `Cp_n = cartanHoradam 2 1 2 1 n`. -/
def cartanPellLucas (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R := cartanHoradam 2 1 2 1 n

theorem cartanPellLucas_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanPellLucas R n = cartanHoradam 2 1 2 1 n := by rfl

@[simp, grind =] theorem cartanPellLucas_zero (R : Type*) [Semiring R] :
    cartanPellLucas R 0 = ⟨2, 1, 4, 9⟩ := by
  rw [cartanPellLucas_def]; ext <;> simp <;> norm_num

@[simp, grind =] theorem cartanPellLucas_one (R : Type*) [Semiring R] :
    cartanPellLucas R 1 = ⟨1, 4, 9, 22⟩ := by
  rw [cartanPellLucas_def]; ext <;> simp <;> norm_num

theorem cartanPellLucas_two (R : Type*) [Semiring R] :
    cartanPellLucas R 2 = ⟨4, 9, 22, 53⟩ := by
  rw [cartanPellLucas_def]; ext <;> simp <;> norm_num

theorem cartanPellLucas_three (R : Type*) [Semiring R] :
    cartanPellLucas R 3 = ⟨9, 22, 53, 128⟩ := by
  rw [cartanPellLucas_def]; ext <;> simp <;> norm_num

/-- Second-order recurrence `Cp_{n+1} = 2 • Cp_n + Cp_{n-1}` for `1 ≤ n`. -/
theorem cartanPellLucas_succ_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    cartanPellLucas R (n + 1) = (2 : R) • cartanPellLucas R n + cartanPellLucas R (n - 1) := by
  simpa only [cartanPellLucas_def, one_smul] using cartanHoradam_succ_eq (2 : R) 1 2 1 hn

/-- The `n`-th modified Cartan Pell number `cartanHoradam 1 1 2 1 n`. -/
def cartanModifiedPell (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R :=
  cartanHoradam 1 1 2 1 n

theorem cartanModifiedPell_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanModifiedPell R n = cartanHoradam 1 1 2 1 n := by rfl

/-- The `n`-th companion Cartan Pell--Lucas number `cartanHoradam 2 2 2 1 n`. -/
def cartanPellCompanion (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R :=
  cartanHoradam 2 2 2 1 n

theorem cartanPellCompanion_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanPellCompanion R n = cartanHoradam 2 2 2 1 n := by rfl

/-- The `n`-th Cartan Jacobsthal number `CJ_n = cartanHoradam 0 1 1 2 n`. -/
def cartanJacobsthal (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R :=
  cartanHoradam 0 1 1 2 n

theorem cartanJacobsthal_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanJacobsthal R n = cartanHoradam 0 1 1 2 n := by rfl

@[simp, grind =] theorem cartanJacobsthal_zero (R : Type*) [Semiring R] :
    cartanJacobsthal R 0 = ⟨0, 1, 1, 3⟩ := by
  rw [cartanJacobsthal_def]; (ext <;> simp); norm_num

@[simp, grind =] theorem cartanJacobsthal_one (R : Type*) [Semiring R] :
    cartanJacobsthal R 1 = ⟨1, 1, 3, 5⟩ := by
  rw [cartanJacobsthal_def]; ext <;> simp <;> norm_num

theorem cartanJacobsthal_two (R : Type*) [Semiring R] :
    cartanJacobsthal R 2 = ⟨1, 3, 5, 11⟩ := by
  rw [cartanJacobsthal_def]; ext <;> simp <;> norm_num

theorem cartanJacobsthal_three (R : Type*) [Semiring R] :
    cartanJacobsthal R 3 = ⟨3, 5, 11, 21⟩ := by
  rw [cartanJacobsthal_def]; ext <;> simp <;> norm_num

/-- Second-order recurrence `CJ_{n+1} = CJ_n + 2 • CJ_{n-1}` for `1 ≤ n`. -/
theorem cartanJacobsthal_succ_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    cartanJacobsthal R (n + 1) =
      cartanJacobsthal R n + (2 : R) • cartanJacobsthal R (n - 1) := by
  simpa only [cartanJacobsthal_def, one_smul] using cartanHoradam_succ_eq (0 : R) 1 1 2 hn

/-- The `n`-th Cartan Jacobsthal--Lucas number `Cj_n = cartanHoradam 2 1 1 2 n`. -/
def cartanJacobsthalLucas (R : Type*) [Semiring R] (n : ℕ) : CartanNumber R :=
  cartanHoradam 2 1 1 2 n

theorem cartanJacobsthalLucas_def (R : Type*) [Semiring R] (n : ℕ) :
    cartanJacobsthalLucas R n = cartanHoradam 2 1 1 2 n := by rfl

@[simp, grind =] theorem cartanJacobsthalLucas_zero (R : Type*) [Semiring R] :
    cartanJacobsthalLucas R 0 = ⟨2, 1, 5, 7⟩ := by
  rw [cartanJacobsthalLucas_def]; ext <;> simp <;> norm_num

@[simp, grind =] theorem cartanJacobsthalLucas_one (R : Type*) [Semiring R] :
    cartanJacobsthalLucas R 1 = ⟨1, 5, 7, 17⟩ := by
  rw [cartanJacobsthalLucas_def]; ext <;> simp <;> norm_num

theorem cartanJacobsthalLucas_two (R : Type*) [Semiring R] :
    cartanJacobsthalLucas R 2 = ⟨5, 7, 17, 31⟩ := by
  rw [cartanJacobsthalLucas_def]; ext <;> simp <;> norm_num

theorem cartanJacobsthalLucas_three (R : Type*) [Semiring R] :
    cartanJacobsthalLucas R 3 = ⟨7, 17, 31, 65⟩ := by
  rw [cartanJacobsthalLucas_def]; ext <;> simp <;> norm_num

/-- Second-order recurrence `Cj_{n+1} = Cj_n + 2 • Cj_{n-1}` for `1 ≤ n`. -/
theorem cartanJacobsthalLucas_succ_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    cartanJacobsthalLucas R (n + 1) =
      cartanJacobsthalLucas R n + (2 : R) • cartanJacobsthalLucas R (n - 1) := by
  simpa only [cartanJacobsthalLucas_def, one_smul] using cartanHoradam_succ_eq (2 : R) 1 1 2 hn

end NamedCartanSequences

/-! ### Linear relations for Cartan Pell and Cartan Jacobsthal sequences -/

section CartanSequenceIdentities

private lemma cartanHoradam_lin_eq {R : Type*} [CommRing R] (c₁ c₂ : R)
    {a₁ b₁ p₁ q₁ a₂ b₂ p₂ q₂ : R} {n₁ n₂ : ℕ} {rhs : CartanNumber R}
    (h0 : c₁ * horadam a₁ b₁ p₁ q₁ n₁ + c₂ * horadam a₂ b₂ p₂ q₂ n₂ = rhs.re)
    (h1 : c₁ * horadam a₁ b₁ p₁ q₁ (n₁ + 1) + c₂ * horadam a₂ b₂ p₂ q₂ (n₂ + 1) = rhs.imI)
    (h2 : c₁ * horadam a₁ b₁ p₁ q₁ (n₁ + 2) + c₂ * horadam a₂ b₂ p₂ q₂ (n₂ + 2) = rhs.imJ)
    (h3 : c₁ * horadam a₁ b₁ p₁ q₁ (n₁ + 3) + c₂ * horadam a₂ b₂ p₂ q₂ (n₂ + 3) = rhs.imK) :
    c₁ • cartanHoradam a₁ b₁ p₁ q₁ n₁ + c₂ • cartanHoradam a₂ b₂ p₂ q₂ n₂ = rhs := by
  ext <;> simp only [QuaternionAlgebra.CartanNumber.re_cartanAdd,
    QuaternionAlgebra.CartanNumber.imI_cartanAdd, QuaternionAlgebra.CartanNumber.imJ_cartanAdd,
    QuaternionAlgebra.CartanNumber.imK_cartanAdd, QuaternionAlgebra.CartanNumber.re_cartanSMul,
    QuaternionAlgebra.CartanNumber.imI_cartanSMul, QuaternionAlgebra.CartanNumber.imJ_cartanSMul,
    QuaternionAlgebra.CartanNumber.imK_cartanSMul, re_cartanHoradam, imI_cartanHoradam,
    imJ_cartanHoradam, imK_cartanHoradam, smul_eq_mul]
  exacts [h0, h1, h2, h3]

private lemma cartanHoradam_lin_smul {R : Type*} [CommRing R] (c₁ c₂ c₃ : R)
    {a₁ b₁ p₁ q₁ a₂ b₂ p₂ q₂ a₃ b₃ p₃ q₃ : R} (n₁ n₂ n₃ : ℕ)
    (h : ∀ k, c₁ * horadam a₁ b₁ p₁ q₁ (n₁ + k) + c₂ * horadam a₂ b₂ p₂ q₂ (n₂ + k) =
      c₃ * horadam a₃ b₃ p₃ q₃ (n₃ + k)) :
    c₁ • cartanHoradam a₁ b₁ p₁ q₁ n₁ + c₂ • cartanHoradam a₂ b₂ p₂ q₂ n₂ =
      c₃ • cartanHoradam a₃ b₃ p₃ q₃ n₃ :=
  cartanHoradam_lin_eq c₁ c₂
    (by simpa only [QuaternionAlgebra.CartanNumber.re_cartanSMul, re_cartanHoradam, smul_eq_mul,
      Nat.add_zero] using h 0)
    (by simpa only [QuaternionAlgebra.CartanNumber.imI_cartanSMul, imI_cartanHoradam,
      smul_eq_mul] using h 1)
    (by simpa only [QuaternionAlgebra.CartanNumber.imJ_cartanSMul, imJ_cartanHoradam,
      smul_eq_mul] using h 2)
    (by simpa only [QuaternionAlgebra.CartanNumber.imK_cartanSMul, imK_cartanHoradam,
      smul_eq_mul] using h 3)

private lemma cartanHoradam_lin_seq {R : Type*} [CommRing R] (c₁ c₂ : R)
    {a₁ b₁ p₁ q₁ a₂ b₂ p₂ q₂ a₃ b₃ p₃ q₃ : R} (n₁ n₂ n₃ : ℕ)
    (h : ∀ k, c₁ * horadam a₁ b₁ p₁ q₁ (n₁ + k) + c₂ * horadam a₂ b₂ p₂ q₂ (n₂ + k) =
      horadam a₃ b₃ p₃ q₃ (n₃ + k)) :
    c₁ • cartanHoradam a₁ b₁ p₁ q₁ n₁ + c₂ • cartanHoradam a₂ b₂ p₂ q₂ n₂ =
      cartanHoradam a₃ b₃ p₃ q₃ n₃ := by
  simpa only [one_smul] using cartanHoradam_lin_smul c₁ c₂ 1 n₁ n₂ n₃ fun k ↦ by
    simpa only [one_mul] using h k

/-- Over any commutative ring `R`, `(2 : R) • cartanPell R n + cartanPell R (n + 1) =
cartanPellLucas R (n + 1)`. -/
theorem two_smul_cartanPell_add_succ (R : Type*) [CommRing R] (n : ℕ) :
    (2 : R) • cartanPell R n + cartanPell R (n + 1) = cartanPellLucas R (n + 1) := by
  simpa only [cartanPell_def, cartanPellLucas_def, one_smul] using
    cartanHoradam_lin_seq (2 : R) 1 n (n + 1) (n + 1) fun k ↦ by
      simpa only [one_mul, ← pellSeq_def, ← pellLucasSeq_def, Nat.add_right_comm] using
        two_mul_pellSeq_add_pellSeq_succ R (n + k)

/-- Over any commutative ring `R`, `(2 : R) • cartanPell R (n + 1) - (3 : R) • cartanPell R n =
cartanPellLucas R n`. -/
theorem two_smul_cartanPell_succ_sub_three_smul (R : Type*) [CommRing R] (n : ℕ) :
    (2 : R) • cartanPell R (n + 1) - (3 : R) • cartanPell R n = cartanPellLucas R n := by
  rw [sub_eq_add_neg, ← neg_smul]
  simpa only [cartanPell_def, cartanPellLucas_def] using
    cartanHoradam_lin_seq (2 : R) (-3) (n + 1) n n fun k ↦ by
      simpa only [neg_mul, ← sub_eq_add_neg, ← pellSeq_def, ← pellLucasSeq_def,
        Nat.add_right_comm] using two_mul_pellSeq_succ_sub_three_mul_pellSeq R (n + k)

/-- Over any commutative ring `R`,
`cartanPell R n + cartanPell R (n + 1) = cartanModifiedPell R (n + 1)`. -/
theorem cartanPell_add_succ (R : Type*) [CommRing R] (n : ℕ) :
    cartanPell R n + cartanPell R (n + 1) = cartanModifiedPell R (n + 1) := by
  simpa only [cartanPell_def, cartanModifiedPell_def, one_smul] using
    cartanHoradam_lin_seq (1 : R) 1 n (n + 1) (n + 1) fun k ↦ by
      simpa only [one_mul, ← pellSeq_def, ← modifiedPellSeq_def, Nat.add_right_comm] using
        pellSeq_add_pellSeq_succ R (n + k)

/-- Over any commutative ring `R`,
`cartanPell R (n + 1) - cartanPell R n = cartanModifiedPell R n`. -/
theorem cartanPell_succ_sub (R : Type*) [CommRing R] (n : ℕ) :
    cartanPell R (n + 1) - cartanPell R n = cartanModifiedPell R n := by
  rw [sub_eq_add_neg, ← neg_one_smul R]
  simpa only [cartanPell_def, cartanModifiedPell_def, one_smul] using
    cartanHoradam_lin_seq (1 : R) (-1) (n + 1) n n fun k ↦ by
      simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, ← pellSeq_def,
        ← modifiedPellSeq_def, Nat.add_right_comm] using pellSeq_succ_sub_pellSeq R (n + k)

/-- Over any commutative ring `R` and `1 ≤ n`,
`cartanPell R (n - 1) + cartanPell R (n + 1) = cartanPellCompanion R n`. -/
theorem cartanPell_pred_add_succ (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    cartanPell R (n - 1) + cartanPell R (n + 1) = cartanPellCompanion R n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.add_sub_cancel, cartanPell_def, cartanPellCompanion_def, one_smul] using
    cartanHoradam_lin_seq (1 : R) 1 m (m + 2) (m + 1) fun k ↦ by
      simpa only [one_mul, ← pellSeq_def, ← pellCompanionSeq_def,
        show m + 1 + k - 1 = m + k by omega, show m + 1 + k + 1 = m + 2 + k by omega] using
        pellSeq_pred_add_pellSeq_succ R (by omega : 1 ≤ m + 1 + k)

/-- Over any commutative ring `R`,
`(2 : R) • cartanPell R n + cartanModifiedPell R n = cartanModifiedPell R (n + 1)`. -/
theorem two_smul_cartanPell_add_cartanModifiedPell (R : Type*) [CommRing R] (n : ℕ) :
    (2 : R) • cartanPell R n + cartanModifiedPell R n = cartanModifiedPell R (n + 1) := by
  simpa only [cartanPell_def, cartanModifiedPell_def, one_smul] using
    cartanHoradam_lin_seq (2 : R) 1 n n (n + 1) fun k ↦ by
      simpa only [one_mul, ← pellSeq_def, ← modifiedPellSeq_def, Nat.add_right_comm] using
        two_mul_pellSeq_add_modifiedPellSeq R (n + k)

/-- Over any commutative ring `R`,
`cartanJacobsthal R n + cartanJacobsthalLucas R n = (2 : R) • cartanJacobsthal R (n + 1)`. -/
theorem cartanJacobsthal_add_cartanJacobsthalLucas (R : Type*) [CommRing R] (n : ℕ) :
    cartanJacobsthal R n + cartanJacobsthalLucas R n = (2 : R) • cartanJacobsthal R (n + 1) := by
  simpa only [cartanJacobsthal_def, cartanJacobsthalLucas_def, one_smul] using
    cartanHoradam_lin_smul (1 : R) 1 2 n n (n + 1) fun k ↦ by
      simpa only [one_mul, ← jacobsthalSeq_def, ← jacobsthalLucasSeq_def, Nat.add_right_comm] using
        jacobsthalSeq_add_jacobsthalLucasSeq R (n + k)

/-- Over any commutative ring `R`,
`(3 : R) • cartanJacobsthal R n + cartanJacobsthalLucas R n = (2 : R) ^ (n + 1) • ⟨1, 2, 4, 8⟩`. -/
theorem three_smul_cartanJacobsthal_add_cartanJacobsthalLucas (R : Type*) [CommRing R] (n : ℕ) :
    (3 : R) • cartanJacobsthal R n + cartanJacobsthalLucas R n =
      (2 : R) ^ (n + 1) • ⟨1, 2, 4, 8⟩ := by
  have h (k : ℕ) : (3 : R) * horadam 0 1 1 2 (n + k) + 1 * horadam 2 1 1 2 (n + k) =
      (2 : R) ^ (n + 1) * (2 : R) ^ k := by
    simpa only [one_mul, ← jacobsthalSeq_def, ← jacobsthalLucasSeq_def,
      ← pow_add, add_right_comm] using three_mul_jacobsthalSeq_add_jacobsthalLucasSeq R (n + k)
  rw [cartanJacobsthal_def, cartanJacobsthalLucas_def, ← one_smul R (cartanHoradam 2 1 1 2 n)]
  refine cartanHoradam_lin_eq (3 : R) 1 ?_ ?_ ?_ ?_ <;>
    simp only [QuaternionAlgebra.CartanNumber.re_cartanSMul,
      QuaternionAlgebra.CartanNumber.imI_cartanSMul,
      QuaternionAlgebra.CartanNumber.imJ_cartanSMul,
      QuaternionAlgebra.CartanNumber.imK_cartanSMul, smul_eq_mul]
  · simpa only [pow_zero, Nat.add_zero] using h 0
  · simpa only [pow_one] using h 1
  · simpa only [show (2 : R) ^ 2 = 4 by norm_num] using h 2
  · simpa only [show (2 : R) ^ 3 = 8 by norm_num] using h 3

/-- Exact evaluation over any commutative ring `R` of the left-hand side of Theorem 2.7
(`cartan_horadam.tex`, line 377):
`(3 : R) • CJ_{n+1} + Cj_n = (3 * (2 : R) ^ n) • ⟨1, 2, 4, 8⟩ +
(2 * (-1 : R) ^ n) • ⟨1, -1, 1, -1⟩`. -/
theorem three_smul_cartanJacobsthal_succ_add_cartanJacobsthalLucas (R : Type*) [CommRing R]
    (n : ℕ) :
    (3 : R) • cartanJacobsthal R (n + 1) + cartanJacobsthalLucas R n =
      (3 * (2 : R) ^ n) • ⟨1, 2, 4, 8⟩ + (2 * (-1 : R) ^ n) • ⟨1, -1, 1, -1⟩ := by
  have h (k : ℕ) : (3 : R) * horadam 0 1 1 2 (n + 1 + k) + 1 * horadam 2 1 1 2 (n + k) =
      3 * (2 : R) ^ n * (2 : R) ^ k + 2 * (-1 : R) ^ n * (-1 : R) ^ k := by
    have h1 := three_mul_jacobsthalSeq R (n + 1 + k)
    have h2 := jacobsthalLucasSeq_eq_pow_add R (n + k)
    rw [jacobsthalSeq_def] at h1; rw [jacobsthalLucasSeq_def] at h2
    rw [one_mul, h1, h2]; ring
  rw [cartanJacobsthal_def, cartanJacobsthalLucas_def, ← one_smul R (cartanHoradam 2 1 1 2 n)]
  refine cartanHoradam_lin_eq (3 : R) 1 ?_ ?_ ?_ ?_ <;>
    simp only [QuaternionAlgebra.CartanNumber.re_cartanAdd,
      QuaternionAlgebra.CartanNumber.imI_cartanAdd,
      QuaternionAlgebra.CartanNumber.imJ_cartanAdd,
      QuaternionAlgebra.CartanNumber.imK_cartanAdd,
      QuaternionAlgebra.CartanNumber.re_cartanSMul,
      QuaternionAlgebra.CartanNumber.imI_cartanSMul,
      QuaternionAlgebra.CartanNumber.imJ_cartanSMul,
      QuaternionAlgebra.CartanNumber.imK_cartanSMul, smul_eq_mul]
  · simpa only [pow_zero, mul_one, Nat.add_zero] using h 0
  · simpa only [pow_one] using h 1
  · simpa only [show (2 : R) ^ 2 = 4 by norm_num, show (-1 : R) ^ 2 = 1 by norm_num,
      mul_one] using h 2
  · simpa only [show (2 : R) ^ 3 = 8 by norm_num, show (-1 : R) ^ 3 = -1 by norm_num] using h 3

/-- Over any commutative ring `R` and `1 ≤ n`,
`cartanJacobsthalLucas R (n + 1) + (2 : R) • cartanJacobsthalLucas R (n - 1) =
(9 : R) • cartanJacobsthal R n`. -/
theorem cartanJacobsthalLucas_succ_add_two_smul_pred (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    cartanJacobsthalLucas R (n + 1) + (2 : R) • cartanJacobsthalLucas R (n - 1) =
      (9 : R) • cartanJacobsthal R n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.add_sub_cancel, cartanJacobsthal_def, cartanJacobsthalLucas_def, one_smul] using
    cartanHoradam_lin_smul (1 : R) 2 9 (m + 2) m (m + 1) fun k ↦ by
      simpa only [one_mul, ← jacobsthalSeq_def, ← jacobsthalLucasSeq_def,
        show m + 1 + k - 1 = m + k by omega, show m + 1 + k + 1 = m + 2 + k by omega] using
        jacobsthalLucasSeq_succ_add_two_mul_pred R (by omega : 1 ≤ m + 1 + k)

end CartanSequenceIdentities

/-! ### Conjugates and 2 × 2 matrix representations of Cartan Horadam numbers -/

section ConjugateAndMatrix

/-- Explicit coordinates of the Cartan conjugate `star (cartanHoradam a b p q n)`. -/
theorem star_cartanHoradam {R : Type*} [CommRing R] (a b p q : R) (n : ℕ) :
    star (cartanHoradam a b p q n) =
      ⟨horadam a b p q n, -horadam a b p q (n + 1),
        -horadam a b p q (n + 2), -horadam a b p q (n + 3)⟩ := by
  rw [QuaternionAlgebra.CartanNumber.cartan_star_def]
  rfl

/-- Explicit coordinates of the Cartan conjugate `star (cartanPell R n)`. -/
theorem star_cartanPell (R : Type*) [CommRing R] (n : ℕ) :
    star (cartanPell R n) =
      ⟨pellSeq R n, -pellSeq R (n + 1), -pellSeq R (n + 2), -pellSeq R (n + 3)⟩ := by
  simpa only [cartanPell_def, ← pellSeq_def] using star_cartanHoradam (0 : R) 1 2 1 n

/-- Explicit coordinates of the Cartan conjugate `star (cartanJacobsthal R n)`. -/
theorem star_cartanJacobsthal (R : Type*) [CommRing R] (n : ℕ) :
    star (cartanJacobsthal R n) =
      ⟨jacobsthalSeq R n, -jacobsthalSeq R (n + 1),
        -jacobsthalSeq R (n + 2), -jacobsthalSeq R (n + 3)⟩ := by
  simpa only [cartanJacobsthal_def, ← jacobsthalSeq_def] using star_cartanHoradam (0 : R) 1 1 2 n

/-- Explicit coordinates of the Cartan conjugate `star (cartanPellLucas R n)`. -/
theorem star_cartanPellLucas (R : Type*) [CommRing R] (n : ℕ) :
    star (cartanPellLucas R n) =
      ⟨pellLucasSeq R n, -pellLucasSeq R (n + 1),
        -pellLucasSeq R (n + 2), -pellLucasSeq R (n + 3)⟩ := by
  simpa only [cartanPellLucas_def, ← pellLucasSeq_def] using star_cartanHoradam (2 : R) 1 2 1 n

/-- Explicit coordinates of the Cartan conjugate `star (cartanJacobsthalLucas R n)`. -/
theorem star_cartanJacobsthalLucas (R : Type*) [CommRing R] (n : ℕ) :
    star (cartanJacobsthalLucas R n) =
      ⟨jacobsthalLucasSeq R n, -jacobsthalLucasSeq R (n + 1),
        -jacobsthalLucasSeq R (n + 2), -jacobsthalLucasSeq R (n + 3)⟩ := by
  simpa only [cartanJacobsthalLucas_def, ← jacobsthalLucasSeq_def] using
    star_cartanHoradam (2 : R) 1 1 2 n

/-- Explicit `2 × 2` matrix representation `CartanNumber.toMatrixField (cartanHoradam a b p q n)`
over any field `K` with `NeZero (2 : K)`. -/
theorem toMatrixField_cartanHoradam {K : Type*} [Field K] [NeZero (2 : K)]
    (a b p q : K) (n : ℕ) :
    CartanNumber.toMatrixField (cartanHoradam a b p q n) =
      Matrix.of
        ![![horadam a b p q n + horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2,
            horadam a b p q (n + 1) - horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2],
          ![horadam a b p q (n + 1) + horadam a b p q (n + 2) - horadam a b p q (n + 3) / 2,
            horadam a b p q n - horadam a b p q (n + 2) - horadam a b p q (n + 3) / 2]] := by rfl

/-- Explicit `2 × 2` matrix representation of `cartanPell K n` over any field `K` with
`NeZero (2 : K)`. -/
theorem toMatrixField_cartanPell (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    CartanNumber.toMatrixField (cartanPell K n) =
      Matrix.of
        ![![pellSeq K n + pellSeq K (n + 2) + pellSeq K (n + 3) / 2,
            pellSeq K (n + 1) - pellSeq K (n + 2) + pellSeq K (n + 3) / 2],
          ![pellSeq K (n + 1) + pellSeq K (n + 2) - pellSeq K (n + 3) / 2,
            pellSeq K n - pellSeq K (n + 2) - pellSeq K (n + 3) / 2]] := by
  simpa only [cartanPell_def, ← pellSeq_def] using toMatrixField_cartanHoradam (0 : K) 1 2 1 n

/-- Explicit `2 × 2` matrix representation of `cartanJacobsthal K n` over any field `K` with
`NeZero (2 : K)`. -/
theorem toMatrixField_cartanJacobsthal (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    CartanNumber.toMatrixField (cartanJacobsthal K n) =
      Matrix.of
        ![![jacobsthalSeq K n + jacobsthalSeq K (n + 2) + jacobsthalSeq K (n + 3) / 2,
            jacobsthalSeq K (n + 1) - jacobsthalSeq K (n + 2) + jacobsthalSeq K (n + 3) / 2],
          ![jacobsthalSeq K (n + 1) + jacobsthalSeq K (n + 2) - jacobsthalSeq K (n + 3) / 2,
            jacobsthalSeq K n - jacobsthalSeq K (n + 2) - jacobsthalSeq K (n + 3) / 2]] := by
  simpa only [cartanJacobsthal_def, ← jacobsthalSeq_def] using
    toMatrixField_cartanHoradam (0 : K) 1 1 2 n

/-- Explicit `2 × 2` matrix representation of `cartanPellLucas K n` over any field `K` with
`NeZero (2 : K)`. -/
theorem toMatrixField_cartanPellLucas (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    CartanNumber.toMatrixField (cartanPellLucas K n) =
      Matrix.of
        ![![pellLucasSeq K n + pellLucasSeq K (n + 2) + pellLucasSeq K (n + 3) / 2,
            pellLucasSeq K (n + 1) - pellLucasSeq K (n + 2) + pellLucasSeq K (n + 3) / 2],
          ![pellLucasSeq K (n + 1) + pellLucasSeq K (n + 2) - pellLucasSeq K (n + 3) / 2,
            pellLucasSeq K n - pellLucasSeq K (n + 2) - pellLucasSeq K (n + 3) / 2]] := by
  simpa only [cartanPellLucas_def, ← pellLucasSeq_def] using
    toMatrixField_cartanHoradam (2 : K) 1 2 1 n

/-- Explicit `2 × 2` matrix representation of `cartanJacobsthalLucas K n` over any field `K` with
`NeZero (2 : K)`. -/
theorem toMatrixField_cartanJacobsthalLucas (K : Type*) [Field K] [NeZero (2 : K)] (n : ℕ) :
    CartanNumber.toMatrixField (cartanJacobsthalLucas K n) =
      Matrix.of
        ![![jacobsthalLucasSeq K n + jacobsthalLucasSeq K (n + 2) +
              jacobsthalLucasSeq K (n + 3) / 2,
            jacobsthalLucasSeq K (n + 1) - jacobsthalLucasSeq K (n + 2) +
              jacobsthalLucasSeq K (n + 3) / 2],
          ![jacobsthalLucasSeq K (n + 1) + jacobsthalLucasSeq K (n + 2) -
              jacobsthalLucasSeq K (n + 3) / 2,
            jacobsthalLucasSeq K n - jacobsthalLucasSeq K (n + 2) -
              jacobsthalLucasSeq K (n + 3) / 2]] := by
  simpa only [cartanJacobsthalLucas_def, ← jacobsthalLucasSeq_def] using
    toMatrixField_cartanHoradam (2 : K) 1 1 2 n

/-- Determinant of the `2 × 2` matrix representation of `cartanHoradam a b p q n`. -/
theorem det_toMatrixField_cartanHoradam {K : Type*} [Field K] [NeZero (2 : K)]
    (a b p q : K) (n : ℕ) :
    (CartanNumber.toMatrixField (cartanHoradam a b p q n)).det =
      horadam a b p q n ^ 2 - horadam a b p q (n + 1) ^ 2 -
        2 * horadam a b p q (n + 2) * horadam a b p q (n + 3) := by
  rw [CartanNumber.det_toMatrixField]
  exact QuaternionAlgebra.CartanNumber.cartanCharacter_def _

end ConjugateAndMatrix

/-! ### Binet formulas for Cartan Horadam numbers -/

section CartanBinet

/-- **Real Binet formula for `cartanHoradam`.** Whenever `0 < p ^ 2 + 4 * q`,
`cartanHoradam a b p q n = α ^ n • X + β ^ n • Y` with `α = horadamRootPlus p q`,
`β = horadamRootMinus p q`, `X = (1 / (2 * √d)) • (2 • CW_1 - p • CW_0 + √d • CW_0)`, and
`Y = (1 / (2 * √d)) • ((√d + p) • CW_0 - 2 • CW_1)`. -/
theorem cartanHoradam_real_eq_binet (a b : ℝ) {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    cartanHoradam a b p q n =
      (horadamRootPlus p q ^ n) •
          ((1 / (2 * Real.sqrt (p ^ 2 + 4 * q))) •
            ((2 : ℝ) • cartanHoradam a b p q 1 - p • cartanHoradam a b p q 0 +
              Real.sqrt (p ^ 2 + 4 * q) • cartanHoradam a b p q 0)) +
        (horadamRootMinus p q ^ n) •
          ((1 / (2 * Real.sqrt (p ^ 2 + 4 * q))) •
            ((Real.sqrt (p ^ 2 + 4 * q) + p) • cartanHoradam a b p q 0 -
              (2 : ℝ) • cartanHoradam a b p q 1)) := by
  ext <;> simp only [QuaternionAlgebra.CartanNumber.re_cartanAdd,
    QuaternionAlgebra.CartanNumber.imI_cartanAdd, QuaternionAlgebra.CartanNumber.imJ_cartanAdd,
    QuaternionAlgebra.CartanNumber.imK_cartanAdd, QuaternionAlgebra.CartanNumber.re_cartanSub,
    QuaternionAlgebra.CartanNumber.imI_cartanSub, QuaternionAlgebra.CartanNumber.imJ_cartanSub,
    QuaternionAlgebra.CartanNumber.imK_cartanSub, QuaternionAlgebra.CartanNumber.re_cartanSMul,
    QuaternionAlgebra.CartanNumber.imI_cartanSMul, QuaternionAlgebra.CartanNumber.imJ_cartanSMul,
    QuaternionAlgebra.CartanNumber.imK_cartanSMul, re_cartanHoradam, imI_cartanHoradam,
    imJ_cartanHoradam, imK_cartanHoradam, smul_eq_mul]
  · rw [horadam_real_eq_binet a b hΔ n]; simp [horadam_zero, horadam_one]; ring
  · rw [horadam_real_add_eq_binet a b hΔ n 1]; simp [horadam_zero, horadam_one]; ring
  · rw [horadam_real_add_eq_binet a b hΔ n 2]; simp [horadam_zero, horadam_one]; ring
  · rw [horadam_real_add_eq_binet a b hΔ n 3]; simp [horadam_zero, horadam_one]; ring

/-- **Complex Binet formula for `cartanHoradam`.** Given `p ^ 2 + 4 * q ≠ 0` and
`s ^ 2 = p ^ 2 + 4 * q`, `cartanHoradam a b p q n` is given in terms of `(p + s) / 2` and
`(p - s) / 2`. -/
theorem cartanHoradam_complex_eq_binet (a b : ℂ) {p q s : ℂ} (hΔ : p ^ 2 + 4 * q ≠ 0)
    (hs_sq : s ^ 2 = p ^ 2 + 4 * q) (n : ℕ) :
    cartanHoradam a b p q n =
      (((p + s) / 2) ^ n) •
          ((1 / (2 * s)) •
            ((2 : ℂ) • cartanHoradam a b p q 1 - p • cartanHoradam a b p q 0 +
              s • cartanHoradam a b p q 0)) +
        (((p - s) / 2) ^ n) •
          ((1 / (2 * s)) •
            ((s + p) • cartanHoradam a b p q 0 - (2 : ℂ) • cartanHoradam a b p q 1)) := by
  ext <;> simp only [QuaternionAlgebra.CartanNumber.re_cartanAdd,
    QuaternionAlgebra.CartanNumber.imI_cartanAdd, QuaternionAlgebra.CartanNumber.imJ_cartanAdd,
    QuaternionAlgebra.CartanNumber.imK_cartanAdd, QuaternionAlgebra.CartanNumber.re_cartanSub,
    QuaternionAlgebra.CartanNumber.imI_cartanSub, QuaternionAlgebra.CartanNumber.imJ_cartanSub,
    QuaternionAlgebra.CartanNumber.imK_cartanSub, QuaternionAlgebra.CartanNumber.re_cartanSMul,
    QuaternionAlgebra.CartanNumber.imI_cartanSMul, QuaternionAlgebra.CartanNumber.imJ_cartanSMul,
    QuaternionAlgebra.CartanNumber.imK_cartanSMul, re_cartanHoradam, imI_cartanHoradam,
    imJ_cartanHoradam, imK_cartanHoradam, smul_eq_mul]
  · rw [horadam_complex_eq_binet a b hΔ hs_sq n]; simp [horadam_zero, horadam_one]; ring
  · rw [horadam_complex_add_eq_binet a b hΔ hs_sq n 1]; simp [horadam_zero, horadam_one]; ring
  · rw [horadam_complex_add_eq_binet a b hΔ hs_sq n 2]; simp [horadam_zero, horadam_one]; ring
  · rw [horadam_complex_add_eq_binet a b hΔ hs_sq n 3]; simp [horadam_zero, horadam_one]; ring

private lemma horadamRoot_two_one :
    horadamRootPlus (2 : ℝ) 1 = 1 + Real.sqrt 2 ∧
      horadamRootMinus (2 : ℝ) 1 = 1 - Real.sqrt 2 ∧
      Real.sqrt ((2 : ℝ) ^ 2 + 4 * 1) = 2 * Real.sqrt 2 := by
  have h8 : Real.sqrt ((2 : ℝ) ^ 2 + 4 * 1) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, h8⟩ <;> [rw [horadamRootPlus_def, h8]; rw [horadamRootMinus_def, h8]] <;> ring

private lemma horadamRoot_one_two :
    horadamRootPlus (1 : ℝ) 2 = 2 ∧ horadamRootMinus (1 : ℝ) 2 = -1 ∧
      Real.sqrt ((1 : ℝ) ^ 2 + 4 * 2) = 3 := by
  have h9 : Real.sqrt ((1 : ℝ) ^ 2 + 4 * 2) = 3 := by
    rw [show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, h9⟩ <;> [rw [horadamRootPlus_def, h9]; rw [horadamRootMinus_def, h9]] <;>
    norm_num

/-- **Binet formula for Cartan Pell numbers `CP_n` over `ℝ`.** -/
theorem cartanPell_real_eq_binet (n : ℕ) :
    cartanPell ℝ n =
      ((1 + Real.sqrt 2) ^ n) •
          ((1 / (2 * Real.sqrt 2)) •
            ⟨1, 1 + Real.sqrt 2, 3 + 2 * Real.sqrt 2, 7 + 5 * Real.sqrt 2⟩) +
        ((1 - Real.sqrt 2) ^ n) •
          ((1 / (2 * Real.sqrt 2)) •
            ⟨-1, Real.sqrt 2 - 1, -3 + 2 * Real.sqrt 2, -7 + 5 * Real.sqrt 2⟩) := by
  obtain ⟨hp, hm, h8⟩ := horadamRoot_two_one
  have h0 : cartanHoradam (0 : ℝ) 1 2 1 0 = ⟨0, 1, 2, 5⟩ := cartanPell_zero ℝ
  have h1 : cartanHoradam (0 : ℝ) 1 2 1 1 = ⟨1, 2, 5, 12⟩ := cartanPell_one ℝ
  rw [cartanPell_def, cartanHoradam_real_eq_binet 0 1 (by norm_num) n, hp, hm, h8, h0, h1]
  ext <;> simp [QuaternionAlgebra.CartanNumber.cartan_smul_def] <;> ring

/-- **Binet formula for Cartan Jacobsthal numbers `CJ_n` over `ℝ`.** -/
theorem cartanJacobsthal_real_eq_binet (n : ℕ) :
    cartanJacobsthal ℝ n =
      ((2 : ℝ) ^ n) • ((1 / 3 : ℝ) • ⟨1, 2, 4, 8⟩) +
        ((-1 : ℝ) ^ n) • ((1 / 3 : ℝ) • ⟨-1, 1, -1, 1⟩) := by
  obtain ⟨hp, hm, h9⟩ := horadamRoot_one_two
  have h0 : cartanHoradam (0 : ℝ) 1 1 2 0 = ⟨0, 1, 1, 3⟩ := cartanJacobsthal_zero ℝ
  have h1 : cartanHoradam (0 : ℝ) 1 1 2 1 = ⟨1, 1, 3, 5⟩ := cartanJacobsthal_one ℝ
  rw [cartanJacobsthal_def, cartanHoradam_real_eq_binet 0 1 (by norm_num) n, hp, hm, h9, h0, h1]
  ext <;> simp [QuaternionAlgebra.CartanNumber.cartan_smul_def] <;> ring

/-- **Binet formula for Cartan Pell--Lucas numbers `Cp_n` over `ℝ`.** -/
theorem cartanPellLucas_real_eq_binet (n : ℕ) :
    cartanPellLucas ℝ n =
      ((1 + Real.sqrt 2) ^ n) •
          ((1 / (2 * Real.sqrt 2)) •
            ⟨-1 + 2 * Real.sqrt 2, 3 + Real.sqrt 2,
              5 + 4 * Real.sqrt 2, 13 + 9 * Real.sqrt 2⟩) +
        ((1 - Real.sqrt 2) ^ n) •
          ((1 / (2 * Real.sqrt 2)) •
            ⟨1 + 2 * Real.sqrt 2, -3 + Real.sqrt 2,
              -5 + 4 * Real.sqrt 2, -13 + 9 * Real.sqrt 2⟩) := by
  obtain ⟨hp, hm, h8⟩ := horadamRoot_two_one
  have h0 : cartanHoradam (2 : ℝ) 1 2 1 0 = ⟨2, 1, 4, 9⟩ := cartanPellLucas_zero ℝ
  have h1 : cartanHoradam (2 : ℝ) 1 2 1 1 = ⟨1, 4, 9, 22⟩ := cartanPellLucas_one ℝ
  rw [cartanPellLucas_def, cartanHoradam_real_eq_binet 2 1 (by norm_num) n, hp, hm, h8, h0, h1]
  ext <;> simp [QuaternionAlgebra.CartanNumber.cartan_smul_def] <;> ring

/-- **Binet formula for companion Cartan Pell--Lucas numbers `cartanPellCompanion ℝ n`.**
Accounts for the coefficients `A^*` and `B^*` in Theorem 2.11 (`cartan_horadam.tex`,
lines 626–627), which correspond to initial values `(2, 2, 2, 1)`. -/
theorem cartanPellCompanion_real_eq_binet (n : ℕ) :
    cartanPellCompanion ℝ n =
      ((1 + Real.sqrt 2) ^ n) •
          ⟨1, 1 + Real.sqrt 2, 3 + 2 * Real.sqrt 2, 7 + 5 * Real.sqrt 2⟩ +
        ((1 - Real.sqrt 2) ^ n) •
          ⟨1, 1 - Real.sqrt 2, 3 - 2 * Real.sqrt 2, 7 - 5 * Real.sqrt 2⟩ := by
  obtain ⟨hp, hm, h8⟩ := horadamRoot_two_one
  have h0 : cartanHoradam (2 : ℝ) 2 2 1 0 = ⟨2, 2, 6, 14⟩ := by
    rw [cartanHoradam_zero]; ext <;> simp <;> norm_num
  have h1 : cartanHoradam (2 : ℝ) 2 2 1 1 = ⟨2, 6, 14, 34⟩ := by
    rw [cartanHoradam_one]; ext <;> simp <;> norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [cartanPellCompanion_def, cartanHoradam_real_eq_binet 2 2 (by norm_num) n, hp, hm, h8, h0, h1]
  ext <;> simp [QuaternionAlgebra.CartanNumber.cartan_smul_def] <;> field_simp <;> ring_nf <;>
    simp only [hsq] <;> ring

/-- **Binet formula for Cartan Jacobsthal--Lucas numbers `Cj_n` over `ℝ`.** -/
theorem cartanJacobsthalLucas_real_eq_binet (n : ℕ) :
    cartanJacobsthalLucas ℝ n =
      ((2 : ℝ) ^ n) • ⟨1, 2, 4, 8⟩ + ((-1 : ℝ) ^ n) • ⟨1, -1, 1, -1⟩ := by
  obtain ⟨hp, hm, h9⟩ := horadamRoot_one_two
  have h0 : cartanHoradam (2 : ℝ) 1 1 2 0 = ⟨2, 1, 5, 7⟩ := cartanJacobsthalLucas_zero ℝ
  have h1 : cartanHoradam (2 : ℝ) 1 1 2 1 = ⟨1, 5, 7, 17⟩ := cartanJacobsthalLucas_one ℝ
  rw [cartanJacobsthalLucas_def, cartanHoradam_real_eq_binet 2 1 (by norm_num) n, hp, hm, h9, h0,
    h1]
  ext <;> simp [QuaternionAlgebra.CartanNumber.cartan_smul_def] <;> ring

end CartanBinet

/-! ### Convergent generating functions for Cartan Horadam sequences -/

section CartanGeneratingFunction

private theorem tsum_cartanHoradam_coords {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b p q x : 𝕜) (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    (∑' n : ℕ, horadam a b p q n * x ^ n) =
        (a + (b - p * a) * x) / (1 - p * x - q * x ^ 2) ∧
      (∑' n : ℕ, horadam a b p q (n + 1) * x ^ n) =
        (horadam a b p q 1 + (horadam a b p q 2 - p * horadam a b p q 1) * x) /
          (1 - p * x - q * x ^ 2) ∧
      (∑' n : ℕ, horadam a b p q (n + 2) * x ^ n) =
        (horadam a b p q 2 + (horadam a b p q 3 - p * horadam a b p q 2) * x) /
          (1 - p * x - q * x ^ 2) ∧
      (∑' n : ℕ, horadam a b p q (n + 3) * x ^ n) =
        (horadam a b p q 3 + (horadam a b p q 4 - p * horadam a b p q 3) * x) /
          (1 - p * x - q * x ^ 2) :=
  ⟨tsum_horadam_mul_pow a b p q x hx, tsum_horadam_add_mul_pow a b p q x 1 hx,
    tsum_horadam_add_mul_pow a b p q x 2 hx, tsum_horadam_add_mul_pow a b p q x 3 hx⟩

/-- **Convergent generating function for `cartanHoradam` on `‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1`.**
Over any complete normed field `𝕜`, the coordinatewise generating series of `cartanHoradam a b p q`
equals `(1 - p * x - q * x ^ 2)⁻¹ • (CW_0 + x • (CW_1 - p • CW_0))`. -/
theorem tsum_cartanHoradam_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b p q x : 𝕜) (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    (⟨∑' n : ℕ, horadam a b p q n * x ^ n,
      ∑' n : ℕ, horadam a b p q (n + 1) * x ^ n,
      ∑' n : ℕ, horadam a b p q (n + 2) * x ^ n,
      ∑' n : ℕ, horadam a b p q (n + 3) * x ^ n⟩ : CartanNumber 𝕜) =
      (1 - p * x - q * x ^ 2)⁻¹ •
        (cartanHoradam a b p q 0 +
          x • (cartanHoradam a b p q 1 - p • cartanHoradam a b p q 0)) := by
  obtain ⟨h0, h1, h2, h3⟩ := tsum_cartanHoradam_coords a b p q x hx
  rw [h0, h1, h2, h3]
  ext <;> simp [QuaternionAlgebra.CartanNumber.cartan_smul_def, horadam_zero, horadam_one,
    div_eq_inv_mul] <;> ring

/-- Cleared-denominator form of `tsum_cartanHoradam_mul_pow`. -/
theorem mul_tsum_cartanHoradam_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b p q x : 𝕜) (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    (1 - p * x - q * x ^ 2) •
        (⟨∑' n : ℕ, horadam a b p q n * x ^ n,
          ∑' n : ℕ, horadam a b p q (n + 1) * x ^ n,
          ∑' n : ℕ, horadam a b p q (n + 2) * x ^ n,
          ∑' n : ℕ, horadam a b p q (n + 3) * x ^ n⟩ : CartanNumber 𝕜) =
      cartanHoradam a b p q 0 +
        x • (cartanHoradam a b p q 1 - p • cartanHoradam a b p q 0) := by
  rw [tsum_cartanHoradam_mul_pow a b p q x hx, ← mul_smul,
    mul_inv_cancel₀ (one_sub_ne_zero_of_norm_mul_add_lt_one hx), one_smul]

private lemma tsum_cartanHoradam_real_eq {a b p q : ℝ} {s : ℕ → ℝ}
    (hs : ∀ n, s n = horadam a b p q n) (q0 q1 d : CartanNumber ℝ)
    (h0 : cartanHoradam a b p q 0 = q0) (h1 : cartanHoradam a b p q 1 = q1)
    (hd : q1 - p • q0 = d) (x : ℝ) (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    (⟨∑' n : ℕ, s n * x ^ n, ∑' n : ℕ, s (n + 1) * x ^ n,
      ∑' n : ℕ, s (n + 2) * x ^ n, ∑' n : ℕ, s (n + 3) * x ^ n⟩ : CartanNumber ℝ) =
      (1 - p * x - q * x ^ 2)⁻¹ • (q0 + x • d) := by
  have h := tsum_cartanHoradam_mul_pow a b p q x hx
  simpa only [hs, h0, h1, hd] using h

/-- **Generating function for Cartan Pell numbers `CP_n` on `2 * |x| + |x| ^ 2 < 1`.** -/
theorem tsum_cartanPell_mul_pow (x : ℝ) (hx : 2 * |x| + |x| ^ 2 < 1) :
    (⟨∑' n : ℕ, pellSeq ℝ n * x ^ n,
      ∑' n : ℕ, pellSeq ℝ (n + 1) * x ^ n,
      ∑' n : ℕ, pellSeq ℝ (n + 2) * x ^ n,
      ∑' n : ℕ, pellSeq ℝ (n + 3) * x ^ n⟩ : CartanNumber ℝ) =
      (1 - 2 * x - x ^ 2)⁻¹ • (⟨0, 1, 2, 5⟩ + x • ⟨1, 0, 1, 2⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_real_eq (pellSeq_def ℝ) ⟨0, 1, 2, 5⟩ ⟨1, 2, 5, 12⟩ ⟨1, 0, 1, 2⟩
      (cartanPell_zero ℝ) (cartanPell_one ℝ) (by ext <;> simp <;> norm_num) x
      (by simpa [Real.norm_eq_abs] using hx)

/-- **Generating function for Cartan Jacobsthal numbers `CJ_n` on `|x| + 2 * |x| ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthal_mul_pow (x : ℝ) (hx : |x| + 2 * |x| ^ 2 < 1) :
    (⟨∑' n : ℕ, jacobsthalSeq ℝ n * x ^ n,
      ∑' n : ℕ, jacobsthalSeq ℝ (n + 1) * x ^ n,
      ∑' n : ℕ, jacobsthalSeq ℝ (n + 2) * x ^ n,
      ∑' n : ℕ, jacobsthalSeq ℝ (n + 3) * x ^ n⟩ : CartanNumber ℝ) =
      (1 - x - 2 * x ^ 2)⁻¹ • (⟨0, 1, 1, 3⟩ + x • ⟨1, 0, 2, 2⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_real_eq (jacobsthalSeq_def ℝ) ⟨0, 1, 1, 3⟩ ⟨1, 1, 3, 5⟩ ⟨1, 0, 2, 2⟩
      (cartanJacobsthal_zero ℝ) (cartanJacobsthal_one ℝ) (by ext <;> simp <;> norm_num) x
      (by simpa [Real.norm_eq_abs] using hx)

/-- **Generating function for Cartan Pell--Lucas numbers `Cp_n` on `2 * |x| + |x| ^ 2 < 1`.** -/
theorem tsum_cartanPellLucas_mul_pow (x : ℝ) (hx : 2 * |x| + |x| ^ 2 < 1) :
    (⟨∑' n : ℕ, pellLucasSeq ℝ n * x ^ n,
      ∑' n : ℕ, pellLucasSeq ℝ (n + 1) * x ^ n,
      ∑' n : ℕ, pellLucasSeq ℝ (n + 2) * x ^ n,
      ∑' n : ℕ, pellLucasSeq ℝ (n + 3) * x ^ n⟩ : CartanNumber ℝ) =
      (1 - 2 * x - x ^ 2)⁻¹ • (⟨2, 1, 4, 9⟩ + x • ⟨-3, 2, 1, 4⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_real_eq (pellLucasSeq_def ℝ) ⟨2, 1, 4, 9⟩ ⟨1, 4, 9, 22⟩ ⟨-3, 2, 1, 4⟩
      (cartanPellLucas_zero ℝ) (cartanPellLucas_one ℝ) (by ext <;> simp <;> norm_num) x
      (by simpa [Real.norm_eq_abs] using hx)

/-- **Generating function for Cartan Jacobsthal--Lucas numbers `Cj_n` on
`|x| + 2 * |x| ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthalLucas_mul_pow (x : ℝ) (hx : |x| + 2 * |x| ^ 2 < 1) :
    (⟨∑' n : ℕ, jacobsthalLucasSeq ℝ n * x ^ n,
      ∑' n : ℕ, jacobsthalLucasSeq ℝ (n + 1) * x ^ n,
      ∑' n : ℕ, jacobsthalLucasSeq ℝ (n + 2) * x ^ n,
      ∑' n : ℕ, jacobsthalLucasSeq ℝ (n + 3) * x ^ n⟩ : CartanNumber ℝ) =
      (1 - x - 2 * x ^ 2)⁻¹ • (⟨2, 1, 5, 7⟩ + x • ⟨-1, 4, 2, 10⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_real_eq (jacobsthalLucasSeq_def ℝ) ⟨2, 1, 5, 7⟩ ⟨1, 5, 7, 17⟩
      ⟨-1, 4, 2, 10⟩ (cartanJacobsthalLucas_zero ℝ) (cartanJacobsthalLucas_one ℝ)
      (by ext <;> simp <;> norm_num) x (by simpa [Real.norm_eq_abs] using hx)

/-- **Formal power series generating function for `cartanHoradam` in `CartanNumber R⟦X⟧`.**
Over any commutative ring `R` (without any convergence hypothesis), multiplying the coordinatewise
generating series of `cartanHoradam a b p q` by `1 - p X - q X^2` yields
`CW_0 + X • (CW_1 - p • CW_0)`. -/
theorem denom_mul_mk_cartanHoradam {R : Type*} [CommRing R] (a b p q : R) :
    ((1 - Polynomial.C p * Polynomial.X - Polynomial.C q * Polynomial.X ^ 2 : Polynomial R) :
        PowerSeries R) •
      (⟨PowerSeries.mk (horadam a b p q),
        PowerSeries.mk (fun n ↦ horadam a b p q (n + 1)),
        PowerSeries.mk (fun n ↦ horadam a b p q (n + 2)),
        PowerSeries.mk (fun n ↦ horadam a b p q (n + 3))⟩ :
          CartanNumber (PowerSeries R)) =
      CartanNumber.map (PowerSeries.C : R →+* PowerSeries R) (cartanHoradam a b p q 0) +
        (PowerSeries.X : PowerSeries R) •
          CartanNumber.map (PowerSeries.C : R →+* PowerSeries R)
            (cartanHoradam a b p q 1 - p • cartanHoradam a b p q 0) := by
  have h0 := denom_mul_mk_horadam a b p q
  have h1 := denom_mul_mk_horadam_add a b p q 1
  have h2 := denom_mul_mk_horadam_add a b p q 2
  have h3 := denom_mul_mk_horadam_add a b p q 3
  apply QuaternionAlgebra.CartanNumber.ext <;>
    simp only [QuaternionAlgebra.CartanNumber.re_cartanSMul,
      QuaternionAlgebra.CartanNumber.imI_cartanSMul,
      QuaternionAlgebra.CartanNumber.imJ_cartanSMul,
      QuaternionAlgebra.CartanNumber.imK_cartanSMul,
      QuaternionAlgebra.CartanNumber.re_cartanAdd,
      QuaternionAlgebra.CartanNumber.imI_cartanAdd,
      QuaternionAlgebra.CartanNumber.imJ_cartanAdd,
      QuaternionAlgebra.CartanNumber.imK_cartanAdd,
      QuaternionAlgebra.CartanNumber.re_cartanNumberMap,
      QuaternionAlgebra.CartanNumber.imI_cartanNumberMap,
      QuaternionAlgebra.CartanNumber.imJ_cartanNumberMap,
      QuaternionAlgebra.CartanNumber.imK_cartanNumberMap,
      QuaternionAlgebra.CartanNumber.re_cartanSub,
      QuaternionAlgebra.CartanNumber.imI_cartanSub,
      QuaternionAlgebra.CartanNumber.imJ_cartanSub,
      QuaternionAlgebra.CartanNumber.imK_cartanSub,
      re_cartanHoradam, imI_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam, smul_eq_mul]
  · rw [h0]
    simp only [horadam_zero, horadam_one, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_C,
      Polynomial.coe_mul, Polynomial.coe_X, map_sub, map_mul]
    ring
  · rw [h1]
    simp only [Nat.zero_add, Nat.reduceAdd, horadam_zero, horadam_one, Polynomial.coe_add,
      Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_X, map_sub,
      map_mul, horadam_add_two]
    ring
  · rw [h2]
    simp only [Nat.zero_add, Nat.reduceAdd, horadam_zero, horadam_one, Polynomial.coe_add,
      Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_X, map_sub,
      map_mul, horadam_add_two]
    ring
  · rw [h3]
    simp only [Nat.zero_add, Nat.reduceAdd, horadam_zero, horadam_one, Polynomial.coe_add,
      Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_X, map_sub,
      map_mul, horadam_add_two]
    ring

private lemma tsum_cartanHoradam_complex_eq {a b p q : ℂ} {s : ℕ → ℂ}
    (hs : ∀ n, s n = horadam a b p q n) (q0 q1 d : CartanNumber ℂ)
    (h0 : cartanHoradam a b p q 0 = q0) (h1 : cartanHoradam a b p q 1 = q1)
    (hd : q1 - p • q0 = d) (x : ℂ) (hx : ‖p‖ * ‖x‖ + ‖q‖ * ‖x‖ ^ 2 < 1) :
    (⟨∑' n : ℕ, s n * x ^ n, ∑' n : ℕ, s (n + 1) * x ^ n,
      ∑' n : ℕ, s (n + 2) * x ^ n, ∑' n : ℕ, s (n + 3) * x ^ n⟩ : CartanNumber ℂ) =
      (1 - p * x - q * x ^ 2)⁻¹ • (q0 + x • d) := by
  have h := tsum_cartanHoradam_mul_pow a b p q x hx
  simpa only [hs, h0, h1, hd] using h

/-- **Complex generating function for Cartan Pell numbers `CP_n` on
`2 * ‖x‖ + ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanPell_mul_pow_complex (x : ℂ) (hx : 2 * ‖x‖ + ‖x‖ ^ 2 < 1) :
    (⟨∑' n : ℕ, pellSeq ℂ n * x ^ n,
      ∑' n : ℕ, pellSeq ℂ (n + 1) * x ^ n,
      ∑' n : ℕ, pellSeq ℂ (n + 2) * x ^ n,
      ∑' n : ℕ, pellSeq ℂ (n + 3) * x ^ n⟩ : CartanNumber ℂ) =
      (1 - 2 * x - x ^ 2)⁻¹ • (⟨0, 1, 2, 5⟩ + x • ⟨1, 0, 1, 2⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_complex_eq (pellSeq_def ℂ) ⟨0, 1, 2, 5⟩ ⟨1, 2, 5, 12⟩ ⟨1, 0, 1, 2⟩
      (cartanPell_zero ℂ) (cartanPell_one ℂ) (by ext <;> simp <;> norm_num) x
      (by simpa using hx)

/-- **Complex generating function for Cartan Jacobsthal numbers `CJ_n` on
`‖x‖ + 2 * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthal_mul_pow_complex (x : ℂ) (hx : ‖x‖ + 2 * ‖x‖ ^ 2 < 1) :
    (⟨∑' n : ℕ, jacobsthalSeq ℂ n * x ^ n,
      ∑' n : ℕ, jacobsthalSeq ℂ (n + 1) * x ^ n,
      ∑' n : ℕ, jacobsthalSeq ℂ (n + 2) * x ^ n,
      ∑' n : ℕ, jacobsthalSeq ℂ (n + 3) * x ^ n⟩ : CartanNumber ℂ) =
      (1 - x - 2 * x ^ 2)⁻¹ • (⟨0, 1, 1, 3⟩ + x • ⟨1, 0, 2, 2⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_complex_eq (jacobsthalSeq_def ℂ) ⟨0, 1, 1, 3⟩ ⟨1, 1, 3, 5⟩ ⟨1, 0, 2, 2⟩
      (cartanJacobsthal_zero ℂ) (cartanJacobsthal_one ℂ) (by ext <;> simp <;> norm_num) x
      (by simpa using hx)

/-- **Complex generating function for Cartan Pell--Lucas numbers `Cp_n` on
`2 * ‖x‖ + ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanPellLucas_mul_pow_complex (x : ℂ) (hx : 2 * ‖x‖ + ‖x‖ ^ 2 < 1) :
    (⟨∑' n : ℕ, pellLucasSeq ℂ n * x ^ n,
      ∑' n : ℕ, pellLucasSeq ℂ (n + 1) * x ^ n,
      ∑' n : ℕ, pellLucasSeq ℂ (n + 2) * x ^ n,
      ∑' n : ℕ, pellLucasSeq ℂ (n + 3) * x ^ n⟩ : CartanNumber ℂ) =
      (1 - 2 * x - x ^ 2)⁻¹ • (⟨2, 1, 4, 9⟩ + x • ⟨-3, 2, 1, 4⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_complex_eq (pellLucasSeq_def ℂ) ⟨2, 1, 4, 9⟩ ⟨1, 4, 9, 22⟩ ⟨-3, 2, 1, 4⟩
      (cartanPellLucas_zero ℂ) (cartanPellLucas_one ℂ) (by ext <;> simp <;> norm_num) x
      (by simpa using hx)

/-- **Complex generating function for Cartan Jacobsthal--Lucas numbers `Cj_n` on
`‖x‖ + 2 * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthalLucas_mul_pow_complex (x : ℂ) (hx : ‖x‖ + 2 * ‖x‖ ^ 2 < 1) :
    (⟨∑' n : ℕ, jacobsthalLucasSeq ℂ n * x ^ n,
      ∑' n : ℕ, jacobsthalLucasSeq ℂ (n + 1) * x ^ n,
      ∑' n : ℕ, jacobsthalLucasSeq ℂ (n + 2) * x ^ n,
      ∑' n : ℕ, jacobsthalLucasSeq ℂ (n + 3) * x ^ n⟩ : CartanNumber ℂ) =
      (1 - x - 2 * x ^ 2)⁻¹ • (⟨2, 1, 5, 7⟩ + x • ⟨-1, 4, 2, 10⟩) := by
  simpa only [one_mul] using
    tsum_cartanHoradam_complex_eq (jacobsthalLucasSeq_def ℂ) ⟨2, 1, 5, 7⟩ ⟨1, 5, 7, 17⟩
      ⟨-1, 4, 2, 10⟩ (cartanJacobsthalLucas_zero ℂ) (cartanJacobsthalLucas_one ℂ)
      (by ext <;> simp <;> norm_num) x (by simpa using hx)

end CartanGeneratingFunction

end Papers.arxiv_2512_07837

end
