module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Selime Beyza Özçevik and Abdullah Dertli, "Cartan Horadam Spinors", arXiv:2512.07837 (v1),
   https://arxiv.org/abs/2512.07837v1. Original paper copyright (c) 2025 Selime Beyza Özçevik and
   Abdullah Dertli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2512_07837.CartanHoradam

import Papers.arxiv_2512_07837.SequenceAnalysis

/-!
# Cartan Horadam Spinor Sequences, Spinor Matrices, Conjugates, Binet, and Generating Functions

This module formalizes Özçevik and Dertli's Cartan--Horadam spinor sequence
`SCW_n = toSpinor (cartanHoradam a b p q n) ∈ ℂ²`, its named specializations (`SCF_n`, `SCL_n`,
`SCP_n`, `SCp_n`, `SCJ_n`, `SCj_n`), the associated `2 × 2` complex spinor matrices `Q̂_W`,
spinors of Cartan conjugates `SCW_n*`, ordinary complex conjugates, Cartan spinor conjugates
`spinorConj SCW_n`, spinor mates `spinorMate SCW_n`, recurrence and initial values, quadratic-root
Binet formulas, and convergent generating functions.

## Main declarations

- `cartanHoradamSpinor`, `cartanFibSpinor`, `cartanLucasSpinor`, `cartanPellSpinor`,
  `cartanPellLucasSpinor`, `cartanJacobsthalSpinor`, `cartanJacobsthalLucasSpinor`: Cartan--Horadam
  spinor sequences in `Fin 2 → ℂ`.
- `cartanHoradamSpinorMatrix`, `cartanPellSpinorMatrix`, `cartanPellLucasSpinorMatrix`,
  `cartanJacobsthalSpinorMatrix`, `cartanJacobsthalLucasSpinorMatrix`,
  `cartanHoradamSpinorMatrix_mem_unitaryGroup_iff`, `cartanHoradamSpinorMatrix_unitary_witness`:
  `2 × 2` complex spinor matrices associated to Cartan--Horadam numbers, unitarity criterion,
  and unitarity witness.
- `cartanHoradamStarSpinor`, `toSpinor_star_cartanPell`, `toSpinor_star_cartanPellLucas`,
  `toSpinor_star_cartanJacobsthal`, `toSpinor_star_cartanJacobsthalLucas`,
  `star_cartanPellSpinor`, `star_cartanPellLucasSpinor`, `star_cartanJacobsthalSpinor`,
  `star_cartanJacobsthalLucasSpinor`, `spinorConj_cartanPellSpinor`,
  `spinorConj_cartanPellLucasSpinor`, `spinorConj_cartanJacobsthalSpinor`,
  `spinorConj_cartanJacobsthalLucasSpinor`, `spinorMate_cartanPellSpinor`,
  `spinorMate_cartanPellLucasSpinor`, `spinorMate_cartanJacobsthalSpinor`,
  `spinorMate_cartanJacobsthalLucasSpinor`: spinor images of Cartan conjugates, ordinary complex
  conjugates, Cartan spinor conjugates, and Castillo–Barrales spinor mates.
- `cartanHoradamSpinor_add_two`, `cartanHoradamSpinor_succ_eq`, `cartanPellSpinor_succ_eq`,
  `cartanPellLucasSpinor_succ_eq`, `cartanJacobsthalSpinor_succ_eq`,
  `cartanJacobsthalLucasSpinor_succ_eq`, `cartanHoradamSpinor_zero`, `cartanHoradamSpinor_one`:
  second-order recurrences and initial spinors.
- `cartanHoradamSpinor_real_eq_binet`, `cartanHoradamSpinor_eq_binet_of_sq_eq`,
  `cartanHoradamSpinor_real_eq_binet_expanded`, `cartanPellSpinor_eq_binet`,
  `cartanPellLucasSpinor_eq_binet`, `cartanJacobsthalSpinor_eq_binet`,
  `cartanJacobsthalLucasSpinor_eq_binet`: Binet formulas for Cartan--Horadam spinor sequences.
- `denom_mul_mk_cartanHoradamSpinor`, `summable_smul_cartanHoradamSpinor`,
  `summable_smul_cartanHoradamSpinor_complex`, `tsum_smul_cartanHoradamSpinor`,
  `tsum_smul_cartanHoradamSpinor_complex`, `tsum_cartanHoradamSpinor_mul_pow`,
  `tsum_cartanHoradamSpinor_mul_pow_complex`, `mul_tsum_cartanHoradamSpinor_mul_pow`,
  `mul_tsum_cartanHoradamSpinor_mul_pow_complex`, `tsum_cartanFibSpinor_mul_pow`,
  `tsum_cartanFibSpinor_mul_pow_complex`, `tsum_cartanPellSpinor_mul_pow`,
  `tsum_cartanPellSpinor_mul_pow_complex`, `tsum_cartanPellLucasSpinor_mul_pow`,
  `tsum_cartanPellLucasSpinor_mul_pow_complex`, `tsum_cartanJacobsthalSpinor_mul_pow`,
  `tsum_cartanJacobsthalSpinor_mul_pow_complex`, `tsum_cartanJacobsthalLucasSpinor_mul_pow`,
  `tsum_cartanJacobsthalLucasSpinor_mul_pow_complex`: formal `PowerSeries` and vector-valued and
  coordinatewise convergent generating functions.

## Source correspondence

- Section 2, Definition 2.13 (`cartan_horadam.tex`, lines 696–732): `cartanHoradamSpinor`,
  `cartanPellSpinor`, `cartanPellLucasSpinor`, `cartanJacobsthalSpinor`,
  `cartanJacobsthalLucasSpinor`.
- Section 2, Definition 2.14 (`cartan_horadam.tex`, lines 734–772): `cartanHoradamSpinorMatrix`,
  `cartanHoradamSpinorMatrix_mem_unitaryGroup_iff`, `cartanHoradamSpinorMatrix_unitary_witness`,
  `cartanPellSpinorMatrix`, `cartanPellLucasSpinorMatrix`, `cartanJacobsthalSpinorMatrix`,
  `cartanJacobsthalLucasSpinorMatrix`.
- Section 2, Conjugates and Mates (`cartan_horadam.tex`, lines 774–956):
  `cartanHoradamStarSpinor`, `star_cartanHoradamSpinor_apply_zero`,
  `star_cartanHoradamSpinor_apply_one`, `spinorConj_cartanHoradamSpinor_apply_zero`,
  `spinorConj_cartanHoradamSpinor_apply_one`, `spinorMate_cartanHoradamSpinor_apply_zero`,
  `spinorMate_cartanHoradamSpinor_apply_one`, `toSpinor_star_cartanPell`,
  `toSpinor_star_cartanPellLucas`, `toSpinor_star_cartanJacobsthal`,
  `toSpinor_star_cartanJacobsthalLucas`,
  `star_cartanPellSpinor`..`star_cartanJacobsthalLucasSpinor`,
  `spinorConj_cartanPellSpinor`..`spinorConj_cartanJacobsthalLucasSpinor`,
  `spinorMate_cartanPellSpinor`..`spinorMate_cartanJacobsthalLucasSpinor`.
- Section 2, Definition 2.15 (`cartan_horadam.tex`, lines 958–1060):
  `cartanHoradamSpinor_add_two`, `cartanHoradamSpinor_succ_eq`, `cartanPellSpinor_succ_eq`,
  `cartanPellLucasSpinor_succ_eq`, `cartanJacobsthalSpinor_succ_eq`,
  `cartanJacobsthalLucasSpinor_succ_eq`, `cartanHoradamSpinor_zero`,
  `cartanHoradamSpinor_one`, `cartanPellSpinor_zero`..`cartanJacobsthalLucasSpinor_one`.
- Section 2, Theorem 2.16 (`cartan_horadam.tex`, lines 1061–1188):
  `cartanHoradamSpinor_real_eq_binet`, `cartanHoradamSpinor_eq_binet_of_sq_eq`,
  `cartanHoradamSpinor_real_eq_binet_expanded`, `cartanPellSpinor_eq_binet`,
  `cartanPellLucasSpinor_eq_binet`, `cartanJacobsthalSpinor_eq_binet`,
  `cartanJacobsthalLucasSpinor_eq_binet`.
- Section 2, Theorem 2.17 (`cartan_horadam.tex`, lines 1191–1255):
  `denom_mul_mk_cartanHoradamSpinor`, `summable_smul_cartanHoradamSpinor`,
  `summable_smul_cartanHoradamSpinor_complex`, `tsum_smul_cartanHoradamSpinor`,
  `tsum_smul_cartanHoradamSpinor_complex`, `tsum_cartanHoradamSpinor_mul_pow`,
  `tsum_cartanHoradamSpinor_mul_pow_complex`, `mul_tsum_cartanHoradamSpinor_mul_pow`,
  `mul_tsum_cartanHoradamSpinor_mul_pow_complex`, `tsum_cartanFibSpinor_mul_pow`,
  `tsum_cartanFibSpinor_mul_pow_complex`, `tsum_cartanPellSpinor_mul_pow`,
  `tsum_cartanPellSpinor_mul_pow_complex`, `tsum_cartanPellLucasSpinor_mul_pow`,
  `tsum_cartanPellLucasSpinor_mul_pow_complex`, `tsum_cartanJacobsthalSpinor_mul_pow`,
  `tsum_cartanJacobsthalSpinor_mul_pow_complex`, `tsum_cartanJacobsthalLucasSpinor_mul_pow`,
  `tsum_cartanJacobsthalLucasSpinor_mul_pow_complex`.

## Formalization notes

- Definition 2.14 (`cartan_horadam.tex`, line 734): `cartanHoradamSpinorMatrix` is unitary if and
  only if `H_n^2 + H_{n+1}^2 + 2 H_{n+2}^2 + H_{n+3}^2 / 2 = 1`.
- Section 2 (`cartan_horadam.tex`, lines 856–912): `spinorConj (cartanHoradamSpinor a b p q n)` has
  real parts `+H_{n+1}` and `-(H_{n+2} + H_{n+3}/2)` (with opposite signs to lines 862, 875, 886,
  899, 910).
- Definition 2.15 (`cartan_horadam.tex`, lines 960, 983, 1003, 1023, 1043): the general recurrence
  is `SCW_{n+1} = p • SCW_n + q • SCW_{n-1}` (with `(p, q) = (2, 1)` for Pell/Pell--Lucas and
  `(1, 2)` for Jacobsthal/Jacobsthal--Lucas).
- Theorem 2.16 (`cartan_horadam.tex`, lines 1066, 1084–1095, 1136–1186): the factor `1 / (2√d)`
  scales both `X α^n` and `Y β^n`; `cartanHoradamSpinor_real_eq_binet_expanded` formalizes the
  exact expanded coefficients `x_0, y_0, x_1, y_1` correcting lines 1084–1095; the specialization
  formulas carry omitted powers `α^n` and `β^n`; `SCP_n` has sign `+(2√2 + 2)i` in the second
  entry of `X`; `SCp_n` has real parts `∓2 + 4√2` and `∓3 - √2` (where source lines 1150–1157
  used `(2, 1, 2, 1)`'s imaginary parts while misprinting `2 + 2√2` and `-3 - √2`); and `SCj_n`
  on lines 1178–1185 omits the spurious `1 / 3` factor.
- Theorem 2.17 (`cartan_horadam.tex`, lines 1193–1195, 1220, 1236, 1252): the general numerator is
  `SCW_0 + x • (SCW_1 - p • SCW_0)`, `SCF_g(x)` has numerator `[x + (2 + 3x/2)i, x/2 + i]`,
  `SCp_g(x)` has second entry `-x - 1/2 + (2x + 1)i`, and `SCj_g(x)` has `+(4x + 1)i`.
-/

public section

namespace Papers.arxiv_2512_07837

open LinearRecurrence

/-! ### Cartan Horadam spinor sequences (Definition 2.13) -/

section SpinorSequences

/-- The `n`-th Cartan--Horadam spinor `SCW_n = CartanNumber.toSpinor (cartanHoradam a b p q n)`
in `ℂ²`. -/
noncomputable def cartanHoradamSpinor (a b p q : ℝ) (n : ℕ) : Fin 2 → ℂ :=
  CartanNumber.toSpinor (cartanHoradam a b p q n)

theorem cartanHoradamSpinor_def (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinor a b p q n = CartanNumber.toSpinor (cartanHoradam a b p q n) := by rfl

@[simp, grind =] theorem cartanHoradamSpinor_apply_zero (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinor a b p q n 0 =
      ((horadam a b p q n : ℝ) : ℂ) +
        ((horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.toSpinor_apply_zero, re_cartanHoradam,
    imJ_cartanHoradam, imK_cartanHoradam]

@[simp, grind =] theorem cartanHoradamSpinor_apply_one (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinor a b p q n 1 =
      ((horadam a b p q (n + 2) - horadam a b p q (n + 3) / 2 : ℝ) : ℂ) +
        ((horadam a b p q (n + 1) : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.toSpinor_apply_one, imJ_cartanHoradam,
    imK_cartanHoradam, imI_cartanHoradam]

/-- The `n`-th Cartan Fibonacci spinor `SCF_n = cartanHoradamSpinor 0 1 1 1 n`. -/
noncomputable def cartanFibSpinor (n : ℕ) : Fin 2 → ℂ := cartanHoradamSpinor 0 1 1 1 n

theorem cartanFibSpinor_def (n : ℕ) :
    cartanFibSpinor n = cartanHoradamSpinor 0 1 1 1 n := by rfl

theorem cartanFibSpinor_eq_toSpinor (n : ℕ) :
    cartanFibSpinor n = CartanNumber.toSpinor (cartanFib ℝ n) := by
  rw [cartanFibSpinor_def, cartanFib_def, cartanHoradamSpinor_def]

/-- The `n`-th Cartan Lucas spinor `SCL_n = cartanHoradamSpinor 2 1 1 1 n`. -/
noncomputable def cartanLucasSpinor (n : ℕ) : Fin 2 → ℂ := cartanHoradamSpinor 2 1 1 1 n

theorem cartanLucasSpinor_def (n : ℕ) :
    cartanLucasSpinor n = cartanHoradamSpinor 2 1 1 1 n := by rfl

theorem cartanLucasSpinor_eq_toSpinor (n : ℕ) :
    cartanLucasSpinor n = CartanNumber.toSpinor (cartanLucas ℝ n) := by
  rw [cartanLucasSpinor_def, cartanLucas_def, cartanHoradamSpinor_def]

/-- The `n`-th Cartan Pell spinor `SCP_n = cartanHoradamSpinor 0 1 2 1 n`. -/
noncomputable def cartanPellSpinor (n : ℕ) : Fin 2 → ℂ := cartanHoradamSpinor 0 1 2 1 n

theorem cartanPellSpinor_def (n : ℕ) :
    cartanPellSpinor n = cartanHoradamSpinor 0 1 2 1 n := by rfl

theorem cartanPellSpinor_eq_toSpinor (n : ℕ) :
    cartanPellSpinor n = CartanNumber.toSpinor (cartanPell ℝ n) := by
  rw [cartanPellSpinor_def, cartanPell_def, cartanHoradamSpinor_def]

/-- The `n`-th Cartan Pell--Lucas spinor `SCp_n = cartanHoradamSpinor 2 1 2 1 n`. -/
noncomputable def cartanPellLucasSpinor (n : ℕ) : Fin 2 → ℂ := cartanHoradamSpinor 2 1 2 1 n

theorem cartanPellLucasSpinor_def (n : ℕ) :
    cartanPellLucasSpinor n = cartanHoradamSpinor 2 1 2 1 n := by rfl

theorem cartanPellLucasSpinor_eq_toSpinor (n : ℕ) :
    cartanPellLucasSpinor n = CartanNumber.toSpinor (cartanPellLucas ℝ n) := by
  rw [cartanPellLucasSpinor_def, cartanPellLucas_def, cartanHoradamSpinor_def]

/-- The `n`-th Cartan Jacobsthal spinor `SCJ_n = cartanHoradamSpinor 0 1 1 2 n`. -/
noncomputable def cartanJacobsthalSpinor (n : ℕ) : Fin 2 → ℂ := cartanHoradamSpinor 0 1 1 2 n

theorem cartanJacobsthalSpinor_def (n : ℕ) :
    cartanJacobsthalSpinor n = cartanHoradamSpinor 0 1 1 2 n := by rfl

theorem cartanJacobsthalSpinor_eq_toSpinor (n : ℕ) :
    cartanJacobsthalSpinor n = CartanNumber.toSpinor (cartanJacobsthal ℝ n) := by
  rw [cartanJacobsthalSpinor_def, cartanJacobsthal_def, cartanHoradamSpinor_def]

/-- The `n`-th Cartan Jacobsthal--Lucas spinor `SCj_n = cartanHoradamSpinor 2 1 1 2 n`. -/
noncomputable def cartanJacobsthalLucasSpinor (n : ℕ) : Fin 2 → ℂ := cartanHoradamSpinor 2 1 1 2 n

theorem cartanJacobsthalLucasSpinor_def (n : ℕ) :
    cartanJacobsthalLucasSpinor n = cartanHoradamSpinor 2 1 1 2 n := by rfl

theorem cartanJacobsthalLucasSpinor_eq_toSpinor (n : ℕ) :
    cartanJacobsthalLucasSpinor n = CartanNumber.toSpinor (cartanJacobsthalLucas ℝ n) := by
  rw [cartanJacobsthalLucasSpinor_def, cartanJacobsthalLucas_def, cartanHoradamSpinor_def]

end SpinorSequences

/-! ### Complex `2 × 2` spinor matrices for Cartan Horadam numbers (Definition 2.14) -/

section SpinorMatrices

/-- The `2 × 2` complex spinor matrix `Q̂_W` corresponding to `cartanHoradam a b p q n`. -/
noncomputable def cartanHoradamSpinorMatrix (a b p q : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  CartanNumber.toSpinorMatrix (cartanHoradam a b p q n)

theorem cartanHoradamSpinorMatrix_def (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinorMatrix a b p q n =
      CartanNumber.toSpinorMatrix (cartanHoradam a b p q n) := by rfl

@[simp, grind =] theorem cartanHoradamSpinorMatrix_apply_zero_zero (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinorMatrix a b p q n 0 0 =
      ((horadam a b p q n : ℝ) : ℂ) +
        ((horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinorMatrix_def, CartanNumber.toSpinorMatrix_apply_zero_zero,
    re_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam]

@[simp, grind =] theorem cartanHoradamSpinorMatrix_apply_zero_one (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinorMatrix a b p q n 0 1 =
      ((horadam a b p q (n + 3) / 2 - horadam a b p q (n + 2) : ℝ) : ℂ) +
        ((horadam a b p q (n + 1) : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinorMatrix_def, CartanNumber.toSpinorMatrix_apply_zero_one,
    imK_cartanHoradam, imJ_cartanHoradam, imI_cartanHoradam]

@[simp, grind =] theorem cartanHoradamSpinorMatrix_apply_one_zero (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinorMatrix a b p q n 1 0 =
      ((horadam a b p q (n + 2) - horadam a b p q (n + 3) / 2 : ℝ) : ℂ) +
        ((horadam a b p q (n + 1) : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinorMatrix_def, CartanNumber.toSpinorMatrix_apply_one_zero,
    imJ_cartanHoradam, imK_cartanHoradam, imI_cartanHoradam]

@[simp, grind =] theorem cartanHoradamSpinorMatrix_apply_one_one (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinorMatrix a b p q n 1 1 =
      ((horadam a b p q n : ℝ) : ℂ) -
        ((horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinorMatrix_def, CartanNumber.toSpinorMatrix_apply_one_one,
    re_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam]

/-- Unitarity criterion for `cartanHoradamSpinorMatrix a b p q n`. -/
theorem cartanHoradamSpinorMatrix_mem_unitaryGroup_iff (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinorMatrix a b p q n ∈ Matrix.unitaryGroup (Fin 2) ℂ ↔
      horadam a b p q n ^ 2 + horadam a b p q (n + 1) ^ 2 +
        2 * horadam a b p q (n + 2) ^ 2 + horadam a b p q (n + 3) ^ 2 / 2 = 1 := by
  rw [cartanHoradamSpinorMatrix_def, CartanNumber.toSpinorMatrix_mem_unitaryGroup_iff,
    re_cartanHoradam, imI_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam]

/-- The `2 × 2` complex spinor matrix `Q̂_P` for Cartan Pell numbers. -/
noncomputable def cartanPellSpinorMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cartanHoradamSpinorMatrix 0 1 2 1 n

theorem cartanPellSpinorMatrix_def (n : ℕ) :
    cartanPellSpinorMatrix n = cartanHoradamSpinorMatrix 0 1 2 1 n := by rfl

/-- The `2 × 2` complex spinor matrix `Q̂_p` for Cartan Pell--Lucas numbers. -/
noncomputable def cartanPellLucasSpinorMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cartanHoradamSpinorMatrix 2 1 2 1 n

theorem cartanPellLucasSpinorMatrix_def (n : ℕ) :
    cartanPellLucasSpinorMatrix n = cartanHoradamSpinorMatrix 2 1 2 1 n := by rfl

/-- The `2 × 2` complex spinor matrix `Q̂_J` for Cartan Jacobsthal numbers. -/
noncomputable def cartanJacobsthalSpinorMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cartanHoradamSpinorMatrix 0 1 1 2 n

theorem cartanJacobsthalSpinorMatrix_def (n : ℕ) :
    cartanJacobsthalSpinorMatrix n = cartanHoradamSpinorMatrix 0 1 1 2 n := by rfl

/-- The `2 × 2` complex spinor matrix `Q̂_j` for Cartan Jacobsthal--Lucas numbers. -/
noncomputable def cartanJacobsthalLucasSpinorMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cartanHoradamSpinorMatrix 2 1 1 2 n

theorem cartanJacobsthalLucasSpinorMatrix_def (n : ℕ) :
    cartanJacobsthalLucasSpinorMatrix n = cartanHoradamSpinorMatrix 2 1 1 2 n := by rfl

/-- Non-trivial unitarity witness for `cartanHoradamSpinorMatrix`: at `(0, 1, 0, 0, 0)`,
`Q̂_W ∈ Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem cartanHoradamSpinorMatrix_unitary_witness :
    cartanHoradamSpinorMatrix 0 1 0 0 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [cartanHoradamSpinorMatrix_mem_unitaryGroup_iff]
  simp [horadam_zero, horadam_one]

end SpinorMatrices

/-! ### Spinor images of Cartan conjugates, complex conjugates, spinor conjugates, and mates -/

section ConjugatesAndMates

/-- The spinor `SCW_n* = CartanNumber.toSpinor (star (cartanHoradam a b p q n))` corresponding to
the Cartan conjugate `H_n - H_{n+1} i - H_{n+2} j - H_{n+3} k`. -/
noncomputable def cartanHoradamStarSpinor (a b p q : ℝ) (n : ℕ) : Fin 2 → ℂ :=
  CartanNumber.toSpinor (star (cartanHoradam a b p q n))

theorem cartanHoradamStarSpinor_def (a b p q : ℝ) (n : ℕ) :
    cartanHoradamStarSpinor a b p q n =
      CartanNumber.toSpinor (star (cartanHoradam a b p q n)) := by rfl

@[simp, grind =] theorem cartanHoradamStarSpinor_apply_zero (a b p q : ℝ) (n : ℕ) :
    cartanHoradamStarSpinor a b p q n 0 =
      ((horadam a b p q n : ℝ) : ℂ) -
        ((horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamStarSpinor_def, CartanNumber.toSpinor_star_apply_zero,
    re_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam]

@[simp, grind =] theorem cartanHoradamStarSpinor_apply_one (a b p q : ℝ) (n : ℕ) :
    cartanHoradamStarSpinor a b p q n 1 =
      ((-horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) -
        ((horadam a b p q (n + 1) : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamStarSpinor_def, CartanNumber.toSpinor_star_apply_one,
    imJ_cartanHoradam, imK_cartanHoradam, imI_cartanHoradam]

/-- Ordinary complex conjugate `star (cartanHoradamSpinor a b p q n)`, entry `0`. -/
theorem star_cartanHoradamSpinor_apply_zero (a b p q : ℝ) (n : ℕ) :
    star (cartanHoradamSpinor a b p q n) 0 =
      ((horadam a b p q n : ℝ) : ℂ) -
        ((horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.star_toSpinor_apply_zero,
    re_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam]

/-- Ordinary complex conjugate `star (cartanHoradamSpinor a b p q n)`, entry `1`. -/
theorem star_cartanHoradamSpinor_apply_one (a b p q : ℝ) (n : ℕ) :
    star (cartanHoradamSpinor a b p q n) 1 =
      ((horadam a b p q (n + 2) - horadam a b p q (n + 3) / 2 : ℝ) : ℂ) -
        ((horadam a b p q (n + 1) : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.star_toSpinor_apply_one,
    imJ_cartanHoradam, imK_cartanHoradam, imI_cartanHoradam]

/-- Cartan spinor conjugate `CartanNumber.spinorConj (cartanHoradamSpinor a b p q n)`, entry `0`.
Note: in `arXiv:2512.07837v1` (lines 862, 875, 886, 899, 910), the real part is written with the
opposite sign `-H_{n+1}` instead of `+H_{n+1}`. -/
theorem spinorConj_cartanHoradamSpinor_apply_zero (a b p q : ℝ) (n : ℕ) :
    CartanNumber.spinorConj (cartanHoradamSpinor a b p q n) 0 =
      ((horadam a b p q (n + 1) : ℝ) : ℂ) +
        ((horadam a b p q (n + 2) - horadam a b p q (n + 3) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.spinorConj_toSpinor_apply_zero,
    imI_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam]

/-- Cartan spinor conjugate `CartanNumber.spinorConj (cartanHoradamSpinor a b p q n)`, entry `1`.
Note: in `arXiv:2512.07837v1` (lines 862, 875, 886, 899, 910), the real part is written with the
opposite sign `+(H_{n+2} + H_{n+3}/2)`. -/
theorem spinorConj_cartanHoradamSpinor_apply_one (a b p q : ℝ) (n : ℕ) :
    CartanNumber.spinorConj (cartanHoradamSpinor a b p q n) 1 =
      -((horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) -
        ((horadam a b p q n : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.spinorConj_toSpinor_apply_one,
    imJ_cartanHoradam, imK_cartanHoradam, re_cartanHoradam]

/-- Castillo–Barrales spinor mate `CartanNumber.spinorMate (cartanHoradamSpinor a b p q n)`,
entry `0`. -/
theorem spinorMate_cartanHoradamSpinor_apply_zero (a b p q : ℝ) (n : ℕ) :
    CartanNumber.spinorMate (cartanHoradamSpinor a b p q n) 0 =
      ((-horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) +
        ((horadam a b p q (n + 1) : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.spinorMate_toSpinor_apply_zero,
    imJ_cartanHoradam, imK_cartanHoradam, imI_cartanHoradam]

/-- Castillo–Barrales spinor mate `CartanNumber.spinorMate (cartanHoradamSpinor a b p q n)`,
entry `1`. -/
theorem spinorMate_cartanHoradamSpinor_apply_one (a b p q : ℝ) (n : ℕ) :
    CartanNumber.spinorMate (cartanHoradamSpinor a b p q n) 1 =
      ((horadam a b p q n : ℝ) : ℂ) -
        ((horadam a b p q (n + 2) + horadam a b p q (n + 3) / 2 : ℝ) : ℂ) * Complex.I := by
  rw [cartanHoradamSpinor_def, CartanNumber.spinorMate_toSpinor_apply_one,
    re_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam]

/-- Spinor image `SCP_n* = toSpinor (star (cartanPell ℝ n))` of the Cartan Pell conjugate. -/
theorem toSpinor_star_cartanPell (n : ℕ) :
    CartanNumber.toSpinor (star (cartanPell ℝ n)) =
      ![((pellSeq ℝ n : ℝ) : ℂ) -
          ((pellSeq ℝ (n + 2) + pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((-pellSeq ℝ (n + 2) + pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((pellSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPell_def, ← cartanHoradamStarSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      cartanHoradamStarSpinor_apply_zero, cartanHoradamStarSpinor_apply_one, pellSeq_def]

/-- Spinor image `SCp_n* = toSpinor (star (cartanPellLucas ℝ n))` of the Cartan Pell--Lucas
conjugate. -/
theorem toSpinor_star_cartanPellLucas (n : ℕ) :
    CartanNumber.toSpinor (star (cartanPellLucas ℝ n)) =
      ![((pellLucasSeq ℝ n : ℝ) : ℂ) -
          ((pellLucasSeq ℝ (n + 2) + pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((-pellLucasSeq ℝ (n + 2) + pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((pellLucasSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPellLucas_def, ← cartanHoradamStarSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      cartanHoradamStarSpinor_apply_zero, cartanHoradamStarSpinor_apply_one, pellLucasSeq_def]

/-- Spinor image `SCJ_n* = toSpinor (star (cartanJacobsthal ℝ n))` of the Cartan Jacobsthal
conjugate. -/
theorem toSpinor_star_cartanJacobsthal (n : ℕ) :
    CartanNumber.toSpinor (star (cartanJacobsthal ℝ n)) =
      ![((jacobsthalSeq ℝ n : ℝ) : ℂ) -
          ((jacobsthalSeq ℝ (n + 2) + jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((-jacobsthalSeq ℝ (n + 2) + jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((jacobsthalSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanJacobsthal_def, ← cartanHoradamStarSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      cartanHoradamStarSpinor_apply_zero, cartanHoradamStarSpinor_apply_one, jacobsthalSeq_def]

/-- Spinor image `SCj_n* = toSpinor (star (cartanJacobsthalLucas ℝ n))` of the Cartan
Jacobsthal--Lucas conjugate. -/
theorem toSpinor_star_cartanJacobsthalLucas (n : ℕ) :
    CartanNumber.toSpinor (star (cartanJacobsthalLucas ℝ n)) =
      ![((jacobsthalLucasSeq ℝ n : ℝ) : ℂ) -
          ((jacobsthalLucasSeq ℝ (n + 2) + jacobsthalLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((-jacobsthalLucasSeq ℝ (n + 2) + jacobsthalLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((jacobsthalLucasSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanJacobsthalLucas_def, ← cartanHoradamStarSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      cartanHoradamStarSpinor_apply_zero, cartanHoradamStarSpinor_apply_one, jacobsthalLucasSeq_def]

/-- Ordinary complex conjugate `star (cartanPellSpinor n)`. -/
theorem star_cartanPellSpinor (n : ℕ) :
    star (cartanPellSpinor n) =
      ![((pellSeq ℝ n : ℝ) : ℂ) -
          ((pellSeq ℝ (n + 2) + pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((pellSeq ℝ (n + 2) - pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((pellSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPellSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_cartanHoradamSpinor_apply_zero, star_cartanHoradamSpinor_apply_one, pellSeq_def]

/-- Ordinary complex conjugate `star (cartanPellLucasSpinor n)`. -/
theorem star_cartanPellLucasSpinor (n : ℕ) :
    star (cartanPellLucasSpinor n) =
      ![((pellLucasSeq ℝ n : ℝ) : ℂ) -
          ((pellLucasSeq ℝ (n + 2) + pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((pellLucasSeq ℝ (n + 2) - pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((pellLucasSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPellLucasSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_cartanHoradamSpinor_apply_zero, star_cartanHoradamSpinor_apply_one, pellLucasSeq_def]

/-- Ordinary complex conjugate `star (cartanJacobsthalSpinor n)`. -/
theorem star_cartanJacobsthalSpinor (n : ℕ) :
    star (cartanJacobsthalSpinor n) =
      ![((jacobsthalSeq ℝ n : ℝ) : ℂ) -
          ((jacobsthalSeq ℝ (n + 2) + jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((jacobsthalSeq ℝ (n + 2) - jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((jacobsthalSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanJacobsthalSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_cartanHoradamSpinor_apply_zero, star_cartanHoradamSpinor_apply_one, jacobsthalSeq_def]

/-- Ordinary complex conjugate `star (cartanJacobsthalLucasSpinor n)`. -/
theorem star_cartanJacobsthalLucasSpinor (n : ℕ) :
    star (cartanJacobsthalLucasSpinor n) =
      ![((jacobsthalLucasSeq ℝ n : ℝ) : ℂ) -
          ((jacobsthalLucasSeq ℝ (n + 2) + jacobsthalLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        ((jacobsthalLucasSeq ℝ (n + 2) - jacobsthalLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((jacobsthalLucasSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I] := by
  rw [cartanJacobsthalLucasSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_cartanHoradamSpinor_apply_zero, star_cartanHoradamSpinor_apply_one,
      jacobsthalLucasSeq_def]

/-- Cartan spinor conjugate `CartanNumber.spinorConj (cartanPellSpinor n)`. -/
theorem spinorConj_cartanPellSpinor (n : ℕ) :
    CartanNumber.spinorConj (cartanPellSpinor n) =
      ![((pellSeq ℝ (n + 1) : ℝ) : ℂ) +
          ((pellSeq ℝ (n + 2) - pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        -((pellSeq ℝ (n + 2) + pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((pellSeq ℝ n : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPellSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorConj_cartanHoradamSpinor_apply_zero, spinorConj_cartanHoradamSpinor_apply_one,
      pellSeq_def]

/-- Cartan spinor conjugate `CartanNumber.spinorConj (cartanPellLucasSpinor n)`. -/
theorem spinorConj_cartanPellLucasSpinor (n : ℕ) :
    CartanNumber.spinorConj (cartanPellLucasSpinor n) =
      ![((pellLucasSeq ℝ (n + 1) : ℝ) : ℂ) +
          ((pellLucasSeq ℝ (n + 2) - pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        -((pellLucasSeq ℝ (n + 2) + pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((pellLucasSeq ℝ n : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPellLucasSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorConj_cartanHoradamSpinor_apply_zero, spinorConj_cartanHoradamSpinor_apply_one,
      pellLucasSeq_def]

/-- Cartan spinor conjugate `CartanNumber.spinorConj (cartanJacobsthalSpinor n)`. -/
theorem spinorConj_cartanJacobsthalSpinor (n : ℕ) :
    CartanNumber.spinorConj (cartanJacobsthalSpinor n) =
      ![((jacobsthalSeq ℝ (n + 1) : ℝ) : ℂ) +
          ((jacobsthalSeq ℝ (n + 2) - jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        -((jacobsthalSeq ℝ (n + 2) + jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((jacobsthalSeq ℝ n : ℝ) : ℂ) * Complex.I] := by
  rw [cartanJacobsthalSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorConj_cartanHoradamSpinor_apply_zero, spinorConj_cartanHoradamSpinor_apply_one,
      jacobsthalSeq_def]

/-- Cartan spinor conjugate `CartanNumber.spinorConj (cartanJacobsthalLucasSpinor n)`. -/
theorem spinorConj_cartanJacobsthalLucasSpinor (n : ℕ) :
    CartanNumber.spinorConj (cartanJacobsthalLucasSpinor n) =
      ![((jacobsthalLucasSeq ℝ (n + 1) : ℝ) : ℂ) +
          ((jacobsthalLucasSeq ℝ (n + 2) - jacobsthalLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I,
        -((jacobsthalLucasSeq ℝ (n + 2) + jacobsthalLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) -
          ((jacobsthalLucasSeq ℝ n : ℝ) : ℂ) * Complex.I] := by
  rw [cartanJacobsthalLucasSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorConj_cartanHoradamSpinor_apply_zero, spinorConj_cartanHoradamSpinor_apply_one,
      jacobsthalLucasSeq_def]

/-- Castillo–Barrales spinor mate `CartanNumber.spinorMate (cartanPellSpinor n)`. -/
theorem spinorMate_cartanPellSpinor (n : ℕ) :
    CartanNumber.spinorMate (cartanPellSpinor n) =
      ![((-pellSeq ℝ (n + 2) + pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) +
          ((pellSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I,
        ((pellSeq ℝ n : ℝ) : ℂ) -
          ((pellSeq ℝ (n + 2) + pellSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPellSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorMate_cartanHoradamSpinor_apply_zero, spinorMate_cartanHoradamSpinor_apply_one,
      pellSeq_def]

/-- Castillo–Barrales spinor mate `CartanNumber.spinorMate (cartanPellLucasSpinor n)`. -/
theorem spinorMate_cartanPellLucasSpinor (n : ℕ) :
    CartanNumber.spinorMate (cartanPellLucasSpinor n) =
      ![((-pellLucasSeq ℝ (n + 2) + pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) +
          ((pellLucasSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I,
        ((pellLucasSeq ℝ n : ℝ) : ℂ) -
          ((pellLucasSeq ℝ (n + 2) + pellLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I] := by
  rw [cartanPellLucasSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorMate_cartanHoradamSpinor_apply_zero, spinorMate_cartanHoradamSpinor_apply_one,
      pellLucasSeq_def]

/-- Castillo–Barrales spinor mate `CartanNumber.spinorMate (cartanJacobsthalSpinor n)`. -/
theorem spinorMate_cartanJacobsthalSpinor (n : ℕ) :
    CartanNumber.spinorMate (cartanJacobsthalSpinor n) =
      ![((-jacobsthalSeq ℝ (n + 2) + jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) +
          ((jacobsthalSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I,
        ((jacobsthalSeq ℝ n : ℝ) : ℂ) -
          ((jacobsthalSeq ℝ (n + 2) + jacobsthalSeq ℝ (n + 3) / 2 : ℝ) : ℂ) * Complex.I] := by
  rw [cartanJacobsthalSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorMate_cartanHoradamSpinor_apply_zero, spinorMate_cartanHoradamSpinor_apply_one,
      jacobsthalSeq_def]

/-- Castillo–Barrales spinor mate `CartanNumber.spinorMate (cartanJacobsthalLucasSpinor n)`. -/
theorem spinorMate_cartanJacobsthalLucasSpinor (n : ℕ) :
    CartanNumber.spinorMate (cartanJacobsthalLucasSpinor n) =
      ![((-jacobsthalLucasSeq ℝ (n + 2) + jacobsthalLucasSeq ℝ (n + 3) / 2 : ℝ) : ℂ) +
          ((jacobsthalLucasSeq ℝ (n + 1) : ℝ) : ℂ) * Complex.I,
        ((jacobsthalLucasSeq ℝ n : ℝ) : ℂ) -
          ((jacobsthalLucasSeq ℝ (n + 2) + jacobsthalLucasSeq ℝ (n +
            3) / 2 : ℝ) : ℂ) * Complex.I] :=
  by
  rw [cartanJacobsthalLucasSpinor_def]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinorMate_cartanHoradamSpinor_apply_zero, spinorMate_cartanHoradamSpinor_apply_one,
      jacobsthalLucasSeq_def]

end ConjugatesAndMates

/-! ### Recurrence and initial spinors (Definition 2.15) -/

section SpinorRecurrence

/-- Second-order linear recurrence `SCW_{n+2} = p • SCW_{n+1} + q • SCW_n` for Cartan--Horadam
spinors. -/
theorem cartanHoradamSpinor_add_two (a b p q : ℝ) (n : ℕ) :
    cartanHoradamSpinor a b p q (n + 2) =
      (p : ℂ) • cartanHoradamSpinor a b p q (n + 1) +
        (q : ℂ) • cartanHoradamSpinor a b p q n := by
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      cartanHoradamSpinor_apply_zero, cartanHoradamSpinor_apply_one,
      horadam_add_two, smul_eq_mul] <;> push_cast <;> ring

/-- Recurrence `SCW_{n+1} = p • SCW_n + q • SCW_{n-1}` for `1 ≤ n`. -/
theorem cartanHoradamSpinor_succ_eq (a b p q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cartanHoradamSpinor a b p q (n + 1) =
      (p : ℂ) • cartanHoradamSpinor a b p q n +
        (q : ℂ) • cartanHoradamSpinor a b p q (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.add_sub_cancel]
  exact cartanHoradamSpinor_add_two a b p q m

/-- Initial spinor `SCW_0` in terms of `H_0, H_1, H_2, H_3`. -/
theorem cartanHoradamSpinor_zero (a b p q : ℝ) :
    cartanHoradamSpinor a b p q 0 =
      ![((horadam a b p q 0 : ℝ) : ℂ) +
          ((horadam a b p q 2 + horadam a b p q 3 / 2 : ℝ) : ℂ) * Complex.I,
        ((horadam a b p q 2 - horadam a b p q 3 / 2 : ℝ) : ℂ) +
          ((horadam a b p q 1 : ℝ) : ℂ) * Complex.I] := by
  ext idx; fin_cases idx <;> simp

/-- First spinor `SCW_1` in terms of `H_1, H_2, H_3, H_4`. -/
theorem cartanHoradamSpinor_one (a b p q : ℝ) :
    cartanHoradamSpinor a b p q 1 =
      ![((horadam a b p q 1 : ℝ) : ℂ) +
          ((horadam a b p q 3 + horadam a b p q 4 / 2 : ℝ) : ℂ) * Complex.I,
        ((horadam a b p q 3 - horadam a b p q 4 / 2 : ℝ) : ℂ) +
          ((horadam a b p q 2 : ℝ) : ℂ) * Complex.I] := by
  ext idx; fin_cases idx <;> simp

/-- Initial Cartan Fibonacci spinor `SCF_0 = [2i, i]`. -/
@[simp, grind =] theorem cartanFibSpinor_zero :
    cartanFibSpinor 0 = ![2 * Complex.I, Complex.I] := by
  ext idx; fin_cases idx <;> simp [cartanFibSpinor_def]
  norm_num

/-- First Cartan Fibonacci spinor `SCF_1 = [1 + (7/2)i, 1/2 + i]`. -/
@[simp, grind =] theorem cartanFibSpinor_one :
    cartanFibSpinor 1 = ![1 + (7 / 2 : ℂ) * Complex.I, (1 / 2 : ℂ) + Complex.I] := by
  ext idx; fin_cases idx <;>
    simp [cartanFibSpinor_def, horadam_add_two] <;> ring

/-- Initial Cartan Pell spinor `SCP_0 = [(9/2)i, -1/2 + i]`. -/
@[simp, grind =] theorem cartanPellSpinor_zero :
    cartanPellSpinor 0 = ![(9 / 2 : ℂ) * Complex.I, -(1 / 2 : ℂ) + Complex.I] := by
  ext idx; fin_cases idx <;> simp [cartanPellSpinor_def] <;> norm_num

/-- First Cartan Pell spinor `SCP_1 = [1 + 11i, -1 + 2i]`. -/
@[simp, grind =] theorem cartanPellSpinor_one :
    cartanPellSpinor 1 = ![1 + 11 * Complex.I, -1 + 2 * Complex.I] := by
  ext idx; fin_cases idx <;>
    simp [cartanPellSpinor_def, horadam_add_two] <;> ring

/-- Initial Cartan Pell--Lucas spinor `SCp_0 = [2 + (17/2)i, -1/2 + i]`. -/
@[simp, grind =] theorem cartanPellLucasSpinor_zero :
    cartanPellLucasSpinor 0 = ![2 + (17 / 2 : ℂ) * Complex.I, -(1 / 2 : ℂ) + Complex.I] := by
  ext idx; fin_cases idx <;> simp [cartanPellLucasSpinor_def] <;> norm_num

/-- First Cartan Pell--Lucas spinor `SCp_1 = [1 + 20i, -2 + 4i]`. -/
@[simp, grind =] theorem cartanPellLucasSpinor_one :
    cartanPellLucasSpinor 1 = ![1 + 20 * Complex.I, -2 + 4 * Complex.I] := by
  ext idx; fin_cases idx <;>
    simp [cartanPellLucasSpinor_def, horadam_add_two] <;> ring

/-- Initial Cartan Jacobsthal spinor `SCJ_0 = [(5/2)i, -1/2 + i]`. -/
@[simp, grind =] theorem cartanJacobsthalSpinor_zero :
    cartanJacobsthalSpinor 0 = ![(5 / 2 : ℂ) * Complex.I, -(1 / 2 : ℂ) + Complex.I] := by
  ext idx; fin_cases idx <;> simp [cartanJacobsthalSpinor_def] <;> norm_num

/-- First Cartan Jacobsthal spinor `SCJ_1 = [1 + (11/2)i, 1/2 + i]`. -/
@[simp, grind =] theorem cartanJacobsthalSpinor_one :
    cartanJacobsthalSpinor 1 = ![1 + (11 / 2 : ℂ) * Complex.I, (1 / 2 : ℂ) + Complex.I] := by
  ext idx; fin_cases idx <;>
    simp [cartanJacobsthalSpinor_def, horadam_add_two] <;> ring

/-- Initial Cartan Jacobsthal--Lucas spinor `SCj_0 = [2 + (17/2)i, 3/2 + i]`. -/
@[simp, grind =] theorem cartanJacobsthalLucasSpinor_zero :
    cartanJacobsthalLucasSpinor 0 = ![2 + (17 / 2 : ℂ) * Complex.I, (3 / 2 : ℂ) + Complex.I] := by
  ext idx; fin_cases idx <;> simp [cartanJacobsthalLucasSpinor_def] <;> norm_num

/-- First Cartan Jacobsthal--Lucas spinor `SCj_1 = [1 + (31/2)i, -3/2 + 5i]`. -/
@[simp, grind =] theorem cartanJacobsthalLucasSpinor_one :
    cartanJacobsthalLucasSpinor 1 =
      ![1 + (31 / 2 : ℂ) * Complex.I, -(3 / 2 : ℂ) + 5 * Complex.I] := by
  ext idx; fin_cases idx <;>
    simp [cartanJacobsthalLucasSpinor_def, horadam_add_two] <;> ring

/-- Second-order recurrence `SCP_{n+1} = 2 • SCP_n + SCP_{n-1}` for `1 ≤ n`. -/
theorem cartanPellSpinor_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    cartanPellSpinor (n + 1) = (2 : ℂ) • cartanPellSpinor n + cartanPellSpinor (n - 1) := by
  simpa only [cartanPellSpinor_def, Complex.ofReal_ofNat, Complex.ofReal_one, one_smul] using
    cartanHoradamSpinor_succ_eq 0 1 2 1 hn

/-- Second-order recurrence `SCp_{n+1} = 2 • SCp_n + SCp_{n-1}` for `1 ≤ n`. -/
theorem cartanPellLucasSpinor_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    cartanPellLucasSpinor (n + 1) =
      (2 : ℂ) • cartanPellLucasSpinor n + cartanPellLucasSpinor (n - 1) := by
  simpa only [cartanPellLucasSpinor_def, Complex.ofReal_ofNat, Complex.ofReal_one, one_smul] using
    cartanHoradamSpinor_succ_eq 2 1 2 1 hn

/-- Second-order recurrence `SCJ_{n+1} = SCJ_n + 2 • SCJ_{n-1}` for `1 ≤ n`. -/
theorem cartanJacobsthalSpinor_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    cartanJacobsthalSpinor (n + 1) =
      cartanJacobsthalSpinor n + (2 : ℂ) • cartanJacobsthalSpinor (n - 1) := by
  simpa only [cartanJacobsthalSpinor_def, Complex.ofReal_one, Complex.ofReal_ofNat, one_smul] using
    cartanHoradamSpinor_succ_eq 0 1 1 2 hn

/-- Second-order recurrence `SCj_{n+1} = SCj_n + 2 • SCj_{n-1}` for `1 ≤ n`. -/
theorem cartanJacobsthalLucasSpinor_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    cartanJacobsthalLucasSpinor (n + 1) =
      cartanJacobsthalLucasSpinor n + (2 : ℂ) • cartanJacobsthalLucasSpinor (n - 1) := by
  simpa only [cartanJacobsthalLucasSpinor_def, Complex.ofReal_one, Complex.ofReal_ofNat,
    one_smul] using cartanHoradamSpinor_succ_eq 2 1 1 2 hn

end SpinorRecurrence

/-! ### Binet formulas for Cartan Horadam spinors (Theorem 2.16) -/

section SpinorBinet

/-- **Binet formula for Cartan--Horadam spinors.** For `0 < p ^ 2 + 4 * q`,
`SCW_n = α ^ n • X + β ^ n • Y` where `α = horadamRootPlus p q`, `β = horadamRootMinus p q`,
`X = (1 / (2 * √d)) • (2 • SCW_1 - p • SCW_0 + √d • SCW_0)`, and
`Y = (1 / (2 * √d)) • ((√d + p) • SCW_0 - 2 • SCW_1)`. -/
theorem cartanHoradamSpinor_real_eq_binet (a b : ℝ) {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    cartanHoradamSpinor a b p q n =
      ((horadamRootPlus p q ^ n : ℝ) : ℂ) •
          (((1 / (2 * Real.sqrt (p ^ 2 + 4 * q)) : ℝ) : ℂ) •
            ((2 : ℂ) • cartanHoradamSpinor a b p q 1 - (p : ℂ) • cartanHoradamSpinor a b p q 0 +
              (Real.sqrt (p ^ 2 + 4 * q) : ℂ) • cartanHoradamSpinor a b p q 0)) +
        ((horadamRootMinus p q ^ n : ℝ) : ℂ) •
          (((1 / (2 * Real.sqrt (p ^ 2 + 4 * q)) : ℝ) : ℂ) •
            (((Real.sqrt (p ^ 2 + 4 * q) : ℂ) + (p : ℂ)) • cartanHoradamSpinor a b p q 0 -
              (2 : ℂ) • cartanHoradamSpinor a b p q 1)) := by
  rw [cartanHoradamSpinor_def, cartanHoradam_real_eq_binet a b hΔ n]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, CartanNumber.toSpinor_apply_zero,
      CartanNumber.toSpinor_apply_one, QuaternionAlgebra.CartanNumber.re_cartanAdd,
      QuaternionAlgebra.CartanNumber.imI_cartanAdd, QuaternionAlgebra.CartanNumber.imJ_cartanAdd,
      QuaternionAlgebra.CartanNumber.imK_cartanAdd, QuaternionAlgebra.CartanNumber.re_cartanSub,
      QuaternionAlgebra.CartanNumber.imI_cartanSub, QuaternionAlgebra.CartanNumber.imJ_cartanSub,
      QuaternionAlgebra.CartanNumber.imK_cartanSub, QuaternionAlgebra.CartanNumber.re_cartanSMul,
      QuaternionAlgebra.CartanNumber.imI_cartanSMul, QuaternionAlgebra.CartanNumber.imJ_cartanSMul,
      QuaternionAlgebra.CartanNumber.imK_cartanSMul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      cartanHoradamSpinor_apply_zero, cartanHoradamSpinor_apply_one, re_cartanHoradam,
      imI_cartanHoradam, imJ_cartanHoradam, imK_cartanHoradam, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      smul_eq_mul] <;>
    ring

/-- **Complex-root Binet formula for Cartan--Horadam spinors.** For any nonzero discriminant
`p ^ 2 + 4 * q ≠ 0` (including negative real discriminant) and `s : ℂ` with
`s ^ 2 = ((p ^ 2 + 4 * q : ℝ) : ℂ)`, `SCW_n` is given in terms of `((p + s) / 2) ^ n` and
`((p - s) / 2) ^ n`. -/
theorem cartanHoradamSpinor_eq_binet_of_sq_eq (a b : ℝ) {p q : ℝ} {s : ℂ}
    (hΔ : p ^ 2 + 4 * q ≠ 0) (hs_sq : s ^ 2 = ((p ^ 2 + 4 * q : ℝ) : ℂ)) (n : ℕ) :
    cartanHoradamSpinor a b p q n =
      ((((p : ℂ) + s) / 2) ^ n) •
          ((1 / (2 * s)) •
            ((2 : ℂ) • cartanHoradamSpinor a b p q 1 - (p : ℂ) • cartanHoradamSpinor a b p q 0 +
              s • cartanHoradamSpinor a b p q 0)) +
        ((((p : ℂ) - s) / 2) ^ n) •
          ((1 / (2 * s)) •
            ((s + (p : ℂ)) • cartanHoradamSpinor a b p q 0 -
              (2 : ℂ) • cartanHoradamSpinor a b p q 1)) := by
  have hΔ' : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have hs_sq' : s ^ 2 = (p : ℂ) ^ 2 + 4 * (q : ℂ) := by exact_mod_cast hs_sq
  have h := cartanHoradam_complex_eq_binet (a : ℂ) (b : ℂ) hΔ' hs_sq' n
  rw [← cartanHoradam_ofReal, ← cartanHoradam_ofReal a b p q 0,
    ← cartanHoradam_ofReal a b p q 1] at h
  have hspin := congrArg CartanNumber.toSpinorComplex h
  simpa only [CartanNumber.toSpinorComplex_ofReal, ← cartanHoradamSpinor_def, map_add, map_sub,
    map_smul] using hspin

/-- **Expanded Binet formula for Cartan--Horadam spinors.** Gives the explicit polynomial
coefficients `x_0, y_0, x_1, y_1` in `(a, b, p, q, √(p ^ 2 + 4 * q))`, correcting the coordinate
expressions in Theorem 2.16 (`cartan_horadam.tex`, lines 1084–1095). -/
theorem cartanHoradamSpinor_real_eq_binet_expanded (a b : ℝ) {p q : ℝ}
    (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    let s : ℝ := Real.sqrt (p ^ 2 + 4 * q)
    cartanHoradamSpinor a b p q n =
      (((1 / (2 * s) : ℝ) : ℂ) * ((horadamRootPlus p q ^ n : ℝ) : ℂ)) •
        ![((2 * b - p * a + s * a : ℝ) : ℂ) +
            ((((p * b + q * a) * (p ^ 2 + p * s + 2 * p + 2 * q + 2 * s) +
                b * q * (p + s + 4)) / 2 : ℝ) : ℂ) * Complex.I,
          ((((p * b + q * a) * (-p ^ 2 - p * s + 2 * p - 2 * q + 2 * s) +
                b * q * (-p - s + 4)) / 2 : ℝ) : ℂ) +
            ((b * p + 2 * a * q + b * s : ℝ) : ℂ) * Complex.I] +
      (((1 / (2 * s) : ℝ) : ℂ) * ((horadamRootMinus p q ^ n : ℝ) : ℂ)) •
        ![((-2 * b + p * a + s * a : ℝ) : ℂ) +
            ((((p * b + q * a) * (-p ^ 2 + p * s - 2 * p - 2 * q + 2 * s) +
                b * q * (-p + s - 4)) / 2 : ℝ) : ℂ) * Complex.I,
          ((((p * b + q * a) * (p ^ 2 - p * s - 2 * p + 2 * q + 2 * s) +
                b * q * (p - s - 4)) / 2 : ℝ) : ℂ) +
            ((-b * p - 2 * a * q + b * s : ℝ) : ℂ) * Complex.I] := by
  intro s
  have h1 : horadam a b p q 1 = b := horadam_one a b p q
  have h2 : horadam a b p q 2 = p * b + q * a := horadam_two a b p q
  have h3 : horadam a b p q 3 = p * (p * b + q * a) + q * b := horadam_three a b p q
  have h4 : horadam a b p q 4 = p * (p * (p * b + q * a) + q * b) + q * (p * b + q * a) := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, horadam_add_two, h3, h2]
  rw [cartanHoradamSpinor_real_eq_binet a b hΔ n]
  dsimp only [s]
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, cartanHoradamSpinor_apply_zero,
      cartanHoradamSpinor_apply_one, Nat.zero_add, Nat.reduceAdd, horadam_zero, h1, h2, h3, h4,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, smul_eq_mul] <;>
    ring

/-- **Binet formula for Cartan Pell spinors `SCP_n`.** -/
theorem cartanPellSpinor_eq_binet (n : ℕ) :
    cartanPellSpinor n =
      (((1 + Real.sqrt 2) ^ n : ℝ) : ℂ) •
          (((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) •
            ![2 + ((9 * Real.sqrt 2 + 13 : ℝ) : ℂ) * Complex.I,
              ((-1 - Real.sqrt 2 : ℝ) : ℂ) + ((2 * Real.sqrt 2 + 2 : ℝ) : ℂ) * Complex.I]) +
        (((1 - Real.sqrt 2) ^ n : ℝ) : ℂ) •
          (((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) •
            ![-2 + ((9 * Real.sqrt 2 - 13 : ℝ) : ℂ) * Complex.I,
              ((1 - Real.sqrt 2 : ℝ) : ℂ) + ((2 * Real.sqrt 2 - 2 : ℝ) : ℂ) * Complex.I]) := by
  have hΔ : (0 : ℝ) < 2 ^ 2 + 4 * 1 := by norm_num
  have h8 : Real.sqrt ((2 : ℝ) ^ 2 + 4 * 1) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hp : horadamRootPlus (2 : ℝ) 1 = 1 + Real.sqrt 2 := by rw [horadamRootPlus_def, h8]; ring
  have hm : horadamRootMinus (2 : ℝ) 1 = 1 - Real.sqrt 2 := by rw [horadamRootMinus_def, h8]; ring
  have h0 : cartanHoradamSpinor 0 1 2 1 0 = cartanPellSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 0 1 2 1 1 = cartanPellSpinor 1 := rfl
  rw [cartanPellSpinor_def, cartanHoradamSpinor_real_eq_binet 0 1 hΔ n, hp, hm, h8, h0, h1,
    cartanPellSpinor_zero, cartanPellSpinor_one]
  ext idx; fin_cases idx <;> simp [div_eq_inv_mul] <;> ring

/-- **Binet formula for Cartan Pell--Lucas spinors `SCp_n`.** -/
theorem cartanPellLucasSpinor_eq_binet (n : ℕ) :
    cartanPellLucasSpinor n =
      (((1 + Real.sqrt 2) ^ n : ℝ) : ℂ) •
          (((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) •
            ![((-2 + 4 * Real.sqrt 2 : ℝ) : ℂ) + ((23 + 17 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I,
              ((-3 - Real.sqrt 2 : ℝ) : ℂ) + ((6 + 2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I]) +
        (((1 - Real.sqrt 2) ^ n : ℝ) : ℂ) •
          (((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) •
            ![((2 + 4 * Real.sqrt 2 : ℝ) : ℂ) + ((-23 + 17 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I,
              ((3 - Real.sqrt 2 : ℝ) : ℂ) + ((-6 + 2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I]) := by
  have hΔ : (0 : ℝ) < 2 ^ 2 + 4 * 1 := by norm_num
  have h8 : Real.sqrt ((2 : ℝ) ^ 2 + 4 * 1) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hp : horadamRootPlus (2 : ℝ) 1 = 1 + Real.sqrt 2 := by rw [horadamRootPlus_def, h8]; ring
  have hm : horadamRootMinus (2 : ℝ) 1 = 1 - Real.sqrt 2 := by rw [horadamRootMinus_def, h8]; ring
  have h0 : cartanHoradamSpinor 2 1 2 1 0 = cartanPellLucasSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 2 1 2 1 1 = cartanPellLucasSpinor 1 := rfl
  rw [cartanPellLucasSpinor_def, cartanHoradamSpinor_real_eq_binet 2 1 hΔ n, hp, hm, h8, h0, h1,
    cartanPellLucasSpinor_zero, cartanPellLucasSpinor_one]
  ext idx; fin_cases idx <;> simp [div_eq_inv_mul] <;> ring

/-- **Binet formula for Cartan Jacobsthal spinors `SCJ_n`.** -/
theorem cartanJacobsthalSpinor_eq_binet (n : ℕ) :
    cartanJacobsthalSpinor n =
      (((2 : ℝ) ^ n : ℝ) : ℂ) • ((1 / 3 : ℂ) • ![1 + 8 * Complex.I, 2 * Complex.I]) +
        ((((-1 : ℝ) ^ n) : ℝ) : ℂ) •
          ((1 / 3 : ℂ) • ![-1 - (1 / 2 : ℂ) * Complex.I, -(3 / 2 : ℂ) + Complex.I]) := by
  have hΔ : (0 : ℝ) < 1 ^ 2 + 4 * 2 := by norm_num
  have h9 : Real.sqrt ((1 : ℝ) ^ 2 + 4 * 2) = 3 := by
    rw [show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : horadamRootPlus (1 : ℝ) 2 = 2 := by rw [horadamRootPlus_def, h9]; norm_num
  have hm : horadamRootMinus (1 : ℝ) 2 = -1 := by rw [horadamRootMinus_def, h9]; norm_num
  have h0 : cartanHoradamSpinor 0 1 1 2 0 = cartanJacobsthalSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 0 1 1 2 1 = cartanJacobsthalSpinor 1 := rfl
  rw [cartanJacobsthalSpinor_def, cartanHoradamSpinor_real_eq_binet 0 1 hΔ n, hp, hm, h9, h0, h1,
    cartanJacobsthalSpinor_zero, cartanJacobsthalSpinor_one]
  ext idx; fin_cases idx <;> simp <;> ring

/-- **Binet formula for Cartan Jacobsthal--Lucas spinors `SCj_n`.** -/
theorem cartanJacobsthalLucasSpinor_eq_binet (n : ℕ) :
    cartanJacobsthalLucasSpinor n =
      (((2 : ℝ) ^ n : ℝ) : ℂ) • ![1 + 8 * Complex.I, 2 * Complex.I] +
        ((((-1 : ℝ) ^ n) : ℝ) : ℂ) • ![1 + (1 / 2 : ℂ) * Complex.I, (3 / 2 : ℂ) - Complex.I] := by
  have hΔ : (0 : ℝ) < 1 ^ 2 + 4 * 2 := by norm_num
  have h9 : Real.sqrt ((1 : ℝ) ^ 2 + 4 * 2) = 3 := by
    rw [show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : horadamRootPlus (1 : ℝ) 2 = 2 := by rw [horadamRootPlus_def, h9]; norm_num
  have hm : horadamRootMinus (1 : ℝ) 2 = -1 := by rw [horadamRootMinus_def, h9]; norm_num
  have h0 : cartanHoradamSpinor 2 1 1 2 0 = cartanJacobsthalLucasSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 2 1 1 2 1 = cartanJacobsthalLucasSpinor 1 := rfl
  rw [cartanJacobsthalLucasSpinor_def, cartanHoradamSpinor_real_eq_binet 2 1 hΔ n, hp, hm, h9,
    h0, h1, cartanJacobsthalLucasSpinor_zero, cartanJacobsthalLucasSpinor_one]
  ext idx; fin_cases idx <;> simp <;> ring

end SpinorBinet

/-! ### Convergent generating functions for Cartan Horadam spinors (Theorem 2.17) -/

section SpinorGeneratingFunction

private lemma horadam_ofReal_eq (a b p q : ℝ) (n : ℕ) :
    ((horadam a b p q n : ℝ) : ℂ) = horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) n := by
  simpa using horadam_map Complex.ofRealHom a b p q n

private lemma summable_horadam_complex (a b p q : ℝ) (x : ℂ) (k : ℕ)
    (hx : |p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1) :
    Summable (fun n : ℕ ↦ ((horadam a b p q (n + k) : ℝ) : ℂ) * x ^ n) := by
  have hx' : ‖(p : ℂ)‖ * ‖x‖ + ‖(q : ℂ)‖ * ‖x‖ ^ 2 < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  simpa only [horadam_ofReal_eq] using
    summable_horadam_add_mul_pow (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) x k hx'

private lemma tsum_horadam_complex_eq (a b p q : ℝ) (x : ℂ) (k : ℕ)
    (hx : |p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1) :
    (∑' n : ℕ, ((horadam a b p q (n + k) : ℝ) : ℂ) * x ^ n) =
      (horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) k +
        (horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (k + 1) -
          (p : ℂ) * horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) k) * x) /
        (1 - (p : ℂ) * x - (q : ℂ) * x ^ 2) := by
  have hx' : ‖(p : ℂ)‖ * ‖x‖ + ‖(q : ℂ)‖ * ‖x‖ ^ 2 < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  simpa only [horadam_ofReal_eq] using
    tsum_horadam_add_mul_pow (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) x k hx'

/-- **Complex-variable generating function for `cartanHoradamSpinor` on
`|p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanHoradamSpinor_mul_pow_complex (a b p q : ℝ) (x : ℂ)
    (hx : |p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1) :
    ![∑' n : ℕ, cartanHoradamSpinor a b p q n 0 * x ^ n,
      ∑' n : ℕ, cartanHoradamSpinor a b p q n 1 * x ^ n] =
      (1 - (p : ℂ) * x - (q : ℂ) * x ^ 2)⁻¹ •
        (cartanHoradamSpinor a b p q 0 +
          x • (cartanHoradamSpinor a b p q 1 - (p : ℂ) • cartanHoradamSpinor a b p q 0)) := by
  have hs0 := summable_horadam_complex a b p q x 0 hx
  have hs1 := summable_horadam_complex a b p q x 1 hx
  have hs2 := summable_horadam_complex a b p q x 2 hx
  have hs3 := summable_horadam_complex a b p q x 3 hx
  have ht0 := tsum_horadam_complex_eq a b p q x 0 hx
  have ht1 := tsum_horadam_complex_eq a b p q x 1 hx
  have ht2 := tsum_horadam_complex_eq a b p q x 2 hx
  have ht3 := tsum_horadam_complex_eq a b p q x 3 hx
  ext idx
  fin_cases idx
  · have hfn : (fun n : ℕ ↦ cartanHoradamSpinor a b p q n 0 * x ^ n) =
        fun n : ℕ ↦ ((horadam a b p q (n + 0) : ℝ) : ℂ) * x ^ n +
          (((horadam a b p q (n + 2) : ℝ) : ℂ) * x ^ n +
            (1 / 2 : ℂ) • (((horadam a b p q (n + 3) : ℝ) : ℂ) * x ^ n)) * Complex.I := by
      ext n; rw [cartanHoradamSpinor_apply_zero]
      simp only [Nat.add_zero, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
        smul_eq_mul]
      ring
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [hfn, hs0.tsum_add ((hs2.add (hs3.const_smul (1 / 2 : ℂ))).mul_right Complex.I),
      (hs2.add (hs3.const_smul (1 / 2 : ℂ))).tsum_mul_right,
      hs2.tsum_add (hs3.const_smul (1 / 2 : ℂ)), hs3.tsum_const_smul, ht0, ht2, ht3]
    simp [horadam_zero, horadam_one, horadam_add_two, div_eq_inv_mul]
    ring
  · have hfn : (fun n : ℕ ↦ cartanHoradamSpinor a b p q n 1 * x ^ n) =
        fun n : ℕ ↦ (((horadam a b p q (n + 2) : ℝ) : ℂ) * x ^ n -
          (1 / 2 : ℂ) • (((horadam a b p q (n + 3) : ℝ) : ℂ) * x ^ n)) +
          (((horadam a b p q (n + 1) : ℝ) : ℂ) * x ^ n) * Complex.I := by
      ext n; rw [cartanHoradamSpinor_apply_one]
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, smul_eq_mul]
      ring
    simp only [Fin.mk_one, Matrix.cons_val_one]
    rw [hfn, (hs2.sub (hs3.const_smul (1 / 2 : ℂ))).tsum_add (hs1.mul_right Complex.I),
      hs2.tsum_sub (hs3.const_smul (1 / 2 : ℂ)), hs3.tsum_const_smul, hs1.tsum_mul_right,
      ht1, ht2, ht3]
    simp [horadam_zero, horadam_one, horadam_add_two, div_eq_inv_mul]
    ring

/-- **Convergent generating function for `cartanHoradamSpinor` on `|p| * |x| + |q| * |x| ^ 2 < 1`.**
The coordinatewise power series `∑_{n=0}^∞ SCW_n x^n` equals
`(1 - p * x - q * x ^ 2)⁻¹ • (SCW_0 + x • (SCW_1 - p • SCW_0))`. -/
theorem tsum_cartanHoradamSpinor_mul_pow (a b p q x : ℝ)
    (hx : |p| * |x| + |q| * |x| ^ 2 < 1) :
    ![∑' n : ℕ, cartanHoradamSpinor a b p q n 0 * (x : ℂ) ^ n,
      ∑' n : ℕ, cartanHoradamSpinor a b p q n 1 * (x : ℂ) ^ n] =
      ((1 - p * x - q * x ^ 2 : ℝ) : ℂ)⁻¹ •
        (cartanHoradamSpinor a b p q 0 +
          (x : ℂ) • (cartanHoradamSpinor a b p q 1 -
            (p : ℂ) • cartanHoradamSpinor a b p q 0)) := by
  simpa using tsum_cartanHoradamSpinor_mul_pow_complex a b p q (x : ℂ) (by simpa using hx)

/-- Cleared-denominator complex form of `tsum_cartanHoradamSpinor_mul_pow_complex`. -/
theorem mul_tsum_cartanHoradamSpinor_mul_pow_complex (a b p q : ℝ) (x : ℂ)
    (hx : |p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1) :
    (1 - (p : ℂ) * x - (q : ℂ) * x ^ 2) •
        ![∑' n : ℕ, cartanHoradamSpinor a b p q n 0 * x ^ n,
          ∑' n : ℕ, cartanHoradamSpinor a b p q n 1 * x ^ n] =
      cartanHoradamSpinor a b p q 0 +
        x • (cartanHoradamSpinor a b p q 1 - (p : ℂ) • cartanHoradamSpinor a b p q 0) := by
  have hx' : ‖(p : ℂ)‖ * ‖x‖ + ‖(q : ℂ)‖ * ‖x‖ ^ 2 < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  rw [tsum_cartanHoradamSpinor_mul_pow_complex a b p q x hx, ← mul_smul,
    mul_inv_cancel₀ (one_sub_ne_zero_of_norm_mul_add_lt_one hx'), one_smul]

/-- Cleared-denominator form of `tsum_cartanHoradamSpinor_mul_pow`. -/
theorem mul_tsum_cartanHoradamSpinor_mul_pow (a b p q x : ℝ)
    (hx : |p| * |x| + |q| * |x| ^ 2 < 1) :
    ((1 - p * x - q * x ^ 2 : ℝ) : ℂ) •
        ![∑' n : ℕ, cartanHoradamSpinor a b p q n 0 * (x : ℂ) ^ n,
          ∑' n : ℕ, cartanHoradamSpinor a b p q n 1 * (x : ℂ) ^ n] =
      cartanHoradamSpinor a b p q 0 +
        (x : ℂ) • (cartanHoradamSpinor a b p q 1 -
          (p : ℂ) • cartanHoradamSpinor a b p q 0) := by
  simpa using mul_tsum_cartanHoradamSpinor_mul_pow_complex a b p q (x : ℂ) (by simpa using hx)

private lemma summable_cartanHoradamSpinor_coord_complex (a b p q : ℝ) (x : ℂ)
    (hx : |p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1) (idx : Fin 2) :
    Summable (fun n : ℕ ↦ cartanHoradamSpinor a b p q n idx * x ^ n) := by
  have hs0 := summable_horadam_complex a b p q x 0 hx
  have hs1 := summable_horadam_complex a b p q x 1 hx
  have hs2 := summable_horadam_complex a b p q x 2 hx
  have hs3 := summable_horadam_complex a b p q x 3 hx
  fin_cases idx
  · have hfn : (fun n : ℕ ↦ cartanHoradamSpinor a b p q n 0 * x ^ n) =
        fun n : ℕ ↦ ((horadam a b p q (n + 0) : ℝ) : ℂ) * x ^ n +
          (((horadam a b p q (n + 2) : ℝ) : ℂ) * x ^ n +
            (1 / 2 : ℂ) • (((horadam a b p q (n + 3) : ℝ) : ℂ) * x ^ n)) * Complex.I := by
      ext n; rw [cartanHoradamSpinor_apply_zero]
      simp only [Nat.add_zero, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
        smul_eq_mul]
      ring
    change Summable (fun n : ℕ ↦ cartanHoradamSpinor a b p q n 0 * x ^ n)
    rw [hfn]
    exact hs0.add ((hs2.add (hs3.const_smul (1 / 2 : ℂ))).mul_right Complex.I)
  · have hfn : (fun n : ℕ ↦ cartanHoradamSpinor a b p q n 1 * x ^ n) =
        fun n : ℕ ↦ (((horadam a b p q (n + 2) : ℝ) : ℂ) * x ^ n -
          (1 / 2 : ℂ) • (((horadam a b p q (n + 3) : ℝ) : ℂ) * x ^ n)) +
          (((horadam a b p q (n + 1) : ℝ) : ℂ) * x ^ n) * Complex.I := by
      ext n; rw [cartanHoradamSpinor_apply_one]
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, smul_eq_mul]
      ring
    change Summable (fun n : ℕ ↦ cartanHoradamSpinor a b p q n 1 * x ^ n)
    rw [hfn]
    exact (hs2.sub (hs3.const_smul (1 / 2 : ℂ))).add (hs1.mul_right Complex.I)

/-- **Complex-variable summability of `∑' n, x ^ n • cartanHoradamSpinor a b p q n` in
`Fin 2 → ℂ` on `|p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1`.** -/
theorem summable_smul_cartanHoradamSpinor_complex (a b p q : ℝ) (x : ℂ)
    (hx : |p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1) :
    Summable (fun n : ℕ ↦ x ^ n • cartanHoradamSpinor a b p q n) := by
  rw [Pi.summable]
  intro idx
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm (x ^ _)] using
    summable_cartanHoradamSpinor_coord_complex a b p q x hx idx

/-- **Summability of the vector-valued Cartan--Horadam spinor power series in `Fin 2 → ℂ`
on `|p| * |x| + |q| * |x| ^ 2 < 1`.** -/
theorem summable_smul_cartanHoradamSpinor (a b p q x : ℝ)
    (hx : |p| * |x| + |q| * |x| ^ 2 < 1) :
    Summable (fun n : ℕ ↦ (x : ℂ) ^ n • cartanHoradamSpinor a b p q n) :=
  summable_smul_cartanHoradamSpinor_complex a b p q (x : ℂ) (by simpa using hx)

/-- **Complex-variable vector-valued generating function for `cartanHoradamSpinor` in
`Fin 2 → ℂ` on `|p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_smul_cartanHoradamSpinor_complex (a b p q : ℝ) (x : ℂ)
    (hx : |p| * ‖x‖ + |q| * ‖x‖ ^ 2 < 1) :
    (∑' n : ℕ, x ^ n • cartanHoradamSpinor a b p q n) =
      (1 - (p : ℂ) * x - (q : ℂ) * x ^ 2)⁻¹ •
        (cartanHoradamSpinor a b p q 0 +
          x • (cartanHoradamSpinor a b p q 1 - (p : ℂ) • cartanHoradamSpinor a b p q 0)) := by
  have hs := summable_smul_cartanHoradamSpinor_complex a b p q x hx
  have hcoord := tsum_cartanHoradamSpinor_mul_pow_complex a b p q x hx
  ext idx
  rw [← (Pi.hasSum.mp hs.hasSum idx).tsum_eq]
  have hmul :
      (∑' n : ℕ, (x ^ n • cartanHoradamSpinor a b p q n) idx) =
        ∑' n : ℕ, cartanHoradamSpinor a b p q n idx * x ^ n := by
    congr 1; ext n; simp [smul_eq_mul, mul_comm]
  rw [hmul]
  have hidx := congrFun hcoord idx
  fin_cases idx <;> simpa using hidx

/-- **Vector-valued generating function for `cartanHoradamSpinor` in `Fin 2 → ℂ` on
`|p| * |x| + |q| * |x| ^ 2 < 1`.** -/
theorem tsum_smul_cartanHoradamSpinor (a b p q x : ℝ)
    (hx : |p| * |x| + |q| * |x| ^ 2 < 1) :
    (∑' n : ℕ, (x : ℂ) ^ n • cartanHoradamSpinor a b p q n) =
      ((1 - p * x - q * x ^ 2 : ℝ) : ℂ)⁻¹ •
        (cartanHoradamSpinor a b p q 0 +
          (x : ℂ) • (cartanHoradamSpinor a b p q 1 -
            (p : ℂ) • cartanHoradamSpinor a b p q 0)) := by
  simpa using tsum_smul_cartanHoradamSpinor_complex a b p q (x : ℂ) (by simpa using hx)

/-- **Complex-variable generating function for Cartan Fibonacci spinors `SCF_n` on
`‖x‖ + ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanFibSpinor_mul_pow_complex (x : ℂ) (hx : ‖x‖ + ‖x‖ ^ 2 < 1) :
    ![∑' n : ℕ, cartanFibSpinor n 0 * x ^ n,
      ∑' n : ℕ, cartanFibSpinor n 1 * x ^ n] =
      (1 - x - x ^ 2)⁻¹ • ![x + (2 + (3 / 2 : ℂ) * x) * Complex.I, x / 2 + Complex.I] := by
  have hx' : |(1 : ℝ)| * ‖x‖ + |(1 : ℝ)| * ‖x‖ ^ 2 < 1 := by simpa using hx
  have h := tsum_cartanHoradamSpinor_mul_pow_complex 0 1 1 1 x hx'
  have h0 : cartanHoradamSpinor 0 1 1 1 0 = cartanFibSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 0 1 1 1 1 = cartanFibSpinor 1 := rfl
  rw [h0, h1, cartanFibSpinor_zero, cartanFibSpinor_one] at h
  simp only [cartanFibSpinor_def]
  rw [h]
  simp only [Complex.ofReal_one, one_mul]
  refine congrArg (fun v : Fin 2 → ℂ ↦ (1 - x - x ^ 2)⁻¹ • v) ?_
  ext idx; fin_cases idx <;> simp <;> ring

/-- **Generating function for Cartan Fibonacci spinors `SCF_n` on `|x| + |x| ^ 2 < 1`.** -/
theorem tsum_cartanFibSpinor_mul_pow (x : ℝ) (hx : |x| + |x| ^ 2 < 1) :
    ![∑' n : ℕ, cartanFibSpinor n 0 * (x : ℂ) ^ n,
      ∑' n : ℕ, cartanFibSpinor n 1 * (x : ℂ) ^ n] =
      ((1 - x - x ^ 2 : ℝ) : ℂ)⁻¹ •
        ![(x : ℂ) + (2 + (3 / 2 : ℂ) * (x : ℂ)) * Complex.I,
          ((x / 2 : ℝ) : ℂ) + Complex.I] := by
  simpa [div_eq_inv_mul] using tsum_cartanFibSpinor_mul_pow_complex (x : ℂ) (by simpa using hx)

/-- **Complex-variable generating function for Cartan Pell spinors `SCP_n` on
`2 * ‖x‖ + ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanPellSpinor_mul_pow_complex (x : ℂ) (hx : 2 * ‖x‖ + ‖x‖ ^ 2 < 1) :
    ![∑' n : ℕ, cartanPellSpinor n 0 * x ^ n,
      ∑' n : ℕ, cartanPellSpinor n 1 * x ^ n] =
      (1 - 2 * x - x ^ 2)⁻¹ •
        ![x * (1 + 2 * Complex.I) + (9 / 2 : ℂ) * Complex.I, -(1 / 2 : ℂ) + Complex.I] := by
  have hx' : |(2 : ℝ)| * ‖x‖ + |(1 : ℝ)| * ‖x‖ ^ 2 < 1 := by simpa using hx
  have h := tsum_cartanHoradamSpinor_mul_pow_complex 0 1 2 1 x hx'
  have h0 : cartanHoradamSpinor 0 1 2 1 0 = cartanPellSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 0 1 2 1 1 = cartanPellSpinor 1 := rfl
  rw [h0, h1, cartanPellSpinor_zero, cartanPellSpinor_one] at h
  simp only [cartanPellSpinor_def]
  rw [h]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, one_mul]
  refine congrArg (fun v : Fin 2 → ℂ ↦ (1 - 2 * x - x ^ 2)⁻¹ • v) ?_
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> ring

/-- **Generating function for Cartan Pell spinors `SCP_n` on `2 * |x| + |x| ^ 2 < 1`.** -/
theorem tsum_cartanPellSpinor_mul_pow (x : ℝ) (hx : 2 * |x| + |x| ^ 2 < 1) :
    ![∑' n : ℕ, cartanPellSpinor n 0 * (x : ℂ) ^ n,
      ∑' n : ℕ, cartanPellSpinor n 1 * (x : ℂ) ^ n] =
      ((1 - 2 * x - x ^ 2 : ℝ) : ℂ)⁻¹ •
        ![(x : ℂ) * (1 + 2 * Complex.I) + (9 / 2 : ℂ) * Complex.I,
          -(1 / 2 : ℂ) + Complex.I] := by
  simpa using tsum_cartanPellSpinor_mul_pow_complex (x : ℂ) (by simpa using hx)

/-- **Complex-variable generating function for Cartan Pell--Lucas spinors `SCp_n` on
`2 * ‖x‖ + ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanPellLucasSpinor_mul_pow_complex (x : ℂ) (hx : 2 * ‖x‖ + ‖x‖ ^ 2 < 1) :
    ![∑' n : ℕ, cartanPellLucasSpinor n 0 * x ^ n,
      ∑' n : ℕ, cartanPellLucasSpinor n 1 * x ^ n] =
      (1 - 2 * x - x ^ 2)⁻¹ •
        ![-3 * x + 2 + (3 * x + 17 / 2) * Complex.I,
          -x - 1 / 2 + (2 * x + 1) * Complex.I] := by
  have hx' : |(2 : ℝ)| * ‖x‖ + |(1 : ℝ)| * ‖x‖ ^ 2 < 1 := by simpa using hx
  have h := tsum_cartanHoradamSpinor_mul_pow_complex 2 1 2 1 x hx'
  have h0 : cartanHoradamSpinor 2 1 2 1 0 = cartanPellLucasSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 2 1 2 1 1 = cartanPellLucasSpinor 1 := rfl
  rw [h0, h1, cartanPellLucasSpinor_zero, cartanPellLucasSpinor_one] at h
  simp only [cartanPellLucasSpinor_def]
  rw [h]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, one_mul]
  refine congrArg (fun v : Fin 2 → ℂ ↦ (1 - 2 * x - x ^ 2)⁻¹ • v) ?_
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> ring

/-- **Generating function for Cartan Pell--Lucas spinors `SCp_n` on `2 * |x| + |x| ^ 2 < 1`.** -/
theorem tsum_cartanPellLucasSpinor_mul_pow (x : ℝ) (hx : 2 * |x| + |x| ^ 2 < 1) :
    ![∑' n : ℕ, cartanPellLucasSpinor n 0 * (x : ℂ) ^ n,
      ∑' n : ℕ, cartanPellLucasSpinor n 1 * (x : ℂ) ^ n] =
      ((1 - 2 * x - x ^ 2 : ℝ) : ℂ)⁻¹ •
        ![-3 * (x : ℂ) + 2 + (3 * (x : ℂ) + 17 / 2) * Complex.I,
          -(x : ℂ) - 1 / 2 + (2 * (x : ℂ) + 1) * Complex.I] := by
  simpa using tsum_cartanPellLucasSpinor_mul_pow_complex (x : ℂ) (by simpa using hx)

/-- **Complex-variable generating function for Cartan Jacobsthal spinors `SCJ_n` on
`‖x‖ + 2 * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthalSpinor_mul_pow_complex (x : ℂ) (hx : ‖x‖ + 2 * ‖x‖ ^ 2 < 1) :
    ![∑' n : ℕ, cartanJacobsthalSpinor n 0 * x ^ n,
      ∑' n : ℕ, cartanJacobsthalSpinor n 1 * x ^ n] =
      (1 - x - 2 * x ^ 2)⁻¹ • ![x + (3 * x + 5 / 2) * Complex.I, x - 1 / 2 + Complex.I] := by
  have hx' : |(1 : ℝ)| * ‖x‖ + |(2 : ℝ)| * ‖x‖ ^ 2 < 1 := by simpa using hx
  have h := tsum_cartanHoradamSpinor_mul_pow_complex 0 1 1 2 x hx'
  have h0 : cartanHoradamSpinor 0 1 1 2 0 = cartanJacobsthalSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 0 1 1 2 1 = cartanJacobsthalSpinor 1 := rfl
  rw [h0, h1, cartanJacobsthalSpinor_zero, cartanJacobsthalSpinor_one] at h
  simp only [cartanJacobsthalSpinor_def]
  rw [h]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, one_mul]
  refine congrArg (fun v : Fin 2 → ℂ ↦ (1 - x - 2 * x ^ 2)⁻¹ • v) ?_
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> ring

/-- **Generating function for Cartan Jacobsthal spinors `SCJ_n` on `|x| + 2 * |x| ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthalSpinor_mul_pow (x : ℝ) (hx : |x| + 2 * |x| ^ 2 < 1) :
    ![∑' n : ℕ, cartanJacobsthalSpinor n 0 * (x : ℂ) ^ n,
      ∑' n : ℕ, cartanJacobsthalSpinor n 1 * (x : ℂ) ^ n] =
      ((1 - x - 2 * x ^ 2 : ℝ) : ℂ)⁻¹ •
        ![(x : ℂ) + (3 * (x : ℂ) + 5 / 2) * Complex.I,
          (x : ℂ) - 1 / 2 + Complex.I] := by
  simpa using tsum_cartanJacobsthalSpinor_mul_pow_complex (x : ℂ) (by simpa using hx)

/-- **Complex-variable generating function for Cartan Jacobsthal--Lucas spinors `SCj_n` on
`‖x‖ + 2 * ‖x‖ ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthalLucasSpinor_mul_pow_complex (x : ℂ) (hx : ‖x‖ + 2 * ‖x‖ ^ 2 < 1) :
    ![∑' n : ℕ, cartanJacobsthalLucasSpinor n 0 * x ^ n,
      ∑' n : ℕ, cartanJacobsthalLucasSpinor n 1 * x ^ n] =
      (1 - x - 2 * x ^ 2)⁻¹ •
        ![2 - x + (7 * x + 17 / 2) * Complex.I,
          3 / 2 - 3 * x + (4 * x + 1) * Complex.I] := by
  have hx' : |(1 : ℝ)| * ‖x‖ + |(2 : ℝ)| * ‖x‖ ^ 2 < 1 := by simpa using hx
  have h := tsum_cartanHoradamSpinor_mul_pow_complex 2 1 1 2 x hx'
  have h0 : cartanHoradamSpinor 2 1 1 2 0 = cartanJacobsthalLucasSpinor 0 := rfl
  have h1 : cartanHoradamSpinor 2 1 1 2 1 = cartanJacobsthalLucasSpinor 1 := rfl
  rw [h0, h1, cartanJacobsthalLucasSpinor_zero, cartanJacobsthalLucasSpinor_one] at h
  simp only [cartanJacobsthalLucasSpinor_def]
  rw [h]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, one_mul]
  refine congrArg (fun v : Fin 2 → ℂ ↦ (1 - x - 2 * x ^ 2)⁻¹ • v) ?_
  ext idx
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> ring

/-- **Generating function for Cartan Jacobsthal--Lucas spinors `SCj_n` on
`|x| + 2 * |x| ^ 2 < 1`.** -/
theorem tsum_cartanJacobsthalLucasSpinor_mul_pow (x : ℝ) (hx : |x| + 2 * |x| ^ 2 < 1) :
    ![∑' n : ℕ, cartanJacobsthalLucasSpinor n 0 * (x : ℂ) ^ n,
      ∑' n : ℕ, cartanJacobsthalLucasSpinor n 1 * (x : ℂ) ^ n] =
      ((1 - x - 2 * x ^ 2 : ℝ) : ℂ)⁻¹ •
        ![2 - (x : ℂ) + (7 * (x : ℂ) + 17 / 2) * Complex.I,
          3 / 2 - 3 * (x : ℂ) + (4 * (x : ℂ) + 1) * Complex.I] := by
  simpa using tsum_cartanJacobsthalLucasSpinor_mul_pow_complex (x : ℂ) (by simpa using hx)

/-- **Formal power series generating function for `cartanHoradamSpinor` in `Fin 2 → ℂ⟦X⟧`.**
Holds unconditionally without any convergence hypothesis. -/
theorem denom_mul_mk_cartanHoradamSpinor (a b p q : ℝ) :
    ((1 - Polynomial.C (p : ℂ) * Polynomial.X - Polynomial.C (q : ℂ) * Polynomial.X ^ 2 :
        Polynomial ℂ) : PowerSeries ℂ) •
      ![PowerSeries.mk (fun n ↦ cartanHoradamSpinor a b p q n 0),
        PowerSeries.mk (fun n ↦ cartanHoradamSpinor a b p q n 1)] =
      ![PowerSeries.C (cartanHoradamSpinor a b p q 0 0) +
          PowerSeries.X *
            PowerSeries.C ((cartanHoradamSpinor a b p q 1 -
              (p : ℂ) • cartanHoradamSpinor a b p q 0) 0),
        PowerSeries.C (cartanHoradamSpinor a b p q 0 1) +
          PowerSeries.X *
            PowerSeries.C ((cartanHoradamSpinor a b p q 1 -
              (p : ℂ) • cartanHoradamSpinor a b p q 0) 1)] := by
  have h0 := denom_mul_mk_horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ)
  have h1 := denom_mul_mk_horadam_add (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) 1
  have h2 := denom_mul_mk_horadam_add (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) 2
  have h3 := denom_mul_mk_horadam_add (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) 3
  refine funext fun idx ↦ ?_
  fin_cases idx
  · have hmk :
        PowerSeries.mk (fun n ↦ cartanHoradamSpinor a b p q n 0) =
          PowerSeries.mk (horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ)) +
            (PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 2)) +
              PowerSeries.C (1 / 2 : ℂ) *
                PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 3))) *
              PowerSeries.C Complex.I := by
      ext n
      simp [cartanHoradamSpinor_apply_zero, horadam_ofReal_eq, div_eq_inv_mul]
    simp only [Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    rw [hmk]
    calc
      ((1 - Polynomial.C (p : ℂ) * Polynomial.X -
            Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
          (PowerSeries.mk (horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ)) +
            (PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 2)) +
              PowerSeries.C (1 / 2 : ℂ) *
                PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 3))) *
              PowerSeries.C Complex.I)
        = (((1 - Polynomial.C (p : ℂ) * Polynomial.X -
              Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
            PowerSeries.mk (horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ))) +
          ((((1 - Polynomial.C (p : ℂ) * Polynomial.X -
                Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
              PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 2))) +
            PowerSeries.C (1 / 2 : ℂ) *
              (((1 - Polynomial.C (p : ℂ) * Polynomial.X -
                  Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
                PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 3)))) *
            PowerSeries.C Complex.I := by ring
      _ = _ := by
        rw [h0, h2, h3]
        simp [cartanHoradamSpinor_apply_zero, horadam_zero, horadam_one, horadam_add_two,
          Polynomial.coe_C, Polynomial.coe_X, div_eq_inv_mul]
        ring
  · have hmk :
        PowerSeries.mk (fun n ↦ cartanHoradamSpinor a b p q n 1) =
          (PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 2)) -
              PowerSeries.C (1 / 2 : ℂ) *
                PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 3))) +
            PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 1)) *
              PowerSeries.C Complex.I := by
      ext n
      simp [cartanHoradamSpinor_apply_one, horadam_ofReal_eq, div_eq_inv_mul]
    simp only [Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul]
    rw [hmk]
    calc
      ((1 - Polynomial.C (p : ℂ) * Polynomial.X -
            Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
          ((PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 2)) -
              PowerSeries.C (1 / 2 : ℂ) *
                PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 3))) +
            PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 1)) *
              PowerSeries.C Complex.I)
        = ((((1 - Polynomial.C (p : ℂ) * Polynomial.X -
                Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
              PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 2))) -
            PowerSeries.C (1 / 2 : ℂ) *
              (((1 - Polynomial.C (p : ℂ) * Polynomial.X -
                  Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
                PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 3)))) +
          (((1 - Polynomial.C (p : ℂ) * Polynomial.X -
                Polynomial.C (q : ℂ) * Polynomial.X ^ 2 : Polynomial ℂ) : PowerSeries ℂ) *
              PowerSeries.mk (fun n ↦ horadam (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (n + 1))) *
            PowerSeries.C Complex.I := by ring
      _ = _ := by
        rw [h1, h2, h3]
        simp [cartanHoradamSpinor_apply_one, horadam_zero, horadam_one, horadam_add_two,
          Polynomial.coe_C, Polynomial.coe_X, div_eq_inv_mul]
        ring

end SpinorGeneratingFunction

end Papers.arxiv_2512_07837

end
