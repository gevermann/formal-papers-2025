module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Selime Beyza Özçevik and Abdullah Dertli, "Cartan Horadam Spinors", arXiv:2512.07837 (v1),
   https://arxiv.org/abs/2512.07837v1. Original paper copyright (c) 2025 Selime Beyza Özçevik and
   Abdullah Dertli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2512_07837.CartanSpinors

/-!
# Counterexamples for Source Discrepancies in `arXiv:2512.07837v1`

This module provides machine-checked counterexamples over the canonical types `CartanNumber ℤ`,
`CartanNumber ℝ`, `Fin 2 → ℂ`, and `Matrix (Fin 2) (Fin 2) ℂ` for every mathematical discrepancy
documented under `## Formalization Notes` in `Papers/arxiv_2512_07837/README.md`.

## Main declarations

- `erratum_theorem2_4_pell_sum_ne`, `erratum_theorem2_4_pell_sub_ne`,
  `erratum_theorem2_4_pell_pred_succ_ne`, `erratum_theorem2_4_pell_two_mul_ne`: counterexamples
  for the unscaled Cartan Pell--Lucas identities in Theorem 2.4 (`cartan_horadam.tex`,
  lines 297–300).
- `erratum_definition2_6_cj3_ne`: counterexample for the evaluation of `Cj_3` in Definition 2.6
  (`cartan_horadam.tex`, line 368).
- `erratum_theorem2_7_first_ne`, `erratum_theorem2_7_second_ne`: counterexamples for the two
  Cartan Jacobsthal--Lucas identities in Theorem 2.7 (`cartan_horadam.tex`, lines 376–377).
- `erratum_definition2_10_cw0_ne`, `erratum_definition2_10_cw1_ne`: counterexamples for the
  polynomial expansions of `CW_0` and `CW_1` in Definition 2.10 (`cartan_horadam.tex`,
  lines 509–510).
- `erratum_theorem2_11_pell_binet_ne`, `erratum_theorem2_11_pell_binet_literal_ne`,
  `erratum_theorem2_11_jacobsthal_binet_ne`, `erratum_theorem2_11_pellLucas_binet_ne`,
  `erratum_theorem2_11_jacobsthalLucas_binet_ne`: counterexamples for the specialization Binet
  formulas in Theorem 2.11 (`cartan_horadam.tex`, lines 599–642).
- `erratum_theorem2_12_general_numerator_ne`, `erratum_theorem2_12_pell_gf_ne`,
  `erratum_theorem2_12_jacobsthal_gf_denom_ne`: counterexamples for the generating functions in
  Theorem 2.12 (`cartan_horadam.tex`, lines 647, 671, 677, 682).
- `erratum_definition2_14_not_unitary`: counterexample showing `cartanPellSpinorMatrix 0` is not
  in `Matrix.unitaryGroup (Fin 2) ℂ` (`cartan_horadam.tex`, line 734).
- `erratum_spinorConj_real_sign_ne`: counterexample for the real-part sign in the expanded Cartan
  spinor conjugate (`cartan_horadam.tex`, lines 862, 875, 886, 899, 910).
- `erratum_definition2_15_pell_spinor_rec_ne`: counterexample showing `SCP_2 ≠ SCP_1 + SCP_0` for
  the unweighted spinor recurrence in Definition 2.15 (`cartan_horadam.tex`, lines 960, 983).
- `erratum_theorem2_16_general_expanded_ne`, `erratum_theorem2_16_pell_binet_ne`,
  `erratum_theorem2_16_pell_binet_step1_ne`, `erratum_theorem2_16_pellLucas_binet_ne`,
  `erratum_theorem2_16_jacobsthal_binet_ne`, `erratum_theorem2_16_jacobsthalLucas_binet_ne`:
  counterexamples for the general and specialized Cartan Horadam spinor Binet formulas in
  Theorem 2.16 (`cartan_horadam.tex`, lines 1066, 1084–1095, 1136–1186).
- `erratum_theorem2_17_fib_gf_ne`, `erratum_theorem2_17_general_gf_ne`,
  `erratum_theorem2_17_pellLucas_gf_ne`, `erratum_theorem2_17_jacobsthalLucas_gf_ne`:
  counterexamples for the spinor generating functions in Theorem 2.17 (`cartan_horadam.tex`,
  lines 1193–1195, 1220, 1236, 1252).
-/

public section

namespace Papers.arxiv_2512_07837

open LinearRecurrence

/-! ### Theorem 2.4 (`cartan_horadam.tex`, lines 297–300) -/

/-- Counterexample at `n = 0` to `CP_n + CP_{n+1} = Cp_{n+1}` under Definition 2.3
`(a, b, p, q) = (2, 1, 2, 1)`. -/
theorem erratum_theorem2_4_pell_sum_ne :
    cartanPell ℤ 0 + cartanPell ℤ 1 ≠ cartanPellLucas ℤ 1 := by
  intro h
  have him := congrArg QuaternionAlgebra.CartanNumber.imI h
  simp [cartanPell_zero, cartanPell_one, cartanPellLucas_one] at him

/-- Counterexample at `n = 0` to `CP_{n+1} - CP_n = Cp_n` under Definition 2.3. -/
theorem erratum_theorem2_4_pell_sub_ne :
    cartanPell ℤ 1 - cartanPell ℤ 0 ≠ cartanPellLucas ℤ 0 := by
  intro h
  have hre := congrArg QuaternionAlgebra.CartanNumber.re h
  simp [cartanPell_zero, cartanPell_one, cartanPellLucas_zero] at hre

/-- Counterexample at `n = 1` to `CP_{n-1} + CP_{n+1} = Cp_n` under Definition 2.3. -/
theorem erratum_theorem2_4_pell_pred_succ_ne :
    cartanPell ℤ 0 + cartanPell ℤ 2 ≠ cartanPellLucas ℤ 1 := by
  intro h
  have hre := congrArg QuaternionAlgebra.CartanNumber.re h
  simp [cartanPell_zero, cartanPell_two, cartanPellLucas_one] at hre

/-- Counterexample at `n = 0` to `2 CP_n + Cp_n = Cp_{n+1}` under Definition 2.3. -/
theorem erratum_theorem2_4_pell_two_mul_ne :
    (2 : ℤ) • cartanPell ℤ 0 + cartanPellLucas ℤ 0 ≠ cartanPellLucas ℤ 1 := by
  intro h
  have hre := congrArg QuaternionAlgebra.CartanNumber.re h
  simp [cartanPell_zero, cartanPellLucas_zero, cartanPellLucas_one] at hre

/-! ### Definition 2.6 (`cartan_horadam.tex`, line 368) -/

/-- Counterexample showing `Cj_3 = ⟨7, 17, 31, 65⟩ ≠ ⟨7, 31, 65, 127⟩`. -/
theorem erratum_definition2_6_cj3_ne :
    cartanJacobsthalLucas ℤ 3 ≠ ⟨7, 31, 65, 127⟩ := by
  intro h
  have him := congrArg QuaternionAlgebra.CartanNumber.imI h
  simp [cartanJacobsthalLucas_three] at him

/-! ### Theorem 2.7 (`cartan_horadam.tex`, lines 376–377) -/

/-- Counterexample at `n = 1` to `CJ_n + Cj_n = 2 CJ_n` (the right-hand side is `2 CJ_{n+1}`). -/
theorem erratum_theorem2_7_first_ne :
    cartanJacobsthal ℤ 1 + cartanJacobsthalLucas ℤ 1 ≠ (2 : ℤ) • cartanJacobsthal ℤ 1 := by
  intro h
  have him := congrArg QuaternionAlgebra.CartanNumber.imI h
  simp [cartanJacobsthal_one, cartanJacobsthalLucas_one] at him

/-- Counterexample at `n = 1` to `3 CJ_{n+1} + Cj_n = 2^{n+1} (1 + 2i + 4j + 8k)`. -/
theorem erratum_theorem2_7_second_ne :
    (3 : ℤ) • cartanJacobsthal ℤ 2 + cartanJacobsthalLucas ℤ 1 ≠
      (2 : ℤ) ^ 2 • ⟨1, 2, 4, 8⟩ := by
  intro h
  have him := congrArg QuaternionAlgebra.CartanNumber.imI h
  simp [cartanJacobsthal_two, cartanJacobsthalLucas_one] at him

/-! ### Definition 2.10 (`cartan_horadam.tex`, lines 509–510) -/

/-- Counterexample at `(a, b, p, q) = (1, 1, 1, 2)` for the `k`-coefficient of `CW_0` when `q * b`
is replaced by `p * b`. -/
theorem erratum_definition2_10_cw0_ne :
    cartanHoradam (1 : ℤ) 1 1 2 0 ≠
      ⟨1, 1, 1 * 1 + 2 * 1, 1 ^ 2 * 1 + 1 * 2 * 1 + 1 * 1⟩ := by
  intro h
  have him := congrArg QuaternionAlgebra.CartanNumber.imK h
  simp [cartanHoradam_zero] at him

/-- Counterexample at `(a, b, p, q) = (2, 1, 1, 2)` for the `k`-coefficient of `CW_1` when
`2 * p * q * b` is replaced by `2 * p * b * q * a`. -/
theorem erratum_definition2_10_cw1_ne :
    cartanHoradam (2 : ℤ) 1 1 2 1 ≠
      ⟨1, 1 * 1 + 2 * 2, 1 ^ 2 * 1 + 1 * 2 * 2 + 2 * 1,
        1 ^ 3 * 1 + 1 ^ 2 * 2 * 2 + 2 * 1 * 1 * 2 * 2 + 2 ^ 2 * 2⟩ := by
  intro h
  have him := congrArg QuaternionAlgebra.CartanNumber.imK h
  simp [cartanHoradam_one] at him

/-! ### Theorem 2.11 (`cartan_horadam.tex`, lines 599–642) -/

/-- Counterexample at `n = 1` for the `j`-component coefficients `4 + 2√2` and `-4 + 2√2` in the
Cartan Pell Binet display (`cartan_horadam.tex`, lines 599–600). -/
theorem erratum_theorem2_11_pell_binet_ne :
    cartanPell ℝ 1 ≠
      (1 + Real.sqrt 2) •
          ((1 / (2 * Real.sqrt 2) : ℝ) •
            ⟨1, 1 + Real.sqrt 2, 4 + 2 * Real.sqrt 2, 7 + 5 * Real.sqrt 2⟩) +
        (1 - Real.sqrt 2) •
          ((1 / (2 * Real.sqrt 2) : ℝ) •
            ⟨-1, Real.sqrt 2 - 1, -4 + 2 * Real.sqrt 2, -7 + 5 * Real.sqrt 2⟩) := by
  intro h
  have hj := congrArg QuaternionAlgebra.CartanNumber.imJ h
  simp only [cartanPell_one, QuaternionAlgebra.CartanNumber.imJ_cartanAdd,
    QuaternionAlgebra.CartanNumber.imJ_cartanSMul, smul_eq_mul] at hj
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 :
      ((1 + Real.sqrt 2) * (1 / (2 * Real.sqrt 2) * (4 + 2 * Real.sqrt 2)) +
          (1 - Real.sqrt 2) * (1 / (2 * Real.sqrt 2) * (-4 + 2 * Real.sqrt 2))) *
        (2 * Real.sqrt 2) = 12 * Real.sqrt 2 := by
    field_simp
    ring_nf
  rw [← hj] at h1
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- Counterexample at `n = 0` for the literal `+(4 + 2√2) + j` in `A` of the Cartan Pell Binet
display (`cartan_horadam.tex`, line 599). -/
theorem erratum_theorem2_11_pell_binet_literal_ne :
    cartanPell ℝ 0 ≠
      ((1 / (2 * Real.sqrt 2) : ℝ) •
        (⟨1 + (4 + 2 * Real.sqrt 2), 1 + Real.sqrt 2, 1, 7 + 5 * Real.sqrt 2⟩ +
          ⟨-1, Real.sqrt 2 - 1, -4 + 2 * Real.sqrt 2, -7 + 5 * Real.sqrt 2⟩)) := by
  intro h
  have hre := congrArg QuaternionAlgebra.CartanNumber.re h
  simp only [cartanPell_zero, QuaternionAlgebra.CartanNumber.re_cartanSMul,
    QuaternionAlgebra.CartanNumber.re_cartanAdd, smul_eq_mul] at hre
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 :
      (1 / (2 * Real.sqrt 2) * (1 + (4 + 2 * Real.sqrt 2) + -1)) * (2 * Real.sqrt 2) =
        4 + 2 * Real.sqrt 2 := by
    field_simp
    ring
  rw [← hre] at h1
  linarith [Real.sqrt_nonneg 2]

/-- Counterexample at `n = 1` for the Cartan Jacobsthal Binet display with literal `C = 1 + 2j + 2k`
and `D = -1 + i - j + k` (`cartan_horadam.tex`, lines 606, 613–614). -/
theorem erratum_theorem2_11_jacobsthal_binet_ne :
    cartanJacobsthal ℝ 1 ≠
      (2 : ℝ) • (⟨1, 0, 2, 2⟩ : CartanNumber ℝ) + (-1 : ℝ) • ⟨-1, 1, -1, 1⟩ := by
  intro h
  have hre := congrArg QuaternionAlgebra.CartanNumber.re h
  simp [cartanJacobsthal_one] at hre

/-- Counterexample at `n = 0` for `Cp_n = A^* a^n + B^* b^n` under Definition 2.3 `(2, 1, 2, 1)`
(`cartan_horadam.tex`, lines 620, 626–627). -/
theorem erratum_theorem2_11_pellLucas_binet_ne :
    cartanPellLucas ℝ 0 ≠
      (⟨1, 1 + Real.sqrt 2, 3 + 2 * Real.sqrt 2, 7 + 5 * Real.sqrt 2⟩ +
        ⟨1, 1 - Real.sqrt 2, 3 - 2 * Real.sqrt 2, 7 - 5 * Real.sqrt 2⟩ : CartanNumber ℝ) := by
  intro h
  have hi := congrArg QuaternionAlgebra.CartanNumber.imI h
  simp [cartanPellLucas_zero] at hi

/-- Counterexample at `n = 1` for `Cj_n = C^* c^n + D^* d^n` with `C^* = -1 + 4i + 2j + 10k` and
`D^* = 3 - 3i + 3j - 3k` (`cartan_horadam.tex`, lines 634, 640–641). -/
theorem erratum_theorem2_11_jacobsthalLucas_binet_ne :
    cartanJacobsthalLucas ℝ 1 ≠
      (2 : ℝ) • (⟨-1, 4, 2, 10⟩ : CartanNumber ℝ) + (-1 : ℝ) • ⟨3, -3, 3, -3⟩ := by
  intro h
  have hre := congrArg QuaternionAlgebra.CartanNumber.re h
  simp [cartanJacobsthalLucas_one] at hre
  norm_num at hre

/-! ### Theorem 2.12 (`cartan_horadam.tex`, lines 647, 671, 677, 682) -/

/-- Counterexample at `(a, b, p, q, x) = (0, 1, 2, 1, 1/4)` showing the general generating
function numerator requires `p • CW_0` rather than `CW_0`. -/
theorem erratum_theorem2_12_general_numerator_ne :
    (⟨∑' n : ℕ, horadam (0 : ℝ) 1 2 1 n * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, horadam (0 : ℝ) 1 2 1 (n + 1) * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, horadam (0 : ℝ) 1 2 1 (n + 2) * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, horadam (0 : ℝ) 1 2 1 (n + 3) * (1 / 4 : ℝ) ^ n⟩ : CartanNumber ℝ) ≠
      (1 - 2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2)⁻¹ •
        (cartanHoradam (0 : ℝ) 1 2 1 0 +
          (1 / 4 : ℝ) • (cartanHoradam (0 : ℝ) 1 2 1 1 - cartanHoradam (0 : ℝ) 1 2 1 0)) := by
  rw [tsum_cartanHoradam_mul_pow (0 : ℝ) 1 2 1 (1 / 4) (by norm_num)]
  intro h
  have hi := congrArg QuaternionAlgebra.CartanNumber.imI h
  simp [cartanHoradam_zero, cartanHoradam_one] at hi
  norm_num at hi

/-- Counterexample at `x = 1/4` showing the `i`-coordinate of `C_P(x)` is `1` rather than
`1 + x`. -/
theorem erratum_theorem2_12_pell_gf_ne :
    (⟨∑' n : ℕ, pellSeq ℝ n * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, pellSeq ℝ (n + 1) * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, pellSeq ℝ (n + 2) * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, pellSeq ℝ (n + 3) * (1 / 4 : ℝ) ^ n⟩ : CartanNumber ℝ) ≠
      (1 - 2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2)⁻¹ •
        ((⟨0, 1, 2, 5⟩ : CartanNumber ℝ) + (1 / 4 : ℝ) • ⟨1, 1, 0, 2⟩) := by
  rw [tsum_cartanPell_mul_pow (1 / 4) (by norm_num)]
  intro h
  have hi := congrArg QuaternionAlgebra.CartanNumber.imI h
  simp at hi
  norm_num at hi

/-- Counterexample at `x = 1/4` showing the denominator of `C_J(x)` is `1 - x - 2x^2` rather than
`1 - 2x - x^2`. -/
theorem erratum_theorem2_12_jacobsthal_gf_denom_ne :
    (⟨∑' n : ℕ, jacobsthalSeq ℝ n * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, jacobsthalSeq ℝ (n + 1) * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, jacobsthalSeq ℝ (n + 2) * (1 / 4 : ℝ) ^ n,
      ∑' n : ℕ, jacobsthalSeq ℝ (n + 3) * (1 / 4 : ℝ) ^ n⟩ : CartanNumber ℝ) ≠
      (1 - 2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2)⁻¹ •
        ((⟨0, 1, 1, 3⟩ : CartanNumber ℝ) + (1 / 4 : ℝ) • ⟨1, 0, 2, 2⟩) := by
  rw [tsum_cartanJacobsthal_mul_pow (1 / 4) (by norm_num)]
  intro h
  have hre := congrArg QuaternionAlgebra.CartanNumber.re h
  simp at hre
  norm_num at hre

/-! ### Definition 2.14 and spinor conjugate (`cartan_horadam.tex`, lines 734, 862) -/

/-- Counterexample showing `cartanPellSpinorMatrix 0` is not unitary
(`‖φ₀‖² + ‖φ₁‖² = 43 / 2 ≠ 1`). -/
theorem erratum_definition2_14_not_unitary :
    cartanPellSpinorMatrix 0 ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [cartanPellSpinorMatrix_def, cartanHoradamSpinorMatrix_mem_unitaryGroup_iff]
  simp [horadam_zero, horadam_one]
  norm_num

/-- Counterexample at `(a, b, p, q, n) = (0, 1, 1, 1, 0)` showing the real part of entry `0` of
`CartanNumber.spinorConj (cartanHoradamSpinor a b p q n)` is `+H_{n+1}`, not `-H_{n+1}`. -/
theorem erratum_spinorConj_real_sign_ne :
    CartanNumber.spinorConj (cartanHoradamSpinor 0 1 1 1 0) 0 ≠
      -(horadam (0 : ℝ) 1 1 1 1 : ℂ) +
        ((horadam (0 : ℝ) 1 1 1 2 - horadam (0 : ℝ) 1 1 1 3 / 2 : ℝ) : ℂ) * Complex.I := by
  intro h
  rw [spinorConj_cartanHoradamSpinor_apply_zero] at h
  have hre := congrArg Complex.re h
  simp [horadam_one] at hre
  norm_num at hre

/-- Counterexample at `n = 1` for the unweighted spinor recurrence `SCP_{n+1} = SCP_n + SCP_{n-1}`
in Definition 2.15 (`cartan_horadam.tex`, lines 960, 983). -/
theorem erratum_definition2_15_pell_spinor_rec_ne :
    cartanPellSpinor 2 ≠ cartanPellSpinor 1 + cartanPellSpinor 0 := by
  rw [cartanPellSpinor_def, cartanHoradamSpinor_add_two]
  intro h
  have h0 := congrFun h 0
  have hre := congrArg Complex.re h0
  simp [← cartanPellSpinor_def, cartanPellSpinor_zero, cartanPellSpinor_one] at hre

/-! ### Theorems 2.16 and 2.17 (`cartan_horadam.tex`, lines 1066, 1084–1095, 1136–1252) -/

/-- Counterexample at `(a, b, p, q, n) = (0, 1, 2, 1, 0)` (`d = 8`, `s = √8`) showing that even
with parentheses around `X + Y`, the expanded polynomials for `x₀, y₀, x₁, y₁` in Theorem 2.16
(`cartan_horadam.tex`, lines 1066, 1084–1095) disagree with `cartanHoradamSpinor 0 1 2 1 0`
(`9/2 ≠ 8` in the imaginary part of entry `0`). -/
theorem erratum_theorem2_16_general_expanded_ne :
    let s : ℝ := Real.sqrt 8
    cartanHoradamSpinor 0 1 2 1 0 ≠
      ((1 / (2 * s) : ℝ) : ℂ) •
        (![((1 - 2 * 0 + 0 * s : ℝ) : ℂ) +
              ((((2 * 1 + 1 * 0) * (2 * 1 + s * (1 + 2 ^ 2 + 2 * 1)) +
                  1 * 1 * (1 + 1 + 2 * s)) / 2 : ℝ) : ℂ) * Complex.I,
            (s : ℂ) * ((2 * 1 + 1 * 0 : ℂ) * (2 - 2) - 1 * 1 + 2 * 1 * Complex.I) / 2 +
              ((2 * 1 + 1 * 0 : ℂ) * (2 * 2 - 2 ^ 2 - 2 * 2 * 1 + 4 * Complex.I) +
                3 * 1 * 2 * 1 - 2 * 1 * 2 * Complex.I) / 2] +
          ![((-1 + 2 * 0 + 0 * s : ℝ) : ℂ) +
              ((((2 * 1 + 1 * 0) * (-(2 * 1) + s * (1 + 2 ^ 2 + 2 * 1)) +
                  1 * 1 * (-1 - 1 + 2 * s)) / 2 : ℝ) : ℂ) * Complex.I,
            (s : ℂ) * ((2 * 1 + 1 * 0 : ℂ) * (2 - 2) - 1 * 1 + 2 * 1 * Complex.I) / 2 -
              ((2 * 1 + 1 * 0 : ℂ) * (2 * 2 - 2 ^ 2 - 2 * 2 * 1 + 4 * Complex.I) +
                3 * 1 * 2 * 1 - 2 * 1 * 2 * Complex.I) / 2]) := by
  intro s h
  have h0 := congrFun h 0
  have him := congrArg Complex.im h0
  simp [horadam_add_two] at him
  have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp at him
  norm_num at him
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 8 by norm_num)]

/-- Counterexample at `n = 0` for the sign of `-2i` in entry `1` of the first Cartan Pell
spinor Binet vector (`cartan_horadam.tex`, line 1138). -/
theorem erratum_theorem2_16_pell_binet_ne :
    cartanPellSpinor 0 ≠
      ((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) •
        (![2 + ((9 * Real.sqrt 2 + 13 : ℝ) : ℂ) * Complex.I,
            ((-1 - Real.sqrt 2 : ℝ) : ℂ) + ((2 * Real.sqrt 2 - 2 : ℝ) : ℂ) * Complex.I] +
          ![-2 + ((9 * Real.sqrt 2 - 13 : ℝ) : ℂ) * Complex.I,
            ((1 - Real.sqrt 2 : ℝ) : ℂ) + ((2 * Real.sqrt 2 - 2 : ℝ) : ℂ) * Complex.I]) := by
  intro h
  have h1 := congrFun h 1
  simp only [cartanPellSpinor_zero, Matrix.cons_val_one, Pi.smul_apply, Pi.add_apply] at h1
  have him :
      (1 : ℝ) = Real.sqrt 2 / 2 * 4⁻¹ * (2 * Real.sqrt 2 - 2 + (2 * Real.sqrt 2 - 2)) := by
    simpa using congrArg Complex.im h1
  have h2 :
      (Real.sqrt 2 / 2 * 4⁻¹ * (2 * Real.sqrt 2 - 2 + (2 * Real.sqrt 2 - 2))) *
        (4 * Real.sqrt 2) = 4 * Real.sqrt 2 - 4 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt 2)]
  rw [← him] at h2
  linarith

/-- Counterexample at `n = 1` for the Cartan Pell spinor Binet display with corrected `+(2√2 + 2)i`
sign, showing the omitted `(1 + √2)^n` and `(1 - √2)^n` powers are required
(`cartan_horadam.tex`, lines 1136–1143). -/
theorem erratum_theorem2_16_pell_binet_step1_ne :
    cartanPellSpinor 1 ≠
      ((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) •
        (![2 + ((9 * Real.sqrt 2 + 13 : ℝ) : ℂ) * Complex.I,
            ((-1 - Real.sqrt 2 : ℝ) : ℂ) + ((2 * Real.sqrt 2 + 2 : ℝ) : ℂ) * Complex.I] +
          ![-2 + ((9 * Real.sqrt 2 - 13 : ℝ) : ℂ) * Complex.I,
            ((1 - Real.sqrt 2 : ℝ) : ℂ) + ((2 * Real.sqrt 2 - 2 : ℝ) : ℂ) * Complex.I]) := by
  intro h
  have h0 := congrFun h 0
  have hre := congrArg Complex.re h0
  simp [cartanPellSpinor_one] at hre

/-- Counterexample at `n = 0` for the Cartan Pell--Lucas spinor Binet display
(`cartan_horadam.tex`, lines 1150–1157). -/
theorem erratum_theorem2_16_pellLucas_binet_ne :
    cartanPellLucasSpinor 0 ≠
      ((1 / (4 * Real.sqrt 2) : ℝ) : ℂ) •
        (![((2 + 2 * Real.sqrt 2 : ℝ) : ℂ) + ((23 + 17 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I,
            ((-3 - Real.sqrt 2 : ℝ) : ℂ) + ((6 + 2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I] +
          ![((2 + 2 * Real.sqrt 2 : ℝ) : ℂ) + ((-23 + 17 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I,
            ((-3 - Real.sqrt 2 : ℝ) : ℂ) + ((-6 + 2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I]) := by
  intro h
  have h0 := congrFun h 0
  have hre := congrArg Complex.re h0
  simp [cartanPellLucasSpinor_zero] at hre
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Counterexample at `n = 1` for the Cartan Jacobsthal spinor Binet display omitting `2^n` and
`(-1)^n` (`cartan_horadam.tex`, lines 1164–1171). -/
theorem erratum_theorem2_16_jacobsthal_binet_ne :
    cartanJacobsthalSpinor 1 ≠
      ((1 / 3 : ℂ) •
        (![1 + 8 * Complex.I, 2 * Complex.I] +
          ![-1 - (1 / 2 : ℂ) * Complex.I, -(3 / 2 : ℂ) + Complex.I])) := by
  intro h
  have h0 := congrFun h 0
  have hre := congrArg Complex.re h0
  simp [cartanJacobsthalSpinor_one] at hre

/-- Counterexample at `n = 0` for the Cartan Jacobsthal--Lucas spinor Binet display with the
spurious `1 / 3` factor (`cartan_horadam.tex`, lines 1178–1185). -/
theorem erratum_theorem2_16_jacobsthalLucas_binet_ne :
    cartanJacobsthalLucasSpinor 0 ≠
      ((1 / 3 : ℂ) •
        (![1 + 8 * Complex.I, 2 * Complex.I] +
          ![1 + (1 / 2 : ℂ) * Complex.I, (3 / 2 : ℂ) - Complex.I])) := by
  intro h
  have h0 := congrFun h 0
  have hre := congrArg Complex.re h0
  simp [cartanJacobsthalLucasSpinor_zero] at hre
  norm_num at hre

/-- Counterexample at `x = 0` for the constant term of `SCF_g(x)` in Theorem 2.17
(`cartan_horadam.tex`, lines 1193–1195). -/
theorem erratum_theorem2_17_fib_gf_ne :
    ![∑' n : ℕ, cartanFibSpinor n 0 * ((0 : ℝ) : ℂ) ^ n,
      ∑' n : ℕ, cartanFibSpinor n 1 * ((0 : ℝ) : ℂ) ^ n] ≠
      ((1 - (0 : ℝ) - (0 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
        ![1 + (0 : ℂ) + (1 + (7 / 2 : ℂ) * (0 : ℂ)) * Complex.I,
          ((0 / 2 : ℝ) : ℂ) + (1 + (0 : ℂ)) * Complex.I] := by
  rw [tsum_cartanFibSpinor_mul_pow 0 (by norm_num)]
  intro h
  have h0 := congrFun h 0
  have hre := congrArg Complex.re h0
  simp at hre

/-- Counterexample at `(a, b, p, q, x) = (0, 1, 1, 1, 0)` showing the general spinor generating
function numerator requires `x • SCW_1` rather than `SCW_1` (`cartan_horadam.tex`, line 1220). -/
theorem erratum_theorem2_17_general_gf_ne :
    ![∑' n : ℕ, cartanHoradamSpinor 0 1 1 1 n 0 * ((0 : ℝ) : ℂ) ^ n,
      ∑' n : ℕ, cartanHoradamSpinor 0 1 1 1 n 1 * ((0 : ℝ) : ℂ) ^ n] ≠
      ((1 - (1 : ℝ) * (0 : ℝ) - (1 : ℝ) * (0 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
        (((1 - (1 : ℝ) * (0 : ℝ) : ℝ) : ℂ) • cartanHoradamSpinor 0 1 1 1 0 +
          cartanHoradamSpinor 0 1 1 1 1) := by
  rw [tsum_cartanHoradamSpinor_mul_pow 0 1 1 1 0 (by norm_num)]
  intro h
  have h0 := congrFun h 0
  have hre := congrArg Complex.re h0
  simp [horadam_zero, horadam_one] at hre

/-- Counterexample at `x = 1/4` for the `-x` term in entry `1` of `SCp_g(x)` in Theorem 2.17
(`cartan_horadam.tex`, line 1236). -/
theorem erratum_theorem2_17_pellLucas_gf_ne :
    ![∑' n : ℕ, cartanPellLucasSpinor n 0 * ((1 / 4 : ℝ) : ℂ) ^ n,
      ∑' n : ℕ, cartanPellLucasSpinor n 1 * ((1 / 4 : ℝ) : ℂ) ^ n] ≠
      ((1 - 2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
        ![-3 * ((1 / 4 : ℝ) : ℂ) + 2 + (3 * ((1 / 4 : ℝ) : ℂ) + 17 / 2) * Complex.I,
          -(1 / 2 : ℂ) + (2 * ((1 / 4 : ℝ) : ℂ) + 1) * Complex.I] := by
  rw [tsum_cartanPellLucasSpinor_mul_pow (1 / 4) (by norm_num)]
  intro h
  have h1 := congrFun h 1
  have hre := congrArg Complex.re h1
  simp at hre
  norm_num at hre

/-- Counterexample at `x = 0` for the sign of `-(4x + 1)i` in entry `1` of `SCj_g(x)` in
Theorem 2.17 (`cartan_horadam.tex`, line 1252). -/
theorem erratum_theorem2_17_jacobsthalLucas_gf_ne :
    ![∑' n : ℕ, cartanJacobsthalLucasSpinor n 0 * ((0 : ℝ) : ℂ) ^ n,
      ∑' n : ℕ, cartanJacobsthalLucasSpinor n 1 * ((0 : ℝ) : ℂ) ^ n] ≠
      ((1 - (0 : ℝ) - 2 * (0 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
        ![2 - (0 : ℂ) + (7 * (0 : ℂ) + 17 / 2) * Complex.I,
          3 / 2 - 3 * (0 : ℂ) - (4 * (0 : ℂ) + 1) * Complex.I] := by
  rw [tsum_cartanJacobsthalLucasSpinor_mul_pow 0 (by norm_num)]
  intro h
  have h1 := congrFun h 1
  have him := congrArg Complex.im h1
  simp at him
  norm_num at him

end Papers.arxiv_2512_07837

end
