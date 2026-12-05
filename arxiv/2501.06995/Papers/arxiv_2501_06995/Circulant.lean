module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajit Sahoo, Narayan Behera,
   "Generalized numerical radius inequalities for certain operator matrices",
   arXiv:2501.06995 (v1), https://arxiv.org/abs/2501.06995. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06995.Preliminaries
public import Papers.arxiv_2501_06995.Nakazato

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `q`-Numerical Radius Inequalities for Circulant Operator Matrices

This module formalizes Sections 4.1–4.3 of Satyajit Sahoo and Narayan Behera,
*Generalized numerical radius inequalities for certain operator matrices* (`arXiv:2501.06995v1`),
in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.06995».fourierRoot`, `Papers.«arxiv-2501.06995».fourierMatrix`,
  `Papers.«arxiv-2501.06995».fourierMatrix_mem_unitary`: primitive `n`-th root of unity
  $\omega = e^{2\pi i / n}$ and the unitary discrete Fourier matrix
  $\mathbb{U} = \frac{1}{\sqrt{n}}[\omega^{jk}]_{j,k=0}^{n-1}$.
- `Papers.«arxiv-2501.06995».fourierMatrix_conj_circulantOp`,
  `Papers.«arxiv-2501.06995».sup'_qNumericalRadius_circulantOp_le`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_circulantOp_bounds_of_complex`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_circulantOp_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_circulantOp_pos_exp_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_circulantOp`: unitary block-diagonalization and
  two-sided `q`-numerical radius bounds for `n × n` circulant operator matrices, with classical
  numerical radius equality at `q = 1`.
- `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_circulant_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_blockOp_circulant`: `2 × 2` symmetric circulant
  block operator bounds and `q = 1` equality.
- `Papers.«arxiv-2501.06995».example_circulant_two_by_two_qNumericalRange`,
  `Papers.«arxiv-2501.06995».example_circulant_two_by_two_qNumericalRadius`,
  `Papers.«arxiv-2501.06995».example_circulant_two_by_two_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_self_circulant_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_one_all`,
  `Papers.«arxiv-2501.06995».example_blockOp_one_all_bounds`: worked `2 × 2` examples and the
  equal-entry specialization `blockOp T T T T`.

## Source correspondence

- `main.tex`, Section 4:
  - Theorem 4.1 (`\label{Thm1}`, lines 564–624) & `q = 1` remark (line 719):
    `qNumericalRadius_circulantOp_bounds`, `qNumericalRadius_circulantOp_pos_exp_bounds`,
    `qNumericalRadius_one_circulantOp`.
  - Corollary 4.2 (`\label{Cor_3.1}`, `\label{eqsymmetric}`, lines 628–636) & `q = 1` remark
    (line 719): `qNumericalRadius_blockOp_circulant_bounds`,
    `qNumericalRadius_one_blockOp_circulant`.
  - Example 4.3 (`\label{Ex_1}`, lines 639–660): `example_circulant_two_by_two_qNumericalRange`,
    `example_circulant_two_by_two_qNumericalRadius`, `example_circulant_two_by_two_bounds`.
  - Remark 4.4 (`\label{eqsymmetric_1}`, lines 666–674):
    `qNumericalRadius_blockOp_self_circulant_bounds`.
  - Example 4.5 (`\label{Ex_2}`, `\label{eqsymmetric_2}`, lines 675–697):
    `qNumericalRadius_blockOp_one_all`, `example_blockOp_one_all_bounds`.

-/

public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2501_06995

/-! ### Section 4.1: Primitive Roots of Unity and the Discrete Fourier Matrix -/

section FourierMatrix

/-- The canonical primitive `n`-th root of unity $\omega = e^{2\pi i / n}$. -/
@[expose] noncomputable def fourierRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

theorem fourierRoot_def (n : ℕ) :
    fourierRoot n = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) :=
  rfl

/-- `fourierRoot n` lies on the unit circle. -/
theorem fourierRoot_norm (n : ℕ) : ‖fourierRoot n‖ = 1 := by
  rw [fourierRoot_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ) =
      ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- For `1 ≤ n`, `(fourierRoot n) ^ n = 1`. -/
theorem fourierRoot_pow_nat {n : ℕ} (hn : 1 ≤ n) : fourierRoot n ^ n = 1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fourierRoot_def, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, Complex.exp_two_pi_mul_I]

/-- For `1 ≤ n`, `(fourierRoot n) ^ (n : ℤ) = 1`. -/
theorem fourierRoot_zpow_nat {n : ℕ} (hn : 1 ≤ n) : fourierRoot n ^ (n : ℤ) = 1 := by
  rw [zpow_natCast]
  exact fourierRoot_pow_nat hn

/-- The conjugate of `fourierRoot n` equals its multiplicative inverse. -/
theorem star_fourierRoot (n : ℕ) : star (fourierRoot n) = (fourierRoot n)⁻¹ := by
  have hω0 : fourierRoot n ≠ 0 := by
    rw [fourierRoot_def]
    exact Complex.exp_ne_zero _
  have hnorm : ‖fourierRoot n‖ = 1 := fourierRoot_norm n
  have hmul : fourierRoot n * star (fourierRoot n) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hnorm, one_pow,
      Complex.ofReal_one]
  exact mul_left_cancel₀ hω0 (hmul.trans (mul_inv_cancel₀ hω0).symm)

/-- For `1 ≤ n` and `0 < m < n`, `(fourierRoot n) ^ m ≠ 1`. -/
theorem fourierRoot_pow_ne_one {n m : ℕ} (hn : 1 ≤ n) (hm0 : 0 < m) (hmn : m < n) :
    fourierRoot n ^ m ≠ 1 := by
  intro h1
  rw [fourierRoot_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have him := congrArg Complex.im hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hmn_real : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have hl :
      ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))).im = (m : ℝ) * (2 * Real.pi) / n := by
    have hr : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) =
        (((m : ℝ) * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hr]; simp
  have hr : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
    have hr' : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hr']; simp
  rw [hl, hr] at him
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_pos : (0 : ℝ) < k := by
    have h0 : 0 < (m : ℝ) * (2 * Real.pi) / n := by positivity
    rw [him] at h0
    exact (mul_pos_iff_of_pos_right hpi).mp h0
  have hk_lt : (k : ℝ) < ((1 : ℤ) : ℝ) := by
    have hlt : (m : ℝ) * (2 * Real.pi) / n < 1 * (2 * Real.pi) := by
      rw [div_lt_iff₀ hn_pos]
      nlinarith
    rw [him] at hlt
    simpa using (mul_lt_mul_iff_of_pos_right hpi).mp hlt
  have hk_int_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
  have hk_int_lt : k < 1 := Int.cast_lt.mp hk_lt
  omega

/-- Orthogonality of characters on `Fin n`: for `1 ≤ n` and `¬ ((n : ℤ) ∣ d)`, the sum of
`(fourierRoot n) ^ (d * j)` over `j : Fin n` vanishes. -/
theorem geom_sum_fourierRoot {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd : ¬ ((n : ℤ) ∣ d)) :
    ∑ j : Fin n, (fourierRoot n) ^ (d * (j.1 : ℤ)) = 0 := by
  have hω0 : fourierRoot n ≠ 0 := by
    rw [fourierRoot_def]
    exact Complex.exp_ne_zero _
  let r : ℂ := (fourierRoot n) ^ d
  have hr_pow : r ^ n = 1 := by
    dsimp only [r]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, fourierRoot_pow_nat hn,
      one_zpow]
  have hr_ne_one : r ≠ 1 := by
    have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (by omega)
    have hmod_nonneg : 0 ≤ d % (n : ℤ) := Int.emod_nonneg d hn_pos.ne'
    have hmod_lt : d % (n : ℤ) < n := Int.emod_lt_of_pos d hn_pos
    have hmod_ne : d % (n : ℤ) ≠ 0 := fun h0 ↦ hd (Int.dvd_iff_emod_eq_zero.mpr h0)
    let m : ℕ := (d % (n : ℤ)).toNat
    have hm_cast : (m : ℤ) = d % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hm0 : 0 < m := by omega
    have hmn : m < n := by omega
    have hr_eq : r = fourierRoot n ^ m := by
      dsimp only [r]
      have hd_decomp : d = (n : ℤ) * (d / (n : ℤ)) + (m : ℤ) := by
        rw [hm_cast]
        exact (Int.mul_ediv_add_emod d n).symm
      rw [hd_decomp, zpow_add₀ hω0, zpow_mul, fourierRoot_zpow_nat hn, one_zpow, one_mul,
        zpow_natCast]
    rw [hr_eq]
    exact fourierRoot_pow_ne_one hn hm0 hmn
  have hsum_eq : ∑ j : Fin n, (fourierRoot n) ^ (d * (j.1 : ℤ)) = ∑ j ∈ Finset.range n, r ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [r]
    rw [← zpow_natCast, ← zpow_mul]
  rw [hsum_eq]
  have hgeom := geom_sum_mul r n
  rw [hr_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne_one)

/-- At `n = 2`, `fourierRoot 2 = -1`. -/
theorem fourierRoot_two : fourierRoot 2 = -1 := by
  rw [fourierRoot_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

/-- The `n × n` discrete Fourier matrix with `(i, j)` entry `(1 / √n) * ω^(i * j)`. -/
@[expose] noncomputable def fourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (i.1 * j.1)

theorem fourierMatrix_def (n : ℕ) :
    fourierMatrix n =
      Matrix.of fun i j : Fin n ↦
        ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (i.1 * j.1) :=
  rfl

@[simp, grind =]
theorem fourierMatrix_apply (n : ℕ) (i j : Fin n) :
    fourierMatrix n i j = ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (i.1 * j.1) :=
  rfl

private lemma inv_sqrt_mul_inv_sqrt (n : ℕ) :
    (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)) =
      ((1 / (n : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]

private lemma not_dvd_sub_of_fin_ne {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    ¬ ((n : ℤ) ∣ ((k.1 : ℤ) - (i.1 : ℤ))) := by
  intro hdvd
  have hik_val : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
  have hi_lt : (i.1 : ℤ) < n := Int.ofNat_lt.mpr i.2
  have hk_lt : (k.1 : ℤ) < n := Int.ofNat_lt.mpr k.2
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by intro h0; subst h0; omega
  have : q ≤ -1 ∨ 1 ≤ q := by omega
  rcases this with hle | hge
  · have : (n : ℤ) * q ≤ (n : ℤ) * (-1) := Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg n)
    omega
  · have : (n : ℤ) * 1 ≤ (n : ℤ) * q := Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg n)
    omega

/-- For `1 ≤ n`, the discrete Fourier matrix `fourierMatrix n` is unitary. -/
theorem fourierMatrix_mem_unitary {n : ℕ} (hn : 1 ≤ n) :
    fourierMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω0 : fourierRoot n ≠ 0 := by
    rw [fourierRoot_def]
    exact Complex.exp_ne_zero _
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, fourierMatrix_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, star_pow, star_fourierRoot]
  have hterm : ∀ j : Fin n,
      (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (i.1 * j.1)) *
        (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((fourierRoot n)⁻¹) ^ (k.1 * j.1)) =
      ((1 / (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (((i.1 : ℤ) - (k.1 : ℤ)) * (j.1 : ℤ)) := by
    intro j
    calc (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (i.1 * j.1)) *
          (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((fourierRoot n)⁻¹) ^ (k.1 * j.1))
        = (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
            ((fourierRoot n) ^ (i.1 * j.1) * ((fourierRoot n)⁻¹) ^ (k.1 * j.1)) := by ring
      _ = ((1 / (n : ℝ) : ℝ) : ℂ) *
            ((fourierRoot n) ^ ((i.1 : ℤ) * (j.1 : ℤ)) *
              (fourierRoot n) ^ (-((k.1 : ℤ) * (j.1 : ℤ)))) := by
          rw [inv_sqrt_mul_inv_sqrt n, ← zpow_natCast, ← zpow_natCast, inv_zpow',
            Nat.cast_mul, Nat.cast_mul]
      _ = ((1 / (n : ℝ) : ℝ) : ℂ) *
            (fourierRoot n) ^ (((i.1 : ℤ) - (k.1 : ℤ)) * (j.1 : ℤ)) := by
          rw [← zpow_add₀ hω0]
          congr 2
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hik : i = k
  · subst hik
    simp [hn0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik,
      geom_sum_fourierRoot hn (not_dvd_sub_of_fin_ne fun h ↦ hik h.symm), mul_zero]

end FourierMatrix

/-! ### Section 4.2: Diagonalization & `q`-Numerical Radius Bounds for Circulant Matrices -/

section CirculantOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma fourierRoot_zpow_fin_add {n : ℕ} (hn : 1 ≤ n) (d : ℤ) (a m : Fin n) :
    (fourierRoot n) ^ (d * ((a + m : Fin n).1 : ℤ)) =
      (fourierRoot n) ^ (d * ((a.1 : ℤ) + (m.1 : ℤ))) := by
  have hω0 : fourierRoot n ≠ 0 := by
    rw [fourierRoot_def]
    exact Complex.exp_ne_zero _
  have hmod : ((a + m : Fin n).1 : ℤ) = ((a.1 : ℤ) + (m.1 : ℤ)) % (n : ℤ) := by
    rw [Fin.val_add, Int.natCast_mod, Nat.cast_add]
  have hdecomp : (a.1 : ℤ) + (m.1 : ℤ) =
      (n : ℤ) * (((a.1 : ℤ) + (m.1 : ℤ)) / (n : ℤ)) + ((a + m : Fin n).1 : ℤ) := by
    rw [hmod]
    exact (Int.mul_ediv_add_emod _ _).symm
  have hexp_eq : d * ((a.1 : ℤ) + (m.1 : ℤ)) =
      (n : ℤ) * (d * (((a.1 : ℤ) + (m.1 : ℤ)) / (n : ℤ))) +
        d * ((a + m : Fin n).1 : ℤ) := by
    calc d * ((a.1 : ℤ) + (m.1 : ℤ))
        = d * ((n : ℤ) * (((a.1 : ℤ) + (m.1 : ℤ)) / (n : ℤ)) +
            ((a + m : Fin n).1 : ℤ)) := by rw [← hdecomp]
      _ = (n : ℤ) * (d * (((a.1 : ℤ) + (m.1 : ℤ)) / (n : ℤ))) +
            d * ((a + m : Fin n).1 : ℤ) := by ring
  have h1 : (fourierRoot n) ^ ((n : ℤ) * (d * (((a.1 : ℤ) + (m.1 : ℤ)) / (n : ℤ)))) = 1 := by
    rw [zpow_mul, fourierRoot_zpow_nat hn, one_zpow]
  rw [hexp_eq, zpow_add₀ hω0, h1, one_mul]

/-- Unitary block-diagonalization of an `n × n` circulant operator matrix via the discrete
Fourier unitary `scalarOpMatrix (fourierMatrix n)`. -/
theorem fourierMatrix_conj_circulantOp {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (S : Fin n → (H →L[ℂ] H)) :
    scalarOpMatrix (H := H) (fourierMatrix n) ∘L circulantOp S ∘L
        star (scalarOpMatrix (H := H) (fourierMatrix n)) =
      blockDiagOp fun k : Fin n ↦
        ∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω0 : fourierRoot n ≠ 0 := by
    rw [fourierRoot_def]
    exact Complex.exp_ne_zero _
  rw [circulantOp_def]
  ext x k
  simp only [ContinuousLinearMap.comp_apply, star_scalarOpMatrix, scalarOpMatrix_apply,
    opMatrix_apply, blockDiagOp_apply, Matrix.conjTranspose_apply, fourierMatrix_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal, star_pow, star_fourierRoot,
    Finset.smul_sum, map_sum, map_smul, smul_smul]
  have hshift : ∀ a : Fin n,
      (∑ b : Fin n,
        ∑ c : Fin n,
          ((((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (k.1 * a.1)) *
            (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((fourierRoot n)⁻¹) ^ (c.1 * b.1))) •
          S (b - a) (x c)) =
      ∑ m : Fin n,
        ∑ c : Fin n,
          (((1 / (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (-((c.1 * m.1 : ℕ) : ℤ)) *
            (fourierRoot n) ^ (((k.1 : ℤ) - (c.1 : ℤ)) * (a.1 : ℤ))) •
          S m (x c) := by
    intro a
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun b ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    have hb_val : (b.1 : ℤ) = ((a + (b - a) : Fin n).1 : ℤ) := by
      congr 2
      exact (add_sub_cancel a b).symm
    have hpow_c : ((fourierRoot n)⁻¹) ^ (c.1 * b.1) =
        (fourierRoot n) ^ (-(c.1 : ℤ) * ((a.1 : ℤ) + ((b - a).1 : ℤ))) := by
      rw [← zpow_natCast, inv_zpow', Nat.cast_mul, ← neg_mul, hb_val]
      exact fourierRoot_zpow_fin_add hn (-(c.1 : ℤ)) a (b - a)
    calc (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (k.1 * a.1)) *
          (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((fourierRoot n)⁻¹) ^ (c.1 * b.1))
        = (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
            ((fourierRoot n) ^ (k.1 * a.1) * ((fourierRoot n)⁻¹) ^ (c.1 * b.1)) := by ring
      _ = ((1 / (n : ℝ) : ℝ) : ℂ) *
            ((fourierRoot n) ^ ((k.1 : ℤ) * (a.1 : ℤ)) *
              (fourierRoot n) ^ (-(c.1 : ℤ) * ((a.1 : ℤ) + ((b - a).1 : ℤ)))) := by
          rw [inv_sqrt_mul_inv_sqrt n, ← zpow_natCast, Nat.cast_mul, hpow_c]
      _ = ((1 / (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (-((c.1 * (b - a).1 : ℕ) : ℤ)) *
            (fourierRoot n) ^ (((k.1 : ℤ) - (c.1 : ℤ)) * (a.1 : ℤ)) := by
          rw [← zpow_add₀ hω0, mul_assoc ((1 / (n : ℝ) : ℝ) : ℂ), ← zpow_add₀ hω0]
          congr 2
          push_cast
          ring
  calc
    (∑ a : Fin n,
      ∑ b : Fin n,
        ∑ c : Fin n,
          ((((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (k.1 * a.1)) *
            (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((fourierRoot n)⁻¹) ^ (c.1 * b.1))) •
          S (b - a) (x c))
      = ∑ a : Fin n,
          ∑ m : Fin n,
            ∑ c : Fin n,
              (((1 / (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (-((c.1 * m.1 : ℕ) : ℤ)) *
                (fourierRoot n) ^ (((k.1 : ℤ) - (c.1 : ℤ)) * (a.1 : ℤ))) •
              S m (x c) :=
        Finset.sum_congr rfl fun a _ ↦ hshift a
    _ = ∑ m : Fin n,
          ∑ a : Fin n,
            ∑ c : Fin n,
              (((1 / (n : ℝ) : ℝ) : ℂ) * (fourierRoot n) ^ (-((c.1 * m.1 : ℕ) : ℤ)) *
                (fourierRoot n) ^ (((k.1 : ℤ) - (c.1 : ℤ)) * (a.1 : ℤ))) •
              S m (x c) :=
        Finset.sum_comm
    _ = (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j) (x k) := by
        simp only [sum_apply, smul_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_eq_single k]
        · simp only [sub_self, zero_mul, zpow_zero, mul_one, ← Finset.sum_smul]
          congr 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
        · intro c _ hck
          rw [← Finset.sum_smul, ← Finset.mul_sum,
            geom_sum_fourierRoot hn (not_dvd_sub_of_fin_ne hck), mul_zero, zero_smul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ k))

private lemma fourierRoot_neg_fin_mul {n : ℕ} (hn : 1 ≤ n) (k j : Fin n) :
    (fourierRoot n) ^ (-(((-k).1 * j.1 : ℕ) : ℤ)) = (fourierRoot n) ^ (k.1 * j.1) := by
  have : NeZero n := ⟨by omega⟩
  have hω0 : fourierRoot n ≠ 0 := by
    rw [fourierRoot_def]
    exact Complex.exp_ne_zero _
  by_cases hk0 : k.1 = 0
  · have hk : k = (0 : Fin n) := Fin.ext (by simpa using hk0)
    subst hk
    simp
  · have hval : (-k).1 = n - k.1 := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) hk0)]
    have hcast : (-(((-k).1 * j.1 : ℕ) : ℤ)) =
        (n : ℤ) * (-(j.1 : ℤ)) + ((k.1 * j.1 : ℕ) : ℤ) := by
      rw [hval, Nat.cast_mul, Nat.cast_sub k.2.le]
      push_cast
      ring
    rw [hcast, zpow_add₀ hω0, zpow_mul, fourierRoot_zpow_nat hn, one_zpow, one_mul, zpow_natCast]

/-- Unconditional lower bound for the `q`-numerical radius of an `n × n` circulant operator
matrix (`1 ≤ n`). -/
theorem sup'_qNumericalRadius_circulantOp_le {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H] (q : ℂ)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius q
            (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) ≤
      qNumericalRadius q (circulantOp S) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hU := scalarOpMatrix_mem_unitary (H := H) (fourierMatrix_mem_unitary hn)
  rw [← qNumericalRadius_unitary_conj' hU q (circulantOp S), fourierMatrix_conj_circulantOp hn]
  exact sup'_qNumericalRadius_le_blockDiagOp q _

/-- Complex-parameter two-sided `q`-numerical radius bounds for `n × n` circulant operator
matrices (`1 ≤ n`, `1 < Module.rank ℂ H`, `q ≠ 0`, `‖q‖ ≤ 1`). -/
theorem qNumericalRadius_circulantOp_bounds_of_complex {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦
            qNumericalRadius q
              (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) ≤
        qNumericalRadius q (circulantOp S) ∧
      qNumericalRadius q (circulantOp S) ≤
        ((‖q‖ + 2 * Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun k : Fin n ↦
              qNumericalRadius q
                (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hU := scalarOpMatrix_mem_unitary (H := H) (fourierMatrix_mem_unitary hn)
  rw [← qNumericalRadius_unitary_conj' hU q (circulantOp S), fourierMatrix_conj_circulantOp hn]
  exact qNumericalRadius_blockDiagOp_bounds_of_complex (fun _ ↦ hH) hq0 hq1 _

/-- **Theorem 4.1 (`\label{Thm1}`)**: Two-sided `q`-numerical radius bounds for `n × n` circulant
operator matrices when `1 ≤ n`, `1 < Module.rank ℂ H`, and `q ∈ (0, 1]`. -/
theorem qNumericalRadius_circulantOp_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) ≤
        qNumericalRadius (q : ℂ) (circulantOp S) ∧
      qNumericalRadius (q : ℂ) (circulantOp S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun k : Fin n ↦
              qNumericalRadius (q : ℂ)
                (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hU := scalarOpMatrix_mem_unitary (H := H) (fourierMatrix_mem_unitary hn)
  rw [← qNumericalRadius_unitary_conj' hU (q : ℂ) (circulantOp S),
    fourierMatrix_conj_circulantOp hn]
  exact qNumericalRadius_blockDiagOp_bounds (fun _ ↦ hH) hq _

private lemma sup'_circulant_neg_eq_pos {n : ℕ} (hn : 1 ≤ n) (q : ℂ) (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius q
            (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius q (∑ j : Fin n, ((fourierRoot n) ^ (k.1 * j.1)) • S j)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have heq :
        (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j) =
          ∑ j : Fin n, ((fourierRoot n) ^ ((-k).1 * j.1)) • S j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← fourierRoot_neg_fin_mul hn (-k) j, neg_neg]
    rw [heq]
    exact Finset.le_sup' (f := fun r : Fin n ↦
      qNumericalRadius q (∑ j : Fin n, ((fourierRoot n) ^ (r.1 * j.1)) • S j))
      (Finset.mem_univ (-k))
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have heq :
        (∑ j : Fin n, ((fourierRoot n) ^ (k.1 * j.1)) • S j) =
          ∑ j : Fin n, ((fourierRoot n) ^ (-(((-k).1 * j.1 : ℕ) : ℤ))) • S j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fourierRoot_neg_fin_mul hn k j]
    rw [heq]
    exact Finset.le_sup' (f := fun r : Fin n ↦
      qNumericalRadius q
        (∑ j : Fin n, ((fourierRoot n) ^ (-((r.1 * j.1 : ℕ) : ℤ))) • S j)) (Finset.mem_univ (-k))

/-- Positive-exponent form of Theorem 4.1 (`∑_{j=0}^{n-1} ω^{k j} S_j`). -/
theorem qNumericalRadius_circulantOp_pos_exp_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦
            qNumericalRadius (q : ℂ) (∑ j : Fin n, ((fourierRoot n) ^ (k.1 * j.1)) • S j)) ≤
        qNumericalRadius (q : ℂ) (circulantOp S) ∧
      qNumericalRadius (q : ℂ) (circulantOp S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun k : Fin n ↦
              qNumericalRadius (q : ℂ) (∑ j : Fin n, ((fourierRoot n) ^ (k.1 * j.1)) • S j)) := by
  have hb := qNumericalRadius_circulantOp_bounds hn hH hq S
  rwa [sup'_circulant_neg_eq_pos hn (q : ℂ) S] at hb

/-- **Classical numerical radius equality (`q = 1`) for circulant operator matrices**: holds
unconditionally on any complex Hilbert space `H` for `1 ≤ n`. -/
theorem qNumericalRadius_one_circulantOp {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (S : Fin n → (H →L[ℂ] H)) :
    qNumericalRadius 1 (circulantOp S) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius 1
            (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hU := scalarOpMatrix_mem_unitary (H := H) (fourierMatrix_mem_unitary hn)
  rw [← qNumericalRadius_unitary_conj' hU 1 (circulantOp S), fourierMatrix_conj_circulantOp hn]
  simp only [qNumericalRadius_one]
  exact numericalRadius_blockDiagOp_eq_sup' _

private lemma sup'_fin2_pair {α : Type*} [LinearOrder α] (f : Fin 2 → α) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

private lemma sup'_circulant_fin2 (q : ℂ) (T S : H →L[ℂ] H) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin 2 ↦
          qNumericalRadius q
            (∑ j : Fin 2, ((fourierRoot 2) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • ![T, S] j)) =
      max (qNumericalRadius q (T + S)) (qNumericalRadius q (T - S)) := by
  rw [sup'_fin2_pair]
  congr 1
  · congr 1
    simp [Fin.sum_univ_two, fourierRoot_two]
  · congr 1
    simp [Fin.sum_univ_two, fourierRoot_two, sub_eq_add_neg]

/-- **Corollary 4.2 (`\label{Cor_3.1}`, `\label{eqsymmetric}`)**: Two-sided `q`-numerical radius
bounds for `2 × 2` symmetric circulant block operators `blockOp T S S T`. -/
theorem qNumericalRadius_blockOp_circulant_bounds [CompleteSpace H] (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    max (qNumericalRadius (q : ℂ) (T + S)) (qNumericalRadius (q : ℂ) (T - S)) ≤
        qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T S S T) ∧
      qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T S S T) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          max (qNumericalRadius (q : ℂ) (T + S)) (qNumericalRadius (q : ℂ) (T - S)) := by
  rw [← piLpFinTwoEquiv_conj_circulantOp T S, qNumericalRadius_linearIsometryEquiv_conj]
  have hb := qNumericalRadius_circulantOp_bounds (n := 2) (by omega) hH hq ![T, S]
  rwa [sup'_circulant_fin2 (q : ℂ) T S] at hb

/-- **Classical numerical radius equality (`q = 1`) for `blockOp T S S T`**. -/
theorem qNumericalRadius_one_blockOp_circulant [CompleteSpace H] (T S : H →L[ℂ] H) :
    qNumericalRadius 1 (ContinuousLinearMap.blockOp T S S T) =
      max (qNumericalRadius 1 (T + S)) (qNumericalRadius 1 (T - S)) := by
  rw [← piLpFinTwoEquiv_conj_circulantOp T S, qNumericalRadius_linearIsometryEquiv_conj,
    qNumericalRadius_one_circulantOp (n := 2) (by omega) ![T, S], sup'_circulant_fin2 1 T S]

end CirculantOp

/-! ### Section 4.3: Examples and Equal-Entry Specialization -/

section ExamplesAndSelfCirculant

/-- **Example 4.3 (`\label{Ex_1}`), part 1**: Exact elliptical `q`-numerical range of
`[[1/10, 1/24], [1/24, 1/10]]` on `EuclideanSpace ℂ (Fin 2)` for `q ∈ [0, 1]`. -/
theorem example_circulant_two_by_two_qNumericalRange {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    qNumericalRange (q : ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (nakazatoMatrix ((1 / 10 : ℝ) : ℂ) (1 / 24) (1 / 24))) =
      {z : ℂ | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        z = (q : ℂ) / 10 + (r : ℂ) / 24 *
          ((Real.cos s : ℂ) + (Real.sqrt (1 - q ^ 2) : ℂ) * (Real.sin s : ℂ) * Complex.I)} := by
  rw [qNumericalRange_nakazatoMatrix hq.1 hq.2 ((1 / 10 : ℝ) : ℂ)
    (by norm_num : (0 : ℝ) ≤ 1 / 24) (le_refl _)]
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, s, hs, rfl⟩
    refine ⟨r, hr, s, hs, ?_⟩
    push_cast
    ring
  · rintro ⟨r, hr, s, hs, rfl⟩
    refine ⟨r, hr, s, hs, ?_⟩
    push_cast
    ring

/-- **Example 4.3 (`\label{Ex_1}`), part 2**: Exact `q`-numerical radius `1 / 24 + q / 10` for
`[[1/10, 1/24], [1/24, 1/10]]` on `EuclideanSpace ℂ (Fin 2)` for `q ∈ [0, 1]`. -/
theorem example_circulant_two_by_two_qNumericalRadius {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    qNumericalRadius (q : ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (nakazatoMatrix ((1 / 10 : ℝ) : ℂ) (1 / 24) (1 / 24))) =
      1 / 24 + q / 10 := by
  rw [qNumericalRadius_nakazatoMatrix_real_symm hq.1 hq.2 (by norm_num) (by norm_num)]
  ring

/-- **Example 4.3 (`\label{Ex_1}`), part 3**: Evaluation of the lower and upper bounds of
Corollary 4.2 for `T = (1 / 10) • I` and `S = (1 / 24) • I` and verification of the resulting
two-sided inequality `(17 / 120) * q ≤ 1 / 24 + q / 10 ≤ (17 / 120) * (q + 2 * √(1 - q^2))`. -/
theorem example_circulant_two_by_two_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    let T : H →L[ℂ] H := ((1 / 10 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
    let S : H →L[ℂ] H := ((1 / 24 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
    max (qNumericalRadius (q : ℂ) (T + S)) (qNumericalRadius (q : ℂ) (T - S)) =
        (17 / 120 : ℝ) * q ∧
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          max (qNumericalRadius (q : ℂ) (T + S)) (qNumericalRadius (q : ℂ) (T - S)) =
        (17 / 120 : ℝ) * (q + 2 * Real.sqrt (1 - q ^ 2)) ∧
      (17 / 120 : ℝ) * q ≤ 1 / 24 + q / 10 ∧
      1 / 24 + q / 10 ≤ (17 / 120 : ℝ) * (q + 2 * Real.sqrt (1 - q ^ 2)) := by
  intro T S
  have hq0 : q ≠ 0 := hq.1.ne'
  have h1 : qNumericalRadius (q : ℂ) (1 : H →L[ℂ] H) = q :=
    qNumericalRadius_ofReal_one_op hH ⟨hq.1.le, hq.2⟩
  have hTS_add : T + S = ((17 / 120 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    dsimp only [T, S]
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have hTS_sub : T - S = ((7 / 120 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    dsimp only [T, S]
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  have hw_add : qNumericalRadius (q : ℂ) (T + S) = (17 / 120 : ℝ) * q := by
    rw [hTS_add, qNumericalRadius_smul, h1, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hw_sub : qNumericalRadius (q : ℂ) (T - S) = (7 / 120 : ℝ) * q := by
    rw [hTS_sub, qNumericalRadius_smul, h1, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hmax : max (qNumericalRadius (q : ℂ) (T + S)) (qNumericalRadius (q : ℂ) (T - S)) =
      (17 / 120 : ℝ) * q := by
    rw [hw_add, hw_sub]
    exact max_eq_left (by nlinarith [hq.1])
  refine ⟨hmax, ?_, ?_, ?_⟩
  · rw [hmax]
    field_simp [hq0]
  · nlinarith [hq.2]
  · have h1q : 0 ≤ 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hsq_le : (5 * (1 - q)) ^ 2 ≤ (34 * Real.sqrt (1 - q ^ 2)) ^ 2 := by
      calc (5 * (1 - q)) ^ 2 = 25 * (1 - q) ^ 2 := by ring
        _ ≤ 25 * (1 - q ^ 2) := by nlinarith [hq.1, hq.2]
        _ ≤ 1156 * (1 - q ^ 2) := by nlinarith
        _ = (34 * Real.sqrt (1 - q ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h1q]
            norm_num
    have hlin : 5 * (1 - q) ≤ 34 * Real.sqrt (1 - q ^ 2) :=
      (sq_le_sq₀ (by nlinarith [hq.2]) (by positivity)).mp hsq_le
    linarith

/-- **Remark 4.4 (`\label{eqsymmetric_1}`)**: Specializing Corollary 4.2 to `S = T` yields
`2 * w_q(T) ≤ w_q(blockOp T T T T) ≤ ((q + 2 * √(1 - q^2)) / q) * (2 * w_q(T))`. -/
theorem qNumericalRadius_blockOp_self_circulant_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T : H →L[ℂ] H) :
    2 * qNumericalRadius (q : ℂ) T ≤
        qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T T T T) ∧
      qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T T T T) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) * (2 * qNumericalRadius (q : ℂ) T) := by
  have hb := qNumericalRadius_blockOp_circulant_bounds hH hq T T
  have hadd : qNumericalRadius (q : ℂ) (T + T) = 2 * qNumericalRadius (q : ℂ) T := by
    rw [← two_smul ℂ T, qNumericalRadius_smul]
    norm_num
  have hsub : qNumericalRadius (q : ℂ) (T - T) = 0 := by
    rw [sub_self, qNumericalRadius_zero]
  have hmax : max (qNumericalRadius (q : ℂ) (T + T)) (qNumericalRadius (q : ℂ) (T - T)) =
      2 * qNumericalRadius (q : ℂ) T := by
    rw [hadd, hsub]
    exact max_eq_left (by positivity [qNumericalRadius_nonneg (q : ℂ) T])
  rwa [hmax] at hb

private lemma inv_sqrt2_smul_inv_sqrt2_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (1 / Real.sqrt 2 : ℝ) • ((1 / Real.sqrt 2 : ℝ) • v) = (1 / 2 : ℝ) • v := by
  rw [smul_smul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]

private lemma half_smul_two_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (1 / 2 : ℝ) • ((2 : ℝ) • v) = v := by
  rw [smul_smul]
  norm_num

private lemma ofReal_norm_sq_eq_inner {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (w : H) : ((‖w‖ : ℂ) ^ 2) = ⟪w, w⟫_ℂ := by
  simp

private lemma parallelogram_sq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    ofReal_norm_sq_eq_inner]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
    inner_sub_right]
  ring

private noncomputable def hadamardProdL2 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun y := WithLp.toLp 2
    ((1 / Real.sqrt 2 : ℝ) • (y.fst + y.snd),
      (1 / Real.sqrt 2 : ℝ) • (y.fst - y.snd))
  invFun y := WithLp.toLp 2
    ((1 / Real.sqrt 2 : ℝ) • (y.fst + y.snd),
      (1 / Real.sqrt 2 : ℝ) • (y.fst - y.snd))
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext
    (by dsimp; rw [add_add_add_comm, smul_add])
    (by dsimp; rw [add_sub_add_comm, smul_add])
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext
    (by dsimp; rw [← smul_add, smul_comm])
    (by dsimp; rw [← smul_sub, smul_comm])
  left_inv y := WithLp.ofLp_injective 2 <| Prod.ext
    (by
      dsimp
      rw [← smul_add, add_add_sub_cancel, inv_sqrt2_smul_inv_sqrt2_smul, ← two_smul ℝ y.fst,
        half_smul_two_smul])
    (by
      dsimp
      rw [← smul_sub, add_sub_sub_cancel, inv_sqrt2_smul_inv_sqrt2_smul, ← two_smul ℝ y.snd,
        half_smul_two_smul])
  right_inv y := WithLp.ofLp_injective 2 <| Prod.ext
    (by
      dsimp
      rw [← smul_add, add_add_sub_cancel, inv_sqrt2_smul_inv_sqrt2_smul, ← two_smul ℝ y.fst,
        half_smul_two_smul])
    (by
      dsimp
      rw [← smul_sub, add_sub_sub_cancel, inv_sqrt2_smul_inv_sqrt2_smul, ← two_smul ℝ y.snd,
        half_smul_two_smul])
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    dsimp
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      mul_pow, one_div_pow, Real.sq_sqrt (by norm_num)]
    linarith [parallelogram_sq y.fst y.snd]

private lemma hadamardProdL2_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (y : WithLp 2 (H × H)) :
    (hadamardProdL2 H : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) y =
      WithLp.toLp 2
        ((1 / Real.sqrt 2 : ℝ) • (y.fst + y.snd),
          (1 / Real.sqrt 2 : ℝ) • (y.fst - y.snd)) :=
  rfl

private lemma hadamardProdL2_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (y : WithLp 2 (H × H)) :
    ((hadamardProdL2 H).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) y =
      WithLp.toLp 2
        ((1 / Real.sqrt 2 : ℝ) • (y.fst + y.snd),
          (1 / Real.sqrt 2 : ℝ) • (y.fst - y.snd)) :=
  rfl

private lemma hadamardProdL2_conj_blockOp_one (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    ((hadamardProdL2 H : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
        ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) (1 : H →L[ℂ] H)
          (1 : H →L[ℂ] H) ∘L
        ((hadamardProdL2 H).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) =
      ContinuousLinearMap.blockOp ((2 : ℂ) • (1 : H →L[ℂ] H)) 0 0 0 := by
  ext y
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, hadamardProdL2_apply, hadamardProdL2_symm_apply,
      ContinuousLinearMap.blockOp_apply, one_apply_eq_self, zero_apply, add_zero,
      WithLp.toLp_fst, WithLp.toLp_snd, FunLike.coe_smul, Pi.smul_apply]
    rw [← smul_add, add_add_sub_cancel, ← smul_add, inv_sqrt2_smul_inv_sqrt2_smul,
      ← two_smul ℝ (y.fst + y.fst), half_smul_two_smul]
    exact (two_smul ℝ y.fst).symm
  · simp only [ContinuousLinearMap.comp_apply, hadamardProdL2_apply, hadamardProdL2_symm_apply,
      ContinuousLinearMap.blockOp_apply, one_apply_eq_self, zero_apply, add_zero,
      WithLp.toLp_fst, WithLp.toLp_snd]
    rw [sub_self, smul_zero]

/-- Exact `q`-numerical radius of the all-identity `2 × 2` block operator `blockOp 1 1 1 1` when
`1 < Module.rank ℂ H` and `q ∈ [0, 1]`. -/
theorem qNumericalRadius_blockOp_one_all {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    qNumericalRadius (q : ℂ)
        (ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) (1 : H →L[ℂ] H)
          (1 : H →L[ℂ] H)) =
      1 + q := by
  rw [← qNumericalRadius_linearIsometryEquiv_conj (q : ℂ) (hadamardProdL2 H),
    hadamardProdL2_conj_blockOp_one H]
  refine le_antisymm ?_ ?_
  · rw [qNumericalRadius_le_iff (by linarith [hq.1])]
    intro x y hx hy hxy
    have hx_sq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
    have hy_sq : ‖y.fst‖ ^ 2 + ‖y.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hy, one_pow]
    have hinner_id : ⟪y.fst, x.fst⟫_ℂ + ⟪y.snd, x.snd⟫_ℂ = (q : ℂ) := by
      simpa [WithLp.prod_inner_apply] using hxy
    have h1_le : 2 * ‖⟪y.fst, x.fst⟫_ℂ‖ ≤ ‖y.fst‖ ^ 2 + ‖x.fst‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two).trans
        (by rw [← mul_assoc]; exact two_mul_le_add_sq ‖y.fst‖ ‖x.fst‖)
    have h2_le : 2 * ‖⟪y.snd, x.snd⟫_ℂ‖ ≤ ‖y.snd‖ ^ 2 + ‖x.snd‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two).trans
        (by rw [← mul_assoc]; exact two_mul_le_add_sq ‖y.snd‖ ‖x.snd‖)
    have hdiff : ⟪y.fst, x.fst⟫_ℂ = (q : ℂ) - ⟪y.snd, x.snd⟫_ℂ := eq_sub_of_add_eq hinner_id
    have h2bound : 2 * ‖⟪y.fst, x.fst⟫_ℂ‖ ≤ 1 + q := by
      have hsub_le : ‖(q : ℂ) - ⟪y.snd, x.snd⟫_ℂ‖ ≤ ‖(q : ℂ)‖ + ‖⟪y.snd, x.snd⟫_ℂ‖ :=
        norm_sub_le (q : ℂ) ⟪y.snd, x.snd⟫_ℂ
      have hq_norm : ‖(q : ℂ)‖ = q := by
        rw [Complex.norm_real, Real.norm_of_nonneg hq.1]
      have h12 : 2 * ‖⟪y.fst, x.fst⟫_ℂ‖ =
          ‖⟪y.fst, x.fst⟫_ℂ‖ + ‖(q : ℂ) - ⟪y.snd, x.snd⟫_ℂ‖ := by
        rw [← hdiff]; ring
      linarith
    have hval : ⟪y, ContinuousLinearMap.blockOp ((2 : ℂ) • (1 : H →L[ℂ] H)) 0 0 0 x⟫_ℂ =
        (2 : ℂ) * ⟪y.fst, x.fst⟫_ℂ := by
      simp [WithLp.prod_inner_apply, inner_smul_right]
    rw [hval, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact h2bound
  · have hnt : Nontrivial H := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hr : Module.rank ℂ H = 0 := rank_subsingleton' ℂ H
      rw [hr] at hH
      exact (zero_le_one' Cardinal).not_gt hH
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
    obtain ⟨u, hu⟩ : ∃ u : H, ‖u‖ = 1 :=
      ⟨((‖u₀‖ : ℂ)⁻¹) • u₀, by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]⟩
    set a : ℝ := Real.sqrt ((1 + q) / 2)
    set b : ℝ := Real.sqrt ((1 - q) / 2)
    have ha_sq : a ^ 2 = (1 + q) / 2 := Real.sq_sqrt (by linarith [hq.1])
    have hb_sq : b ^ 2 = (1 - q) / 2 := Real.sq_sqrt (by linarith [hq.2])
    let x : WithLp 2 (H × H) := WithLp.toLp 2 ((a : ℂ) • u, (b : ℂ) • u)
    let y : WithLp 2 (H × H) := WithLp.toLp 2 ((a : ℂ) • u, (-(b : ℂ)) • u)
    have hx0 : x.ofLp.1 = (a : ℂ) • u := rfl
    have hx1 : x.ofLp.2 = (b : ℂ) • u := rfl
    have hy0 : y.ofLp.1 = (a : ℂ) • u := rfl
    have hy1 : y.ofLp.2 = (-(b : ℂ)) • u := rfl
    have hx : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 = 1 ^ 2
      rw [hx0, hx1, norm_smul, norm_smul, hu, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ha_sq, hb_sq]
      ring
    have hy : ‖y‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖y.ofLp.1‖ ^ 2 + ‖y.ofLp.2‖ ^ 2 = 1 ^ 2
      rw [hy0, hy1, norm_smul, norm_smul, norm_neg, hu, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ha_sq, hb_sq]
      ring
    have hxy : ⟪y, x⟫_ℂ = (q : ℂ) := by
      rw [WithLp.prod_inner_apply, hy0, hy1, hx1, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
      simp only [RCLike.ofReal_one, one_pow, mul_one, map_neg, Complex.conj_ofReal]
      have : ((a : ℂ) * (a : ℂ) + -(b : ℂ) * (b : ℂ)) = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, ha_sq, hb_sq]
      push_cast; ring
    have hval : ⟪y, ContinuousLinearMap.blockOp ((2 : ℂ) • (1 : H →L[ℂ] H)) 0 0 0 x⟫_ℂ =
        ((1 + q : ℝ) : ℂ) := by
      have h1 :
          ⟪y, ContinuousLinearMap.blockOp ((2 : ℂ) • (1 : H →L[ℂ] H)) 0 0 0 x⟫_ℂ =
            ⟪(a : ℂ) • u, (2 : ℂ) • ((a : ℂ) • u)⟫_ℂ := by
        rw [WithLp.prod_inner_apply, ContinuousLinearMap.blockOp_apply]
        have hxf : x.fst = (a : ℂ) • u := rfl
        have hyf : y.fst = (a : ℂ) • u := rfl
        simp [hyf, hxf]
      rw [h1, inner_smul_right, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
      simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.conj_ofReal]
      have : ((2 : ℂ) * ((a : ℂ) * (a : ℂ))) = ((2 * a ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ha_sq]
      push_cast; ring
    have hmem : ((1 + q : ℝ) : ℂ) ∈
        qNumericalRange (q : ℂ) (ContinuousLinearMap.blockOp ((2 : ℂ) • (1 : H →L[ℂ] H)) 0 0 0) :=
      ⟨x, y, hx, hy, hxy, hval⟩
    have hle := norm_le_qNumericalRadius_of_mem hmem
    rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith [hq.1])] at hle

/-- **Example 4.5 (`\label{Ex_2}`, `\label{eqsymmetric_2}`)**: For `T = I` and `q ∈ (0, 1]`,
`w_q(I) = q`, `w_q(blockOp I I I I) = 1 + q`, and `2 * q ≤ 1 + q ≤ 2 * (q + 2 * √(1 - q^2))`. -/
theorem example_blockOp_one_all_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    qNumericalRadius (q : ℂ) (1 : H →L[ℂ] H) = q ∧
      qNumericalRadius (q : ℂ)
          (ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) (1 : H →L[ℂ] H)
            (1 : H →L[ℂ] H)) =
        1 + q ∧
      2 * q ≤ 1 + q ∧
      1 + q ≤ 2 * (q + 2 * Real.sqrt (1 - q ^ 2)) := by
  have hq_icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2⟩
  have h1 : qNumericalRadius (q : ℂ) (1 : H →L[ℂ] H) = q :=
    qNumericalRadius_ofReal_one_op hH hq_icc
  have h2 :
      qNumericalRadius (q : ℂ)
          (ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) (1 : H →L[ℂ] H)
            (1 : H →L[ℂ] H)) =
        1 + q :=
    qNumericalRadius_blockOp_one_all hH hq_icc
  have hrem := qNumericalRadius_blockOp_self_circulant_bounds hH hq (1 : H →L[ℂ] H)
  rw [h1, h2] at hrem
  have hupper : 1 + q ≤ 2 * (q + 2 * Real.sqrt (1 - q ^ 2)) := by
    have hq0 : q ≠ 0 := hq.1.ne'
    have hrw : ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) * (2 * q) =
        2 * (q + 2 * Real.sqrt (1 - q ^ 2)) := by
      field_simp [hq0]
    have hrem2 := hrem.2
    rwa [hrw] at hrem2
  exact ⟨h1, h2, hrem.1, hupper⟩

end ExamplesAndSelfCirculant

end Papers.arxiv_2501_06995
