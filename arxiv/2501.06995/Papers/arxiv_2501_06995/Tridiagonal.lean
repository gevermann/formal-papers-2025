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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2501_06995.Preliminaries

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric

/-!
# `q`-Numerical Radius Inequalities for `n × n` Symmetric Tridiagonal Operator Matrices

This module formalizes Sections 3.1–3.4 (lines 283–419) of Satyajit Sahoo and Narayan Behera,
*Generalized numerical radius inequalities for certain operator matrices* (`arXiv:2501.06995v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.06995».sineTransformMatrix`,
  `Papers.«arxiv-2501.06995».sineTransformMatrix_mul_self`,
  `Papers.«arxiv-2501.06995».sineTransformMatrix_mem_unitary`: the `n × n` real-symmetric
  unitary discrete sine transform matrix.
- `Papers.«arxiv-2501.06995».symTridiagOp_unitary_conj`,
  `Papers.«arxiv-2501.06995».sup'_qNumericalRadius_le_symTridiagOp`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_symTridiagOp_bounds`,
  `Papers.«arxiv-2501.06995».numericalRadius_symTridiagOp_eq_sup'`: Theorem 3.1
  (`\label{tridiagonalmatrix}`) and its classical `q = 1` equality remark (line 413).
- `Papers.«arxiv-2501.06995».qNumericalRadius_symTridiagOp_three_bounds`,
  `Papers.«arxiv-2501.06995».example_3_3_max_eq`,
  `Papers.«arxiv-2501.06995».example_3_3_bounds`: Remark 3.2 (`\label{Rem1111}`) and Example 3.3
  (`\label{Ex_0}`).
- `Papers.«arxiv-2501.06995».qNumericalRadius_symTridiagOp_zero_left_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_symTridiagOp_zero_right_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_symTridiagOp_self_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_symTridiagOp_I_smul_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_symm_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_offDiag_symm_bounds`,
  `Papers.«arxiv-2501.06995».numericalRadius_blockOp_symm_eq`: Remarks 3.4 (`\label{Rem_tridiag}`)
  and 3.5 (`\label{Rem3.4}`).
- `Papers.«arxiv-2501.06995».erratum_remark_3_4_ii_counterexample`: counterexample for the
  compiled source discrepancy in Remark 3.4(ii).

## Source correspondence

- `main.tex`, Section 3 (lines 283–419): Theorem 3.1
  (`\label{tridiagonalmatrix}`), Remark 3.2 (`\label{Rem1111}`), Example 3.3 (`\label{Ex_0}`),
  Remark 3.4 (`\label{Rem_tridiag}`), and Remark 3.5 (`\label{Rem3.4}`).

## Formalization notes

- **Remark 3.3(ii) (lines 372–375)**: When $S = 0$, the bounds involve $w_q(T)$ rather than
  $w_q(S) = 0$ (see `erratum_remark_3_4_ii_counterexample`).
-/

public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2501_06995

/-! ### Section 3.1: Discrete Sine Transform Matrix and Unitarity -/

section SineTransform

/-- The `n × n` discrete sine transform matrix with `(i, j)`-entry
`√(2 / (n + 1)) * sin(((i + 1) * (j + 1) * π) / (n + 1))`. -/
@[expose] noncomputable def sineTransformMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    ((Real.sqrt (2 / (n + 1 : ℝ)) *
      Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ)

theorem sineTransformMatrix_def (n : ℕ) :
    sineTransformMatrix n = Matrix.of fun i j : Fin n ↦
      ((Real.sqrt (2 / (n + 1 : ℝ)) *
        Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem sineTransformMatrix_apply (n : ℕ) (i j : Fin n) :
    sineTransformMatrix n i j =
      ((Real.sqrt (2 / (n + 1 : ℝ)) *
        Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem sineTransformMatrix_transpose (n : ℕ) :
    (sineTransformMatrix n).transpose = sineTransformMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, sineTransformMatrix_apply]
  congr 2; ring

@[simp, grind =]
theorem sineTransformMatrix_conjTranspose (n : ℕ) :
    (sineTransformMatrix n)ᴴ = sineTransformMatrix n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, sineTransformMatrix_apply, Complex.star_def,
    Complex.conj_ofReal]
  congr 2; ring

private lemma re_inv_sub_one_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    ((ζ - 1)⁻¹).re = -(1 / 2) := by
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsz : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hζ, one_pow, Complex.ofReal_one]
  have hstar_sub : star (ζ - 1) = (-star ζ) * (ζ - 1) := by
    rw [star_sub, star_one]
    calc star ζ - 1 = star ζ - star ζ * ζ := by rw [hsz]
      _ = (-star ζ) * (ζ - 1) := by ring
  have hstar_inv : (star ζ)⁻¹ = ζ := inv_eq_of_mul_eq_one_right hsz
  have hsum : (ζ - 1)⁻¹ + star ((ζ - 1)⁻¹) = -1 := by
    rw [star_inv₀, hstar_sub, mul_inv, inv_neg, hstar_inv]
    calc (ζ - 1)⁻¹ + (-ζ) * (ζ - 1)⁻¹ = -((ζ - 1) * (ζ - 1)⁻¹) := by ring
      _ = -1 := by rw [mul_inv_cancel₀ hζ1]
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.neg_re, Complex.one_re]
    at hre
  linarith

private lemma sum_cos_mul_pi_div (n : ℕ) (m : ℤ) (hm0 : m ≠ 0)
    (hm_lo : -(n + 1 : ℤ) < m) (hm_hi : m < 2 * (n + 1 : ℤ)) :
    ∑ j : Fin n, Real.cos ((m : ℝ) * ((j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
      if Even m then -1 else 0 := by
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  let θ : ℝ := (m : ℝ) * Real.pi / (n + 1 : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp h1
    have hθ_eq : (θ : ℂ) = (r : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc (θ : ℂ) * Complex.I = (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hr
        _ = (r : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I := by ring
    have hreal : θ = (r : ℝ) * (2 * Real.pi) := Complex.ofReal_injective (by simpa using hθ_eq)
    have hm_int : m = 2 * (n + 1 : ℤ) * r := by
      apply Int.cast_injective (α := ℝ)
      have hdiv : (m : ℝ) * Real.pi = (r : ℝ) * (2 * Real.pi) * (n + 1 : ℝ) :=
        (div_eq_iff hn1).mp hreal
      have hmul : (m : ℝ) = (r : ℝ) * 2 * (n + 1 : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      push_cast; linarith
    have hn_pos : (0 : ℤ) < n + 1 := by omega
    rcases lt_trichotomy r 0 with hr_lt | rfl | hr_gt
    · nlinarith
    · simp [hm_int] at hm0
    · nlinarith
  have hζ_pow : ζ ^ (n + 1) = (-1 : ℂ) ^ m := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have harg :
        ((n + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = (m : ℂ) * (Real.pi * Complex.I) := by
      dsimp [θ]; push_cast; field_simp [show (n + 1 : ℂ) ≠ 0 by exact_mod_cast hn1]
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hgeom : (1 : ℂ) + ∑ j : Fin n, ζ ^ (j.1 + 1) = (ζ ^ (n + 1) - 1) / (ζ - 1) := by
    have hs := geom_sum_eq hζ_ne (n + 1)
    rw [Finset.sum_range_succ', pow_zero, add_comm] at hs
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ (k + 1)) n]
    exact hs
  have hre_term : ∀ j : Fin n,
      (ζ ^ (j.1 + 1)).re = Real.cos ((m : ℝ) * ((j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) := by
    intro j; dsimp [ζ]; rw [← Complex.exp_nat_mul]
    have harg : ((j.1 + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (((m : ℝ) * ((j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hre := congrArg Complex.re hgeom
  simp only [Complex.add_re, Complex.one_re, Complex.re_sum, hre_term] at hre
  by_cases hev : Even m
  · simp only [hev, ↓reduceIte]
    have hpow1 : ζ ^ (n + 1) = 1 := by rw [hζ_pow, hev.neg_one_zpow]
    rw [hpow1, sub_self, zero_div, Complex.zero_re] at hre
    linarith
  · simp only [hev, ↓reduceIte]
    have hpowm1 : ζ ^ (n + 1) = -1 := by
      rw [hζ_pow, (Int.not_even_iff_odd.mp hev).neg_one_zpow]
    rw [hpowm1] at hre
    have hdiv_eq : ((-1 : ℂ) - 1) / (ζ - 1) = (-2 : ℝ) * (ζ - 1)⁻¹ := by
      rw [div_eq_mul_inv]; norm_num
    rw [hdiv_eq, Complex.re_ofReal_mul, re_inv_sub_one_of_norm_eq_one hζ_norm hζ_ne] at hre
    linarith

private lemma sum_sin_mul_sin_eq (n : ℕ) (i k : Fin n) :
    ∑ j : Fin n,
      Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) *
        Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
      if i = k then (n + 1 : ℝ) / 2 else 0 := by
  have h2sum :
      2 * ∑ j : Fin n,
          Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) *
            Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
        (∑ j : Fin n,
          Real.cos ((((i.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) *
            ((j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) -
        (∑ j : Fin n,
          Real.cos ((((i.1 : ℤ) + (k.1 : ℤ) + 2 : ℤ) : ℝ) *
            ((j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Real.two_mul_sin_mul_sin]
    congr 2 <;> push_cast <;> ring
  have hi := i.2; have hk := k.2
  rw [sum_cos_mul_pi_div n ((i.1 : ℤ) + (k.1 : ℤ) + 2) (by omega) (by omega) (by omega)]
    at h2sum
  by_cases hik : i = k
  · subst hik
    have hev2 : Even ((i.1 : ℤ) + (i.1 : ℤ) + 2) := ⟨(i.1 : ℤ) + 1, by ring⟩
    simp only [sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      hev2, ↓reduceIte] at h2sum ⊢
    linarith
  · have hm1_ne : (i.1 : ℤ) - (k.1 : ℤ) ≠ 0 := fun h ↦ hik (Fin.ext (by omega))
    rw [sum_cos_mul_pi_div n ((i.1 : ℤ) - (k.1 : ℤ)) hm1_ne (by omega) (by omega)] at h2sum
    have hev_iff : Even ((i.1 : ℤ) - (k.1 : ℤ)) ↔ Even ((i.1 : ℤ) + (k.1 : ℤ) + 2) :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨r + (k.1 : ℤ) + 1, by omega⟩,
        fun ⟨r, hr⟩ ↦ ⟨r - (k.1 : ℤ) - 1, by omega⟩⟩
    by_cases hev1 : Even ((i.1 : ℤ) - (k.1 : ℤ))
    · simp only [hev1, hev_iff.mp hev1, hik, ↓reduceIte, sub_self] at h2sum ⊢; linarith
    · simp only [hev1, mt hev_iff.mpr hev1, hik, ↓reduceIte, sub_self] at h2sum ⊢; linarith

/-- The `n × n` discrete sine transform matrix satisfies `U * U = 1`. -/
theorem sineTransformMatrix_mul_self (n : ℕ) :
    sineTransformMatrix n * sineTransformMatrix n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hscale : Real.sqrt (2 / (n + 1 : ℝ)) * Real.sqrt (2 / (n + 1 : ℝ)) = 2 / (n + 1 : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hreal :
      (∑ j : Fin n,
        (Real.sqrt (2 / (n + 1 : ℝ)) *
          Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) *
        (Real.sqrt (2 / (n + 1 : ℝ)) *
          Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)))) =
      if i = k then 1 else 0 := by
    have hfactor :
        (∑ j : Fin n,
          (Real.sqrt (2 / (n + 1 : ℝ)) *
            Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) *
          (Real.sqrt (2 / (n + 1 : ℝ)) *
            Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)))) =
        (Real.sqrt (2 / (n + 1 : ℝ)) * Real.sqrt (2 / (n + 1 : ℝ))) *
          ∑ j : Fin n,
            Real.sin (((i.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) *
              Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hfactor, hscale, sum_sin_mul_sin_eq]
    split_ifs with hik
    · have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hn1]
    · simp
  have hcomplex := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hcomplex
  rw [apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero] at hcomplex
  simpa [sineTransformMatrix_apply] using hcomplex

/-- The `n × n` discrete sine transform matrix is unitary. -/
theorem sineTransformMatrix_mem_unitary (n : ℕ) :
    sineTransformMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, sineTransformMatrix_conjTranspose] using
      sineTransformMatrix_mul_self n
  · simpa [Matrix.star_eq_conjTranspose, sineTransformMatrix_conjTranspose] using
      sineTransformMatrix_mul_self n

end SineTransform

/-! ### Section 3.2: Symmetric Toeplitz Tridiagonal Operator Matrices (Theorem 3.1) -/

section Theorem3_1

private def symTridiagScalar (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0

private lemma symTridiagScalar_transpose (n : ℕ) :
    (symTridiagScalar n).transpose = symTridiagScalar n := by
  ext i j
  simp only [Matrix.transpose_apply, symTridiagScalar, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 h1.symm
  · exfalso; exact h1 h2.symm
  · rfl

private lemma sin_recurrence_sum (n : ℕ) (i k : Fin n) :
    let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)
    (∑ j : Fin n,
      (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℝ) else 0) *
        Real.sin ((j.1 + 1 : ℝ) * θ)) =
      2 * Real.cos θ * Real.sin ((i.1 + 1 : ℝ) * θ) := by
  intro θ
  let f : ℕ → ℝ := fun m ↦ Real.sin ((m : ℝ) * θ)
  have hf0 : f 0 = 0 := by simp [f]
  have hfn1 : f (n + 1) = 0 := by
    dsimp [f, θ]
    have harg : ((n + 1 : ℕ) : ℝ) * (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn1]
    rw [harg, Real.sin_nat_mul_pi]
  have hf_rec : f i.1 + f (i.1 + 2) = 2 * Real.cos θ * f (i.1 + 1) := by
    dsimp [f]
    have h1 : ((i.1 : ℕ) : ℝ) * θ = ((i.1 + 1 : ℝ) * θ) - θ := by ring
    have h2 : ((i.1 + 2 : ℕ) : ℝ) * θ = ((i.1 + 1 : ℝ) * θ) + θ := by push_cast; ring
    have h3 : ((i.1 + 1 : ℕ) : ℝ) * θ = (i.1 + 1 : ℝ) * θ := by rw [Nat.cast_add_one]
    rw [h1, h2, h3, Real.sin_sub, Real.sin_add]; ring
  have hlhs : ∀ j : Fin n, Real.sin ((j.1 + 1 : ℝ) * θ) = f (j.1 + 1) := by
    intro j
    dsimp [f]
    push_cast
    rfl
  simp_rw [hlhs]
  rw [← hf_rec]
  by_cases hi0 : i.1 = 0
  · rw [hi0, hf0, zero_add]
    by_cases hn1 : 1 < n
    · let j₁ : Fin n := ⟨1, hn1⟩
      rw [Finset.sum_eq_single j₁]
      · simp [j₁]
      · intro j _ hne
        have hj1 : j.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
        have hcond : ¬ (0 + 1 = j.1 ∨ j.1 + 1 = 0) := by omega
        simp only [hcond, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₁))
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      have hidx2 : (0 : ℕ) + 2 = 1 + 1 := rfl
      rw [hidx2, hfn1, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : j.1 = 0 := by omega
      have hcond : ¬ (0 + 1 = j.1 ∨ j.1 + 1 = 0) := by omega
      simp only [hcond, ↓reduceIte, zero_mul]
  · by_cases hin : i.1 + 1 < n
    · let j₀ : Fin n := ⟨i.1 - 1, by omega⟩
      let j₁ : Fin n := ⟨i.1 + 1, hin⟩
      have hj_ne : j₀ ≠ j₁ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₁⟩)]
      have h0 : (if i.1 + 1 = j₀.1 ∨ j₀.1 + 1 = i.1 then (1 : ℝ) else 0) * f (j₀.1 + 1) =
          f i.1 := by
        have hcond : i.1 + 1 = j₀.1 ∨ j₀.1 + 1 = i.1 := Or.inr (by dsimp [j₀]; omega)
        have hidx : j₀.1 + 1 = i.1 := by dsimp [j₀]; omega
        simp only [hcond, ↓reduceIte, one_mul]
        rw [hidx]
      have h1 : (if i.1 + 1 = j₁.1 ∨ j₁.1 + 1 = i.1 then (1 : ℝ) else 0) * f (j₁.1 + 1) =
          f (i.1 + 2) := by
        have hcond : i.1 + 1 = j₁.1 ∨ j₁.1 + 1 = i.1 := Or.inl rfl
        simp only [hcond, ↓reduceIte, one_mul]
        rfl
      have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
          (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℝ) else 0) * f (j.1 + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        have hne1 : j.1 ≠ i.1 + 1 := fun h ↦ hj.1 (Fin.ext h)
        have hne0 : j.1 ≠ i.1 - 1 := fun h ↦ hj.2.1 (Fin.ext h)
        have hcond : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
        simp only [hcond, ↓reduceIte, zero_mul]
      rw [h0, h1, hrest, add_zero]
    · have hin_eq : i.1 + 1 = n := by omega
      have hidx2 : i.1 + 2 = n + 1 := by omega
      rw [hidx2, hfn1, add_zero]
      let j₀ : Fin n := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hcond : i.1 + 1 = j₀.1 ∨ j₀.1 + 1 = i.1 := Or.inr (by dsimp [j₀]; omega)
        have hidx : j₀.1 + 1 = i.1 := by dsimp [j₀]; omega
        simp only [hcond, ↓reduceIte, one_mul]
        rw [hidx]
      · intro j _ hne
        have hne0 : j.1 ≠ i.1 - 1 := fun h ↦ hne (Fin.ext h)
        have hcond : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
        simp only [hcond, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

private lemma symTridiagScalar_mul_sineTransformMatrix (n : ℕ) :
    symTridiagScalar n * sineTransformMatrix n =
      sineTransformMatrix n * Matrix.diagonal
        (fun k : Fin n ↦ ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ)) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal, sineTransformMatrix_apply]
  have hreal := sin_recurrence_sum n i k
  dsimp only at hreal
  have hscale := congrArg (fun r : ℝ ↦ ((Real.sqrt (2 / (n + 1 : ℝ)) * r : ℝ) : ℂ)) hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_sum] at hscale
  have hrew :
      (∑ j : Fin n, symTridiagScalar n i j * sineTransformMatrix n j k) =
        (Real.sqrt (2 / (n + 1 : ℝ)) : ℂ) *
          ∑ j : Fin n,
            (((if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℝ) else 0) : ℝ) : ℂ) *
              (Real.sin ((j.1 + 1 : ℝ) * (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [symTridiagScalar, Matrix.of_apply, sineTransformMatrix_apply, Complex.ofReal_mul]
    rw [mul_left_comm]
    congr 2
    · split_ifs <;> simp
    · congr 2; ring
  rw [hrew, hscale]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma sineTransformMatrix_mul_symTridiagScalar_mul_conjTranspose (n : ℕ) :
    sineTransformMatrix n * symTridiagScalar n * (sineTransformMatrix n)ᴴ =
      Matrix.diagonal
        (fun k : Fin n ↦ ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ)) := by
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal
    (fun k : Fin n ↦ ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ))
  have hcomm : sineTransformMatrix n * symTridiagScalar n = D * sineTransformMatrix n := by
    have ht := congrArg Matrix.transpose (symTridiagScalar_mul_sineTransformMatrix n)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, symTridiagScalar_transpose,
      sineTransformMatrix_transpose, Matrix.diagonal_transpose] at ht
    exact ht
  rw [hcomm, Matrix.mul_assoc, sineTransformMatrix_conjTranspose, sineTransformMatrix_mul_self,
    Matrix.mul_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Unitary diagonalization in Theorem 3.1**: conjugating `symTridiagOp n T S` by
`scalarOpMatrix (sineTransformMatrix n)` yields
`blockDiagOp (fun k ↦ T + (2 * cos((k + 1)π / (n + 1))) • S)`. -/
theorem symTridiagOp_unitary_conj [CompleteSpace H] (n : ℕ) (T S : H →L[ℂ] H) :
    scalarOpMatrix (sineTransformMatrix n) ∘L symTridiagOp n T S ∘L
        star (scalarOpMatrix (sineTransformMatrix n)) =
      blockDiagOp (fun k : Fin n ↦
        T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S) := by
  have hdecomp : symTridiagOp n T S =
      opMatrix (fun i j : Fin n ↦
        ∑ m : Fin 2,
          (![(1 : Matrix (Fin n) (Fin n) ℂ), symTridiagScalar n] m i j) • (![T, S] m)) := by
    rw [symTridiagOp_def, tridiagOp_def]
    congr 1; ext i j
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, symTridiagScalar, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hcond : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · rcases hcond with h1 | h2
        · simp [hij, h1]
        · have h1 : ¬ (i.1 + 1 = j.1) := by omega
          simp [hij, h1, h2]
      · have h1 : ¬ (i.1 + 1 = j.1) := fun h ↦ hcond (Or.inl h)
        have h2 : ¬ (j.1 + 1 = i.1) := fun h ↦ hcond (Or.inr h)
        simp [hij, h1, h2]
  rw [hdecomp, scalarOpMatrix_conj_sum_smul]
  have hU1 : sineTransformMatrix n * (1 : Matrix (Fin n) (Fin n) ℂ) *
      (sineTransformMatrix n)ᴴ = 1 := by
    rw [Matrix.mul_one, sineTransformMatrix_conjTranspose, sineTransformMatrix_mul_self]
  rw [← opMatrix_diagonal_eq_blockDiagOp]
  congr 1; ext i j
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hU1,
    sineTransformMatrix_mul_symTridiagScalar_mul_conjTranspose, Matrix.one_apply,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- Unconditional lower bound in Theorem 3.1 for `1 ≤ n` and any `q : ℂ`. -/
theorem sup'_qNumericalRadius_le_symTridiagOp {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (q : ℂ) (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius q
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) ≤
      qNumericalRadius q (symTridiagOp n T S) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hU := scalarOpMatrix_mem_unitary (H := H) (sineTransformMatrix_mem_unitary n)
  rw [← qNumericalRadius_unitary_conj' hU q (symTridiagOp n T S), symTridiagOp_unitary_conj]
  exact sup'_qNumericalRadius_le_blockDiagOp q _

/-- **Theorem 3.1** (`\label{tridiagonalmatrix}`): two-sided `q`-numerical radius bounds for an
`n × n` symmetric Toeplitz tridiagonal operator matrix (`1 ≤ n`, `1 < Module.rank ℂ H`,
`q ∈ (0, 1]`). -/
theorem qNumericalRadius_symTridiagOp_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius (q : ℂ)
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) ≤
      qNumericalRadius (q : ℂ) (symTridiagOp n T S) ∧
    qNumericalRadius (q : ℂ) (symTridiagOp n T S) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          qNumericalRadius (q : ℂ)
            (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hU := scalarOpMatrix_mem_unitary (H := H) (sineTransformMatrix_mem_unitary n)
  rw [← qNumericalRadius_unitary_conj' hU (q : ℂ) (symTridiagOp n T S), symTridiagOp_unitary_conj]
  exact qNumericalRadius_blockDiagOp_bounds (fun _ ↦ hH) hq _

/-- Classical `q = 1` specialization of Theorem 3.1 (Remark at line 413):
`w(symTridiagOp n T S) = max_{1 ≤ k ≤ n} w(T + (2 cos(kπ/(n+1))) S)`. -/
theorem numericalRadius_symTridiagOp_eq_sup' {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (T S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (symTridiagOp n T S).numericalRadius =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        ContinuousLinearMap.numericalRadius
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hU := scalarOpMatrix_mem_unitary (H := H) (sineTransformMatrix_mem_unitary n)
  rw [← qNumericalRadius_one, ← qNumericalRadius_unitary_conj' hU 1 (symTridiagOp n T S),
    symTridiagOp_unitary_conj, qNumericalRadius_one, numericalRadius_blockDiagOp_eq_sup']

end Theorem3_1

/-! ### Section 3.3: `n = 3` Specialization (Remark 3.2 & Example 3.3) -/

section Remark3_2AndExample3_3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma two_mul_cos_fin3_zero :
    2 * Real.cos (((0 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) = Real.sqrt 2 := by
  rw [show ((0 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  ring

private lemma two_mul_cos_fin3_one :
    2 * Real.cos (((1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) = 0 := by
  rw [show ((1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    mul_zero]

private lemma two_mul_cos_fin3_two :
    2 * Real.cos (((2 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) = -Real.sqrt 2 := by
  rw [show ((2 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ) = Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

private lemma sup'_fin3_symTridiag (q : ℂ) (T S : H →L[ℂ] H) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
        qNumericalRadius q
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S)) =
      max (qNumericalRadius q (T + (Real.sqrt 2 : ℂ) • S))
        (max (qNumericalRadius q T) (qNumericalRadius q (T - (Real.sqrt 2 : ℂ) • S))) := by
  have h0 :
      T + ((2 * Real.cos ((((0 : Fin 3).1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S =
        T + (Real.sqrt 2 : ℂ) • S := by
    simp only [Fin.val_zero, Nat.cast_zero, two_mul_cos_fin3_zero]
  have h1 :
      T + ((2 * Real.cos ((((1 : Fin 3).1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S =
        T := by
    simp only [Fin.val_one, Nat.cast_one, two_mul_cos_fin3_one, Complex.ofReal_zero, zero_smul,
      add_zero]
  have h2 :
      T + ((2 * Real.cos ((((2 : Fin 3).1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S =
        T - (Real.sqrt 2 : ℂ) • S := by
    simp only [Fin.val_two, Nat.cast_ofNat, two_mul_cos_fin3_two, Complex.ofReal_neg, neg_smul,
      ← sub_eq_add_neg]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    fin_cases k
    · change qNumericalRadius q
          (T + ((2 * Real.cos ((((0 : Fin 3).1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S) ≤ _
      rw [h0]; exact le_max_left _ _
    · change qNumericalRadius q
          (T + ((2 * Real.cos ((((1 : Fin 3).1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S) ≤ _
      rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · change qNumericalRadius q
          (T + ((2 * Real.cos ((((2 : Fin 3).1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S) ≤ _
      rw [h2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le ?_ (max_le ?_ ?_)
    · have hle0 := Finset.le_sup' (fun k : Fin 3 ↦ qNumericalRadius q
        (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S))
        (Finset.mem_univ (0 : Fin 3))
      simpa only [h0] using hle0
    · have hle1 := Finset.le_sup' (fun k : Fin 3 ↦ qNumericalRadius q
        (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S))
        (Finset.mem_univ (1 : Fin 3))
      simpa only [h1] using hle1
    · have hle2 := Finset.le_sup' (fun k : Fin 3 ↦ qNumericalRadius q
        (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (3 + 1 : ℝ)) : ℝ) : ℂ) • S))
        (Finset.mem_univ (2 : Fin 3))
      simpa only [h2] using hle2

/-- **Remark 3.2** (`\label{Rem1111}`, Eq. `\eqref{Eqrem}`): specialization of Theorem 3.1 to the
`3 × 3` symmetric Toeplitz tridiagonal operator matrix `symTridiagOp 3 T S`. -/
theorem qNumericalRadius_symTridiagOp_three_bounds [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    max (qNumericalRadius (q : ℂ) (T + (Real.sqrt 2 : ℂ) • S))
        (max (qNumericalRadius (q : ℂ) T)
          (qNumericalRadius (q : ℂ) (T - (Real.sqrt 2 : ℂ) • S))) ≤
      qNumericalRadius (q : ℂ) (symTridiagOp 3 T S) ∧
    qNumericalRadius (q : ℂ) (symTridiagOp 3 T S) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        max (qNumericalRadius (q : ℂ) (T + (Real.sqrt 2 : ℂ) • S))
          (max (qNumericalRadius (q : ℂ) T)
            (qNumericalRadius (q : ℂ) (T - (Real.sqrt 2 : ℂ) • S))) := by
  have h := qNumericalRadius_symTridiagOp_bounds (by decide : 1 ≤ 3) hH hq T S
  simp only [Nat.cast_ofNat] at h
  rw [sup'_fin3_symTridiag (q : ℂ) T S] at h
  exact h

/-- Exact evaluation of the `n = 3` maximum in **Example 3.3** (`\label{Ex_0}`) for `T = 2 • 1`,
`S = 1`, and `q ∈ [0, 1]`. -/
theorem example_3_3_max_eq (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    max (qNumericalRadius (q : ℂ) ((2 : ℂ) • (1 : H →L[ℂ] H) + (Real.sqrt 2 : ℂ) • 1))
        (max (qNumericalRadius (q : ℂ) ((2 : ℂ) • (1 : H →L[ℂ] H)))
          (qNumericalRadius (q : ℂ) ((2 : ℂ) • (1 : H →L[ℂ] H) - (Real.sqrt 2 : ℂ) • 1))) =
      (2 + Real.sqrt 2) * q := by
  have hqn : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
  have hq1 : ‖(q : ℂ)‖ ≤ 1 := hqn.symm ▸ hq.2
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hplus : (2 : ℂ) • (1 : H →L[ℂ] H) + (Real.sqrt 2 : ℂ) • 1 =
      ((2 + Real.sqrt 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by push_cast; module
  have hminus : (2 : ℂ) • (1 : H →L[ℂ] H) - (Real.sqrt 2 : ℂ) • 1 =
      ((2 - Real.sqrt 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by push_cast; module
  have hw1 : qNumericalRadius (q : ℂ) ((2 : ℂ) • (1 : H →L[ℂ] H) + (Real.sqrt 2 : ℂ) • 1) =
      (2 + Real.sqrt 2) * q := by
    rw [hplus, qNumericalRadius_smul_one hH hq1, hqn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hw2 : qNumericalRadius (q : ℂ) ((2 : ℂ) • (1 : H →L[ℂ] H)) = 2 * q := by
    rw [qNumericalRadius_smul_one hH hq1, hqn]; norm_num
  have hw3 : qNumericalRadius (q : ℂ) ((2 : ℂ) • (1 : H →L[ℂ] H) - (Real.sqrt 2 : ℂ) • 1) =
      (2 - Real.sqrt 2) * q := by
    rw [hminus, qNumericalRadius_smul_one hH hq1, hqn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hle1 : (2 - Real.sqrt 2) * q ≤ 2 * q := by nlinarith [hq.1]
  have hle2 : 2 * q ≤ (2 + Real.sqrt 2) * q := by nlinarith [hq.1]
  rw [hw1, hw2, hw3, max_eq_left hle1, max_eq_left hle2]

/-- **Example 3.3** (`\label{Ex_0}`): explicit lower bound `(2 + √2) q` and upper bound
`(2 + √2)(q + 2√(1 - q²))` for `symTridiagOp 3 (2 • 1) 1` when `q ∈ (0, 1]` and
`1 < Module.rank ℂ H`. -/
theorem example_3_3_bounds [CompleteSpace H] (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) :
    (2 + Real.sqrt 2) * q ≤
        qNumericalRadius (q : ℂ) (symTridiagOp 3 ((2 : ℂ) • (1 : H →L[ℂ] H)) 1) ∧
      qNumericalRadius (q : ℂ) (symTridiagOp 3 ((2 : ℂ) • (1 : H →L[ℂ] H)) 1) ≤
        (2 + Real.sqrt 2) * (q + 2 * Real.sqrt (1 - q ^ 2)) := by
  have h := qNumericalRadius_symTridiagOp_three_bounds hH hq ((2 : ℂ) • (1 : H →L[ℂ] H)) 1
  rw [example_3_3_max_eq hH ⟨hq.1.le, hq.2⟩] at h
  have hupper : ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) * ((2 + Real.sqrt 2) * q) =
      (2 + Real.sqrt 2) * (q + 2 * Real.sqrt (1 - q ^ 2)) := by field_simp [hq.1.ne']
  rwa [hupper] at h

end Remark3_2AndExample3_3

/-! ### Section 3.4: Special Cases of Theorem 3.1 (Remarks 3.4 & 3.5) and Erratum #2a -/

section Remarks3_4And3_5

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Remark 3.4(i)** (`\label{Rem_tridiag}`): special case `T = 0` of Theorem 3.1. -/
theorem qNumericalRadius_symTridiagOp_zero_left_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (S : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        (2 * |Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))|) *
          qNumericalRadius (q : ℂ) S) ≤
      qNumericalRadius (q : ℂ) (symTridiagOp n 0 S) ∧
    qNumericalRadius (q : ℂ) (symTridiagOp n 0 S) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          (2 * |Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))|) *
            qNumericalRadius (q : ℂ) S) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_symTridiagOp_bounds hn hH hq (0 : H →L[ℂ] H) S
  have hterm : ∀ k : Fin n,
      qNumericalRadius (q : ℂ)
          ((0 : H →L[ℂ] H) +
            ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • S) =
        (2 * |Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))|) *
          qNumericalRadius (q : ℂ) S := by
    intro k
    rw [zero_add, qNumericalRadius_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num)]
  simp only [hterm] at h
  exact h

/-- **Remark 3.4(ii)** (`\label{Rem_tridiag}`, repaired): when `S = 0`, `symTridiagOp n T 0` is
diagonal with constant entry `T`, so its bounds are governed by `w_q(T)` (rather than `w_q(S)`). -/
theorem qNumericalRadius_symTridiagOp_zero_right_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T : H →L[ℂ] H) :
    qNumericalRadius (q : ℂ) T ≤ qNumericalRadius (q : ℂ) (symTridiagOp n T 0) ∧
      qNumericalRadius (q : ℂ) (symTridiagOp n T 0) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) * qNumericalRadius (q : ℂ) T := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_symTridiagOp_bounds hn hH hq T (0 : H →L[ℂ] H)
  simp only [smul_zero, add_zero, Finset.sup'_const] at h
  exact h

/-- **Erratum #2a counterexample** to Remark 3.4(ii) (`\label{Rem_tridiag}`, lines 372–375):
for `n = 2`, `H = EuclideanSpace ℂ (Fin 2)`, `T = 1`, `S = 0`, and `q = 1 / 2`, we have
`w_{1/2}(symTridiagOp 2 1 0) = 1 / 2`, whereas the printed upper bound
`((q + 2√(1 - q²)) / q) * w_q(S)` evaluates to `0`. -/
theorem erratum_remark_3_4_ii_counterexample :
    let H := EuclideanSpace ℂ (Fin 2)
    qNumericalRadius ((1 / 2 : ℝ) : ℂ) (symTridiagOp 2 (1 : H →L[ℂ] H) 0) = 1 / 2 ∧
      (((1 / 2 : ℝ) + 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ)) *
          qNumericalRadius ((1 / 2 : ℝ) : ℂ) (0 : H →L[ℂ] H) = 0 ∧
      ¬ (qNumericalRadius ((1 / 2 : ℝ) : ℂ) (symTridiagOp 2 (1 : H →L[ℂ] H) 0) ≤
          (((1 / 2 : ℝ) + 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ)) *
            qNumericalRadius ((1 / 2 : ℝ) : ℂ) (0 : H →L[ℂ] H)) := by
  intro H
  have hH : 1 < Module.rank ℂ H := one_lt_rank_euclideanSpace_of_two_le le_rfl
  have hq : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hbounds := qNumericalRadius_symTridiagOp_zero_right_bounds (by decide : 1 ≤ 2) hH hq
    (1 : H →L[ℂ] H)
  have hone : qNumericalRadius ((1 / 2 : ℝ) : ℂ) (1 : H →L[ℂ] H) = 1 / 2 :=
    qNumericalRadius_ofReal_one_op hH ⟨by norm_num, by norm_num⟩
  have hle : qNumericalRadius ((1 / 2 : ℝ) : ℂ) (symTridiagOp 2 (1 : H →L[ℂ] H) 0) ≤ 1 / 2 := by
    have hop : symTridiagOp 2 (1 : H →L[ℂ] H) 0 = 1 := by
      ext x i
      simp only [symTridiagOp_def, tridiagOp_def, opMatrix_apply, Fin.sum_univ_two,
        one_apply_eq_self]
      fin_cases i <;> simp
    rw [hop, qNumericalRadius_le_iff (by norm_num)]
    intro x y _ _ hxy
    rw [one_apply_eq_self, hxy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hge : 1 / 2 ≤ qNumericalRadius ((1 / 2 : ℝ) : ℂ) (symTridiagOp 2 (1 : H →L[ℂ] H) 0) := by
    have h1 := hbounds.1
    rw [hone] at h1
    exact h1
  have heq : qNumericalRadius ((1 / 2 : ℝ) : ℂ) (symTridiagOp 2 (1 : H →L[ℂ] H) 0) = 1 / 2 :=
    le_antisymm hle hge
  refine ⟨heq, by simp, ?_⟩
  rw [heq]
  norm_num

/-- **Remark 3.4(iii)** (`\label{Rem_tridiag}`): special case `T = S` of Theorem 3.1. -/
theorem qNumericalRadius_symTridiagOp_self_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        |1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))| *
          qNumericalRadius (q : ℂ) T) ≤
      qNumericalRadius (q : ℂ) (symTridiagOp n T T) ∧
    qNumericalRadius (q : ℂ) (symTridiagOp n T T) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          |1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))| *
            qNumericalRadius (q : ℂ) T) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_symTridiagOp_bounds hn hH hq T T
  have hterm : ∀ k : Fin n,
      qNumericalRadius (q : ℂ)
          (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • T) =
        |1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))| *
          qNumericalRadius (q : ℂ) T := by
    intro k
    have hsum : T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • T =
        ((1 + 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • T := by
      push_cast; module
    rw [hsum, qNumericalRadius_smul, Complex.norm_real, Real.norm_eq_abs]
  simp only [hterm] at h
  exact h

/-- **Remark 3.4(iv)** (`\label{Rem_tridiag}`): special case `S = Complex.I • T` of Theorem 3.1. -/
theorem qNumericalRadius_symTridiagOp_I_smul_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T : H →L[ℂ] H) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        qNumericalRadius (q : ℂ)
          ((1 + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) *
            Complex.I) • T)) ≤
      qNumericalRadius (q : ℂ) (symTridiagOp n T (Complex.I • T)) ∧
    qNumericalRadius (q : ℂ) (symTridiagOp n T (Complex.I • T)) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          qNumericalRadius (q : ℂ)
            ((1 + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) *
              Complex.I) • T)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := qNumericalRadius_symTridiagOp_bounds hn hH hq T (Complex.I • T)
  have hterm : ∀ k : Fin n,
      T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) • (Complex.I • T) =
        (1 + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ) *
          Complex.I) • T := by
    intro k; rw [smul_smul, add_smul, one_smul]
  simp only [hterm] at h
  exact h

private lemma two_mul_cos_fin2_zero :
    2 * Real.cos (((0 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) = 1 := by
  rw [show ((0 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  ring

private lemma two_mul_cos_fin2_one :
    2 * Real.cos (((1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) = -1 := by
  rw [show ((1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sup'_fin2_symTridiag {α : Type*} [LinearOrder α] (f : (H →L[ℂ] H) → α)
    (T S : H →L[ℂ] H) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
        f (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℝ) : ℂ) • S)) =
      max (f (T + S)) (f (T - S)) := by
  have h0 :
      T + ((2 * Real.cos ((((0 : Fin 2).1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℝ) : ℂ) • S =
        T + S := by
    simp only [Fin.val_zero, Nat.cast_zero, two_mul_cos_fin2_zero, Complex.ofReal_one, one_smul]
  have h1 :
      T + ((2 * Real.cos ((((1 : Fin 2).1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℝ) : ℂ) • S =
        T - S := by
    simp only [Fin.val_one, Nat.cast_one, two_mul_cos_fin2_one, Complex.ofReal_neg,
      Complex.ofReal_one, neg_smul, one_smul, ← sub_eq_add_neg]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    fin_cases k
    · change f
          (T + ((2 * Real.cos ((((0 : Fin 2).1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℝ) : ℂ) • S) ≤ _
      rw [h0]; exact le_max_left _ _
    · change f
          (T + ((2 * Real.cos ((((1 : Fin 2).1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℝ) : ℂ) • S) ≤ _
      rw [h1]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · have hle0 := Finset.le_sup' (fun k : Fin 2 ↦
        f (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℝ) : ℂ) • S))
        (Finset.mem_univ (0 : Fin 2))
      simpa only [h0] using hle0
    · have hle1 := Finset.le_sup' (fun k : Fin 2 ↦
        f (T + ((2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (2 + 1 : ℝ)) : ℝ) : ℂ) • S))
        (Finset.mem_univ (1 : Fin 2))
      simpa only [h1] using hle1

/-- **Remark 3.5(i)** (`\label{Rem3.4}`, citing Stanković et al.): `n = 2` specialization of
Theorem 3.1 for `ContinuousLinearMap.blockOp T S S T`. -/
theorem qNumericalRadius_blockOp_symm_bounds [CompleteSpace H] (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    max (qNumericalRadius (q : ℂ) (T + S)) (qNumericalRadius (q : ℂ) (T - S)) ≤
      qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T S S T) ∧
    qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T S S T) ≤
      ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
        max (qNumericalRadius (q : ℂ) (T + S)) (qNumericalRadius (q : ℂ) (T - S)) := by
  have h := qNumericalRadius_symTridiagOp_bounds (by decide : 1 ≤ 2) hH hq T S
  simp only [Nat.cast_ofNat] at h
  rw [← piLpFinTwoEquiv_conj_symTridiagOp T S,
    qNumericalRadius_linearIsometryEquiv_conj (q : ℂ) (piLpFinTwoEquiv H) (symTridiagOp 2 T S),
    ← sup'_fin2_symTridiag (qNumericalRadius (q : ℂ)) T S]
  exact h

/-- Particular case `T = 0` of Remarks 3.4(i) and 3.5(i) for `blockOp 0 S S 0`. -/
theorem qNumericalRadius_blockOp_offDiag_symm_bounds [CompleteSpace H] (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (S : H →L[ℂ] H) :
    qNumericalRadius (q : ℂ) S ≤
        qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp 0 S S 0) ∧
      qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp 0 S S 0) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) * qNumericalRadius (q : ℂ) S := by
  have h := qNumericalRadius_blockOp_symm_bounds hH hq (0 : H →L[ℂ] H) S
  simp only [zero_add, zero_sub, qNumericalRadius_neg, max_self] at h
  exact h

/-- **Remark 3.5(ii)** (`\label{Rem3.4}`, citing Hirzallah et al.): classical numerical radius
equality `w(blockOp T S S T) = max (w(T + S)) (w(T - S))`. -/
theorem numericalRadius_blockOp_symm_eq [CompleteSpace H] (T S : H →L[ℂ] H) :
    (ContinuousLinearMap.blockOp T S S T).numericalRadius =
      max (T + S).numericalRadius (T - S).numericalRadius := by
  have h := numericalRadius_symTridiagOp_eq_sup' (by decide : 1 ≤ 2) T S
  simp only [Nat.cast_ofNat] at h
  rw [← piLpFinTwoEquiv_conj_symTridiagOp T S, ← qNumericalRadius_one,
    qNumericalRadius_linearIsometryEquiv_conj 1 (piLpFinTwoEquiv H) (symTridiagOp 2 T S),
    qNumericalRadius_one, ← sup'_fin2_symTridiag ContinuousLinearMap.numericalRadius T S]
  exact h

end Remarks3_4And3_5

end Papers.arxiv_2501_06995
