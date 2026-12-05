module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natig Atakishiyev, "On the eigenvectors of
   the 5D discrete Fourier transform number operator in Newtonian basis", arXiv:2501.00148 (v1),
   https://arxiv.org/abs/2501.00148v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations for the 5D Discrete Fourier Transform and Reflection Symmetry (`arXiv:2501.00148v1`)

This module defines the primitive fifth root of unity $q = \exp(2\pi i / 5)$, the trigonometric
parameters $s_n = 2\sin(2\pi n / 5)$ and $c_n = 2\cos(2\pi n / 5)$, the general-$N$ and
five-dimensional discrete Fourier transform matrices $\Phi_N$ and $\Phi_5$, the discrete
trigonometric orthonormal basis $\epsilon_n = \Phi_N e_n$ of $\mathbb{C}^N$, the basic circulant
matrix $C_5$, the backward identity matrix $J_5$, and the discrete reflection matrix
$P_d = C_5^{\intercal} J_5$.

## Main declarations

* `Papers.arxiv_2501_00148.q5`: the primitive $5$-th root of unity $q = \exp(2\pi i / 5)$.
* `Papers.arxiv_2501_00148.s`, `Papers.arxiv_2501_00148.c`: the trigonometric quantities
  $s_n = 2\sin(2\pi n / 5)$ and $c_n = 2\cos(2\pi n / 5)$.
* `Papers.arxiv_2501_00148.dftMatrix`, `Papers.arxiv_2501_00148.discreteTrigVec`,
  `Papers.arxiv_2501_00148.discreteTrigOrthonormalBasis`: the $N \times N$ unitary DFT matrix
  $\Phi_N$ and discrete trigonometric `OrthonormalBasis` $\epsilon_n$ on
  `EuclideanSpace ℂ (Fin N)`.
* `Papers.arxiv_2501_00148.Φ₅`, `Papers.arxiv_2501_00148.C₅`, `Papers.arxiv_2501_00148.J₅`,
  `Papers.arxiv_2501_00148.Pd`: the $5 \times 5$ DFT, circulant shift (`Matrix.circulant`),
  backward identity (`Fin.rev` permutation matrix), and discrete reflection matrices.

## Source correspondence

* Section 1: `q5`, `Φ₅`, `Φ₅_mem_unitaryGroup`, `Φ₅_pow_four`,
  `Φ₅_eigenvalue_mem`, `Φ₅_mul_conjTranspose`, `Φ₅_transpose`.
* Section 1: `C₅`, `C₅_def`, `C₅_apply`, `J₅`, `J₅_def`, `J₅_apply`, `Pd`,
  `Pd_eq_J₅_mul_C₅`, `commute_Φ₅_Pd`.
* Section 2: `s`, `c`, `dftMatrix`, `discreteTrigVec`,
  `discreteTrigVec_orthonormal`, `discreteTrigOrthonormalBasis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

open Complex Matrix
open scoped Matrix

/-- The primitive $5$-th root of unity $q = \exp(2\pi i / 5)$. -/
noncomputable def q5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

lemma q5_def : q5 = Complex.exp (2 * Real.pi * Complex.I / 5) := rfl

/-- $q = \exp(2\pi i / 5)$ is a primitive $5$-th root of unity. -/
theorem isPrimitiveRoot_q5 : IsPrimitiveRoot q5 5 := by
  rw [q5_def]
  convert Complex.isPrimitiveRoot_exp 5 (by decide : 5 ≠ 0) using 2

/-- Fifth-power identity $q^5 = 1$. -/
@[simp]
theorem q5_pow_five : q5 ^ 5 = 1 :=
  isPrimitiveRoot_q5.pow_eq_one

/-- Minimal cyclotomic relation $1 + q + q^2 + q^3 + q^4 = 0$. -/
theorem one_add_q5_cyclotomic : 1 + q5 + q5 ^ 2 + q5 ^ 3 + q5 ^ 4 = 0 := by
  have h1 : q5 ^ 5 - 1 = 0 := sub_eq_zero.mpr q5_pow_five
  have hne : q5 - 1 ≠ 0 := sub_ne_zero.mpr (isPrimitiveRoot_q5.ne_one (by decide))
  have hfac : q5 ^ 5 - 1 = (q5 - 1) * (1 + q5 + q5 ^ 2 + q5 ^ 3 + q5 ^ 4) := by ring
  rw [hfac, mul_eq_zero] at h1
  exact h1.resolve_left hne

/-- Complex conjugation $q^* = q^4$. -/
@[simp]
theorem star_q5 : star q5 = q5 ^ 4 := by
  rw [q5_def, RCLike.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / 5) =
      -(2 * Real.pi * Complex.I / 5) := by
    simp only [div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hconj, Complex.exp_neg]
  have h5 : Complex.exp (2 * Real.pi * Complex.I / 5) ^ 5 = 1 := q5_pow_five
  have hne : Complex.exp (2 * Real.pi * Complex.I / 5) ≠ 0 := Complex.exp_ne_zero _
  calc
    (Complex.exp (2 * Real.pi * Complex.I / 5))⁻¹
        = (Complex.exp (2 * Real.pi * Complex.I / 5))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I / 5) ^ 5 := by rw [h5, mul_one]
    _ = Complex.exp (2 * Real.pi * Complex.I / 5) ^ 4 := by field_simp [hne]

/-- The sine parameter $s_n = 2 \sin(2\pi n / 5)$ for $n \in \mathbb{N}$. -/
noncomputable def s (n : ℕ) : ℝ :=
  2 * Real.sin (2 * Real.pi * n / 5)

lemma s_def (n : ℕ) : s n = 2 * Real.sin (2 * Real.pi * n / 5) := rfl

/-- The cosine parameter $c_n = 2 \cos(2\pi n / 5)$ for $n \in \mathbb{N}$. -/
noncomputable def c (n : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi * n / 5)

lemma c_def (n : ℕ) : c n = 2 * Real.cos (2 * Real.pi * n / 5) := rfl

/-- Evaluation $s_0 = 0$. -/
@[simp]
theorem s_zero : s 0 = 0 := by
  simp [s_def]

/-- Evaluation $c_0 = 2$. -/
@[simp]
theorem c_zero : c 0 = 2 := by
  simp [c_def]

/-- Reflection identity $s_3 = -s_2$. -/
theorem s_three_eq_neg_s_two : s 3 = -s 2 := by
  simp only [s_def, Nat.cast_ofNat]
  have h : 2 * Real.pi * 3 / 5 = 2 * Real.pi - 2 * Real.pi * 2 / 5 := by ring
  rw [h, Real.sin_two_pi_sub]
  ring

/-- Reflection identity $s_4 = -s_1$. -/
theorem s_four_eq_neg_s_one : s 4 = -s 1 := by
  simp only [s_def, Nat.cast_ofNat, Nat.cast_one]
  have h : 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi * 1 / 5 := by ring
  rw [h, Real.sin_two_pi_sub]
  ring

/-- Reflection identity $c_3 = c_2$. -/
theorem c_three_eq_c_two : c 3 = c 2 := by
  simp only [c_def, Nat.cast_ofNat]
  have h : 2 * Real.pi * 3 / 5 = 2 * Real.pi - 2 * Real.pi * 2 / 5 := by ring
  rw [h, Real.cos_two_pi_sub]

/-- Reflection identity $c_4 = c_1$. -/
theorem c_four_eq_c_one : c 4 = c 1 := by
  simp only [c_def, Nat.cast_ofNat, Nat.cast_one]
  have h : 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi * 1 / 5 := by ring
  rw [h, Real.cos_two_pi_sub]

private lemma q5_pow_eq_cos_add_sin (n : ℕ) :
    q5 ^ n = Real.cos (2 * Real.pi * n / 5) + Real.sin (2 * Real.pi * n / 5) * Complex.I := by
  rw [q5_def, ← Complex.exp_nat_mul]
  have h : (n : ℂ) * (2 * Real.pi * Complex.I / 5) =
      ((2 * Real.pi * n / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Cyclotomic representation $c_1 = q + q^4$. -/
theorem ofReal_c_one : (c 1 : ℂ) = q5 + q5 ^ 4 := by
  have h1 := q5_pow_eq_cos_add_sin 1
  simp only [pow_one] at h1
  have h4 := q5_pow_eq_cos_add_sin 4
  have hs4 : Real.sin (2 * Real.pi * (4 : ℕ) / 5) = -Real.sin (2 * Real.pi * (1 : ℕ) / 5) := by
    have := s_four_eq_neg_s_one
    simp only [s_def] at this
    linarith
  have hc4 : Real.cos (2 * Real.pi * (4 : ℕ) / 5) = Real.cos (2 * Real.pi * (1 : ℕ) / 5) := by
    have := c_four_eq_c_one
    simp only [c_def] at this
    linarith
  rw [c_def, h4, h1, hs4, hc4]
  push_cast
  ring

/-- Cyclotomic representation $c_2 = q^2 + q^3$. -/
theorem ofReal_c_two : (c 2 : ℂ) = q5 ^ 2 + q5 ^ 3 := by
  have h2 := q5_pow_eq_cos_add_sin 2
  have h3 := q5_pow_eq_cos_add_sin 3
  have hs3 : Real.sin (2 * Real.pi * (3 : ℕ) / 5) = -Real.sin (2 * Real.pi * (2 : ℕ) / 5) := by
    have := s_three_eq_neg_s_two
    simp only [s_def] at this
    linarith
  have hc3 : Real.cos (2 * Real.pi * (3 : ℕ) / 5) = Real.cos (2 * Real.pi * (2 : ℕ) / 5) := by
    have := c_three_eq_c_two
    simp only [c_def] at this
    linarith
  rw [c_def, h2, h3, hs3, hc3]
  push_cast
  ring

/-- Cyclotomic representation $s_1 = i(q^4 - q)$. -/
theorem ofReal_s_one : (s 1 : ℂ) = Complex.I * (q5 ^ 4 - q5) := by
  have h1 := q5_pow_eq_cos_add_sin 1
  simp only [pow_one] at h1
  have h4 := q5_pow_eq_cos_add_sin 4
  have hs4 : Real.sin (2 * Real.pi * (4 : ℕ) / 5) = -Real.sin (2 * Real.pi * (1 : ℕ) / 5) := by
    have := s_four_eq_neg_s_one
    simp only [s_def] at this
    linarith
  have hc4 : Real.cos (2 * Real.pi * (4 : ℕ) / 5) = Real.cos (2 * Real.pi * (1 : ℕ) / 5) := by
    have := c_four_eq_c_one
    simp only [c_def] at this
    linarith
  rw [s_def, h4, h1, hs4, hc4]
  simp only [Nat.cast_one]
  push_cast
  linear_combination 2 * Complex.sin (2 * ↑Real.pi * 1 / 5) * Complex.I_sq

/-- Cyclotomic representation $s_2 = i(q^3 - q^2)$. -/
theorem ofReal_s_two : (s 2 : ℂ) = Complex.I * (q5 ^ 3 - q5 ^ 2) := by
  have h2 := q5_pow_eq_cos_add_sin 2
  have h3 := q5_pow_eq_cos_add_sin 3
  have hs3 : Real.sin (2 * Real.pi * (3 : ℕ) / 5) = -Real.sin (2 * Real.pi * (2 : ℕ) / 5) := by
    have := s_three_eq_neg_s_two
    simp only [s_def] at this
    linarith
  have hc3 : Real.cos (2 * Real.pi * (3 : ℕ) / 5) = Real.cos (2 * Real.pi * (2 : ℕ) / 5) := by
    have := c_three_eq_c_two
    simp only [c_def] at this
    linarith
  rw [s_def, h2, h3, hs3, hc3]
  simp only [Nat.cast_ofNat]
  push_cast
  linear_combination 2 * Complex.sin (2 * ↑Real.pi * 2 / 5) * Complex.I_sq

/-- Strict positivity $0 < s_1 = 2\sin(2\pi / 5)$. -/
theorem s_one_pos : 0 < s 1 := by
  rw [s_def]
  have h1 : 0 < 2 * Real.pi * (1 : ℕ) / 5 := by positivity
  have h2 : 2 * Real.pi * (1 : ℕ) / 5 < Real.pi := by push_cast; linarith [Real.pi_pos]
  exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)

/-- Strict positivity $0 < s_2 = 2\sin(4\pi / 5)$. -/
theorem s_two_pos : 0 < s 2 := by
  rw [s_def]
  have h1 : 0 < 2 * Real.pi * (2 : ℕ) / 5 := by positivity
  have h2 : 2 * Real.pi * (2 : ℕ) / 5 < Real.pi := by push_cast; linarith [Real.pi_pos]
  exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)

/-- Strict positivity $0 < c_1 = 2\cos(2\pi / 5)$. -/
theorem c_one_pos : 0 < c 1 := by
  rw [c_def]
  have h1 : -(Real.pi / 2) < 2 * Real.pi * (1 : ℕ) / 5 := by push_cast; linarith [Real.pi_pos]
  have h2 : 2 * Real.pi * (1 : ℕ) / 5 < Real.pi / 2 := by push_cast; linarith [Real.pi_pos]
  exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)

/-- Strict negativity $c_2 = 2\cos(4\pi / 5) < 0$. -/
theorem c_two_neg : c 2 < 0 := by
  rw [c_def]
  have h1 : Real.pi / 2 < 2 * Real.pi * (2 : ℕ) / 5 := by push_cast; linarith [Real.pi_pos]
  have h2 : 2 * Real.pi * (2 : ℕ) / 5 < 3 * Real.pi / 2 := by push_cast; linarith [Real.pi_pos]
  have h1' : -(Real.pi / 2) < Real.pi - 2 * Real.pi * (2 : ℕ) / 5 := by linarith
  have h2' : Real.pi - 2 * Real.pi * (2 : ℕ) / 5 < Real.pi / 2 := by linarith
  have hcos : Real.cos (Real.pi - 2 * Real.pi * (2 : ℕ) / 5) =
      -Real.cos (2 * Real.pi * (2 : ℕ) / 5) := Real.cos_pi_sub _
  linarith [Real.cos_pos_of_mem_Ioo ⟨h1', h2'⟩]

/-- Golden-ratio sum identity $c_1 + c_2 = -1$. -/
theorem c_one_add_c_two : c 1 + c 2 = -1 := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_c_one, ofReal_c_two]
  linear_combination one_add_q5_cyclotomic

/-- Golden-ratio product identity $c_1 c_2 = -1$. -/
theorem c_one_mul_c_two : c 1 * c 2 = -1 := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_c_one, ofReal_c_two]
  have h5 : q5 ^ 5 - 1 = 0 := sub_eq_zero.mpr q5_pow_five
  linear_combination (q5 + q5 ^ 2) * h5 + one_add_q5_cyclotomic

/-- Squared sine identity $s_1^2 = 2 - c_2$. -/
theorem s_one_sq : s 1 ^ 2 = 2 - c 2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_s_one, ofReal_c_two]
  have h5 : q5 ^ 5 - 1 = 0 := sub_eq_zero.mpr q5_pow_five
  linear_combination (q5 ^ 4 - q5) ^ 2 * Complex.I_sq + (-q5 ^ 3 + 2) * h5

/-- Squared sine identity $s_2^2 = 2 - c_1$. -/
theorem s_two_sq : s 2 ^ 2 = 2 - c 1 := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_s_two, ofReal_c_one]
  have h5 : q5 ^ 5 - 1 = 0 := sub_eq_zero.mpr q5_pow_five
  linear_combination (q5 ^ 3 - q5 ^ 2) ^ 2 * Complex.I_sq + (-q5 + 2) * h5

/-- Product identity $s_1 s_2 = \sqrt{5}$. -/
theorem s_one_mul_s_two : s 1 * s 2 = Real.sqrt 5 := by
  have hsq : (s 1 * s 2) ^ 2 = 5 := by
    calc
      (s 1 * s 2) ^ 2 = s 1 ^ 2 * s 2 ^ 2 := by ring
      _ = (2 - c 2) * (2 - c 1) := by rw [s_one_sq, s_two_sq]
      _ = 4 - 2 * (c 1 + c 2) + c 1 * c 2 := by ring
      _ = 5 := by rw [c_one_add_c_two, c_one_mul_c_two]; norm_num
  have hpos : 0 ≤ s 1 * s 2 := mul_nonneg s_one_pos.le s_two_pos.le
  rw [← Real.sqrt_sq hpos, hsq]

/-- Lower bound $1 < s_2$. -/
theorem one_lt_s_two : 1 < s 2 := by
  have hc1 : c 1 < 1 := by
    have hmul := c_one_mul_c_two
    have hadd := c_one_add_c_two
    have hc1pos := c_one_pos
    nlinarith
  have hsq : 1 < s 2 ^ 2 := by linarith [s_two_sq]
  nlinarith [s_two_pos]

/-- The $N \times N$ discrete Fourier transform matrix $(\Phi_N)_{kl} = N^{-1/2} q_N^{kl}$
for $q_N = \exp(2\pi i / N)$. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k l ↦
    ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I / N) ^ (k.val * l.val)

lemma dftMatrix_apply (N : ℕ) (k l : Fin N) :
    dftMatrix N k l =
      ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I / N) ^ (k.val * l.val) :=
  rfl

/-- Discrete trigonometric basis vector $\epsilon_n = \Phi_N e_n$. -/
noncomputable def discreteTrigVec (N : ℕ) (n : Fin N) : Fin N → ℂ :=
  (dftMatrix N).mulVec (Pi.single n 1)

lemma discreteTrigVec_apply (N : ℕ) (n k : Fin N) :
    discreteTrigVec N n k =
      ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I / N) ^ (k.val * n.val) := by
  simp [discreteTrigVec, mulVec, dftMatrix_apply, dotProduct, Pi.single_apply]

/-- Orthonormality $(\epsilon_m, \epsilon_n) = \delta_{m,n}$ of the discrete trigonometric basis in
$\mathbb{C}^N$. -/
theorem discreteTrigVec_orthonormal (N : ℕ) [NeZero N] (m n : Fin N) :
    star (discreteTrigVec N m) ⬝ᵥ discreteTrigVec N n = if m = n then 1 else 0 := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζprim : IsPrimitiveRoot ζ N :=
    Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hζstar : starRingEnd ℂ ζ = ζ⁻¹ := by
    dsimp [ζ]
    rw [← Complex.exp_conj]
    have hc : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / N) =
        -(2 * Real.pi * Complex.I / N) := by
      simp only [div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, map_ofNat]
      ring
    rw [hc, Complex.exp_neg]
  have hterm : ∀ k : Fin N,
      star (discreteTrigVec N m k) * discreteTrigVec N n k =
        ((N : ℂ)⁻¹) * (ζ⁻¹ ^ m.val * ζ ^ n.val) ^ k.val := by
    intro k
    rw [discreteTrigVec_apply, discreteTrigVec_apply]
    simp only [star_mul, star_inv₀, RCLike.star_def, Complex.conj_ofReal, star_pow]
    change (starRingEnd ℂ ζ) ^ (k.val * m.val) * ((Real.sqrt N : ℂ)⁻¹) *
        (((Real.sqrt N : ℂ)⁻¹) * ζ ^ (k.val * n.val)) = _
    rw [hζstar]
    have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hNpos.le
    calc
      (ζ⁻¹) ^ (k.val * m.val) * ((Real.sqrt N : ℂ)⁻¹) *
          (((Real.sqrt N : ℂ)⁻¹) * ζ ^ (k.val * n.val))
          = (((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ))⁻¹) *
              ((ζ⁻¹ ^ m.val) ^ k.val * (ζ ^ n.val) ^ k.val) := by
            rw [mul_inv, pow_mul', pow_mul']
            ring
      _ = ((N : ℂ)⁻¹) * (ζ⁻¹ ^ m.val * ζ ^ n.val) ^ k.val := by
            rw [hsq, mul_pow]
  simp only [dotProduct, Pi.star_apply, hterm, ← Finset.mul_sum]
  split_ifs with hmn
  · subst hmn
    have hone : ζ⁻¹ ^ m.val * ζ ^ m.val = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (hζprim.ne_zero (NeZero.ne N)), one_pow]
    rw [hone]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  · set r : ℂ := ζ⁻¹ ^ m.val * ζ ^ n.val
    have hrN : r ^ N = 1 := by
      dsimp [r]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m.val N, mul_comm n.val N, pow_mul, pow_mul,
        inv_pow, hζprim.pow_eq_one]
      simp only [inv_one, one_pow, one_mul]
    have hrne : r ≠ 1 := by
      intro hr1
      have hζne : ζ ≠ 0 := hζprim.ne_zero (NeZero.ne N)
      have heq : ζ ^ n.val = ζ ^ m.val := by
        calc
          ζ ^ n.val = ζ ^ m.val * (ζ⁻¹ ^ m.val * ζ ^ n.val) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζne, one_pow, one_mul]
          _ = ζ ^ m.val * r := rfl
          _ = ζ ^ m.val := by rw [hr1, mul_one]
      rcases lt_trichotomy m.val n.val with hlt | heq' | hgt
      · have hdvd : ζ ^ (n.val - m.val) = 1 := by
          have hpow : ζ ^ m.val * ζ ^ (n.val - m.val) = ζ ^ m.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le, heq, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ hζne) hpow
        exact hζprim.pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt hlt).ne'
          (lt_of_le_of_lt (Nat.sub_le _ _) n.isLt) hdvd
      · exact hmn (Fin.ext heq')
      · have hdvd : ζ ^ (m.val - n.val) = 1 := by
          have hpow : ζ ^ n.val * ζ ^ (m.val - n.val) = ζ ^ n.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hgt.le, heq, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ hζne) hpow
        exact hζprim.pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt hgt).ne'
          (lt_of_le_of_lt (Nat.sub_le _ _) m.isLt) hdvd
    have hsum : ∑ k : Fin N, r ^ k.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hgeom : (r - 1) * ∑ i ∈ Finset.range N, r ^ i = r ^ N - 1 := by
        rw [mul_comm]
        exact geom_sum_mul r N
      rw [hrN, sub_self, mul_eq_zero] at hgeom
      exact hgeom.resolve_left (sub_ne_zero.mpr hrne)
    rw [hsum, mul_zero]

/-- `Orthonormal ℂ` property of the discrete trigonometric family in `EuclideanSpace ℂ (Fin N)`. -/
theorem orthonormal_discreteTrigVec (N : ℕ) [NeZero N] :
    Orthonormal ℂ (fun n : Fin N ↦ WithLp.toLp 2 (discreteTrigVec N n)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  exact discreteTrigVec_orthonormal N m n

/-- Bundled `OrthonormalBasis` of `EuclideanSpace ℂ (Fin N)` formed by the discrete trigonometric
vectors $\epsilon_n = \Phi_N e_n$. -/
noncomputable def discreteTrigOrthonormalBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  (basisOfLinearIndependentOfCardEqFinrank (orthonormal_discreteTrigVec N).linearIndependent
    (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin N) ℂ).toBasis).symm
  ).toOrthonormalBasis (by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact orthonormal_discreteTrigVec N)

/-- Evaluation of `discreteTrigOrthonormalBasis` on basis index $n$. -/
@[simp]
theorem discreteTrigOrthonormalBasis_apply (N : ℕ) [NeZero N] (n : Fin N) :
    discreteTrigOrthonormalBasis N n = WithLp.toLp 2 (discreteTrigVec N n) := by
  simp [discreteTrigOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The $5 \times 5$ discrete Fourier transform matrix $\Phi_5$. -/
noncomputable def Φ₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  dftMatrix 5

lemma Φ₅_def : Φ₅ = dftMatrix 5 := rfl

lemma Φ₅_apply (k l : Fin 5) : Φ₅ k l = ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ (k.val * l.val) :=
  rfl

/-- The $5 \times 5$ basic circulant permutation matrix $(C_5)_{kl} = \delta_{k, l-1}$, defined via
`Matrix.circulant`. -/
def C₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.circulant ![0, 0, 0, 0, 1]

lemma C₅_def : C₅ = Matrix.circulant ![0, 0, 0, 0, 1] := rfl

lemma C₅_apply (k l : Fin 5) : C₅ k l = if (k.val + 1) % 5 = l.val then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [C₅_def, Matrix.circulant_apply]

/-- The $5 \times 5$ backward identity permutation matrix $(J_5)_{kl} = \delta_{k+l, 4}$, defined
as the permutation matrix of `Fin.rev`. -/
def J₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  (1 : Matrix (Fin 5) (Fin 5) ℂ).submatrix Fin.rev id

lemma J₅_def : J₅ = (1 : Matrix (Fin 5) (Fin 5) ℂ).submatrix Fin.rev id := rfl

lemma J₅_apply (k l : Fin 5) : J₅ k l = if k.val + l.val = 4 then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [J₅_def, Matrix.submatrix_apply, Matrix.one_apply, Fin.rev]

/-- The $5 \times 5$ discrete reflection matrix $P_d := C_5^{\intercal} J_5$. -/
def Pd : Matrix (Fin 5) (Fin 5) ℂ :=
  C₅ᵀ * J₅

lemma Pd_def : Pd = C₅ᵀ * J₅ := rfl

/-- $P_d = C_5^{\intercal} J_5 = J_5 C_5$. -/
theorem Pd_eq_J₅_mul_C₅ : Pd = J₅ * C₅ := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Pd_def, Matrix.mul_apply, Fin.sum_univ_five, C₅_apply, J₅_apply]

/-- $P_d^2 = I_5$. -/
theorem Pd_sq : Pd * Pd = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Pd_def, Matrix.mul_apply, Fin.sum_univ_five, C₅_apply, J₅_apply]

/-- $\Phi_5$ is symmetric: $\Phi_5^{\intercal} = \Phi_5$. -/
theorem Φ₅_transpose : Φ₅ᵀ = Φ₅ := by
  ext k l
  simp [Φ₅_apply, mul_comm]

/-- $\Phi_5$ is unitary: $\Phi_5 \Phi_5^{\dagger} = I_5$. -/
theorem Φ₅_mul_conjTranspose : Φ₅ * Φ₅ᴴ = 1 := by
  ext k l
  have horth := discreteTrigVec_orthonormal 5 l k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Φ₅_apply, Matrix.one_apply]
  convert horth using 1
  · simp only [dotProduct, Pi.star_apply, discreteTrigVec_apply, q5_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm m.val l.val, mul_comm m.val k.val, mul_comm]
    norm_num
  · by_cases hkl : k = l <;> simp [hkl, eq_comm]

/-- $\Phi_5^{\dagger} \Phi_5 = I_5$. -/
theorem Φ₅_conjTranspose_mul : Φ₅ᴴ * Φ₅ = 1 := by
  ext k l
  have h := congrFun (congrFun Φ₅_mul_conjTranspose l) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
  convert h using 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : Φ₅ j l = Φ₅ l j := by simp [Φ₅_apply, mul_comm]
    have h2 : Φ₅ j k = Φ₅ k j := by simp [Φ₅_apply, mul_comm]
    rw [h1, h2, mul_comm]
  · by_cases hkl : k = l <;> simp [hkl, eq_comm]

/-- $\Phi_5$ belongs to the $5 \times 5$ unitary group. -/
theorem Φ₅_mem_unitaryGroup : Φ₅ ∈ Matrix.unitaryGroup (Fin 5) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr Φ₅_conjTranspose_mul

/-- Periodic power reduction $q^n = q^{n \bmod 5}$ for $n \ge 5$. -/
theorem q5_pow_of_five_le (n : ℕ) (h : 5 ≤ n) : q5 ^ n = q5 ^ (n % 5) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, q5_pow_five, one_mul, Nat.add_mod_left]
  conv_lhs => rw [← Nat.div_add_mod m 5]
  rw [pow_add, pow_mul, q5_pow_five, one_pow, one_mul]

/-- $\Phi_5^2 = P_d$. -/
theorem Φ₅_sq_eq_Pd : Φ₅ * Φ₅ = Pd := by
  have hsqrt : ((Real.sqrt 5 : ℂ)⁻¹) ^ 2 = (5 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 5)
  ext k l
  fin_cases k <;> fin_cases l <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_five, Φ₅_apply, Pd_def, Matrix.transpose_apply,
      C₅_apply, J₅_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two];
     norm_num;
     ring_nf;
     simp (discharger := decide) only [hsqrt, q5_pow_of_five_le];
     norm_num;
     first | done | linear_combination (1 / 5 : ℂ) * one_add_q5_cyclotomic)

/-- $\Phi_5^4 = I_5$. -/
theorem Φ₅_pow_four : Φ₅ ^ 4 = 1 := by
  calc
    Φ₅ ^ 4 = (Φ₅ * Φ₅) * (Φ₅ * Φ₅) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = Pd * Pd := by rw [Φ₅_sq_eq_Pd]
    _ = 1 := Pd_sq

/-- Because $\Phi_5^4 = I_5$, every eigenvalue of $\Phi_5$ belongs to $\{1, -1, i, -i\}$. -/
theorem Φ₅_eigenvalue_mem {f : Fin 5 → ℂ} {μ : ℂ} (hf : f ≠ 0) (hΦ : Φ₅.mulVec f = μ • f) :
    μ = 1 ∨ μ = -1 ∨ μ = Complex.I ∨ μ = -Complex.I := by
  have hpow : ∀ n : ℕ, (Φ₅ ^ n).mulVec f = (μ ^ n) • f := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hΦ, smul_smul, ← pow_succ]
  have h4 := hpow 4
  rw [Φ₅_pow_four, Matrix.one_mulVec] at h4
  obtain ⟨k, hk⟩ : ∃ k : Fin 5, f k ≠ 0 := Function.ne_iff.mp hf
  have hk4 := congrFun h4 k
  simp only [Pi.smul_apply, smul_eq_mul] at hk4
  have hμ4 : μ ^ 4 = 1 :=
    mul_right_cancel₀ hk (by linear_combination -hk4)
  have hfac : (μ - 1) * (μ + 1) * (μ - Complex.I) * (μ + Complex.I) = 0 := by
    linear_combination hμ4 - Complex.I_sq * (μ ^ 2 - 1)
  rcases mul_eq_zero.mp hfac with h123 | h4'
  · rcases mul_eq_zero.mp h123 with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact Or.inl (sub_eq_zero.mp h1')
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2'))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3')))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4')))

/-- $\Phi_5$ commutes with $P_d$: $[\Phi_5, P_d] = \Phi_5 P_d - P_d \Phi_5 = 0$. -/
theorem commute_Φ₅_Pd : Φ₅ * Pd - Pd * Φ₅ = 0 := by
  rw [← Φ₅_sq_eq_Pd, mul_assoc, sub_self]

end Papers.arxiv_2501_00148
