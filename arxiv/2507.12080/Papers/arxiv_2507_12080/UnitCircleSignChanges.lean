/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrityunjoy Charan, Jaban Meher, and Siddhi
   Pathak, "Variant of Ramanujan polynomials and a conjecture of Maji & Sarkar",
   arXiv:2507.12080 (v1), https://arxiv.org/abs/2507.12080. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12080.TrigApproximation

/-!
# Trigonometric Identities and Unit-Circle Sign Changes of Monic Even Counterparts

This module formalizes the parity-split trigonometric representations of `f_{k,\ell}` (including
exact algebraic values at `\pi / 2` and `3\pi / 2`) and the lower bound of at least `2k - 2`
distinct zeros of `M_{k,\ell}` on the unit circle for `k \ge 3` and `\ell \ge 1` (Theorem 4.1).

## Main declarations

* `Papers.arxiv_2507_12080.sin_mul_circleApproxF_of_odd`,
  `Papers.arxiv_2507_12080.circleApproxF_of_odd_of_sin_ne_zero`,
  `Papers.arxiv_2507_12080.cos_mul_circleApproxF_of_even_odd`,
  `Papers.arxiv_2507_12080.circleApproxF_of_even_odd_of_cos_ne_zero`,
  `Papers.arxiv_2507_12080.cos_mul_circleApproxF_of_even_even`,
  `Papers.arxiv_2507_12080.circleApproxF_of_even_even_of_cos_ne_zero`: trigonometric identities
  for `f_{k,\ell}` in Cases (i)–(iii) for all `k \ge 2` and `\ell \in \mathbb{N}`.
* `Papers.arxiv_2507_12080.circleApproxF_pi_div_two_of_even_odd`,
  `Papers.arxiv_2507_12080.circleApproxF_three_pi_div_two_of_even_odd`,
  `Papers.arxiv_2507_12080.circleApproxF_pi_div_two_of_even_even`,
  `Papers.arxiv_2507_12080.circleApproxF_three_pi_div_two_of_even_even`: exact finite-sum
  evaluations of `f_{k,\ell}` at `\pi / 2` and `3\pi / 2` when `\ell` is even and `k \ge 2`.
* `Papers.arxiv_2507_12080.exists_finset_unitCircle_roots_monicEvenCounterpart`: existence of at
  least `2k - 2` distinct roots of `M_{k,\ell}` on the unit circle for `k \ge 3` and
  `\ell \ge 1`.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex` (`arXiv:2507.12080v1`):
  * Theorem `\label{aux-thm-complex-zeros}` (lines 876–1057):
    `Papers.arxiv_2507_12080.sin_mul_circleApproxF_of_odd`,
    `Papers.arxiv_2507_12080.circleApproxF_of_odd_of_sin_ne_zero`,
    `Papers.arxiv_2507_12080.cos_mul_circleApproxF_of_even_odd`,
    `Papers.arxiv_2507_12080.circleApproxF_of_even_odd_of_cos_ne_zero`,
    `Papers.arxiv_2507_12080.cos_mul_circleApproxF_of_even_even`,
    `Papers.arxiv_2507_12080.circleApproxF_of_even_even_of_cos_ne_zero`,
    `Papers.arxiv_2507_12080.circleApproxF_pi_div_two_of_even_odd`,
    `Papers.arxiv_2507_12080.circleApproxF_three_pi_div_two_of_even_odd`,
    `Papers.arxiv_2507_12080.circleApproxF_pi_div_two_of_even_even`,
    `Papers.arxiv_2507_12080.circleApproxF_three_pi_div_two_of_even_even`,
    `Papers.arxiv_2507_12080.exists_finset_unitCircle_roots_monicEvenCounterpart`

## Source proof notes

* In the proof of Theorem `\label{aux-thm-complex-zeros}` Case (iii) (`arXiv:2507.12080v1`,
  compiled line 1052), the evaluation at `\theta_{(3k/2)-1} = 3\pi/2` writes
  `2^\ell \cdot 3(k - 1)` instead of the exact algebraic value `2^\ell (k - 1)` inside the
  positive bracket. Neither the sign `(-1)^{3k/2 - 1}` nor the lower bound
  `> 2(2q_1)^\ell - 2^\ell - 2` is affected.
* In the prose of Theorem `\label{aux-thm-complex-zeros}` (lines 880, 993, 1023, 1054), the paper
  says `F_{k,\ell}` changes sign at least `2k - 1` times in `[0, 2\pi]`; the node-grid argument
  yields `2k - 2` sign changes in Cases (i)–(ii) and `2k - 3` interior sign changes plus the
  explicit root at `\theta = 0` (`z = 1`) in Case (iii), giving at least `2k - 2` unit-circle
  zeros as claimed in the theorem statement.
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Polynomial Finset
open scoped BigOperators

section TrigIdentitiesAndZeros

private lemma monicEvenCounterpart_eq_sum_qCoeff (k ℓ : ℕ) :
    monicEvenCounterpart k ℓ =
      X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
        C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Finset.Icc 1 k,
            C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * qCoeff k j ^ ℓ) * X ^ (2 * j) := by
  simpa only [← qCoeff_def] using monicEvenCounterpart_eq_sum_zeta k ℓ


private lemma aeval_ofReal (p : ℝ[X]) (x : ℝ) :
    aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  rw [aeval_def, ← Complex.coe_algebraMap, eval₂_hom]

private lemma eval_one_monicEvenCounterpart_lt_zero_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓ_odd : Odd ℓ) :
    (monicEvenCounterpart k ℓ).eval 1 < 0 := by
  rw [monicEvenCounterpart_eq_sum_qCoeff]
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_mul, eval_finsetSum, one_pow]
  have hsign : (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) = 1 :=
    ((hℓ_odd.add_one).mul_right _).neg_one_pow
  have hsum_gt : 1 < ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * qCoeff k j ^ ℓ := by
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        1 < (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * qCoeff k j ^ ℓ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [((hℓ_odd.add_one).mul_right _).neg_one_pow, one_mul]
      exact one_lt_pow₀ (one_lt_qCoeff hk hj.1 hj.2) (by omega)
    have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
    have hsum := Finset.single_le_sum (f := fun j ↦ (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) *
      qCoeff k j ^ ℓ) (fun j hj ↦ by linarith [hterm j hj]) h1_mem
    linarith [hterm 1 h1_mem]
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
  rw [hsign]; simp only [mul_one]; nlinarith

private lemma eval_one_monicEvenCounterpart_eq_zero_of_even {k ℓ : ℕ} (hk : Even k) (hℓ : Even ℓ) :
    (monicEvenCounterpart k ℓ).eval 1 = 0 := by
  have h := pow_mul_eval_inv_monicEvenCounterpart (k := k) (ℓ := ℓ) (x := (1 : ℝ)) one_ne_zero
  have hodd : Odd ((ℓ + 1) * (k + 1)) := (hℓ.add_one).mul (hk.add_one)
  rw [one_pow, one_mul, inv_one, hodd.neg_one_pow, neg_one_mul] at h
  linarith

private lemma circleEvalF_zero_eq_eval_one {k ℓ : ℕ} (hke : ¬ (Even k ∧ Even ℓ)) :
    circleEvalF k ℓ 0 = (monicEvenCounterpart k ℓ).eval 1 := by
  rw [circleEvalF_def, ite_eq_right hke, Complex.ofReal_zero, mul_zero, mul_zero,
    Complex.exp_zero, one_mul, one_mul, ← Complex.ofReal_one, aeval_ofReal,
    Complex.ofReal_re]

private lemma circleEvalF_pi_eq_eval_one_of_odd {k ℓ : ℕ} (hℓ_odd : Odd ℓ) :
    circleEvalF k ℓ Real.pi = (-1 : ℝ) ^ (k + 1) * (monicEvenCounterpart k ℓ).eval 1 := by
  have hke : ¬ (Even k ∧ Even ℓ) := fun h ↦ (Nat.not_odd_iff_even.mpr h.2) hℓ_odd
  rw [circleEvalF_def, ite_eq_right hke]
  have hexp1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hexp2 : Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) =
      (-1 : ℂ) ^ (k + 1) := by
    rw [show -Complex.I * ((k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) =
        ((k + 1 : ℕ) : ℂ) * (-(Real.pi * Complex.I)) by ring,
      Complex.exp_nat_mul, Complex.exp_neg_pi_mul_I]
  rw [hexp1, hexp2, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
    aeval_ofReal (monicEvenCounterpart k ℓ) (-1), eval_neg_monicEvenCounterpart, one_mul]
  norm_cast

private lemma circleEvalF_zero_eq_zero_of_even {k ℓ : ℕ} (hk : Even k) (hℓ : Even ℓ) :
    circleEvalF k ℓ 0 = 0 := by
  rw [circleEvalF_eq_zero_iff]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by push_cast; rfl, aeval_ofReal,
    eval_one_monicEvenCounterpart_eq_zero_of_even hk hℓ, Complex.ofReal_zero]

private lemma exp_I_mul_add_exp_neg_I_mul (x : ℝ) :
    Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x) = (2 * Real.cos x : ℝ) := by
  rw [mul_comm Complex.I,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_I_mul_sub_exp_neg_I_mul (x : ℝ) :
    Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x) = 2 * Complex.I * Real.sin x := by
  rw [mul_comm Complex.I,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_I_nat_add (n : ℕ) (θ : ℝ) :
    Complex.exp (Complex.I * (n : ℂ) * θ) + Complex.exp (-Complex.I * (n : ℂ) * θ) =
      (2 * Real.cos ((n : ℝ) * θ) : ℝ) := by
  simpa [mul_assoc, Complex.ofReal_mul, Complex.ofReal_natCast] using
    exp_I_mul_add_exp_neg_I_mul ((n : ℝ) * θ)

private lemma exp_I_nat_sub (n : ℕ) (θ : ℝ) :
    Complex.exp (Complex.I * (n : ℂ) * θ) - Complex.exp (-Complex.I * (n : ℂ) * θ) =
      2 * Complex.I * Real.sin ((n : ℝ) * θ) := by
  simpa [mul_assoc, Complex.ofReal_mul, Complex.ofReal_natCast] using
    exp_I_mul_sub_exp_neg_I_mul ((n : ℝ) * θ)

private lemma sin_mul_sum_exp_Ico {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    (Real.sin θ : ℂ) *
        ∑ j ∈ Finset.Ico 2 k,
          Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
      (Real.sin ((k - 2 : ℕ) * θ) : ℂ) := by
  refine mul_left_cancel₀ (by simp [Complex.I_ne_zero] : (2 : ℂ) * Complex.I ≠ 0) ?_
  let g : ℕ → ℂ := fun m ↦
    Complex.exp (Complex.I * (((2 * (m : ℤ) + 2 - (k : ℤ)) : ℤ) : ℂ) * θ)
  have hterm : ∀ m : ℕ,
      (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) *
          Complex.exp (Complex.I * (((2 * ((2 + m : ℕ) : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
        g (m + 1) - g m := fun m ↦ by
    dsimp only [g]; rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  calc (2 * Complex.I) * ((Real.sin θ : ℂ) * ∑ j ∈ Finset.Ico 2 k,
          Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ))
      = (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) *
          ∑ m ∈ Finset.range (k - 2),
            Complex.exp (Complex.I * (((2 * ((2 + m : ℕ) : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) := by
          rw [← mul_assoc, ← exp_I_mul_sub_exp_neg_I_mul θ, Finset.sum_Ico_eq_sum_range]
    _ = ∑ m ∈ Finset.range (k - 2), (g (m + 1) - g m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = g (k - 2) - g 0 := Finset.sum_range_sub g (k - 2)
    _ = Complex.exp (Complex.I * ((k - 2 : ℕ) : ℂ) * θ) -
          Complex.exp (-Complex.I * ((k - 2 : ℕ) : ℂ) * θ) := by
          dsimp only [g]
          rw [show (2 * ((k - 2 : ℕ) : ℤ) + 2 - (k : ℤ) : ℤ) = ((k - 2 : ℕ) : ℤ) by omega,
            show (2 * ((0 : ℕ) : ℤ) + 2 - (k : ℤ) : ℤ) = -((k - 2 : ℕ) : ℤ) by omega]
          push_cast; ring_nf
    _ = 2 * Complex.I * (Real.sin (((k - 2 : ℕ) : ℝ) * θ) : ℂ) := exp_I_nat_sub (k - 2) θ

private lemma cos_mul_sum_neg_one_pow_exp_Ico {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    (Real.cos θ : ℂ) *
        ∑ j ∈ Finset.Ico 2 k,
          (-1 : ℂ) ^ j * Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
      (1 / 2 : ℂ) *
        ((-1 : ℂ) ^ (k - 1) * Complex.exp (Complex.I * ((k - 2 : ℕ) : ℂ) * θ) +
          Complex.exp (-Complex.I * ((k - 2 : ℕ) : ℂ) * θ)) := by
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
  have hcos : (2 : ℂ) * (Real.cos θ : ℂ) =
      Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using (exp_I_mul_add_exp_neg_I_mul θ).symm
  let h : ℕ → ℂ := fun m ↦
    (-1 : ℂ) ^ (m + 1) * Complex.exp (Complex.I * (((2 * (m : ℤ) + 2 - (k : ℤ)) : ℤ) : ℂ) * θ)
  have hterm : ∀ m : ℕ,
      (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) *
          ((-1 : ℂ) ^ (2 + m) *
            Complex.exp (Complex.I * (((2 * ((2 + m : ℕ) : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ)) =
        h (m + 1) - h m := fun m ↦ by
    dsimp only [h]
    have hpow : (-1 : ℂ) ^ (2 + m) = (-1 : ℂ) ^ (m + 1 + 1) := by
      rw [show 2 + m = m + 1 + 1 by omega]
    have hexpA :
        Complex.exp (Complex.I * θ) *
            Complex.exp (Complex.I * (((2 * ((2 + m : ℕ) : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
          Complex.exp (Complex.I * (((2 * ((m + 1 : ℕ) : ℤ) + 2 - (k : ℤ)) : ℤ) : ℂ) * θ) := by
      rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hexpB :
        Complex.exp (-Complex.I * θ) *
            Complex.exp (Complex.I * (((2 * ((2 + m : ℕ) : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
          Complex.exp (Complex.I * (((2 * (m : ℤ) + 2 - (k : ℤ)) : ℤ) : ℂ) * θ) := by
      rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hpow, add_mul, mul_left_comm _ ((-1 : ℂ) ^ (m + 1 + 1)),
      mul_left_comm (Complex.exp (-Complex.I * θ)) ((-1 : ℂ) ^ (m + 1 + 1)),
      hexpA, hexpB, pow_succ (-1 : ℂ) (m + 1)]; ring
  calc (2 : ℂ) * ((Real.cos θ : ℂ) * ∑ j ∈ Finset.Ico 2 k,
          (-1 : ℂ) ^ j * Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ))
      = (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) *
          ∑ m ∈ Finset.range (k - 2), (-1 : ℂ) ^ (2 + m) *
            Complex.exp (Complex.I * (((2 * ((2 + m : ℕ) : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) := by
          rw [← mul_assoc, hcos, Finset.sum_Ico_eq_sum_range]
    _ = ∑ m ∈ Finset.range (k - 2), (h (m + 1) - h m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = h (k - 2) - h 0 := Finset.sum_range_sub h (k - 2)
    _ = (-1 : ℂ) ^ (k - 1) * Complex.exp (Complex.I * ((k - 2 : ℕ) : ℂ) * θ) +
          Complex.exp (-Complex.I * ((k - 2 : ℕ) : ℂ) * θ) := by
          dsimp only [h]
          rw [show (2 * ((k - 2 : ℕ) : ℤ) + 2 - (k : ℤ) : ℤ) = ((k - 2 : ℕ) : ℤ) by omega,
            show (2 * ((0 : ℕ) : ℤ) + 2 - (k : ℤ) : ℤ) = -((k - 2 : ℕ) : ℤ) by omega,
            show k - 2 + 1 = k - 1 by omega, zero_add, pow_one]
          push_cast; ring_nf
    _ = 2 * ((1 / 2 : ℂ) * ((-1 : ℂ) ^ (k - 1) *
          Complex.exp (Complex.I * ((k - 2 : ℕ) : ℂ) * θ) +
          Complex.exp (-Complex.I * ((k - 2 : ℕ) : ℂ) * θ))) := by ring

private lemma ofReal_circleApproxF_eq_sum {k ℓ : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    (circleApproxF k ℓ θ : ℂ) =
      (if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) * (
        (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * θ) +
          (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) -
        ((2 * qCoeff k 1) ^ ℓ : ℂ) *
          (Complex.exp (Complex.I * ((k - 1 : ℕ) : ℂ) * θ) +
            (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * Complex.exp (-Complex.I * ((k - 1 : ℕ) : ℂ) * θ)) -
        (2 : ℂ) ^ ℓ * ∑ j ∈ Finset.Ico 2 k,
          (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ)) := by
  rw [ofReal_circleApproxF, trigApproxPoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_sum, aeval_X, aeval_C,
    Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [mul_assoc]
  congr 1
  set e : ℂ := Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ)
  set z : ℂ := Complex.exp (Complex.I * θ)
  have hpow : ∀ m : ℕ, e * z ^ (2 * m) =
      Complex.exp (Complex.I * (((2 * (m : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) := fun m ↦ by
    dsimp only [e, z]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; push_cast; ring
  have h2k2 : e * z ^ (2 * k + 2) = Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * θ) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, hpow]; congr 2; push_cast; ring
  have h2k : e * z ^ (2 * k) = Complex.exp (Complex.I * ((k - 1 : ℕ) : ℂ) * θ) := by
    rw [hpow, show (2 * (k : ℤ) - (k + 1 : ℤ) : ℤ) = ((k - 1 : ℕ) : ℤ) by omega]; push_cast; rfl
  have h2 : e * z ^ 2 = Complex.exp (-Complex.I * ((k - 1 : ℕ) : ℂ) * θ) := by
    rw [show (2 : ℕ) = 2 * 1 by ring, hpow,
      show (2 * ((1 : ℕ) : ℤ) - (k + 1 : ℤ) : ℤ) = -((k - 1 : ℕ) : ℤ) by omega]
    push_cast; ring_nf
  have hsum :
      e * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z ^ (2 * j) =
      ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) *
        Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm, hpow]
  rw [mul_sub e, mul_sub e, mul_left_comm e ((2 : ℂ) ^ ℓ), hsum, mul_add e,
    mul_left_comm e ((2 * (qCoeff k 1 : ℂ)) ^ ℓ), mul_add e, h2k2, h2k, mul_left_comm e, h2]
  ring

private lemma cancel_trig_div_add {s x a b c d : ℝ} (hs : s ≠ 0)
    (h : s * x = s * a - b * (c * s + d)) : x = a - b * (c + d / s) := by
  apply mul_left_cancel₀ hs
  rw [h, mul_sub s a, mul_left_comm s b, mul_add s, mul_div_cancel₀ _ hs]; ring

private lemma cancel_trig_div_sub {s x a b c d : ℝ} (hs : s ≠ 0)
    (h : s * x = s * a - b * (c * s - d)) : x = a - b * (c - d / s) := by
  apply mul_left_cancel₀ hs
  rw [h, mul_sub s a, mul_left_comm s b, mul_sub s, mul_div_cancel₀ _ hs]; ring

/-- Trigonometric identity for `circleApproxF` when `\ell` is odd (Case (i)), in division-free
product form valid for all `\theta \in \mathbb{R}` and `2 \le k`. -/
theorem sin_mul_circleApproxF_of_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_odd : Odd ℓ) (θ : ℝ) :
    Real.sin θ * circleApproxF k ℓ θ =
      Real.sin θ * Real.cos ((k - 1 : ℕ) * θ) *
          (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ) -
        Real.sin ((k - 1 : ℕ) * θ) *
          (2 * Real.sin (2 * θ) * Real.sin θ + (2 : ℝ) ^ ℓ * Real.cos θ) := by
  have hke : ¬ (Even k ∧ Even ℓ) := fun h ↦ (Nat.not_odd_iff_even.mpr h.2) hℓ_odd
  have hcomplex :
      ((Real.sin θ * circleApproxF k ℓ θ : ℝ) : ℂ) =
        ((Real.sin θ * (2 * Real.cos ((k + 1 : ℕ) * θ) -
            2 * (2 * qCoeff k 1) ^ ℓ * Real.cos ((k - 1 : ℕ) * θ)) -
          (2 : ℝ) ^ ℓ * Real.sin ((k - 2 : ℕ) * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ofReal_circleApproxF_eq_sum (by omega) θ, ite_eq_right hke, one_mul]
    have hsign : ∀ m : ℕ, (-1 : ℂ) ^ ((ℓ + 1) * m) = 1 := fun m ↦
      ((hℓ_odd.add_one).mul_right m).neg_one_pow
    simp_rw [hsign, one_mul]
    rw [exp_I_nat_add (k + 1) θ, exp_I_nat_add (k - 1) θ]
    have hmul := sin_mul_sum_exp_Ico hk θ
    calc (Real.sin θ : ℂ) *
          ((2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℝ) -
            ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) * (2 * Real.cos (((k - 1 : ℕ) : ℝ) * θ) : ℝ) -
            (2 : ℂ) ^ ℓ * ∑ j ∈ Finset.Ico 2 k,
              Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ))
        = (Real.sin θ : ℂ) *
            ((2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℝ) -
              ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) * (2 * Real.cos (((k - 1 : ℕ) : ℝ) * θ) : ℝ)) -
          (2 : ℂ) ^ ℓ * ((Real.sin θ : ℂ) * ∑ j ∈ Finset.Ico 2 k,
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ)) := by ring
      _ = _ := by rw [hmul]; push_cast; ring
  have hreal := Complex.ofReal_injective hcomplex
  have hcos_add : Real.cos ((k + 1 : ℕ) * θ) =
      Real.cos ((k - 1 : ℕ) * θ) * Real.cos (2 * θ) -
        Real.sin ((k - 1 : ℕ) * θ) * Real.sin (2 * θ) := by
    rw [show ((k + 1 : ℕ) : ℝ) * θ = ((k - 1 : ℕ) : ℝ) * θ + 2 * θ by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.cos_add]
  have hsin_sub : Real.sin ((k - 2 : ℕ) * θ) =
      Real.sin ((k - 1 : ℕ) * θ) * Real.cos θ - Real.cos ((k - 1 : ℕ) * θ) * Real.sin θ := by
    rw [show ((k - 2 : ℕ) : ℝ) * θ = ((k - 1 : ℕ) : ℝ) * θ - θ by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring, Real.sin_sub]
  rw [hreal, hcos_add, hsin_sub]; ring

/-- Trigonometric identity for `circleApproxF` when `\ell` is odd (Case (i)) away from
`\sin \theta = 0` for `2 \le k`. -/
theorem circleApproxF_of_odd_of_sin_ne_zero {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_odd : Odd ℓ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    circleApproxF k ℓ θ =
      Real.cos ((k - 1 : ℕ) * θ) *
          (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ) -
        Real.sin ((k - 1 : ℕ) * θ) * (2 * Real.sin (2 * θ) + (2 : ℝ) ^ ℓ * Real.cot θ) := by
  have h := sin_mul_circleApproxF_of_odd (k := k) (ℓ := ℓ) hk hℓ_odd θ
  rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc]
  exact cancel_trig_div_add hsin (by simpa only [mul_assoc] using h)

/-- Trigonometric identity for `circleApproxF` when `\ell` is even and `k` is odd (Case (ii)),
in division-free product form valid for all `\theta \in \mathbb{R}` and `2 \le k`. -/
theorem cos_mul_circleApproxF_of_even_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_odd : Odd k) (θ : ℝ) :
    Real.cos θ * circleApproxF k ℓ θ =
      Real.cos θ * Real.cos ((k - 1 : ℕ) * θ) *
          (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ) -
        Real.sin ((k - 1 : ℕ) * θ) *
          (2 * Real.sin (2 * θ) * Real.cos θ - (2 : ℝ) ^ ℓ * Real.sin θ) := by
  have hke : ¬ (Even k ∧ Even ℓ) := fun h ↦ (Nat.not_odd_iff_even.mpr h.1) hk_odd
  have hcomplex :
      ((Real.cos θ * circleApproxF k ℓ θ : ℝ) : ℂ) =
        ((Real.cos θ * (2 * Real.cos ((k + 1 : ℕ) * θ) -
            2 * (2 * qCoeff k 1) ^ ℓ * Real.cos ((k - 1 : ℕ) * θ)) +
          (2 : ℝ) ^ ℓ * Real.cos ((k - 2 : ℕ) * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ofReal_circleApproxF_eq_sum (by omega) θ, ite_eq_right hke, one_mul]
    have hsign_top : (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) = 1 :=
      ((hk_odd.add_one).mul_left _).neg_one_pow
    have hsign_j : ∀ j : ℕ, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) = -((-1 : ℂ) ^ j) := fun j ↦ by
      rw [pow_mul, (hℓ_even.add_one).neg_one_pow, pow_add, hk_odd.neg_one_pow]; ring
    rw [hsign_top, one_mul, one_mul, exp_I_nat_add (k + 1) θ, exp_I_nat_add (k - 1) θ]
    have hsum_eq :
        ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
          -∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsign_j j]; ring
    rw [hsum_eq]
    have hmul := cos_mul_sum_neg_one_pow_exp_Ico hk θ
    have hk1_even : Even (k - 1) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m, by omega⟩
    rw [hk1_even.neg_one_pow, one_mul, exp_I_nat_add (k - 2) θ] at hmul
    have hmul' :
        (Real.cos θ : ℂ) * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
          (Real.cos (((k - 2 : ℕ) : ℝ) * θ) : ℂ) := by
      rw [hmul]; push_cast; ring
    calc (Real.cos θ : ℂ) *
          ((2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℝ) -
            ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) * (2 * Real.cos (((k - 1 : ℕ) : ℝ) * θ) : ℝ) -
            (2 : ℂ) ^ ℓ * (-∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
              Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ)))
        = (Real.cos θ : ℂ) *
            ((2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℝ) -
              ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) * (2 * Real.cos (((k - 1 : ℕ) : ℝ) * θ) : ℝ)) +
          (2 : ℂ) ^ ℓ * ((Real.cos θ : ℂ) * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ)) := by ring
      _ = _ := by rw [hmul']; push_cast; ring
  have hreal := Complex.ofReal_injective hcomplex
  have hcos_add : Real.cos ((k + 1 : ℕ) * θ) =
      Real.cos ((k - 1 : ℕ) * θ) * Real.cos (2 * θ) -
        Real.sin ((k - 1 : ℕ) * θ) * Real.sin (2 * θ) := by
    rw [show ((k + 1 : ℕ) : ℝ) * θ = ((k - 1 : ℕ) : ℝ) * θ + 2 * θ by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.cos_add]
  have hcos_sub : Real.cos ((k - 2 : ℕ) * θ) =
      Real.cos ((k - 1 : ℕ) * θ) * Real.cos θ + Real.sin ((k - 1 : ℕ) * θ) * Real.sin θ := by
    rw [show ((k - 2 : ℕ) : ℝ) * θ = ((k - 1 : ℕ) : ℝ) * θ - θ by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring, Real.cos_sub]
  rw [hreal, hcos_add, hcos_sub]; ring

/-- Trigonometric identity for `circleApproxF` when `\ell` is even and `k` is odd (Case (ii))
away from `\cos \theta = 0` for `2 \le k`. -/
theorem circleApproxF_of_even_odd_of_cos_ne_zero {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_odd : Odd k) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    circleApproxF k ℓ θ =
      Real.cos ((k - 1 : ℕ) * θ) *
          (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ) -
        Real.sin ((k - 1 : ℕ) * θ) * (2 * Real.sin (2 * θ) - (2 : ℝ) ^ ℓ * Real.tan θ) := by
  have h := cos_mul_circleApproxF_of_even_odd (k := k) (ℓ := ℓ) hk hℓ_even hk_odd θ
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc]
  exact cancel_trig_div_sub hcos (by simpa only [mul_assoc] using h)

/-- Trigonometric identity for `circleApproxF` when `k` and `\ell` are both even (Case (iii)),
in division-free product form valid for all `\theta \in \mathbb{R}` and `2 \le k`. -/
theorem cos_mul_circleApproxF_of_even_even {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_even : Even k) (θ : ℝ) :
    Real.cos θ * circleApproxF k ℓ θ =
      Real.cos θ * Real.sin ((k - 1 : ℕ) * θ) *
          (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ) +
        Real.cos ((k - 1 : ℕ) * θ) *
          (2 * Real.sin (2 * θ) * Real.cos θ - (2 : ℝ) ^ ℓ * Real.sin θ) := by
  have hke : Even k ∧ Even ℓ := ⟨hk_even, hℓ_even⟩
  have hcomplex :
      ((Real.cos θ * circleApproxF k ℓ θ : ℝ) : ℂ) =
        ((Real.cos θ * (2 * Real.sin ((k + 1 : ℕ) * θ) -
            2 * (2 * qCoeff k 1) ^ ℓ * Real.sin ((k - 1 : ℕ) * θ)) +
          (2 : ℝ) ^ ℓ * Real.sin ((k - 2 : ℕ) * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ofReal_circleApproxF_eq_sum (by omega) θ, ite_eq_left hke]
    have hsign_top : (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) = -1 :=
      ((hℓ_even.add_one).mul (hk_even.add_one)).neg_one_pow
    have hsign_j : ∀ j : ℕ, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) = (-1 : ℂ) ^ j := fun j ↦ by
      rw [pow_mul, (hℓ_even.add_one).neg_one_pow, pow_add, hk_even.neg_one_pow, one_mul]
    rw [hsign_top, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      exp_I_nat_sub (k + 1) θ, exp_I_nat_sub (k - 1) θ]
    have hsum_eq :
        ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
          ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hsign_j j]
    rw [hsum_eq]
    have hmul := cos_mul_sum_neg_one_pow_exp_Ico hk θ
    have hk1_odd : Odd (k - 1) := by obtain ⟨m, rfl⟩ := hk_even; exact ⟨m - 1, by omega⟩
    rw [hk1_odd.neg_one_pow, neg_one_mul] at hmul
    have hmul' :
        (Real.cos θ : ℂ) * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
            Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ) =
          -Complex.I * (Real.sin (((k - 2 : ℕ) : ℝ) * θ) : ℂ) := by
      rw [hmul]
      have hsub := exp_I_nat_sub (k - 2) θ
      have hneg : -(Complex.exp (Complex.I * ((k - 2 : ℕ) : ℂ) * θ) -
            Complex.exp (-Complex.I * ((k - 2 : ℕ) : ℂ) * θ)) =
          -Complex.exp (Complex.I * ((k - 2 : ℕ) : ℂ) * θ) +
            Complex.exp (-Complex.I * ((k - 2 : ℕ) : ℂ) * θ) := by ring
      rw [← hneg, hsub]; ring
    calc (Real.cos θ : ℂ) * (-Complex.I *
          (2 * Complex.I * (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) -
            ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) *
              (2 * Complex.I * (Real.sin (((k - 1 : ℕ) : ℝ) * θ) : ℂ)) -
            (2 : ℂ) ^ ℓ * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
              Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ)))
        = (Real.cos θ : ℂ) *
            ((2 * (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) -
              ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) *
                (2 * (Real.sin (((k - 1 : ℕ) : ℝ) * θ) : ℂ)))) +
          (2 : ℂ) ^ ℓ * (Complex.I * ((Real.cos θ : ℂ) *
            ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ j *
              Complex.exp (Complex.I * (((2 * (j : ℤ) - (k + 1 : ℤ)) : ℤ) : ℂ) * θ))) := by
          have hI : -Complex.I * (2 * Complex.I) = 2 := by
            rw [neg_mul, mul_comm 2, ← mul_assoc, Complex.I_mul_I]; ring
          rw [mul_sub (-Complex.I), mul_sub (-Complex.I),
            show -Complex.I * (2 * Complex.I * (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ)) =
              (-Complex.I * (2 * Complex.I)) * (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) by ring,
            show -Complex.I * (((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) *
                (2 * Complex.I * (Real.sin (((k - 1 : ℕ) : ℝ) * θ) : ℂ))) =
              (-Complex.I * (2 * Complex.I)) * (((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) *
                (Real.sin (((k - 1 : ℕ) : ℝ) * θ) : ℂ)) by ring, hI]
          ring
      _ = _ := by
          rw [hmul', ← mul_assoc Complex.I,
            show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_mul]
          push_cast; ring
  have hreal := Complex.ofReal_injective hcomplex
  have hsin_add : Real.sin ((k + 1 : ℕ) * θ) =
      Real.sin ((k - 1 : ℕ) * θ) * Real.cos (2 * θ) +
        Real.cos ((k - 1 : ℕ) * θ) * Real.sin (2 * θ) := by
    rw [show ((k + 1 : ℕ) : ℝ) * θ = ((k - 1 : ℕ) : ℝ) * θ + 2 * θ by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.sin_add]
  have hsin_sub : Real.sin ((k - 2 : ℕ) * θ) =
      Real.sin ((k - 1 : ℕ) * θ) * Real.cos θ - Real.cos ((k - 1 : ℕ) * θ) * Real.sin θ := by
    rw [show ((k - 2 : ℕ) : ℝ) * θ = ((k - 1 : ℕ) : ℝ) * θ - θ by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring, Real.sin_sub]
  rw [hreal, hsin_add, hsin_sub]; ring

/-- Trigonometric identity for `circleApproxF` when `k` and `\ell` are both even (Case (iii))
away from `\cos \theta = 0` for `2 \le k`. -/
theorem circleApproxF_of_even_even_of_cos_ne_zero {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_even : Even k) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    circleApproxF k ℓ θ =
      Real.sin ((k - 1 : ℕ) * θ) *
          (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ) +
        Real.cos ((k - 1 : ℕ) * θ) * (2 * Real.sin (2 * θ) - (2 : ℝ) ^ ℓ * Real.tan θ) := by
  have h := cos_mul_circleApproxF_of_even_even (k := k) (ℓ := ℓ) hk hℓ_even hk_even θ
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc]
  have h' : Real.cos θ * circleApproxF k ℓ θ =
      Real.cos θ * (Real.sin ((k - 1 : ℕ) * θ) *
          (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ)) -
        (-Real.cos ((k - 1 : ℕ) * θ)) *
          (2 * Real.sin (2 * θ) * Real.cos θ - (2 : ℝ) ^ ℓ * Real.sin θ) := by
    linarith [h]
  simpa only [neg_mul, sub_neg_eq_add] using cancel_trig_div_sub hcos h'

private lemma exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm]; exact Complex.exp_pi_div_two_mul_I

private lemma exp_I_mul_three_pi_div_two :
    Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  push_cast
  rw [show Complex.I * (3 * (Real.pi : ℂ) / 2) = Real.pi * Complex.I + Real.pi / 2 * Complex.I by
      ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring

private lemma exp_neg_I_mul_pi_div_two_pow (n : ℕ) :
    Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = (-Complex.I) ^ n := by
  rw [show -Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
      (n : ℂ) * (-(Real.pi / 2) * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
  congr 1; simpa only [neg_div] using Complex.exp_neg_pi_div_two_mul_I

private lemma exp_neg_I_mul_three_pi_div_two_pow (n : ℕ) :
    Complex.exp (-Complex.I * (n : ℂ) * ((3 * Real.pi / 2 : ℝ) : ℂ)) = Complex.I ^ n := by
  rw [show -Complex.I * (n : ℂ) * ((3 * Real.pi / 2 : ℝ) : ℂ) =
      (n : ℂ) * (-((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul]
  congr 1
  rw [show -((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      -(Real.pi * Complex.I) + (-(Real.pi / 2) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg_pi_mul_I]
  simpa only [neg_div, neg_one_mul, neg_neg] using
    congrArg ((-1 : ℂ) * ·) Complex.exp_neg_pi_div_two_mul_I

private lemma aeval_pm_I_trigApproxPoly_of_even {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    {z : ℂ} (hz2 : z ^ 2 = -1) :
    aeval z (trigApproxPoly k ℓ) =
      (-1 : ℂ) ^ (k + 1) *
        ((2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ + 2 + (2 : ℝ) ^ ℓ * ((k : ℝ) - 1) : ℝ) : ℂ) := by
  rw [trigApproxPoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_sum, aeval_X, aeval_C,
    Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hℓ1 : Odd (ℓ + 1) := hℓ_even.add_one
  have hz_pow : ∀ m : ℕ, z ^ (2 * m) = (-1 : ℂ) ^ m := fun m ↦ by rw [pow_mul, hz2]
  have hsum :
      ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z ^ (2 * j) =
        (-1 : ℂ) ^ k * ((k - 2 : ℕ) : ℂ) := by
    have hterm : ∀ j ∈ Finset.Ico 2 k,
        (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z ^ (2 * j) = (-1 : ℂ) ^ k := fun j _ ↦ by
      rw [pow_mul, hℓ1.neg_one_pow, pow_add, hz_pow, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, hz_pow (k + 1), hz_pow k, hz2,
    show (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) = (-1 : ℂ) ^ (k + 1) by rw [pow_mul, hℓ1.neg_one_pow],
    hsum, Nat.cast_sub hk, Nat.cast_ofNat]
  push_cast
  rw [show (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) by rw [pow_succ]; ring]
  ring

/-- Exact finite-sum value of `circleApproxF k ℓ (π / 2)` when `\ell` is even and `k` is odd,
for `2 \le k`. -/
theorem circleApproxF_pi_div_two_of_even_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_odd : Odd k) :
    circleApproxF k ℓ (Real.pi / 2) =
      (-1 : ℝ) ^ ((k - 1) / 2 + 1) *
        (2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ + 2 + (2 : ℝ) ^ ℓ * ((k : ℝ) - 1)) := by
  have hke : ¬ (Even k ∧ Even ℓ) := fun h ↦ (Nat.not_odd_iff_even.mpr h.1) hk_odd
  apply Complex.ofReal_injective
  rw [ofReal_circleApproxF, ite_eq_right hke, one_mul, exp_I_mul_pi_div_two,
    exp_neg_I_mul_pi_div_two_pow (k + 1), aeval_pm_I_trigApproxPoly_of_even hk hℓ_even Complex.I_sq]
  obtain ⟨m, rfl⟩ := hk_odd
  have hpow : (-Complex.I) ^ (2 * m + 1 + 1) = (-1 : ℂ) ^ (m + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul,
      show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
  rw [show (2 * m + 1 - 1) / 2 + 1 = m + 1 by omega, hpow, ← mul_assoc,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul (-1 : ℂ) 2 (m + 1)]
  norm_num

/-- Exact finite-sum value of `circleApproxF k ℓ (3 * π / 2)` when `\ell` is even and `k` is odd,
for `2 \le k`. -/
theorem circleApproxF_three_pi_div_two_of_even_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_odd : Odd k) :
    circleApproxF k ℓ (3 * Real.pi / 2) =
      (-1 : ℝ) ^ (3 * (k - 1) / 2 + 1) *
        (2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ + 2 + (2 : ℝ) ^ ℓ * ((k : ℝ) - 1)) := by
  have hke : ¬ (Even k ∧ Even ℓ) := fun h ↦ (Nat.not_odd_iff_even.mpr h.1) hk_odd
  apply Complex.ofReal_injective
  rw [ofReal_circleApproxF, ite_eq_right hke, one_mul, exp_I_mul_three_pi_div_two,
    exp_neg_I_mul_three_pi_div_two_pow (k + 1),
    aeval_pm_I_trigApproxPoly_of_even hk hℓ_even (by rw [neg_sq, Complex.I_sq])]
  obtain ⟨m, rfl⟩ := hk_odd
  have hpow : Complex.I ^ (2 * m + 1 + 1) = (-1 : ℂ) ^ (m + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, Complex.I_sq]
  have hm_eq : (-1 : ℝ) ^ (3 * (2 * m + 1 - 1) / 2 + 1) = (-1 : ℝ) ^ (m + 1) := by
    rw [show 3 * (2 * m + 1 - 1) / 2 + 1 = m + 1 + 2 * m by omega, pow_add, pow_mul]; norm_num
  rw [hm_eq, hpow, ← mul_assoc, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    pow_mul (-1 : ℂ) 2 (m + 1)]
  norm_num

/-- Exact finite-sum value of `circleApproxF k ℓ (π / 2)` when `k` and `\ell` are both even,
for `2 \le k`. -/
theorem circleApproxF_pi_div_two_of_even_even {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_even : Even k) :
    circleApproxF k ℓ (Real.pi / 2) =
      (-1 : ℝ) ^ (k / 2) *
        (2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ + 2 + (2 : ℝ) ^ ℓ * ((k : ℝ) - 1)) := by
  have hke : Even k ∧ Even ℓ := ⟨hk_even, hℓ_even⟩
  apply Complex.ofReal_injective
  rw [ofReal_circleApproxF, ite_eq_left hke, exp_I_mul_pi_div_two,
    exp_neg_I_mul_pi_div_two_pow (k + 1), aeval_pm_I_trigApproxPoly_of_even hk hℓ_even Complex.I_sq]
  obtain ⟨m, rfl⟩ := hk_even
  have hpref : -Complex.I * (-Complex.I) ^ (m + m + 1) * (-1 : ℂ) ^ (m + m + 1) =
      (-1 : ℂ) ^ m := by
    rw [← pow_succ' (-Complex.I) (m + m + 1), show m + m + 1 + 1 = 2 * (m + 1) by omega, pow_mul,
      show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq],
      show m + m + 1 = 2 * m + 1 by omega, pow_succ (-1 : ℂ) (2 * m), pow_mul (-1 : ℂ) 2 m]
    norm_num; rw [pow_succ]; ring
  calc -Complex.I * (-Complex.I) ^ (m + m + 1) * ((-1 : ℂ) ^ (m + m + 1) *
          ↑(2 * (2 * qCoeff (m + m) 1) ^ ℓ - 2 ^ ℓ + 2 + 2 ^ ℓ * (↑(m + m) - 1)))
      = (-Complex.I * (-Complex.I) ^ (m + m + 1) * (-1 : ℂ) ^ (m + m + 1)) *
          ↑(2 * (2 * qCoeff (m + m) 1) ^ ℓ - 2 ^ ℓ + 2 + 2 ^ ℓ * (↑(m + m) - 1)) := by ring
    _ = _ := by rw [hpref, show (m + m) / 2 = m by omega]; push_cast; ring

/-- Exact finite-sum value of `circleApproxF k ℓ (3 * π / 2)` when `k` and `\ell` are both even,
for `2 \le k`. -/
theorem circleApproxF_three_pi_div_two_of_even_even {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ_even : Even ℓ)
    (hk_even : Even k) :
    circleApproxF k ℓ (3 * Real.pi / 2) =
      (-1 : ℝ) ^ (3 * k / 2 - 1) *
        (2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ + 2 + (2 : ℝ) ^ ℓ * ((k : ℝ) - 1)) := by
  have hke : Even k ∧ Even ℓ := ⟨hk_even, hℓ_even⟩
  apply Complex.ofReal_injective
  rw [ofReal_circleApproxF, ite_eq_left hke, exp_I_mul_three_pi_div_two,
    exp_neg_I_mul_three_pi_div_two_pow (k + 1),
    aeval_pm_I_trigApproxPoly_of_even hk hℓ_even (by rw [neg_sq, Complex.I_sq])]
  obtain ⟨m, rfl⟩ := hk_even
  have hpref : -Complex.I * Complex.I ^ (m + m + 1) * (-1 : ℂ) ^ (m + m + 1) =
      -((-1 : ℂ) ^ m) := by
    rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ', pow_mul Complex.I 2 m, Complex.I_sq,
      pow_succ (-1 : ℂ) (2 * m), pow_mul (-1 : ℂ) 2 m]
    norm_num; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hm_eq : (-1 : ℝ) ^ (3 * (m + m) / 2 - 1) = -((-1 : ℝ) ^ m) := by
    rw [show 3 * (m + m) / 2 - 1 = m + 1 + 2 * (m - 1) by omega, pow_add, pow_mul, pow_succ]
    norm_num
  calc -Complex.I * Complex.I ^ (m + m + 1) * ((-1 : ℂ) ^ (m + m + 1) *
          ↑(2 * (2 * qCoeff (m + m) 1) ^ ℓ - 2 ^ ℓ + 2 + 2 ^ ℓ * (↑(m + m) - 1)))
      = (-Complex.I * Complex.I ^ (m + m + 1) * (-1 : ℂ) ^ (m + m + 1)) *
          ↑(2 * (2 * qCoeff (m + m) 1) ^ ℓ - 2 ^ ℓ + 2 + 2 ^ ℓ * (↑(m + m) - 1)) := by ring
    _ = _ := by rw [hm_eq, hpref]; push_cast; ring

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma sign_circleEvalF_of_approx {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) (m : ℕ) (θ : ℝ)
    (happrox : 2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ - 2 ≤ (-1 : ℝ) ^ m * circleApproxF k ℓ θ) :
    0 < (-1 : ℝ) ^ m * circleEvalF k ℓ θ := by
  have habs : |(-1 : ℝ) ^ m * circleEvalF k ℓ θ - (-1 : ℝ) ^ m * circleApproxF k ℓ θ| <
      2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ - 2 := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (abs_circleEvalF_sub_circleApproxF_lt hk hℓ θ).trans (unitCircle_margin_gt hk hℓ)
  linarith [(abs_lt.mp habs).1]

private lemma sign_circleEvalF_of_cos_formula {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (m s : ℕ) (θ : ℝ) (hms : (-1 : ℝ) ^ m * (-1 : ℝ) ^ s = -1)
    (happrox : circleApproxF k ℓ θ =
      (-1 : ℝ) ^ s * (2 * Real.cos (2 * θ) - 2 * (2 * qCoeff k 1) ^ ℓ + (2 : ℝ) ^ ℓ)) :
    0 < (-1 : ℝ) ^ m * circleEvalF k ℓ θ := by
  refine sign_circleEvalF_of_approx hk hℓ m θ ?_
  rw [happrox, ← mul_assoc, hms]
  linarith [Real.cos_le_one (2 * θ)]

private lemma sign_circleEvalF_of_bracket {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) (m : ℕ) (θ : ℝ)
    (happrox : circleApproxF k ℓ θ =
      (-1 : ℝ) ^ m * (2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ + 2 + (2 : ℝ) ^ ℓ * ((k : ℝ) - 1))) :
    0 < (-1 : ℝ) ^ m * circleEvalF k ℓ θ := by
  refine sign_circleEvalF_of_approx hk hℓ m θ ?_
  rw [happrox, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hk1 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  nlinarith

private lemma sin_ne_zero_of_mem_Ioo_pi {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi)
    (hpi : θ ≠ Real.pi) : Real.sin θ ≠ 0 := by
  intro hsin
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hn0 : (0 : ℝ) < n := (mul_pos_iff_of_pos_right Real.pi_pos).mp (hn.symm ▸ h0)
  have hn2 : (n : ℝ) < 2 := lt_of_mul_lt_mul_right (hn.symm ▸ h2pi) Real.pi_pos.le
  have hn_int : n = 1 := by
    have : 0 < n := by exact_mod_cast hn0
    have : n < 2 := by exact_mod_cast hn2
    omega
  rw [hn_int, Int.cast_one, one_mul] at hn
  exact hpi hn.symm

private lemma cos_ne_zero_of_mem_Ico {θ : ℝ} (h0 : 0 ≤ θ) (h2pi : θ < 2 * Real.pi)
    (h1 : θ ≠ Real.pi / 2) (h3 : θ ≠ 3 * Real.pi / 2) : Real.cos θ ≠ 0 := by
  intro hcos
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hcos
  have hn0 : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 := by nlinarith [Real.pi_pos, hn ▸ h0]
  have hn4 : 2 * (n : ℝ) + 1 < 4 := by nlinarith [Real.pi_pos, hn ▸ h2pi]
  have hn_int : n = 0 ∨ n = 1 := by
    have ha : (0 : ℤ) ≤ 2 * n + 1 := by exact_mod_cast hn0
    have hb : 2 * n + 1 < 4 := by exact_mod_cast hn4
    omega
  rcases hn_int with rfl | rfl
  · apply h1; simpa using hn
  · apply h3; rw [hn]; ring

private lemma exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hneg : f a * f b < 0) : ∃ c ∈ Set.Ioo a b, f c = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) ∨ (0 : ℝ) ∈ Set.Icc (f b) (f a) := by
    rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb.le, ha.le⟩
    · exact Or.inl ⟨ha.le, hb.le⟩
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Set.Icc a b, f c = 0 := by
    rcases hmem with h1 | h2
    · exact intermediate_value_Icc hab.le hf.continuousOn h1
    · exact intermediate_value_Icc' hab.le hf.continuousOn h2
  have hca : c ≠ a := by rintro rfl; simp [hfc] at hneg
  have hcb : c ≠ b := by rintro rfl; simp [hfc] at hneg
  exact ⟨c, ⟨lt_of_le_of_ne hc.1 hca.symm, lt_of_le_of_ne hc.2 hcb⟩, hfc⟩

private lemma exists_finset_roots_Ioo_of_grid {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ)
    (θ : ℕ → ℝ) (hθ_mono : ∀ i < N, θ i < θ (i + 1)) (h0 : 0 ≤ θ 0) (hN : θ N ≤ 2 * Real.pi)
    (hpos : ∀ i ≤ N, 0 < (-1 : ℝ) ^ (i + 1) * f (θ i)) :
    ∃ A : Finset ℝ, A.card = N ∧ ∀ φ ∈ A, φ ∈ Set.Ioo 0 (2 * Real.pi) ∧ f φ = 0 := by
  classical
  have hsign : ∀ i < N, f (θ i) * f (θ (i + 1)) < 0 := fun i hi ↦ by
    have hprod := mul_pos (hpos i hi.le) (hpos (i + 1) hi)
    have h1 : (-1 : ℝ) ^ (i + 1) * (-1 : ℝ) ^ (i + 1 + 1) = -1 := by
      rw [pow_succ (-1 : ℝ) (i + 1)]; linarith [neg_one_pow_mul_self (i + 1)]
    have heq : ((-1 : ℝ) ^ (i + 1) * f (θ i)) * ((-1 : ℝ) ^ (i + 1 + 1) * f (θ (i + 1))) =
        -(f (θ i) * f (θ (i + 1))) := by
      calc _ = ((-1 : ℝ) ^ (i + 1) * (-1 : ℝ) ^ (i + 1 + 1)) * (f (θ i) * f (θ (i + 1))) := by ring
        _ = _ := by rw [h1, neg_one_mul]
    linarith
  have hθ_le : ∀ {i j : ℕ}, i ≤ j → j ≤ N → θ i ≤ θ j := by
    intro i j hij hjN
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hθ_mono m (by omega)).le
  choose φ hφ using fun i (hi : i < N) ↦
    exists_root_Ioo_of_mul_neg hf (hθ_mono i hi) (hsign i hi)
  let g : ℕ → ℝ := fun i ↦ if hi : i < N then φ i hi else 0
  have hg_mem : ∀ i < N, g i ∈ Set.Ioo (θ i) (θ (i + 1)) ∧ f (g i) = 0 := fun i hi ↦ by
    simpa [g, hi] using hφ i hi
  have hg_inj : Set.InjOn g (Finset.range N) := by
    intro i hi j hj _
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := (hg_mem i hi).1.2
      have h2 := hθ_le (Nat.succ_le_of_lt hlt) hj.le
      have h3 := (hg_mem j hj).1.1
      linarith
    · rfl
    · have h1 := (hg_mem j hj).1.2
      have h2 := hθ_le (Nat.succ_le_of_lt hgt) hi.le
      have h3 := (hg_mem i hi).1.1
      linarith
  refine ⟨(Finset.range N).image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]
  · intro x hx
    rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx; rw [Finset.mem_range] at hi
    have hm := hg_mem i hi
    refine ⟨⟨lt_of_le_of_lt (h0.trans (hθ_le (Nat.zero_le i) hi.le)) hm.1.1,
      lt_of_lt_of_le hm.1.2 ((hθ_le (Nat.succ_le_of_lt hi) le_rfl).trans hN)⟩, hm.2⟩

private lemma exists_finset_unitCircle_roots_of_angles {k ℓ M : ℕ} (A : Finset ℝ)
    (hcard : M ≤ A.card) (hA : ∀ φ ∈ A, φ ∈ Set.Ico 0 (2 * Real.pi) ∧ circleEvalF k ℓ φ = 0) :
    ∃ S : Finset ℂ, M ≤ S.card ∧
      ∀ z ∈ S, ‖z‖ = 1 ∧ aeval z (monicEvenCounterpart k ℓ) = 0 := by
  classical
  have hinj : Set.InjOn (fun φ : ℝ ↦ Complex.exp (Complex.I * φ)) A := by
    intro φ₁ h1 φ₂ h2 heq
    have hc : Circle.exp φ₁ = Circle.exp φ₂ := by
      apply Subtype.ext; simpa only [Circle.coe_exp, mul_comm Complex.I] using heq
    exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
      (hA φ₁ h1).1 (hA φ₂ h2).1 hc
  refine ⟨A.image (fun φ : ℝ ↦ Complex.exp (Complex.I * φ)), ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn hinj]
  · intro z hz
    rw [Finset.mem_image] at hz; obtain ⟨φ, hφ, rfl⟩ := hz
    exact ⟨Complex.norm_exp_I_mul_ofReal φ, (circleEvalF_eq_zero_iff k ℓ φ).mp (hA φ hφ).2⟩

private lemma even_grid_mono {k : ℕ} (hk : 3 ≤ k) :
    let θ : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / ((k : ℝ) - 1)
    (∀ i < 2 * k - 2, θ i < θ (i + 1)) ∧ 0 ≤ θ 0 ∧ θ (2 * k - 2) = 2 * Real.pi := by
  intro θ
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨fun i _ ↦ div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) Real.pi_pos) hk1_pos,
    by simp [θ], ?_⟩
  dsimp only [θ]
  rw [Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hk1_pos.ne']

private lemma unitCircle_roots_case_odd {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) (hℓ_odd : Odd ℓ) :
    ∃ S : Finset ℂ, 2 * k - 2 ≤ S.card ∧
      ∀ z ∈ S, ‖z‖ = 1 ∧ aeval z (monicEvenCounterpart k ℓ) = 0 := by
  have hke : ¬ (Even k ∧ Even ℓ) := fun h ↦ (Nat.not_odd_iff_even.mpr h.2) hℓ_odd
  let θ : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / ((k : ℝ) - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨hθ_mono, h0, h2pi⟩ := even_grid_mono hk
  have hpos : ∀ j ≤ 2 * k - 2, 0 < (-1 : ℝ) ^ (j + 1) * circleEvalF k ℓ (θ j) := by
    intro j hj
    have hev := eval_one_monicEvenCounterpart_lt_zero_of_odd (k := k) (ℓ := ℓ) (by omega) hℓ hℓ_odd
    by_cases hj0 : j = 0
    · subst hj0
      rw [show θ 0 = 0 by simp [θ], zero_add, pow_one, circleEvalF_zero_eq_eval_one hke]
      nlinarith
    · by_cases hjk1 : j = k - 1
      · subst hjk1
        have hθpi : θ (k - 1) = Real.pi := by
          dsimp only [θ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          field_simp [hk1_pos.ne']
        rw [hθpi, circleEvalF_pi_eq_eval_one_of_odd hℓ_odd, show k - 1 + 1 = k by omega,
          ← mul_assoc, pow_succ' (-1 : ℝ) k,
          show (-1 : ℝ) ^ k * (-1 * (-1 : ℝ) ^ k) = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) by ring,
          neg_one_pow_mul_self]
        nlinarith
      · by_cases hjtop : j = 2 * k - 2
        · subst hjtop
          rw [show θ (2 * k - 2) = 0 + 2 * Real.pi by rw [zero_add]; exact h2pi,
            circleEvalF_add_two_pi, circleEvalF_zero_eq_eval_one hke,
            (show Odd (2 * k - 2 + 1) from ⟨k - 1, by omega⟩).neg_one_pow]
          nlinarith
        · have hj_lt : j < 2 * k - 2 := by omega
          have hθ_pos : 0 < θ j := by
            have : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
            dsimp only [θ]; positivity
          have hθ_lt : θ j < 2 * Real.pi := by
            rw [← h2pi]; dsimp only [θ]
            exact div_lt_div_of_pos_right
              (mul_lt_mul_of_pos_right (by exact_mod_cast hj_lt) Real.pi_pos) hk1_pos
          have hθ_ne : θ j ≠ Real.pi := fun heq ↦ hjk1 <| by
            dsimp only [θ] at heq
            field_simp [hk1_pos.ne'] at heq
            rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ k)] at heq
            exact Nat.cast_injective heq
          have hsin_ne : Real.sin (θ j) ≠ 0 := sin_ne_zero_of_mem_Ioo_pi hθ_pos hθ_lt hθ_ne
          have harg : (k - 1 : ℕ) * θ j = (j : ℝ) * Real.pi := by
            dsimp only [θ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            field_simp [hk1_pos.ne']
          have hid := sin_mul_circleApproxF_of_odd (k := k) (ℓ := ℓ) (by omega) hℓ_odd (θ j)
          rw [harg, Real.sin_nat_mul_pi, zero_mul, sub_zero, Real.cos_nat_mul_pi] at hid
          refine sign_circleEvalF_of_cos_formula hk hℓ (j + 1) j (θ j)
            (by rw [pow_succ (-1 : ℝ) j]; linarith [neg_one_pow_mul_self j]) ?_
          exact mul_left_cancel₀ hsin_ne (by linarith [hid])
  obtain ⟨A, hAcard, hA⟩ := exists_finset_roots_Ioo_of_grid (continuous_circleEvalF k ℓ)
    (2 * k - 2) θ hθ_mono h0 h2pi.le hpos
  exact exists_finset_unitCircle_roots_of_angles A hAcard.ge fun φ hφ ↦
    ⟨⟨(hA φ hφ).1.1.le, (hA φ hφ).1.2⟩, (hA φ hφ).2⟩

private lemma unitCircle_roots_case_even_odd {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓ_even : Even ℓ) (hk_odd : Odd k) :
    ∃ S : Finset ℂ, 2 * k - 2 ≤ S.card ∧
      ∀ z ∈ S, ‖z‖ = 1 ∧ aeval z (monicEvenCounterpart k ℓ) = 0 := by
  let θ : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / ((k : ℝ) - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨hθ_mono, h0, h2pi⟩ := even_grid_mono hk
  have hpos_lt : ∀ j < 2 * k - 2, 0 < (-1 : ℝ) ^ (j + 1) * circleEvalF k ℓ (θ j) := by
    intro j hj
    by_cases hj1 : j = (k - 1) / 2
    · have ⟨m, hm_eq⟩ := hk_odd
      have hk_eq : k = 2 * j + 1 := by omega
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hθpi2 : θ j = Real.pi / 2 := by
        dsimp only [θ]; rw [hk_eq]; push_cast; field_simp [hj0]; ring
      refine sign_circleEvalF_of_bracket hk hℓ (j + 1) (θ j) ?_
      rw [hθpi2, circleApproxF_pi_div_two_of_even_odd (by omega) hℓ_even hk_odd,
        show (k - 1) / 2 + 1 = j + 1 by omega]
    · by_cases hj3 : j = 3 * (k - 1) / 2
      · have ⟨m, hm_eq⟩ := hk_odd
        have hjm : j = 3 * m := by omega
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hθ3pi2 : θ j = 3 * Real.pi / 2 := by
          dsimp only [θ]; rw [hjm, hm_eq]; push_cast; field_simp [hm0]; ring
        refine sign_circleEvalF_of_bracket hk hℓ (j + 1) (θ j) ?_
        rw [hθ3pi2, circleApproxF_three_pi_div_two_of_even_odd (by omega) hℓ_even hk_odd,
          show 3 * (k - 1) / 2 + 1 = j + 1 by omega]
      · have hθ_nonneg : 0 ≤ θ j := by dsimp only [θ]; positivity
        have hθ_lt : θ j < 2 * Real.pi := by
          rw [← h2pi]; dsimp only [θ]
          exact div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_right (by exact_mod_cast hj) Real.pi_pos) hk1_pos
        have ⟨m, hm_eq⟩ := hk_odd
        have hθ_ne1 : θ j ≠ Real.pi / 2 := fun heq ↦ hj1 <| by
          dsimp only [θ] at heq; field_simp [hk1_pos.ne'] at heq
          rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_one,
            ← Nat.cast_sub (by omega : 1 ≤ k)] at heq
          have : j * 2 = k - 1 := Nat.cast_injective heq
          omega
        have hθ_ne3 : θ j ≠ 3 * Real.pi / 2 := fun heq ↦ hj3 <| by
          dsimp only [θ] at heq; field_simp [hk1_pos.ne'] at heq
          have h3 : ((k : ℝ) - 1) * 3 = ((3 * (k - 1) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_ofNat, Nat.cast_one]; ring
          rw [← Nat.cast_two, ← Nat.cast_mul, h3] at heq
          have : j * 2 = 3 * (k - 1) := Nat.cast_injective heq
          omega
        have hcos_ne := cos_ne_zero_of_mem_Ico hθ_nonneg hθ_lt hθ_ne1 hθ_ne3
        have harg : (k - 1 : ℕ) * θ j = (j : ℝ) * Real.pi := by
          dsimp only [θ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          field_simp [hk1_pos.ne']
        have hid := cos_mul_circleApproxF_of_even_odd (k := k) (ℓ := ℓ)
          (by omega) hℓ_even hk_odd (θ j)
        rw [harg, Real.sin_nat_mul_pi, zero_mul, sub_zero, Real.cos_nat_mul_pi] at hid
        refine sign_circleEvalF_of_cos_formula hk hℓ (j + 1) j (θ j)
          (by rw [pow_succ (-1 : ℝ) j]; linarith [neg_one_pow_mul_self j]) ?_
        exact mul_left_cancel₀ hcos_ne (by linarith [hid])
  have hpos : ∀ j ≤ 2 * k - 2, 0 < (-1 : ℝ) ^ (j + 1) * circleEvalF k ℓ (θ j) := by
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact hpos_lt j hlt
    · have h0_pos := hpos_lt 0 (by omega)
      rw [show θ 0 = 0 by simp [θ], zero_add, pow_one] at h0_pos
      rw [show θ (2 * k - 2) = 0 + 2 * Real.pi by rw [zero_add]; exact h2pi,
        circleEvalF_add_two_pi, (show Odd (2 * k - 2 + 1) from ⟨k - 1, by omega⟩).neg_one_pow]
      exact h0_pos
  obtain ⟨A, hAcard, hA⟩ := exists_finset_roots_Ioo_of_grid (continuous_circleEvalF k ℓ)
    (2 * k - 2) θ hθ_mono h0 h2pi.le hpos
  exact exists_finset_unitCircle_roots_of_angles A hAcard.ge fun φ hφ ↦
    ⟨⟨(hA φ hφ).1.1.le, (hA φ hφ).1.2⟩, (hA φ hφ).2⟩

private lemma unitCircle_roots_case_even_even {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓ_even : Even ℓ) (hk_even : Even k) :
    ∃ S : Finset ℂ, 2 * k - 2 ≤ S.card ∧
      ∀ z ∈ S, ‖z‖ = 1 ∧ aeval z (monicEvenCounterpart k ℓ) = 0 := by
  have hk4 : 4 ≤ k := by have ⟨m, hm_eq⟩ := hk_even; omega
  let θ : ℕ → ℝ := fun i ↦ ((2 * i + 1 : ℕ) : ℝ) * Real.pi / (2 * ((k : ℝ) - 1))
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hden_pos : (0 : ℝ) < 2 * ((k : ℝ) - 1) := by linarith
  have hθ_mono : ∀ i < 2 * k - 3, θ i < θ (i + 1) := fun i _ ↦ by
    dsimp only [θ]
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ Real.pi_pos) hden_pos
    exact_mod_cast show 2 * i + 1 < 2 * (i + 1) + 1 by omega
  have h0 : 0 ≤ θ 0 := by dsimp only [θ]; positivity
  have hN : θ (2 * k - 3) ≤ 2 * Real.pi := by
    dsimp only [θ]
    have hnum : ((2 * (2 * k - 3) + 1 : ℕ) : ℝ) ≤ 4 * ((k : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 2 * k)]; push_cast; linarith
    calc ((2 * (2 * k - 3) + 1 : ℕ) : ℝ) * Real.pi / (2 * ((k : ℝ) - 1))
        ≤ (4 * ((k : ℝ) - 1)) * Real.pi / (2 * ((k : ℝ) - 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum Real.pi_pos.le) hden_pos.le
      _ = 2 * Real.pi := by field_simp [hk1_pos.ne']; ring
  have hpos : ∀ i ≤ 2 * k - 3, 0 < (-1 : ℝ) ^ (i + 1) * circleEvalF k ℓ (θ i) := by
    intro i hi
    have ⟨m, hm_eq⟩ := hk_even
    by_cases hik1 : i = k / 2 - 1
    · have hθpi2 : θ i = Real.pi / 2 := by
        dsimp only [θ]
        rw [show 2 * i + 1 = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        field_simp [hk1_pos.ne']
      refine sign_circleEvalF_of_bracket hk hℓ (i + 1) (θ i) ?_
      rw [hθpi2, circleApproxF_pi_div_two_of_even_even (by omega) hℓ_even hk_even,
        show k / 2 = i + 1 by omega]
    · by_cases hik3 : i = 3 * k / 2 - 2
      · have hθ3pi2 : θ i = 3 * Real.pi / 2 := by
          dsimp only [θ]
          rw [show 2 * i + 1 = 3 * (k - 1) by omega, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          field_simp [hk1_pos.ne']
        refine sign_circleEvalF_of_bracket hk hℓ (i + 1) (θ i) ?_
        rw [hθ3pi2, circleApproxF_three_pi_div_two_of_even_even (by omega) hℓ_even hk_even,
          show 3 * k / 2 - 1 = i + 1 by omega]
      · have hθ_nonneg : 0 ≤ θ i := by dsimp only [θ]; positivity
        have hθ_lt : θ i < 2 * Real.pi := by
          dsimp only [θ]
          have hnum_lt : ((2 * i + 1 : ℕ) : ℝ) < 4 * ((k : ℝ) - 1) := by
            have h1' : ((2 * i + 1 : ℕ) : ℝ) < ((4 * k - 4 : ℕ) : ℝ) :=
              Nat.cast_lt.mpr (by omega)
            rw [Nat.cast_sub (by omega : 4 ≤ 4 * k)] at h1'
            push_cast at h1' ⊢; linarith
          calc ((2 * i + 1 : ℕ) : ℝ) * Real.pi / (2 * ((k : ℝ) - 1))
              < (4 * ((k : ℝ) - 1)) * Real.pi / (2 * ((k : ℝ) - 1)) :=
                div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hnum_lt Real.pi_pos) hden_pos
            _ = 2 * Real.pi := by field_simp [hk1_pos.ne']; ring
        have hθ_ne1 : θ i ≠ Real.pi / 2 := fun heq ↦ hik1 <| by
          dsimp only [θ] at heq; field_simp [hk1_pos.ne'] at heq
          rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]] at heq
          have : 2 * i + 1 = k - 1 := Nat.cast_injective heq
          omega
        have hθ_ne3 : θ i ≠ 3 * Real.pi / 2 := fun heq ↦ hik3 <| by
          dsimp only [θ] at heq; field_simp [hk1_pos.ne'] at heq
          have h3 : ((k : ℝ) - 1) * 3 = ((3 * (k - 1) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_ofNat, Nat.cast_one]; ring
          rw [h3] at heq
          have : 2 * i + 1 = 3 * (k - 1) := Nat.cast_injective heq
          omega
        have hcos_ne := cos_ne_zero_of_mem_Ico hθ_nonneg hθ_lt hθ_ne1 hθ_ne3
        have harg : (k - 1 : ℕ) * θ i = (i : ℝ) * Real.pi + Real.pi / 2 := by
          dsimp only [θ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          push_cast; field_simp [hk1_pos.ne']
        have hid := cos_mul_circleApproxF_of_even_even (k := k) (ℓ := ℓ)
          (by omega) hℓ_even hk_even (θ i)
        rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, zero_mul, add_zero,
          Real.sin_add_pi_div_two, Real.cos_nat_mul_pi] at hid
        refine sign_circleEvalF_of_cos_formula hk hℓ (i + 1) i (θ i)
          (by rw [pow_succ (-1 : ℝ) i]; linarith [neg_one_pow_mul_self i]) ?_
        exact mul_left_cancel₀ hcos_ne (by linarith [hid])
  obtain ⟨A, hAcard, hA⟩ := exists_finset_roots_Ioo_of_grid (continuous_circleEvalF k ℓ)
    (2 * k - 3) θ hθ_mono h0 hN hpos
  have h0_not_mem : (0 : ℝ) ∉ A := fun hmem ↦ (hA 0 hmem).1.1.false
  have hBcard : 2 * k - 2 ≤ (insert (0 : ℝ) A).card := by
    rw [Finset.card_insert_of_notMem h0_not_mem, hAcard]; omega
  refine exists_finset_unitCircle_roots_of_angles (insert (0 : ℝ) A) hBcard fun φ hφ ↦ ?_
  rw [Finset.mem_insert] at hφ
  rcases hφ with rfl | hφA
  · exact ⟨⟨le_rfl, Real.two_pi_pos⟩, circleEvalF_zero_eq_zero_of_even hk_even hℓ_even⟩
  · exact ⟨⟨(hA φ hφA).1.1.le, (hA φ hφA).1.2⟩, (hA φ hφA).2⟩

/-- Existence of at least `2 * k - 2` distinct roots of `monicEvenCounterpart k ℓ` on the unit
circle `‖z‖ = 1` for every `k \ge 3` and `\ell \ge 1`. -/
theorem exists_finset_unitCircle_roots_monicEvenCounterpart {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃ S : Finset ℂ, 2 * k - 2 ≤ S.card ∧
      ∀ z ∈ S, ‖z‖ = 1 ∧ aeval z (monicEvenCounterpart k ℓ) = 0 := by
  rcases Nat.even_or_odd ℓ with hℓ_even | hℓ_odd
  · rcases Nat.even_or_odd k with hk_even | hk_odd
    · exact unitCircle_roots_case_even_even hk hℓ hℓ_even hk_even
    · exact unitCircle_roots_case_even_odd hk hℓ hℓ_even hk_odd
  · exact unitCircle_roots_case_odd hk hℓ hℓ_odd

end TrigIdentitiesAndZeros

end Papers.arxiv_2507_12080
