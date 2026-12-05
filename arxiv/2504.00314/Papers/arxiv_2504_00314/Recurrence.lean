module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Papers.arxiv_2504_00314.Defs

/-!
# Recurrence Theory and Maximal Coefficient Sequences

This module formalizes Section 3 of Sungkon Chang, *"The Chung-Graham Expansion"*
(`arXiv:2504.00314v1`): Binet formulas in $\mathbb{Q}[\varphi]$, the minimal polynomial of
$\varphi^d$, the second-order linear recurrence satisfied by `fibStepSeq d` for even `d`, and
the maximal coefficient sequences `maximalSeq d n` ($\beta^{(n)}$) together with their carry-over
identity $1 + \mathrm{eval}(\beta^{(n)}) = H_{n+1}$.

## Main declarations

* `coe_lucas_eq`, `goldenRatio_pow_eq`, `goldenConj_pow_eq`, `fibStepSeq_eq_binet_adjoin`:
  Binet formulas for Lucas numbers, powers of $\varphi$ and $\widetilde{\varphi}$, and
  `fibStepSeq d` in $\mathbb{Q}[\varphi]$.
* `lucas_sq_sub_five_mul_fib_sq_paper`, `minpoly_goldenRatio_pow`,
  `minpoly_goldenRatio_pow_eq_neg_one_pow`, `goldenRatio_pow_sq`, `goldenConj_pow_sq`:
  norm identity, minimal polynomial of $\varphi^d$, and characteristic equations.
* `fibStepSeq_add_two_int`, `fibStepSeq_add_two_add`, `fibStepSeq_lt_lucas_mul`,
  `fibStepSeq_le_lucas_mul`, `fibStepSeq_add_two`, `isSolution_orderTwo_fibStepSeq`:
  second-order linear recurrence $H_{k+2} = K_d H_{k+1} - H_k$ for even `d`.
* `maximalSeq`, `seqOrd_maximalSeq`, `isChungGraham_maximalSeq`, `one_add_evalSeq_maximalSeq`,
  `evalSeq_maximalSeq_lt`: maximal coefficient sequences $\beta^{(n)}$ and their carry-over
  identity $1 + \mathrm{eval}(\beta^{(n)}) = H_{n+1}$.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`), Section 3
  (`\label{sec:CG-expansions}`, lines 249–383):
  * Binet formulas (`\label{eq:Binet}`, lines 255–274) — `coe_lucas_eq`,
    `goldenRatio_pow_eq`, `goldenConj_pow_eq`, `fibStepSeq_eq_binet_adjoin`.
  * Minimal polynomial and Lemma 3.1 (lines 275–289) — `lucas_sq_sub_five_mul_fib_sq_paper`,
    `minpoly_goldenRatio_pow`, `minpoly_goldenRatio_pow_eq_neg_one_pow`,
    `goldenRatio_pow_sq`, `goldenConj_pow_sq`.
  * Recurrence `\label{eq:the-recurrence}` (lines 288–295) — `fibStepSeq_add_two_int`,
    `fibStepSeq_add_two_add`, `fibStepSeq_lt_lucas_mul`, `fibStepSeq_le_lucas_mul`,
    `fibStepSeq_add_two`, `isSolution_orderTwo_fibStepSeq`.
  * Maximal sequences `\label{def:beta-n}`, and Lemma 3.3 — `maximalSeq`, `seqOrd_maximalSeq`,
    `isChungGraham_maximalSeq`,
    `one_add_evalSeq_maximalSeq`, `evalSeq_maximalSeq_lt`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2504_00314

/-! ### Binet formulas, minimal polynomial, and linear recurrence -/

/-- Binet's formula for the companion Lucas sequence:
`(Nat.lucas k : ℝ) = Real.goldenRatio ^ k + Real.goldenConj ^ k`. -/
theorem coe_lucas_eq (k : ℕ) :
    (Nat.lucas k : ℝ) = Real.goldenRatio ^ k + Real.goldenConj ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [Nat.lucas_zero]
  | one =>
    simp [Nat.lucas_one, Real.goldenRatio_add_goldenConj]
  | more k ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1, pow_add, pow_add, pow_one, pow_one]
    have hgr : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hgc : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
    calc
      Real.goldenRatio ^ k + Real.goldenConj ^ k +
          (Real.goldenRatio ^ k * Real.goldenRatio + Real.goldenConj ^ k * Real.goldenConj)
        = Real.goldenRatio ^ k * (Real.goldenRatio + 1) +
            Real.goldenConj ^ k * (Real.goldenConj + 1) := by ring
      _ = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 +
            Real.goldenConj ^ k * Real.goldenConj ^ 2 := by rw [← hgr, ← hgc]
      _ = Real.goldenRatio ^ (k + 2) + Real.goldenConj ^ (k + 2) := by
          rw [← pow_add, ← pow_add]

/-- Explicit expression `Real.goldenRatio ^ d = ((Nat.lucas d : ℝ) + (Nat.fib d : ℝ) * √5) / 2`. -/
theorem goldenRatio_pow_eq (d : ℕ) :
    Real.goldenRatio ^ d = ((Nat.lucas d : ℝ) + (Nat.fib d : ℝ) * √5) / 2 := by
  have hfib : (Nat.fib d : ℝ) * √5 = Real.goldenRatio ^ d - Real.goldenConj ^ d := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ (by positivity)]
  rw [coe_lucas_eq, hfib]
  ring

/-- Explicit expression `Real.goldenConj ^ d = ((Nat.lucas d : ℝ) - (Nat.fib d : ℝ) * √5) / 2`. -/
theorem goldenConj_pow_eq (d : ℕ) :
    Real.goldenConj ^ d = ((Nat.lucas d : ℝ) - (Nat.fib d : ℝ) * √5) / 2 := by
  have hfib : (Nat.fib d : ℝ) * √5 = Real.goldenRatio ^ d - Real.goldenConj ^ d := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ (by positivity)]
  rw [coe_lucas_eq, hfib]
  ring

private theorem sqrt5_mem_adjoin :
    √5 ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ) := by
  have hphi : Real.goldenRatio ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ) :=
    Algebra.self_mem_adjoin_singleton ℚ Real.goldenRatio
  have h2 : (2 : ℝ) ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ) :=
    Subalgebra.natCast_mem _ 2
  have h1 : (1 : ℝ) ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ) :=
    Subalgebra.one_mem _
  have heq : √5 = 2 * Real.goldenRatio - 1 := by
    rw [Real.goldenRatio]
    ring
  rw [heq]
  exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h2 hphi) h1

/-- Binet expansion of `fibStepSeq d` as `a * (φ ^ d) ^ (k + 1) + b * (ψ ^ d) ^ (k + 1)` with
coefficients `a, b ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ)`. -/
theorem fibStepSeq_eq_binet_adjoin (d : ℕ) :
    ∃ a ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ),
      ∃ b ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ),
        ∀ k : ℕ, (fibStepSeq d k : ℝ) =
          a * (Real.goldenRatio ^ d) ^ (k + 1) + b * (Real.goldenConj ^ d) ^ (k + 1) := by
  let S := Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ)
  have hphi : Real.goldenRatio ∈ S := Algebra.self_mem_adjoin_singleton ℚ Real.goldenRatio
  have h1 : (1 : ℝ) ∈ S := Subalgebra.one_mem S
  have hpsi : Real.goldenConj ∈ S := by
    rw [← Real.one_sub_goldenConj]
    exact Subalgebra.sub_mem S h1 hphi
  have hphi_inv : Real.goldenRatio⁻¹ ∈ S := by
    have heq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
      rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
      ring
    rw [heq]
    exact Subalgebra.sub_mem S hphi h1
  have hpsi_inv : Real.goldenConj⁻¹ ∈ S := by
    rw [Real.inv_goldenConj]
    exact Subalgebra.neg_mem S hphi
  have hsqrt_inv : (√5)⁻¹ ∈ S := by
    have heq : (√5)⁻¹ = algebraMap ℚ ℝ (1 / 5 : ℚ) * √5 := by
      have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
      have hne : √5 ≠ 0 := by positivity
      calc
        (√5)⁻¹ = (√5)⁻¹ * 1 := by ring
        _ = (√5)⁻¹ * (√5 * (√5)⁻¹) := by rw [mul_inv_cancel₀ hne]
        _ = (√5 * √5)⁻¹ * √5 := by rw [mul_inv]; ring
        _ = (5 : ℝ)⁻¹ * √5 := by rw [h5]
        _ = algebraMap ℚ ℝ (1 / 5 : ℚ) * √5 := by norm_num
    rw [heq]
    exact Subalgebra.mul_mem S (Subalgebra.algebraMap_mem S _) sqrt5_mem_adjoin
  let a : ℝ := Real.goldenRatio ^ 2 * (Real.goldenRatio⁻¹) ^ d * (√5)⁻¹
  let b : ℝ := -(Real.goldenConj ^ 2 * (Real.goldenConj⁻¹) ^ d * (√5)⁻¹)
  refine ⟨a, ?_, b, ?_, fun k ↦ ?_⟩
  · exact Subalgebra.mul_mem S
      (Subalgebra.mul_mem S (Subalgebra.pow_mem S hphi 2) (Subalgebra.pow_mem S hphi_inv d))
      hsqrt_inv
  · exact Subalgebra.neg_mem S (Subalgebra.mul_mem S
      (Subalgebra.mul_mem S (Subalgebra.pow_mem S hpsi 2) (Subalgebra.pow_mem S hpsi_inv d))
      hsqrt_inv)
  · rw [fibStepSeq_def, Real.coe_fib_eq]
    have hphi_cancel : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 :=
      inv_mul_cancel₀ Real.goldenRatio_ne_zero
    have hpsi_cancel : Real.goldenConj⁻¹ * Real.goldenConj = 1 :=
      inv_mul_cancel₀ Real.goldenConj_ne_zero
    have hpow_phi : (Real.goldenRatio⁻¹) ^ d * (Real.goldenRatio ^ d) ^ (k + 1) =
        Real.goldenRatio ^ (d * k) := by
      rw [pow_succ', ← mul_assoc, ← mul_pow, hphi_cancel, one_pow, one_mul, ← pow_mul]
    have hpow_psi : (Real.goldenConj⁻¹) ^ d * (Real.goldenConj ^ d) ^ (k + 1) =
        Real.goldenConj ^ (d * k) := by
      rw [pow_succ', ← mul_assoc, ← mul_pow, hpsi_cancel, one_pow, one_mul, ← pow_mul]
    calc
      (Real.goldenRatio ^ (2 + d * k) - Real.goldenConj ^ (2 + d * k)) / √5
        = Real.goldenRatio ^ 2 * Real.goldenRatio ^ (d * k) * (√5)⁻¹ -
            Real.goldenConj ^ 2 * Real.goldenConj ^ (d * k) * (√5)⁻¹ := by
          rw [pow_add, pow_add, div_eq_mul_inv]
          ring
      _ = Real.goldenRatio ^ 2 * ((Real.goldenRatio⁻¹) ^ d * (Real.goldenRatio ^ d) ^ (k + 1)) *
              (√5)⁻¹ -
            Real.goldenConj ^ 2 * ((Real.goldenConj⁻¹) ^ d * (Real.goldenConj ^ d) ^ (k + 1)) *
              (√5)⁻¹ := by
          rw [hpow_phi, hpow_psi]
      _ = a * (Real.goldenRatio ^ d) ^ (k + 1) + b * (Real.goldenConj ^ d) ^ (k + 1) := by
          dsimp [a, b]
          ring

/-- Fibonacci–Lucas norm identity $K_d^2 - 5 F_d^2 = (-1)^d \cdot 4$ in `ℤ`. -/
theorem lucas_sq_sub_five_mul_fib_sq_paper (d : ℕ) :
    (Nat.lucas d : ℤ) ^ 2 - 5 * (Nat.fib d : ℤ) ^ 2 = (-1 : ℤ) ^ d * 4 := by
  rw [Nat.lucas_sq_sub_five_mul_fib_sq, mul_comm]

private theorem irrational_goldenRatio_pow {d : ℕ} (hd : 0 < d) :
    Irrational (Real.goldenRatio ^ d) := by
  have h5 : Irrational √5 := Nat.Prime.irrational_sqrt (by norm_num)
  have hfib_ne : (Nat.fib d : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr hd).ne'
  have hdiv : ((Nat.fib d : ℚ) / 2) ≠ 0 := div_ne_zero hfib_ne two_ne_zero
  have hirr : Irrational (((Nat.lucas d : ℚ) / 2 : ℚ) + (((Nat.fib d : ℚ) / 2 : ℚ) * √5)) :=
    (h5.ratCast_mul hdiv).ratCast_add ((Nat.lucas d : ℚ) / 2)
  convert hirr using 1
  rw [goldenRatio_pow_eq]
  push_cast
  ring

/-- Minimal polynomial over `ℚ` of `Real.goldenRatio ^ d` for `0 < d`:
`X ^ 2 - C (Nat.lucas d : ℚ) * X + C (((Nat.lucas d : ℚ) ^ 2 - 5 * (Nat.fib d : ℚ) ^ 2) / 4)`. -/
theorem minpoly_goldenRatio_pow {d : ℕ} (hd : 0 < d) :
    minpoly ℚ (Real.goldenRatio ^ d) =
      Polynomial.X ^ 2 - Polynomial.C (Nat.lucas d : ℚ) * Polynomial.X +
        Polynomial.C (((Nat.lucas d : ℚ) ^ 2 - 5 * (Nat.fib d : ℚ) ^ 2) / 4) := by
  let p : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C (Nat.lucas d : ℚ) * Polynomial.X +
      Polynomial.C (((Nat.lucas d : ℚ) ^ 2 - 5 * (Nat.fib d : ℚ) ^ 2) / 4)
  have hdisc : ((Nat.lucas d : ℚ) ^ 2 - 5 * (Nat.fib d : ℚ) ^ 2) / 4 = (-1 : ℚ) ^ d := by
    have h := congrArg (Int.cast (R := ℚ)) (lucas_sq_sub_five_mul_fib_sq_paper d)
    push_cast at h
    linarith
  have hp_eq : p = Polynomial.X ^ 2 - Polynomial.C (Nat.lucas d : ℚ) * Polynomial.X +
      Polynomial.C ((-1 : ℚ) ^ d) := by
    simp [p, hdisc]
  have hmonic : p.Monic := by
    rw [hp_eq]
    monicity!
  have hdeg : p.degree = 2 := by
    rw [hp_eq]
    compute_degree!
  have haeval : Polynomial.aeval (Real.goldenRatio ^ d) p = 0 := by
    rw [hp_eq]
    simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
      eq_ratCast, Rat.cast_natCast, Rat.cast_neg, Rat.cast_one]
    have hL : (Nat.lucas d : ℝ) = Real.goldenRatio ^ d + Real.goldenConj ^ d := coe_lucas_eq d
    have hprod : Real.goldenRatio ^ d * Real.goldenConj ^ d = (-1 : ℝ) ^ d := by
      rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
    rw [hL, ← hprod]
    ring
  refine (minpoly.unique' ℚ (Real.goldenRatio ^ d) hmonic haeval fun q hq ↦ ?_).symm
  rw [or_iff_not_imp_left]
  intro hq0 hqa
  have hndeg : q.natDegree ≤ 1 := by
    have hq_lt : q.degree < ((2 : ℕ) : WithBot ℕ) := by
      simpa [hdeg] using hq
    have h1 := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hq_lt
    omega
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hndeg] at hq0 hqa
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast] at hqa
  by_cases hc1 : q.coeff 1 = 0
  · have hc0 : q.coeff 0 ≠ 0 := by
      intro hc0
      apply hq0
      simp [hc1, hc0]
    simp only [hc1, Rat.cast_zero, zero_mul, zero_add] at hqa
    exact hc0 (Rat.cast_injective
      (show ((q.coeff 0 : ℚ) : ℝ) = ((0 : ℚ) : ℝ) by simpa using hqa))
  · have hrat : Real.goldenRatio ^ d = ((-(q.coeff 0) / q.coeff 1 : ℚ) : ℝ) := by
      push_cast
      have hc1r : (q.coeff 1 : ℝ) ≠ 0 := by exact_mod_cast hc1
      field_simp; linarith
    exact (irrational_goldenRatio_pow hd).ne_rat (-(q.coeff 0) / q.coeff 1) hrat

/-- Simplified form of the minimal polynomial of `Real.goldenRatio ^ d` for `0 < d`:
`X ^ 2 - C (Nat.lucas d : ℚ) * X + C ((-1 : ℚ) ^ d)`. -/
theorem minpoly_goldenRatio_pow_eq_neg_one_pow {d : ℕ} (hd : 0 < d) :
    minpoly ℚ (Real.goldenRatio ^ d) =
      Polynomial.X ^ 2 - Polynomial.C (Nat.lucas d : ℚ) * Polynomial.X +
        Polynomial.C ((-1 : ℚ) ^ d) := by
  rw [minpoly_goldenRatio_pow hd]
  have h := congrArg (Int.cast (R := ℚ)) (lucas_sq_sub_five_mul_fib_sq_paper d)
  push_cast at h
  rw [show ((Nat.lucas d : ℚ) ^ 2 - 5 * (Nat.fib d : ℚ) ^ 2) / 4 = (-1 : ℚ) ^ d by linarith]

/-- Characteristic equation for `Real.goldenRatio ^ d`:
`(φ ^ d) ^ 2 = (Nat.lucas d : ℝ) * φ ^ d - (-1 : ℝ) ^ d`. -/
theorem goldenRatio_pow_sq (d : ℕ) :
    (Real.goldenRatio ^ d) ^ 2 = (Nat.lucas d : ℝ) * Real.goldenRatio ^ d - (-1 : ℝ) ^ d := by
  have hL := coe_lucas_eq d
  have hprod : Real.goldenRatio ^ d * Real.goldenConj ^ d = (-1 : ℝ) ^ d := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  calc
    (Real.goldenRatio ^ d) ^ 2
      = Real.goldenRatio ^ d * (Real.goldenRatio ^ d + Real.goldenConj ^ d) -
          Real.goldenRatio ^ d * Real.goldenConj ^ d := by ring
    _ = (Nat.lucas d : ℝ) * Real.goldenRatio ^ d - (-1 : ℝ) ^ d := by rw [← hL, hprod]; ring

/-- Characteristic equation for `Real.goldenConj ^ d`:
`(ψ ^ d) ^ 2 = (Nat.lucas d : ℝ) * ψ ^ d - (-1 : ℝ) ^ d`. -/
theorem goldenConj_pow_sq (d : ℕ) :
    (Real.goldenConj ^ d) ^ 2 = (Nat.lucas d : ℝ) * Real.goldenConj ^ d - (-1 : ℝ) ^ d := by
  have hL := coe_lucas_eq d
  have hprod : Real.goldenRatio ^ d * Real.goldenConj ^ d = (-1 : ℝ) ^ d := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  calc
    (Real.goldenConj ^ d) ^ 2
      = Real.goldenConj ^ d * (Real.goldenRatio ^ d + Real.goldenConj ^ d) -
          Real.goldenRatio ^ d * Real.goldenConj ^ d := by ring
    _ = (Nat.lucas d : ℝ) * Real.goldenConj ^ d - (-1 : ℝ) ^ d := by rw [← hL, hprod]; ring

/-- Second-order linear recurrence for `fibStepSeq d` in `ℤ` when `d` is even:
`H_{k+2} = K_d * H_{k+1} - H_k`. -/
theorem fibStepSeq_add_two_int {d : ℕ} (hd : Even d) (k : ℕ) :
    (fibStepSeq d (k + 2) : ℤ) =
      (Nat.lucas d : ℤ) * fibStepSeq d (k + 1) - fibStepSeq d k := by
  have hreal : (fibStepSeq d (k + 2) : ℝ) =
      (Nat.lucas d : ℝ) * fibStepSeq d (k + 1) - fibStepSeq d k := by
    have hneg1 : (-1 : ℝ) ^ d = 1 := hd.neg_one_pow
    have hphi2 : (Real.goldenRatio ^ d) ^ 2 = (Nat.lucas d : ℝ) * Real.goldenRatio ^ d - 1 := by
      rw [goldenRatio_pow_sq, hneg1]
    have hpsi2 : (Real.goldenConj ^ d) ^ 2 = (Nat.lucas d : ℝ) * Real.goldenConj ^ d - 1 := by
      rw [goldenConj_pow_sq, hneg1]
    rw [fibStepSeq_def, fibStepSeq_def, fibStepSeq_def,
      Real.coe_fib_eq, Real.coe_fib_eq, Real.coe_fib_eq]
    have hidx1 : 2 + d * (k + 1) = (2 + d * k) + d := by ring
    have hidx2 : 2 + d * (k + 2) = (2 + d * k) + 2 * d := by ring
    have hpow_phi2 : Real.goldenRatio ^ (2 * d) = (Real.goldenRatio ^ d) ^ 2 := by
      rw [mul_comm, pow_mul]
    have hpow_psi2 : Real.goldenConj ^ (2 * d) = (Real.goldenConj ^ d) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hidx1, hidx2, pow_add, pow_add, pow_add, pow_add, hpow_phi2, hpow_psi2, hphi2, hpsi2]
    ring
  exact_mod_cast hreal

/-- Second-order additive relation `fibStepSeq d (k + 2) + fibStepSeq d k = Nat.lucas d *
fibStepSeq d (k + 1)` when `Even d`. -/
theorem fibStepSeq_add_two_add {d : ℕ} (hd : Even d) (k : ℕ) :
    fibStepSeq d (k + 2) + fibStepSeq d k = Nat.lucas d * fibStepSeq d (k + 1) := by
  have h := fibStepSeq_add_two_int hd k
  omega

/-- Strict bound `fibStepSeq d (k + 2) < Nat.lucas d * fibStepSeq d (k + 1)` when `Even d`. -/
theorem fibStepSeq_lt_lucas_mul {d : ℕ} (hd : Even d) (k : ℕ) :
    fibStepSeq d (k + 2) < Nat.lucas d * fibStepSeq d (k + 1) := by
  have h := fibStepSeq_add_two_add hd k
  have hpos := fibStepSeq_pos d k
  omega

/-- Bound `fibStepSeq d (k + 2) ≤ Nat.lucas d * fibStepSeq d (k + 1)` when `Even d`. -/
theorem fibStepSeq_le_lucas_mul {d : ℕ} (hd : Even d) (k : ℕ) :
    fibStepSeq d (k + 2) ≤ Nat.lucas d * fibStepSeq d (k + 1) :=
  (fibStepSeq_lt_lucas_mul hd k).le

/-- Second-order recurrence `fibStepSeq d (k + 2) = Nat.lucas d * fibStepSeq d (k + 1) -
fibStepSeq d k` in `ℕ` when `Even d`. -/
theorem fibStepSeq_add_two {d : ℕ} (hd : Even d) (k : ℕ) :
    fibStepSeq d (k + 2) = Nat.lucas d * fibStepSeq d (k + 1) - fibStepSeq d k := by
  have h := fibStepSeq_add_two_add hd k
  omega

/-- For even `d`, `(fun k ↦ (fibStepSeq d k : ℤ))` is a solution of `LinearRecurrence.orderTwo
(Nat.lucas d : ℤ) 1`. -/
theorem isSolution_orderTwo_fibStepSeq {d : ℕ} (hd : Even d) :
    (LinearRecurrence.orderTwo (Nat.lucas d : ℤ) 1).IsSolution
      (fun k ↦ (fibStepSeq d k : ℤ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  simpa only [one_mul] using fibStepSeq_add_two_int hd

/-! ### Maximal sequences `maximalSeq` and carry-over identity -/

/-- The maximal coefficient sequence $\beta^{(n)}$ of order `n` (returning `0` at `n = 0`):
$\beta^{(1)} = (B)$, $\beta^{(2)} = (B - 1, A)$, and
$\beta^{(n)} = (B - 1, A - 1, \dots, A - 1, A)$ for $n \ge 3$. -/
noncomputable def maximalSeq (d : ℕ) : ℕ → (ℕ →₀ ℕ)
  | 0 => 0
  | 1 => Finsupp.single 0 (paramB d)
  | n + 2 =>
    Finsupp.single 0 (paramB d - 1) +
      (∑ k ∈ Finset.Ico 1 (n + 1), Finsupp.single k (paramA d - 1)) +
      Finsupp.single (n + 1) (paramA d)

/-- Explicit unfolding equation for `maximalSeq`. -/
theorem maximalSeq_def (d n : ℕ) :
    maximalSeq d n = match n with
      | 0 => 0
      | 1 => Finsupp.single 0 (paramB d)
      | n' + 2 =>
        Finsupp.single 0 (paramB d - 1) +
          (∑ k ∈ Finset.Ico 1 (n' + 1), Finsupp.single k (paramA d - 1)) +
          Finsupp.single (n' + 1) (paramA d) := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base case `maximalSeq d 0 = 0`. -/
@[simp]
theorem maximalSeq_zero (d : ℕ) : maximalSeq d 0 = 0 := by
  rw [maximalSeq_def]

/-- Explicit form of `maximalSeq d 1`. -/
theorem maximalSeq_one (d : ℕ) :
    maximalSeq d 1 = Finsupp.single 0 (paramB d) := by
  rw [maximalSeq_def]

/-- Explicit form of `maximalSeq d 2`. -/
theorem maximalSeq_two (d : ℕ) :
    maximalSeq d 2 = Finsupp.single 0 (paramB d - 1) + Finsupp.single 1 (paramA d) := by
  simp [maximalSeq_def]

/-- Initial entry of `maximalSeq d 1` is `paramB d`. -/
theorem maximalSeq_apply_zero_one (d : ℕ) : maximalSeq d 1 0 = paramB d := by
  simp [maximalSeq_one]

/-- Initial entry of `maximalSeq d n` for `2 ≤ n` is `paramB d - 1`. -/
theorem maximalSeq_apply_zero_of_two_le {d n : ℕ} (hn : 2 ≤ n) :
    maximalSeq d n 0 = paramB d - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [maximalSeq_def]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, ↓reduceIte]
  have h01 : (∑ x ∈ Finset.Ico 1 (m + 1), (if x = 0 then paramA d - 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      exact ite_eq_right_iff.mpr fun h0 ↦ by omega
  rw [h01, add_zero, ite_eq_right_iff.mpr (by omega), add_zero]

/-- Middle entries of `maximalSeq d n` for `1 ≤ k < n - 1` equal `paramA d - 1`. -/
theorem maximalSeq_apply_of_one_le_lt {d n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n - 1) :
    maximalSeq d n k = paramA d - 1 := by
  have hn : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [maximalSeq_def]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hk_ico : k ∈ Finset.Ico 1 (m + 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
  have hsum :
      (∑ x ∈ Finset.Ico 1 (m + 1), (if x = k then paramA d - 1 else 0)) = paramA d - 1 := by
    rw [Finset.sum_eq_single k (fun x _ hxk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hxk)
      (fun hnot ↦ absurd hk_ico hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [ite_eq_right_iff.mpr (by omega), zero_add, hsum, ite_eq_right_iff.mpr (by omega), add_zero]

/-- Leading entry of `maximalSeq d n` at `n - 1` for `2 ≤ n` equals `paramA d`. -/
theorem maximalSeq_apply_pred_of_two_le {d n : ℕ} (hn : 2 ≤ n) :
    maximalSeq d n (n - 1) = paramA d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [maximalSeq_def, show m + 2 - 1 = m + 1 by omega]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, ↓reduceIte]
  have hsum :
      (∑ x ∈ Finset.Ico 1 (m + 1), (if x = m + 1 then paramA d - 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [ite_eq_right_iff.mpr (by omega), hsum, zero_add, zero_add]

/-- Entries of `maximalSeq d n` at indices `k ≥ n` vanish. -/
theorem maximalSeq_apply_of_le {d n k : ℕ} (hk : n ≤ k) :
    maximalSeq d n k = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [maximalSeq_one]
      exact Finsupp.single_eq_of_ne (by omega)
    | succ m' =>
      rw [maximalSeq_def]
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
      have hsum :
          (∑ x ∈ Finset.Ico 1 (m' + 1), (if x = k then paramA d - 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_Ico] at hx
          exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [ite_eq_right_iff.mpr (by omega), hsum, ite_eq_right_iff.mpr (by omega)]
      simp

/-- For `2 ≤ d` and `1 ≤ n`, `maximalSeq d n` is nonzero. -/
theorem maximalSeq_ne_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    maximalSeq d n ≠ 0 := by
  intro h0
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h0
    rw [maximalSeq_apply_zero_one] at h
    have hp := one_le_paramB (by omega : 1 ≤ d)
    simp at h
    omega
  · have h := congrArg (fun f : ℕ →₀ ℕ ↦ f (n - 1)) h0
    rw [maximalSeq_apply_pred_of_two_le hn2] at h
    have hp := one_le_paramA hd
    simp at h
    omega

/-- For `2 ≤ d` and `1 ≤ n`, the order of `maximalSeq d n` equals `n`. -/
theorem seqOrd_maximalSeq {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    seqOrd (maximalSeq d n) = n := by
  rw [seqOrd_eq_iff hn (maximalSeq_ne_zero hd hn)]
  refine ⟨?_, fun k hk ↦ maximalSeq_apply_of_le hk⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [maximalSeq_apply_zero_one]
    exact Nat.ne_of_gt (one_le_paramB (by omega : 1 ≤ d))
  · rw [maximalSeq_apply_pred_of_two_le hn2]
    exact Nat.ne_of_gt (one_le_paramA hd)

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

/-- For positive even `d` and `1 ≤ n`, `maximalSeq d n` satisfies `IsChungGraham d`. -/
theorem isChungGraham_maximalSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {n : ℕ} (hn : 1 ≤ n) : IsChungGraham d (maximalSeq d n) := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd2
  have hB2 : 2 ≤ paramB d := two_le_paramB hd2
  rw [isChungGraham_iff]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun m hm1 hm _ ↦ ?_, fun k _ hk1 _ hk _ ↦ ?_⟩
    · rw [maximalSeq_apply_zero_one]
    · rw [maximalSeq_apply_of_le hk]
      exact Nat.zero_le _
    · rw [maximalSeq_apply_of_le hm1] at hm
      omega
    · rw [maximalSeq_apply_of_le hk1] at hk
      omega
  · have h_lt_n_sub : ∀ {k : ℕ}, 1 ≤ k → maximalSeq d n k = paramA d → k = n - 1 := by
      intro k hk1 hval
      rcases lt_trichotomy k (n - 1) with hlt | rfl | hgt
      · rw [maximalSeq_apply_of_one_le_lt hk1 hlt] at hval
        omega
      · rfl
      · rw [maximalSeq_apply_of_le (by omega : n ≤ k)] at hval
        omega
    refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun _ _ _ _ ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
    · rw [maximalSeq_apply_zero_of_two_le hn2]
      omega
    · rcases lt_trichotomy k (n - 1) with hlt | rfl | hgt
      · rw [maximalSeq_apply_of_one_le_lt hk hlt]
        omega
      · rw [maximalSeq_apply_pred_of_two_le hn2]
      · rw [maximalSeq_apply_of_le (by omega : n ≤ k)]
        exact Nat.zero_le _
    · rw [maximalSeq_apply_zero_of_two_le hn2]
      omega
    · have hk_eq := h_lt_n_sub hk1 hk
      have hj_eq := h_lt_n_sub (by omega) hj
      omega

/-- Carry-over identity for `maximalSeq`: for positive even `d` and `1 ≤ n`,
`1 + evalSeq (fibStepSeq d) (maximalSeq d n) = fibStepSeq d n`. -/
theorem one_add_evalSeq_maximalSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {n : ℕ} (hn : 1 ≤ n) :
    1 + evalSeq (fibStepSeq d) (maximalSeq d n) = fibStepSeq d n := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA1 : 1 ≤ paramA d := one_le_paramA hd2
  have hB1 : 1 ≤ paramB d := one_le_paramB (by omega : 1 ≤ d)
  have hL : Nat.lucas d = paramA d + 1 := lucas_eq_paramA_add_one (by omega : 1 ≤ d)
  have hB : fibStepSeq d 1 = paramB d + 1 := fibStepSeq_one_eq_paramB_add_one d
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [maximalSeq_one, evalSeq_single, fibStepSeq_zero, mul_one, hB, add_comm]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    induction m with
    | zero =>
      rw [zero_add, maximalSeq_two, evalSeq_add, evalSeq_single, evalSeq_single, fibStepSeq_zero,
        mul_one]
      have hrec := fibStepSeq_add_two_add hd_even 0
      rw [zero_add, fibStepSeq_zero, hL, hB] at hrec
      change 1 + (paramB d - 1 + paramA d * fibStepSeq d 1) = fibStepSeq d 2
      rw [hB]
      zify [hA1, hB1] at hrec ⊢
      have hcalc : (1 : ℤ) + ((paramB d : ℤ) - 1 + (paramA d : ℤ) * ((paramB d : ℤ) + 1)) =
          ((paramA d : ℤ) + 1) * ((paramB d : ℤ) + 1) - 1 := by ring
      linarith [hcalc, hrec]
    | succ m ih =>
      have hstep : maximalSeq d (m + 1 + 2) + Finsupp.single (m + 1) 1 =
          maximalSeq d (m + 2) + Finsupp.single (m + 2) (paramA d) := by
        rw [maximalSeq_def d (m + 1 + 2), maximalSeq_def d (m + 2)]
        dsimp only
        rw [show m + 1 + 1 = m + 2 by omega,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
        ext k
        simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply]
        by_cases h0 : 0 = k
        · subst h0
          have hsum0 : (∑ x ∈ Finset.Ico 1 (m + 1), if x = 0 then paramA d - 1 else 0) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              rw [Finset.mem_Ico] at hx; exact ite_eq_right_iff.mpr fun h ↦ by omega
          simp [hsum0]
        · by_cases hm1 : m + 1 = k
          · subst hm1
            have hsum1 : (∑ x ∈ Finset.Ico 1 (m + 1),
                if x = m + 1 then paramA d - 1 else 0) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                rw [Finset.mem_Ico] at hx; exact ite_eq_right_iff.mpr fun h ↦ by omega
            simp [hsum1]
            omega
          · by_cases hm2 : m + 2 = k
            · subst hm2
              have hsum2 : (∑ x ∈ Finset.Ico 1 (m + 1),
                  if x = m + 2 then paramA d - 1 else 0) = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by
                  rw [Finset.mem_Ico] at hx; exact ite_eq_right_iff.mpr fun h ↦ by omega
              simp [hsum2]
            · simp [hm1, hm2]
      have heval := congrArg (evalSeq (fibStepSeq d)) hstep
      simp only [evalSeq_add, evalSeq_single, one_mul] at heval
      have hrec := fibStepSeq_add_two_add hd_even (m + 1)
      have ihm := ih (by omega) (by omega)
      rw [hL, show m + 1 + 1 = m + 2 by omega] at hrec
      change 1 + evalSeq (fibStepSeq d) (maximalSeq d (m + 1 + 2)) = fibStepSeq d (m + 1 + 2)
      change 1 + evalSeq (fibStepSeq d) (maximalSeq d (m + 2)) = fibStepSeq d (m + 2) at ihm
      have hrec' : fibStepSeq d (m + 1 + 2) + fibStepSeq d (m + 1) =
          paramA d * fibStepSeq d (m + 2) + fibStepSeq d (m + 2) := by
        rw [hrec, Nat.add_mul, one_mul]
      omega

/-- Strict upper bound `evalSeq (fibStepSeq d) (maximalSeq d n) < fibStepSeq d n` for positive
even `d` and `1 ≤ n`. -/
theorem evalSeq_maximalSeq_lt {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {n : ℕ} (hn : 1 ≤ n) :
    evalSeq (fibStepSeq d) (maximalSeq d n) < fibStepSeq d n := by
  have h := one_add_evalSeq_maximalSeq hd_pos hd_even hn
  omega

end Papers.arxiv_2504_00314

end
