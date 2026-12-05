module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Setty, "A Quantum Linear Systems
   Pathway for Solving Differential Equations", arXiv:2510.06837,
   https://arxiv.org/abs/2510.06837, DOI: https://doi.org/10.1088/1751-8121/ae5cef. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

/-!
# Parity and Real Palindromic Fejér--Riesz Factorization (`arXiv:2510.06837`, Appendix A)

This support module provides polynomial parity predicates and an elementary proof of the
real palindromic Fejér--Riesz factorization theorem used to prove Theorem 1 (`theorem_qsp`,
Appendix A.1) of Abhishek Setty, *A Quantum Linear Systems Pathway for Solving Differential
Equations* (`arXiv:2510.06837`), under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2510_06837.HasParity`: definite polynomial parity modulo `2`.

## Main results

- `Papers.arxiv_2510_06837.hasParity_iff_eval_neg_real`: characterization of definite parity
  via $P(-x) = (-1)^d P(x)$.
- `Papers.arxiv_2510_06837.exists_real_qsp_completion`: given $P \in \mathbb{R}[X]$ of degree
  $\le d$, parity $d \bmod 2$, and $|P(a)| \le 1$ on $[-1, 1]$, constructs real polynomials
  $C, B \in \mathbb{R}[X]$ of degrees $\le d, d - 1$ and parities $d, d - 1 \bmod 2$ with
  $P^2 + C^2 + (1 - X^2) B^2 = 1$.
-/

public section

namespace Papers.arxiv_2510_06837

open Complex Real Polynomial

/-! ### Polynomial Parity -/

/-- A polynomial $P$ has parity $d \bmod 2$ if all coefficients of opposite parity vanish. -/
def HasParity {R : Type*} [Semiring R] (d : ℕ) (P : R[X]) : Prop :=
  ∀ k : ℕ, k % 2 ≠ d % 2 → P.coeff k = 0

/-- Characterization of `HasParity` in terms of coefficients. -/
theorem hasParity_iff {R : Type*} [Semiring R] {d : ℕ} {P : R[X]} :
    HasParity d P ↔ ∀ k : ℕ, k % 2 ≠ d % 2 → P.coeff k = 0 :=
  Iff.rfl

/-- Applying `HasParity` to an index of opposite parity yields zero coefficient. -/
theorem HasParity.coeff_eq_zero {R : Type*} [Semiring R] {d : ℕ} {P : R[X]}
    (hP : HasParity d P) {k : ℕ} (hk : k % 2 ≠ d % 2) : P.coeff k = 0 :=
  hP k hk

/-- The zero polynomial has every parity. -/
lemma hasParity_zero {R : Type*} [Semiring R] (d : ℕ) : HasParity d (0 : R[X]) := by
  intro k _; simp

/-- Sum preserves definite parity. -/
lemma hasParity_add {R : Type*} [Semiring R] {d : ℕ} {P Q : R[X]}
    (hP : HasParity d P) (hQ : HasParity d Q) : HasParity d (P + Q) := by
  intro k hk; simp [hP k hk, hQ k hk]

/-- Negation preserves definite parity. -/
lemma hasParity_neg {R : Type*} [Ring R] {d : ℕ} {P : R[X]}
    (hP : HasParity d P) : HasParity d (-P) := by
  intro k hk; simp [hP k hk]

/-- Difference preserves definite parity. -/
lemma hasParity_sub {R : Type*} [Ring R] {d : ℕ} {P Q : R[X]}
    (hP : HasParity d P) (hQ : HasParity d Q) : HasParity d (P - Q) := by
  intro k hk; simp [hP k hk, hQ k hk]

/-- Scalar polynomial multiplication preserves definite parity. -/
lemma hasParity_C_mul {R : Type*} [Semiring R] {d : ℕ} (c : R) {P : R[X]}
    (hP : HasParity d P) : HasParity d (C c * P) := by
  intro k hk; simp [Polynomial.coeff_C_mul, hP k hk]

/-- Multiplying by `X` shifts parity by `1`. -/
lemma hasParity_X_mul {R : Type*} [Semiring R] {d : ℕ} {P : R[X]}
    (hP : HasParity d P) : HasParity (d + 1) (X * P) := by
  intro k hk
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul]
    exact hP k (by omega)

/-- Multiplying by `1 - X ^ 2` preserves parity. -/
lemma hasParity_one_sub_X_sq_mul {R : Type*} [CommRing R] {d : ℕ} {P : R[X]}
    (hP : HasParity d P) : HasParity d ((1 - X ^ 2) * P) := by
  intro k hk
  rw [sub_mul, one_mul, Polynomial.coeff_sub, hP k hk, zero_sub, neg_eq_zero,
    Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · exact hP (k - 2) (by omega)
  · rfl

/-- Parity depends only on `d % 2`. -/
lemma hasParity_mod_eq {R : Type*} [Semiring R] {d₁ d₂ : ℕ} {P : R[X]}
    (h : d₁ % 2 = d₂ % 2) (hP : HasParity d₁ P) : HasParity d₂ P :=
  fun k hk ↦ hP k (h.symm ▸ hk)

/-- Mapping real polynomials into `ℂ[X]` preserves parity. -/
lemma hasParity_map_real_complex {d : ℕ} {P : ℝ[X]} (hP : HasParity d P) :
    HasParity d (P.map (algebraMap ℝ ℂ)) := by
  intro k hk; simp [Polynomial.coeff_map, hP k hk]

/-- A real polynomial has parity $d \bmod 2$ iff $P(-x) = (-1)^d P(x)$ for all $x \in \mathbb{R}$.
-/
theorem hasParity_iff_eval_neg_real {d : ℕ} {P : ℝ[X]} :
    HasParity d P ↔ ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x := by
  constructor
  · intro hP x
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k % 2 = d % 2
    · have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ d := by
        rw [← Nat.div_add_mod k 2, ← Nat.div_add_mod d 2, hk]
        simp [pow_add, pow_mul]
      calc P.coeff k * (-x) ^ k = P.coeff k * ((-1 : ℝ) ^ k * x ^ k) := by
            rw [neg_eq_neg_one_mul, mul_pow]
        _ = (-1 : ℝ) ^ d * (P.coeff k * x ^ k) := by rw [hpow]; ring
    · simp [hP k hk]
  · intro heval
    have hpoly : P.comp (-X) = C ((-1 : ℝ) ^ d) * P := by
      apply Polynomial.funext
      intro x
      simp [Polynomial.eval_comp, heval x]
    intro k hk
    have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff k) hpoly
    have hlhs : (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
      have hcomp_neg : ∀ q : ℝ[X], (q.comp (-X)).coeff k = (-1 : ℝ) ^ k * q.coeff k := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          rw [Polynomial.add_comp, Polynomial.coeff_add, hp₁, hp₂, Polynomial.coeff_add, mul_add]
        | monomial n a =>
          rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow]
          have hc1 : ((-1 : ℝ[X]) ^ n) = C ((-1 : ℝ) ^ n) := by simp
          rw [hc1, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_monomial]
          by_cases hkn : k = n
          · subst hkn; simp [mul_comm]
          · simp [hkn]
      exact hcomp_neg P
    rw [hlhs, Polynomial.coeff_C_mul] at hcoeff
    have hneq : (-1 : ℝ) ^ k ≠ (-1 : ℝ) ^ d := by
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1 <;>
        rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
      · exact absurd (hk0.trans hd0.symm) hk
      · rw [← Nat.div_add_mod k 2, ← Nat.div_add_mod d 2, hk0, hd1]
        norm_num [pow_add, pow_mul]
      · rw [← Nat.div_add_mod k 2, ← Nat.div_add_mod d 2, hk1, hd0]
        norm_num [pow_add, pow_mul]
      · exact absurd (hk1.trans hd1.symm) hk
    by_contra hc
    exact hneq (mul_right_cancel₀ hc hcoeff)

/-! ### Real Palindromic Fejér--Riesz Factorization -/

private def IsPalindromic (d : ℕ) (H : ℝ[X]) : Prop :=
  H.natDegree ≤ 2 * d ∧ ∀ k ≤ 2 * d, H.coeff k = H.coeff (2 * d - k)

private lemma eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]

private lemma isPalindromic_eval_inv {d : ℕ} {H : ℝ[X]} (hpal : IsPalindromic d H)
    {z : ℂ} (hz : z ≠ 0) :
    z ^ (2 * d) * (H.map (algebraMap ℝ ℂ)).eval z⁻¹ = (H.map (algebraMap ℝ ℂ)).eval z := by
  have hdeg : (H.map (algebraMap ℝ ℂ)).natDegree ≤ 2 * d :=
    Polynomial.natDegree_map_le.trans hpal.1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦ (H.map (algebraMap ℝ ℂ)).coeff k * z ^ k) (2 * d + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have href : 2 * d + 1 - 1 - k = 2 * d - k := by omega
  rw [href, Polynomial.coeff_map, Polynomial.coeff_map, hpal.2 k hk_le]
  have hpow : z ^ (2 * d) * (z⁻¹) ^ k = z ^ (2 * d - k) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero k hz), ← pow_add,
      Nat.sub_add_cancel hk_le]
  calc z ^ (2 * d) * ((algebraMap ℝ ℂ) (H.coeff (2 * d - k)) * (z⁻¹) ^ k)
      = (algebraMap ℝ ℂ) (H.coeff (2 * d - k)) * (z ^ (2 * d) * (z⁻¹) ^ k) := by ring
    _ = (algebraMap ℝ ℂ) (H.coeff (2 * d - k)) * z ^ (2 * d - k) := by rw [hpow]

private lemma isPalindromic_eval_unitCircle_real {d : ℕ} {H : ℝ[X]} (hpal : IsPalindromic d H)
    (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))) =
    Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hz_conj : starRingEnd ℂ z = z⁻¹ := by
    simp only [z, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      Complex.exp_neg]
  have hzd : Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) = (z ^ d)⁻¹ := by
    simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
  have hzd_conj : starRingEnd ℂ (z ^ d)⁻¹ = z ^ d := by
    rw [map_inv₀, map_pow, hz_conj, inv_pow, inv_inv]
  have heval_conj : starRingEnd ℂ ((H.map (algebraMap ℝ ℂ)).eval z) =
      (H.map (algebraMap ℝ ℂ)).eval z⁻¹ := by
    have hmap : (H.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = H.map (algebraMap ℝ ℂ) := by
      rw [Polynomial.map_map]; congr 1; ext x; simp
    rw [← hz_conj, ← Polynomial.eval_map_apply, hmap]
  rw [hzd, map_mul, hzd_conj, heval_conj]
  have hinv := isPalindromic_eval_inv hpal hz
  have h2d : z ^ (2 * d) = z ^ d * z ^ d := by rw [two_mul, pow_add]
  have hzd0 : z ^ d ≠ 0 := pow_ne_zero d hz
  apply mul_left_cancel₀ hzd0
  calc z ^ d * (z ^ d * (H.map (algebraMap ℝ ℂ)).eval z⁻¹)
      = z ^ (2 * d) * (H.map (algebraMap ℝ ℂ)).eval z⁻¹ := by rw [h2d, mul_assoc]
    _ = (H.map (algebraMap ℝ ℂ)).eval z := hinv
    _ = z ^ d * ((z ^ d)⁻¹ * (H.map (algebraMap ℝ ℂ)).eval z) := by
          rw [← mul_assoc, mul_inv_cancel₀ hzd0, one_mul]

private lemma isPalindromic_eval_unitCircle_eq_ofReal {d : ℕ} {H : ℝ[X]}
    (hpal : IsPalindromic d H) (θ : ℝ) :
    Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
    ((Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (isPalindromic_eval_unitCircle_real hpal θ)).symm

private lemma isPalindromic_div {d m : ℕ} {H q H' : ℝ[X]} (hm : m ≤ d)
    (hH : IsPalindromic d H) (hq : IsPalindromic m q) (hq0 : q.coeff 0 ≠ 0)
    (hmul : H = q * H') : IsPalindromic (d - m) H' := by
  have hq_deg : q.natDegree = 2 * m := by
    apply le_antisymm hq.1
    apply Polynomial.le_natDegree_of_ne_zero
    rw [← Nat.sub_zero (2 * m), ← hq.2 0 (Nat.zero_le _)]
    exact hq0
  have hq_ne : q ≠ 0 := by intro h; rw [h] at hq0; exact hq0 rfl
  by_cases hH'0 : H' = 0
  · refine ⟨by simp [hH'0], fun k _ ↦ by simp [hH'0]⟩
  have hH'_deg : H'.natDegree ≤ 2 * (d - m) := by
    have hdeg := Polynomial.natDegree_mul hq_ne hH'0
    rw [← hmul, hq_deg] at hdeg
    have := hH.1
    omega
  refine ⟨hH'_deg, ?_⟩
  have hrev_eq : ∀ r : ℝ, r ≠ 0 → q.eval r ≠ 0 →
      r ^ (2 * (d - m)) * H'.eval r⁻¹ = H'.eval r := by
    intro r hr hqr
    have h1 := isPalindromic_eval_inv hH (Complex.ofReal_ne_zero.mpr hr)
    have h2 := isPalindromic_eval_inv hq (Complex.ofReal_ne_zero.mpr hr)
    rw [hmul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul] at h1
    have hpow : (r : ℂ) ^ (2 * d) = (r : ℂ) ^ (2 * m) * (r : ℂ) ^ (2 * (d - m)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, show (r : ℂ) ^ (2 * m) * (r : ℂ) ^ (2 * (d - m)) *
        ((q.map (algebraMap ℝ ℂ)).eval (r : ℂ)⁻¹ * (H'.map (algebraMap ℝ ℂ)).eval (r : ℂ)⁻¹) =
        ((r : ℂ) ^ (2 * m) * (q.map (algebraMap ℝ ℂ)).eval (r : ℂ)⁻¹) *
        ((r : ℂ) ^ (2 * (d - m)) * (H'.map (algebraMap ℝ ℂ)).eval (r : ℂ)⁻¹) by ring, h2] at h1
    have hqr' : (q.map (algebraMap ℝ ℂ)).eval (r : ℂ) ≠ 0 := by
      rw [eval_map_ofReal]; exact Complex.ofReal_ne_zero.mpr hqr
    have hcancel := mul_left_cancel₀ hqr' h1
    rw [← Complex.ofReal_inv, eval_map_ofReal, eval_map_ofReal] at hcancel
    exact_mod_cast hcancel
  let P_rev : ℝ[X] := ∑ k ∈ Finset.range (2 * (d - m) + 1),
    C (H'.coeff (2 * (d - m) - k)) * X ^ k
  have hP_rev_eval : ∀ r : ℝ, r ≠ 0 → P_rev.eval r = r ^ (2 * (d - m)) * H'.eval r⁻¹ := by
    intro r hr
    simp only [P_rev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hH'_deg), Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun k ↦ H'.coeff (2 * (d - m) - k) * r ^ k) (2 * (d - m) + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ 2 * (d - m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : 2 * (d - m) + 1 - 1 - k = 2 * (d - m) - k := by omega
    have hsub2 : 2 * (d - m) - (2 * (d - m) - k) = k := by omega
    rw [hsub1, hsub2, inv_pow, ← div_eq_mul_inv]
    have hpow : r ^ (2 * (d - m)) / r ^ k = r ^ (2 * (d - m) - k) := by
      rw [div_eq_iff (pow_ne_zero k hr), ← pow_add, Nat.sub_add_cancel hk_le]
    calc H'.coeff k * r ^ (2 * (d - m) - k)
        = H'.coeff k * (r ^ (2 * (d - m)) / r ^ k) := by rw [hpow]
      _ = r ^ (2 * (d - m)) * (H'.coeff k / r ^ k) := by ring
  have hP_rev_eq : P_rev = H' := by
    have hinf : Set.Infinite {r : ℝ | r ≠ 0 ∧ q.eval r ≠ 0} := by
      have hfin : ({0} ∪ {r : ℝ | q.eval r = 0}).Finite := by
        refine (Set.finite_singleton (0 : ℝ)).union ?_
        have hsub : {r : ℝ | q.eval r = 0} ⊆ (q.roots.toFinset : Set ℝ) := by
          intro r hr
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne,
            Polynomial.IsRoot.def]
          exact hr
        exact (q.roots.toFinset.finite_toSet).subset hsub
      exact (Set.infinite_univ.sdiff hfin).mono fun r hr ↦ by
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, true_and, not_or] at hr
        exact hr
    have hdiff_zero : P_rev - H' = 0 := by
      by_contra hne
      have hroots_sub : {r : ℝ | r ≠ 0 ∧ q.eval r ≠ 0} ⊆ ((P_rev - H').roots.toFinset : Set ℝ) := by
        intro r ⟨hr0, hqr⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
        rw [hP_rev_eval r hr0, hrev_eq r hr0 hqr]
      exact hinf (((P_rev - H').roots.toFinset.finite_toSet).subset hroots_sub)
    exact sub_eq_zero.mp hdiff_zero
  intro k hk
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k) hP_rev_eq
  simp only [P_rev, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_of_le hk, ↓reduceIte] at hcoeff
  exact hcoeff.symm

private lemma deriv_eval_zero_of_unitCircle_min {d : ℕ} {H : ℝ[X]} (hpal : IsPalindromic d H)
    (hnn : ∀ θ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re)
    {θ₀ : ℝ}
    (hroot : (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0) :
    ((Polynomial.derivative H).map (algebraMap ℝ ℂ)).eval
      (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0 := by
  let fC : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
    (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))
  let fR : ℝ → ℝ := fun θ ↦ (fC θ).re
  have hfR_min : IsLocalMin fR θ₀ := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    have hf0 : fR θ₀ = 0 := by simp only [fR, fC, hroot, mul_zero, Complex.zero_re]
    rw [hf0]
    exact hnn θ
  have hderiv_re_zero : deriv fR θ₀ = 0 := hfR_min.deriv_eq_zero
  have hhasDeriv_exp1 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)))
      (Complex.exp (-Complex.I * (d : ℂ) * (θ₀ : ℂ)) * (-Complex.I * (d : ℂ))) θ₀ := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ -Complex.I * (d : ℂ) * (θ : ℂ))
        (-Complex.I * (d : ℂ)) θ₀ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ₀)).const_mul (-Complex.I * (d : ℂ))
    exact hlin.cexp
  have hhasDeriv_exp2 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
      (Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.I) θ₀ := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) Complex.I θ₀ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ₀)).const_mul Complex.I
    exact hlin.cexp
  have hhasDeriv_eval : HasDerivAt
      (fun θ : ℝ ↦ (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))))
      ((Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.I) *
        (Polynomial.derivative (H.map (algebraMap ℝ ℂ))).eval
          (Complex.exp (Complex.I * (θ₀ : ℂ)))) θ₀ := by
    have hcomp := (Polynomial.hasDerivAt (H.map (algebraMap ℝ ℂ))
      (Complex.exp (Complex.I * (θ₀ : ℂ)))).scomp θ₀ hhasDeriv_exp2
    simpa [Function.comp_def, smul_eq_mul] using hcomp
  have hhasDeriv_fC : HasDerivAt fC
      ((Complex.exp (-Complex.I * (d : ℂ) * (θ₀ : ℂ)) * (-Complex.I * (d : ℂ))) *
        (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ₀ : ℂ))) +
       Complex.exp (-Complex.I * (d : ℂ) * (θ₀ : ℂ)) *
        ((Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.I) *
          (Polynomial.derivative (H.map (algebraMap ℝ ℂ))).eval
            (Complex.exp (Complex.I * (θ₀ : ℂ))))) θ₀ :=
    hhasDeriv_exp1.mul hhasDeriv_eval
  rw [hroot, mul_zero, zero_add] at hhasDeriv_fC
  have hfC_eq : fC = fun θ ↦ (fR θ : ℂ) := by
    funext θ; exact isPalindromic_eval_unitCircle_eq_ofReal hpal θ
  have hhasDeriv_fR : HasDerivAt fR
      ((Complex.exp (-Complex.I * (d : ℂ) * (θ₀ : ℂ)) *
        ((Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.I) *
          (Polynomial.derivative (H.map (algebraMap ℝ ℂ))).eval
            (Complex.exp (Complex.I * (θ₀ : ℂ)))))).re θ₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hhasDeriv_fC
  have hhasDeriv_fC' : HasDerivAt fC (0 : ℂ) θ₀ := by
    have hr0 : HasDerivAt fR 0 θ₀ := by
      have hd := hhasDeriv_fR.deriv
      rw [hderiv_re_zero] at hd
      rwa [← hd] at hhasDeriv_fR
    rw [hfC_eq]
    simpa using hr0.ofReal_comp
  have hval_zero := hhasDeriv_fC.unique hhasDeriv_fC'
  have hcoeff_ne : Complex.exp (-Complex.I * (d : ℂ) * (θ₀ : ℂ)) *
      (Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  rw [← mul_assoc] at hval_zero
  have hder0 := (mul_eq_zero.mp hval_zero).resolve_left hcoeff_ne
  rwa [Polynomial.derivative_map] at hder0

private lemma real_dvd_of_complex_dvd {p q : ℝ[X]}
    (h : q.map (algebraMap ℝ ℂ) ∣ p.map (algebraMap ℝ ℂ)) : q ∣ p := by
  obtain ⟨r, hr⟩ := h
  let rRe : ℝ[X] := ∑ k ∈ Finset.range (r.natDegree + 1), C (r.coeff k).re * X ^ k
  have hrRe_coeff : ∀ k : ℕ, rRe.coeff k = (r.coeff k).re := by
    intro k
    simp only [rRe, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_re]
  refine ⟨rRe, ?_⟩
  ext n
  have hn := congrArg (fun f : ℂ[X] ↦ (f.coeff n).re) hr
  simp only [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_re,
    Polynomial.coeff_mul, Complex.re_sum] at hn ⊢
  rw [hn]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp [hrRe_coeff]

/-- Helper: if `g : ℝ → ℝ` is continuous and `g t ≥ 0` whenever `exp(I t) ∉ S` for a finite set
`S ⊆ ℂ`, then `g θ ≥ 0` for all `θ`. -/
private lemma nonneg_of_continuous_avoiding_finite {g : ℝ → ℝ} (hg : Continuous g)
    {S : Set ℂ} (hS : S.Finite)
    (hnn : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) ∉ S → 0 ≤ g t) (θ : ℝ) :
    0 ≤ g θ := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ θ + (1 : ℝ) / ((n : ℝ) + 2))
      Filter.atTop (nhds θ) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa using h1.const_add θ
  have hinj : Function.Injective
      (fun n : ℕ ↦ Complex.exp (Complex.I * ((θ + (1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ))) := by
    intro m n heq
    dsimp only at heq
    by_contra hmn
    set δ : ℝ := (1 : ℝ) / ((m : ℝ) + 2) - 1 / ((n : ℝ) + 2)
    have hdiv : Complex.exp (Complex.I * (δ : ℂ)) = 1 := by
      have hmul : Complex.exp (Complex.I * ((θ + 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (δ : ℂ)) =
          Complex.exp (Complex.I * ((θ + 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        have : Complex.I * ((θ + 1 / ((n : ℝ) + 2) : ℝ) : ℂ) + Complex.I * (δ : ℂ) =
            Complex.I * ((θ + 1 / ((m : ℝ) + 2) : ℝ) : ℂ) := by simp only [δ]; push_cast; ring
        rw [this, heq]
      exact (mul_eq_left₀ (Complex.exp_ne_zero _)).mp hmul
    have hcos : Real.cos δ = 1 := by
      have hre := congrArg Complex.re hdiv
      rw [mul_comm Complex.I (δ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      exact hre
    have hne0 : δ ≠ 0 := by
      intro h
      have h1 : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := sub_eq_zero.mp h
      have h2 := congrArg Inv.inv h1
      simp only [one_div, inv_inv] at h2
      exact hmn (by exact_mod_cast (by linarith : (m : ℝ) = n))
    have habs : |δ| < Real.pi := by
      have hm1 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
      have hm2 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hn1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      have hn2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]
    have hcos_lt : Real.cos |δ| < 1 := by
      calc Real.cos |δ| < Real.cos 0 :=
            Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
              ⟨abs_nonneg δ, habs.le⟩ (abs_pos.mpr hne0)
        _ = 1 := Real.cos_zero
    rw [Real.cos_abs] at hcos_lt
    linarith
  have hfin_bad : ((fun n : ℕ ↦
      Complex.exp (Complex.I * ((θ + 1 / ((n : ℝ) + 2) : ℝ) : ℂ))) ⁻¹' S).Finite :=
    hS.preimage (fun _ _ _ _ h ↦ hinj h)
  obtain ⟨N, hN⟩ := hfin_bad.bddAbove
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g (θ + 1 / ((n : ℝ) + 2)) := by
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hnn _ ?_⟩
    intro hmem
    have := hN hmem
    omega
  exact ge_of_tendsto (hg.continuousAt.tendsto.comp htend) hev

/-- Real palindromic Fejér--Riesz factorization: every real palindromic polynomial $H$ of order $2d$
with $e^{-i d \theta} H(e^{i\theta}) \ge 0$ for all $\theta \in \mathbb{R}$ factors as
$e^{-i d \theta} H(e^{i\theta}) = |G(e^{i\theta})|^2$ for some $G \in \mathbb{R}[X]$ with
$\deg G \le d$. -/
private theorem exists_real_palindromic_fejer_riesz :
    ∀ (d : ℕ) (H : ℝ[X]), IsPalindromic d H →
      (∀ θ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
        (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re) →
      ∃ G : ℝ[X], G.natDegree ≤ d ∧
        ∀ θ : ℝ, ‖(G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
          (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
            (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro H hpal hnn
    by_cases hH0 : H = 0
    · refine ⟨0, by simp, fun θ ↦ by simp [hH0]⟩
    cases d with
    | zero =>
      have hdeg0 : H.natDegree = 0 := Nat.eq_zero_of_le_zero hpal.1
      have hH_eq : H = C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : 0 ≤ H.coeff 0 := by
        have h0 := hnn 0; rw [hH_eq] at h0; simpa using h0
      refine ⟨C (Real.sqrt (H.coeff 0)), by simp, fun θ ↦ ?_⟩
      rw [hH_eq]; simp [Real.sq_sqrt hc0, abs_of_nonneg (Real.sqrt_nonneg _)]
    | succ d =>
      -- Case 0: `H.coeff 0 = 0`, factor out `X`
      by_cases h0 : H.coeff 0 = 0
      · obtain ⟨H₁, hH₁⟩ := Polynomial.X_dvd_iff.mpr h0
        have hpal₁ : IsPalindromic d H₁ := by
          have hH₁_ne : H₁ ≠ 0 := by intro h; rw [h, mul_zero] at hH₁; exact hH0 hH₁
          have hcoeff_2d2 : H.coeff (2 * (d + 1)) = 0 := by
            rw [← Nat.sub_zero (2 * (d + 1)), ← hpal.2 0 (Nat.zero_le _)]; exact h0
          have hdeg_lt : H.natDegree < 2 * (d + 1) := by
            apply lt_of_le_of_ne hpal.1
            intro heq
            exact (Polynomial.leadingCoeff_ne_zero.mpr hH0)
              (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff_2d2)
          have hdeg₁ : H₁.natDegree ≤ 2 * d := by
            have := Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ℝ)) hH₁_ne
            rw [← hH₁, Polynomial.natDegree_X] at this; omega
          refine ⟨hdeg₁, fun k hk ↦ ?_⟩
          have hk' := hpal.2 (k + 1) (by omega)
          have hsub : 2 * (d + 1) - (k + 1) = (2 * d - k) + 1 := by omega
          rw [hH₁, Polynomial.coeff_X_mul, hsub, Polynomial.coeff_X_mul] at hk'
          exact hk'
        have hnn₁ : ∀ θ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
            (H₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re := by
          intro θ
          have hstep := hnn θ
          rw [hH₁, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X,
            Polynomial.eval_X] at hstep
          have hexp : Complex.exp (-Complex.I * ((d + 1 : ℕ) : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ)) =
              Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rwa [← mul_assoc, hexp] at hstep
        obtain ⟨G, hGdeg, hGeq⟩ := ih d (Nat.lt_succ_self d) H₁ hpal₁ hnn₁
        refine ⟨G, hGdeg.trans (Nat.le_succ d), fun θ ↦ ?_⟩
        rw [hGeq θ, hH₁, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X,
          Polynomial.eval_X]
        have hexp : Complex.exp (-Complex.I * ((d + 1 : ℕ) : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (θ : ℂ)) =
            Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← mul_assoc, hexp]
      -- Now `H.coeff 0 ≠ 0`, so `deg H = 2 * (d + 1)` and `H_ℂ` has a nonzero root `r`
      have hdegH : H.natDegree = 2 * (d + 1) := by
        apply le_antisymm hpal.1
        apply Polynomial.le_natDegree_of_ne_zero
        rw [← Nat.sub_zero (2 * (d + 1)), ← hpal.2 0 (Nat.zero_le _)]; exact h0
      have hdegHC : (H.map (algebraMap ℝ ℂ)).degree > 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.degree_eq_natDegree hH0, hdegH]
        exact_mod_cast (by omega : 0 < 2 * (d + 1))
      obtain ⟨r, hr⟩ := Complex.exists_root hdegHC
      have hr0 : r ≠ 0 := by
        intro h
        rw [h, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_map] at hr
        exact h0 (by simpa using hr)
      by_cases hrim : r.im = 0
      · -- Case A/B: real root `a = r.re ≠ 0`
        let a : ℝ := r.re
        have hr_eq : r = (a : ℂ) := Complex.ext rfl (by simp [a, hrim])
        have ha0 : a ≠ 0 := fun h ↦ hr0 (by rw [hr_eq, h]; simp)
        have hroot_a : H.eval a = 0 := by
          have := hr; rw [Polynomial.IsRoot.def, hr_eq, eval_map_ofReal] at this
          exact_mod_cast this
        let q : ℝ[X] := C (-a) * ((X - C a) * (X - C a⁻¹))
        have hq_expand : q = C (-a) * X ^ 2 + C (1 + a ^ 2) * X + C (-a) := by
          have hinv : C a * C a⁻¹ = (1 : ℝ[X]) := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
          have hmid : -(C (-a) * (C a * X)) - C (-a) * (X * C a⁻¹) = C (1 + a ^ 2) * X := by
            ext k
            simp only [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
              Polynomial.coeff_mul_C, Polynomial.coeff_X, mul_ite, mul_one, mul_zero]
            split_ifs with hk
            · field_simp [ha0]; ring
            · ring
          calc q = C (-a) * X ^ 2 + (-(C (-a) * (C a * X)) - C (-a) * (X * C a⁻¹)) +
                  C (-a) * (C a * C a⁻¹) := by simp only [q]; ring
            _ = C (-a) * X ^ 2 + C (1 + a ^ 2) * X + C (-a) := by rw [hmid, hinv, mul_one]
        have hq_pal : IsPalindromic 1 q := by
          rw [hq_expand]
          refine ⟨?_, fun k hk ↦ ?_⟩
          · have h1 : (C (-a) * X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            have h2 : (C (1 + a ^ 2) * X : ℝ[X]).natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            have h3 := Polynomial.natDegree_add_le (C (-a) * X ^ 2) (C (1 + a ^ 2) * X)
            have h4 := Polynomial.natDegree_add_le
              (C (-a) * X ^ 2 + C (1 + a ^ 2) * X) (C (-a))
            simp only [Polynomial.natDegree_C] at h4
            omega
          · interval_cases k <;>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                Polynomial.coeff_X, Polynomial.coeff_C] <;>
              norm_num
        have hq_coeff0 : q.coeff 0 ≠ 0 := by rw [hq_expand]; simp [ha0]
        have hq_dvd : q ∣ H := by
          have hdvd_pair : (X - C a) * (X - C a⁻¹) ∣ H := by
            by_cases ha_eq : a = a⁻¹
            · have ha_sq : a ^ 2 = 1 := by
                have := congrArg (fun x ↦ x * a) ha_eq; rw [inv_mul_cancel₀ ha0] at this; nlinarith
              let θ₀ : ℝ := if a = 1 then 0 else Real.pi
              have hexp_θ₀ : Complex.exp (Complex.I * (θ₀ : ℂ)) = (a : ℂ) := by
                rcases sq_eq_one_iff.mp ha_sq with ha1 | ha1
                · simp [θ₀, ha1]
                · simp only [θ₀, ha1, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte,
                    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, Complex.ofReal_neg,
                    Complex.ofReal_one]
              have hder0C := deriv_eval_zero_of_unitCircle_min hpal hnn
                (show (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0 by
                  rw [hexp_θ₀, ← hr_eq]; exact hr)
              rw [hexp_θ₀, eval_map_ofReal] at hder0C
              have hder0 : (Polynomial.derivative H).eval a = 0 := by exact_mod_cast hder0C
              rw [← ha_eq, ← sq]
              obtain ⟨H₁, hH₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_a
              have hder1 : H₁.eval a = 0 := by
                have hd := congrArg Polynomial.derivative hH₁
                rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
                have hev := congrArg (fun p : ℝ[X] ↦ p.eval a) hd
                simp [hder0] at hev; exact hev.symm
              obtain ⟨H₂, hH₂⟩ := Polynomial.dvd_iff_isRoot.mpr hder1
              exact ⟨H₂, by rw [hH₁, hH₂]; ring⟩
            · have hroot_inv : H.eval a⁻¹ = 0 := by
                have hinv := isPalindromic_eval_inv hpal hr0
                rw [hr_eq, ← Complex.ofReal_inv, eval_map_ofReal, eval_map_ofReal, hroot_a,
                  Complex.ofReal_zero] at hinv
                have h0' := (mul_eq_zero.mp hinv).resolve_left
                  (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha0))
                exact_mod_cast h0'
              obtain ⟨H₁, hH₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_a
              have hroot_inv1 : H₁.eval a⁻¹ = 0 := by
                have hev := congrArg (fun p : ℝ[X] ↦ p.eval a⁻¹) hH₁
                simp only [hroot_inv, Polynomial.eval_mul, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] at hev
                exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr (Ne.symm ha_eq))
              obtain ⟨H₂, hH₂⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_inv1
              exact ⟨H₂, by rw [hH₁, hH₂]; ring⟩
          obtain ⟨H', hH'⟩ := hdvd_pair
          refine ⟨C (-a⁻¹) * H', ?_⟩
          have hcancel : C (-a) * C (-a⁻¹) = (1 : ℝ[X]) := by
            rw [← map_mul]; simp [mul_inv_cancel₀ ha0]
          calc H = (X - C a) * (X - C a⁻¹) * H' := hH'
            _ = (C (-a) * C (-a⁻¹)) * ((X - C a) * (X - C a⁻¹) * H') := by rw [hcancel, one_mul]
            _ = q * (C (-a⁻¹) * H') := by simp only [q]; ring
        obtain ⟨H', hH'⟩ := hq_dvd
        have hpal' : IsPalindromic d H' := by
          simpa using isPalindromic_div (Nat.succ_le_succ (Nat.zero_le d)) hpal hq_pal hq_coeff0 hH'
        have hq_unit : ∀ θ : ℝ,
            Complex.exp (-Complex.I * (θ : ℂ)) *
              (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
            (‖Complex.exp (Complex.I * (θ : ℂ)) - (a : ℂ)‖ ^ 2 : ℂ) := by
          intro θ
          set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
          have hz_conj : starRingEnd ℂ z = z⁻¹ := by
            simp only [z, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
              neg_mul, Complex.exp_neg]
          have hnorm : ((‖z - (a : ℂ)‖ ^ 2 : ℝ) : ℂ) = (z - (a : ℂ)) * (z⁻¹ - (a : ℂ)) := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; simp [hz_conj]
          rw [Complex.ofReal_pow] at hnorm
          rw [hnorm, hq_expand, show Complex.exp (-Complex.I * (θ : ℂ)) = z⁻¹ by
            simp [z, ← Complex.exp_neg]]
          have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
          have hzz' : z * z⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Complex.coe_algebraMap]
          push_cast
          calc z⁻¹ * (-↑a * z ^ 2 + (1 + ↑a ^ 2) * z + -↑a)
              = -(↑a) * (z⁻¹ * z) * z + (1 + ↑a ^ 2) * (z⁻¹ * z) - ↑a * z⁻¹ := by ring
            _ = (z - ↑a) * (z⁻¹ - ↑a) := by rw [hzz]; linear_combination -hzz'
        have hfactor_re : ∀ θ : ℝ,
            (Complex.exp (-Complex.I * ((d + 1 : ℕ) : ℂ) * (θ : ℂ)) *
              (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re =
            ‖Complex.exp (Complex.I * (θ : ℂ)) - (a : ℂ)‖ ^ 2 *
            (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
              (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re := by
          intro θ
          have hexp : Complex.exp (-Complex.I * ((d + 1 : ℕ) : ℂ) * (θ : ℂ)) =
              Complex.exp (-Complex.I * (θ : ℂ)) *
                Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hH', Polynomial.map_mul, Polynomial.eval_mul, hexp,
            show Complex.exp (-Complex.I * ↑θ) * Complex.exp (-Complex.I * ↑d * ↑θ) *
              ((q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ)) *
               (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ))) =
              (Complex.exp (-Complex.I * ↑θ) *
                (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ))) *
              (Complex.exp (-Complex.I * ↑d * ↑θ) *
                (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ))) by ring,
            hq_unit θ, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        have hnn' : ∀ θ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
            (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re := by
          refine nonneg_of_continuous_avoiding_finite (by fun_prop)
            (Set.finite_singleton (a : ℂ)) ?_
          intro t ht
          have hpos : 0 < ‖Complex.exp (Complex.I * (t : ℂ)) - (a : ℂ)‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Set.notMem_singleton_iff.mp ht)))
          have hprod := hnn t; rw [hfactor_re t] at hprod
          exact nonneg_of_mul_nonneg_right hprod hpos
        obtain ⟨G', hG'deg, hG'eq⟩ := ih d (Nat.lt_succ_self d) H' hpal' hnn'
        refine ⟨(X - C a) * G', ?_, fun θ ↦ ?_⟩
        · calc ((X - C a) * G').natDegree ≤ (X - C a).natDegree + G'.natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 + d := by simp [hG'deg]
            _ = d + 1 := by omega
        · rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            Complex.coe_algebraMap, norm_mul, mul_pow, hG'eq θ, hfactor_re θ]
      · -- Case C/D: non-real root `r` (`r.im ≠ 0`)
        have hr_ne_conj : r ≠ starRingEnd ℂ r := by
          intro h; have him := congrArg Complex.im h; simp at him; exact hrim (by linarith)
        let p : ℝ[X] := X ^ 2 - C (2 * r.re) * X + C (Complex.normSq r)
        let pRev : ℝ[X] := C (Complex.normSq r) * X ^ 2 - C (2 * r.re) * X + 1
        let q : ℝ[X] := p * pRev
        have hp_map : p.map (algebraMap ℝ ℂ) = (X - C r) * (X - C (starRingEnd ℂ r)) := by
          simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
          have hsum : r + starRingEnd ℂ r = ((2 * r.re : ℝ) : ℂ) := by
            rw [Complex.add_conj]
          have hprod : r * starRingEnd ℂ r = (Complex.normSq r : ℂ) := Complex.mul_conj r
          calc X ^ 2 - C ((2 * r.re : ℝ) : ℂ) * X + C (Complex.normSq r : ℂ)
              = X ^ 2 - C (r + starRingEnd ℂ r) * X + C (r * starRingEnd ℂ r) := by
                  rw [hsum, hprod]
            _ = (X - C r) * (X - C (starRingEnd ℂ r)) := by simp only [map_add, map_mul]; ring
        have hnsq_pos : 0 < Complex.normSq r := Complex.normSq_pos.mpr hr0
        have hnsq_ne : Complex.normSq r ≠ 0 := ne_of_gt hnsq_pos
        have hpRev_map : pRev.map (algebraMap ℝ ℂ) =
            C (Complex.normSq r : ℂ) * ((X - C r⁻¹) * (X - C (starRingEnd ℂ r)⁻¹)) := by
          simp only [pRev, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
            Complex.coe_algebraMap]
          have hrinv : r⁻¹ = (Complex.normSq r : ℂ)⁻¹ * starRingEnd ℂ r := by
            rw [Complex.inv_def, Complex.ofReal_inv]; ring
          have hcrinv : (starRingEnd ℂ r)⁻¹ = (Complex.normSq r : ℂ)⁻¹ * r := by
            rw [← map_inv₀, hrinv, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]
          have hnsqC : (Complex.normSq r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq_ne
          have hsum : (Complex.normSq r : ℂ) * (r⁻¹ + (starRingEnd ℂ r)⁻¹) =
              ((2 * r.re : ℝ) : ℂ) := by
            rw [hrinv, hcrinv]
            calc (Complex.normSq r : ℂ) *
                  ((Complex.normSq r : ℂ)⁻¹ * starRingEnd ℂ r + (Complex.normSq r : ℂ)⁻¹ * r)
                = ((Complex.normSq r : ℂ) * (Complex.normSq r : ℂ)⁻¹) *
                    (r + starRingEnd ℂ r) := by ring
              _ = r + starRingEnd ℂ r := by rw [mul_inv_cancel₀ hnsqC, one_mul]
              _ = ((2 * r.re : ℝ) : ℂ) := by rw [Complex.add_conj]
          have hprod : (Complex.normSq r : ℂ) * (r⁻¹ * (starRingEnd ℂ r)⁻¹) = 1 := by
            rw [← mul_inv, Complex.mul_conj r, mul_inv_cancel₀ hnsqC]
          calc C (Complex.normSq r : ℂ) * X ^ 2 - C ((2 * r.re : ℝ) : ℂ) * X + 1
              = C (Complex.normSq r : ℂ) * X ^ 2 -
                  C ((Complex.normSq r : ℂ) * (r⁻¹ + (starRingEnd ℂ r)⁻¹)) * X +
                  C ((Complex.normSq r : ℂ) * (r⁻¹ * (starRingEnd ℂ r)⁻¹)) := by
                  rw [hsum, hprod, map_one]
            _ = C (Complex.normSq r : ℂ) * ((X - C r⁻¹) * (X - C (starRingEnd ℂ r)⁻¹)) := by
                  simp only [map_add, map_mul]; ring
        have hq_dvd : q ∣ H := by
          apply real_dvd_of_complex_dvd
          rw [Polynomial.map_mul, hp_map, hpRev_map]
          have hHC_r : (H.map (algebraMap ℝ ℂ)).IsRoot r := hr
          have hHC_cr : (H.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ r) := by
            rw [Polynomial.IsRoot.def]
            have hconj := congrArg (starRingEnd ℂ) (Polynomial.IsRoot.def.mp hr)
            rw [map_zero, ← Polynomial.eval_map_apply] at hconj
            have hmap : (H.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = H.map (algebraMap ℝ ℂ) := by
              rw [Polynomial.map_map]; congr 1; ext x; simp
            rwa [hmap] at hconj
          have hHC_rinv : (H.map (algebraMap ℝ ℂ)).IsRoot r⁻¹ := by
            rw [Polynomial.IsRoot.def]
            have hinv := isPalindromic_eval_inv hpal hr0
            rw [Polynomial.IsRoot.def.mp hr] at hinv
            exact (mul_eq_zero.mp hinv).resolve_left (pow_ne_zero _ hr0)
          have hHC_crinv : (H.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ r)⁻¹ := by
            rw [Polynomial.IsRoot.def]
            have hcr0 : starRingEnd ℂ r ≠ 0 := (_root_.map_ne_zero _).mpr hr0
            have hinv := isPalindromic_eval_inv hpal hcr0
            rw [Polynomial.IsRoot.def.mp hHC_cr] at hinv
            exact (mul_eq_zero.mp hinv).resolve_left (pow_ne_zero _ hcr0)
          have hC_unit : IsUnit (C (Complex.normSq r : ℂ) : ℂ[X]) :=
            Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hnsq_ne))
          rw [show (X - C r) * (X - C (starRingEnd ℂ r)) *
              (C (Complex.normSq r : ℂ) * ((X - C r⁻¹) * (X - C (starRingEnd ℂ r)⁻¹))) =
              C (Complex.normSq r : ℂ) * ((X - C r) * (X - C (starRingEnd ℂ r)) *
                (X - C r⁻¹) * (X - C (starRingEnd ℂ r)⁻¹)) by ring]
          refine hC_unit.mul_left_dvd.mpr ?_
          by_cases hnorm1 : Complex.normSq r = 1
          · have hrinv_eq : r⁻¹ = starRingEnd ℂ r := by rw [Complex.inv_def, hnorm1]; simp
            have hcrinv_eq : (starRingEnd ℂ r)⁻¹ = r := by rw [← hrinv_eq, inv_inv]
            rw [hrinv_eq, hcrinv_eq]
            have hnorm_eq1 : ‖r‖ = 1 := by
              have hsq : ‖r‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnorm1]
              nlinarith [norm_nonneg r]
            let θ₀ : ℝ := Complex.arg r
            have hexp_θ₀ : Complex.exp (Complex.I * (θ₀ : ℂ)) = r := by
              have h := Complex.norm_mul_exp_arg_mul_I r
              rw [hnorm_eq1, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h; exact h
            have hder_r : (Polynomial.derivative (H.map (algebraMap ℝ ℂ))).eval r = 0 := by
              have hd0 := deriv_eval_zero_of_unitCircle_min hpal hnn (hexp_θ₀.symm ▸ hr)
              rwa [hexp_θ₀, ← Polynomial.derivative_map] at hd0
            have hder_cr : (Polynomial.derivative (H.map (algebraMap ℝ ℂ))).eval
                (starRingEnd ℂ r) = 0 := by
              have hexp_neg : Complex.exp (Complex.I * ((-θ₀ : ℝ) : ℂ)) = starRingEnd ℂ r := by
                rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, hexp_θ₀, hrinv_eq]
              have hd0 := deriv_eval_zero_of_unitCircle_min hpal hnn (hexp_neg.symm ▸ hHC_cr)
              rwa [hexp_neg, ← Polynomial.derivative_map] at hd0
            have hdvd_sq : ∀ w : ℂ, (H.map (algebraMap ℝ ℂ)).IsRoot w →
                (Polynomial.derivative (H.map (algebraMap ℝ ℂ))).eval w = 0 →
                (X - C w) ^ 2 ∣ H.map (algebraMap ℝ ℂ) := by
              intro w hw hdw
              obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hw
              have hQ₁_w : Q₁.eval w = 0 := by
                have hd := congrArg Polynomial.derivative hQ₁
                rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
                have hev := congrArg (fun f : ℂ[X] ↦ f.eval w) hd
                simp only [hdw, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
                exact hev.symm
              obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_w
              exact ⟨Q₂, by rw [hQ₁, hQ₂]; ring⟩
            have hcop : IsCoprime ((X - C r) ^ 2) ((X - C (starRingEnd ℂ r)) ^ 2) :=
              (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
                (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hr_ne_conj))).pow
            have hmul_dvd := hcop.mul_dvd (hdvd_sq r hHC_r hder_r)
              (hdvd_sq (starRingEnd ℂ r) hHC_cr hder_cr)
            rwa [show (X - C r) * (X - C (starRingEnd ℂ r)) * (X - C (starRingEnd ℂ r)) *
                (X - C r) = (X - C r) ^ 2 * (X - C (starRingEnd ℂ r)) ^ 2 by ring]
          · have hne_nsq : ∀ w : ℂ, Complex.normSq w = Complex.normSq r →
                w ≠ r⁻¹ ∧ w ≠ (starRingEnd ℂ r)⁻¹ := by
              intro w hw
              have hinv_nsq : Complex.normSq r⁻¹ ≠ Complex.normSq r := by
                rw [map_inv₀]; intro h
                have h2 : (Complex.normSq r) ^ 2 = 1 := by
                  have := congrArg (fun x ↦ x * Complex.normSq r) h
                  rw [inv_mul_cancel₀ hnsq_ne] at this; nlinarith
                exact hnorm1 (by nlinarith [hnsq_pos])
              exact ⟨fun heq ↦ hinv_nsq (heq ▸ hw), fun heq ↦ hinv_nsq (by
                have h2 : Complex.normSq (starRingEnd ℂ r)⁻¹ = Complex.normSq r⁻¹ := by
                  simp [Complex.normSq_conj]
                exact h2 ▸ heq ▸ hw)⟩
            have hcop_lin : ∀ a b : ℂ, a ≠ b → IsCoprime (X - C a) (X - C b) := fun a b hab ↦
              Polynomial.isCoprime_X_sub_C_of_isUnit_sub
                (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
            have h1 : (X - C r) * (X - C (starRingEnd ℂ r)) ∣ H.map (algebraMap ℝ ℂ) :=
              (hcop_lin _ _ hr_ne_conj).mul_dvd (Polynomial.dvd_iff_isRoot.mpr hHC_r)
                (Polynomial.dvd_iff_isRoot.mpr hHC_cr)
            have h2 : (X - C r) * (X - C (starRingEnd ℂ r)) * (X - C r⁻¹) ∣
                H.map (algebraMap ℝ ℂ) :=
              ((hcop_lin _ _ (hne_nsq r rfl).1).mul_left
                (hcop_lin _ _ (hne_nsq _ (Complex.normSq_conj r)).1)).mul_dvd h1
                (Polynomial.dvd_iff_isRoot.mpr hHC_rinv)
            exact (((hcop_lin _ _ (hne_nsq r rfl).2).mul_left
              (hcop_lin _ _ (hne_nsq _ (Complex.normSq_conj r)).2)).mul_left
              (hcop_lin _ _ (fun h ↦ hr_ne_conj (inv_injective h)))).mul_dvd h2
              (Polynomial.dvd_iff_isRoot.mpr hHC_crinv)
        have hq_coeff0 : q.coeff 0 ≠ 0 := by
          rw [show q = p * pRev from rfl, Polynomial.mul_coeff_zero]
          simp [p, pRev, hnsq_ne]
        have hp_deg : p.natDegree = 2 := by
          have h2 : (C (2 * r.re) * X : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
            have hle : (C (2 * r.re) * X : ℝ[X]).natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            rw [Polynomial.natDegree_X_pow]; omega
          have h3 : (X ^ 2 - C (2 * r.re) * X : ℝ[X]).natDegree = 2 := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, Polynomial.natDegree_X_pow]
          have h4 : (C (Complex.normSq r) : ℝ[X]).natDegree <
              (X ^ 2 - C (2 * r.re) * X : ℝ[X]).natDegree := by
            rw [h3, Polynomial.natDegree_C]; omega
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h4, h3]
        have hpRev_deg : pRev.natDegree = 2 := by
          have h1 : (C (Complex.normSq r) * X ^ 2 : ℝ[X]).natDegree = 2 := by
            rw [Polynomial.natDegree_C_mul hnsq_ne, Polynomial.natDegree_X_pow]
          have h2 : (C (2 * r.re) * X : ℝ[X]).natDegree <
              (C (Complex.normSq r) * X ^ 2 : ℝ[X]).natDegree := by
            have hle : (C (2 * r.re) * X : ℝ[X]).natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            omega
          have h3 : (C (Complex.normSq r) * X ^ 2 - C (2 * r.re) * X : ℝ[X]).natDegree = 2 := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
          have h4 : (1 : ℝ[X]).natDegree <
              (C (Complex.normSq r) * X ^ 2 - C (2 * r.re) * X : ℝ[X]).natDegree := by
            rw [h3, Polynomial.natDegree_one]; omega
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h4, h3]
        have hq_deg4 : q.natDegree = 4 := by
          have hp_ne : p ≠ 0 := by intro h; rw [h] at hp_deg; simp at hp_deg
          have hpRev_ne : pRev ≠ 0 := by intro h; rw [h] at hpRev_deg; simp at hpRev_deg
          rw [Polynomial.natDegree_mul hp_ne hpRev_ne, hp_deg, hpRev_deg]
        have hq_pal : IsPalindromic 2 q := by
          refine ⟨le_of_eq hq_deg4, ?_⟩
          have hp_c : ∀ k, p.coeff k = match k with
            | 0 => Complex.normSq r | 1 => -(2 * r.re) | 2 => 1 | _ => 0 := by
            intro k; rcases k with _ | _ | _ | k <;>
              simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] <;>
              norm_num
          have hpRev_c : ∀ k, pRev.coeff k = match k with
            | 0 => 1 | 1 => -(2 * r.re) | 2 => Complex.normSq r | _ => 0 := by
            intro k; rcases k with _ | _ | _ | k <;>
              simp only [pRev, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] <;>
              norm_num
          intro k hk
          interval_cases k <;>
            simp [q, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hp_c, hpRev_c] <;>
            ring
        obtain ⟨H', hH'⟩ := hq_dvd
        have hd_ge2 : 2 ≤ d + 1 := by
          have hH'_ne : H' ≠ 0 := by intro h; rw [h, mul_zero] at hH'; exact hH0 hH'
          have hq_ne : q ≠ 0 := by intro h; rw [h] at hq_deg4; simp at hq_deg4
          have hdeg_mul := Polynomial.natDegree_mul hq_ne hH'_ne
          rw [← hH', hdegH, hq_deg4] at hdeg_mul; omega
        have hpal' : IsPalindromic (d + 1 - 2) H' :=
          isPalindromic_div hd_ge2 hpal hq_pal hq_coeff0 hH'
        have hq_unit : ∀ θ : ℝ,
            Complex.exp (-Complex.I * (2 : ℂ) * (θ : ℂ)) *
              (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
            (‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 : ℂ) := by
          intro θ
          set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
          have hz_conj : starRingEnd ℂ z = z⁻¹ := by
            simp only [z, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
              neg_mul, Complex.exp_neg]
          have hrev_eval : Complex.exp (-Complex.I * (2 : ℂ) * (θ : ℂ)) *
              (pRev.map (algebraMap ℝ ℂ)).eval z =
              starRingEnd ℂ ((p.map (algebraMap ℝ ℂ)).eval z) := by
            have hz2 : Complex.exp (-Complex.I * (2 : ℂ) * (θ : ℂ)) = (z⁻¹) ^ 2 := by
              rw [inv_pow]; simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_neg]
              congr 1; push_cast; ring
            rw [hz2]
            have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
            simp only [p, pRev, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
              Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
              Complex.coe_algebraMap, map_add, map_sub, map_mul, map_pow,
              Complex.conj_ofReal, hz_conj]
            push_cast
            calc (z⁻¹) ^ 2 * ((Complex.normSq r : ℂ) * z ^ 2 - (2 : ℂ) * (r.re : ℂ) * z + 1)
                = (Complex.normSq r : ℂ) * (z⁻¹ * z) ^ 2 -
                    (2 : ℂ) * (r.re : ℂ) * (z⁻¹ * z) * z⁻¹ + (z⁻¹) ^ 2 := by ring
              _ = (z⁻¹) ^ 2 - (2 : ℂ) * (r.re : ℂ) * z⁻¹ + (Complex.normSq r : ℂ) := by
                    rw [hzz]; ring
          rw [Polynomial.map_mul, Polynomial.eval_mul, ← Complex.ofReal_pow,
            ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          calc Complex.exp (-Complex.I * 2 * ↑θ) *
                ((p.map (algebraMap ℝ ℂ)).eval z * (pRev.map (algebraMap ℝ ℂ)).eval z)
              = (p.map (algebraMap ℝ ℂ)).eval z *
                (Complex.exp (-Complex.I * 2 * ↑θ) * (pRev.map (algebraMap ℝ ℂ)).eval z) := by ring
            _ = (p.map (algebraMap ℝ ℂ)).eval z *
                starRingEnd ℂ ((p.map (algebraMap ℝ ℂ)).eval z) := by rw [hrev_eval]
        have hfactor_re : ∀ θ : ℝ,
            (Complex.exp (-Complex.I * ((d + 1 : ℕ) : ℂ) * (θ : ℂ)) *
              (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re =
            ‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 *
            (Complex.exp (-Complex.I * ((d + 1 - 2 : ℕ) : ℂ) * (θ : ℂ)) *
              (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re := by
          intro θ
          have hexp : Complex.exp (-Complex.I * ((d + 1 : ℕ) : ℂ) * (θ : ℂ)) =
              Complex.exp (-Complex.I * (2 : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * ((d + 1 - 2 : ℕ) : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1
            have hcast : ((d + 1 : ℕ) : ℂ) = (2 : ℂ) + ((d + 1 - 2 : ℕ) : ℂ) := by
              exact_mod_cast (by omega : d + 1 = 2 + (d + 1 - 2))
            rw [hcast]; ring
          rw [hH', Polynomial.map_mul, Polynomial.eval_mul, hexp,
            show Complex.exp (-Complex.I * 2 * ↑θ) *
                Complex.exp (-Complex.I * ((d + 1 - 2 : ℕ) : ℂ) * ↑θ) *
                ((q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ)) *
                 (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ))) =
              (Complex.exp (-Complex.I * 2 * ↑θ) *
                (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ))) *
              (Complex.exp (-Complex.I * ((d + 1 - 2 : ℕ) : ℂ) * ↑θ) *
                (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ↑θ))) by ring,
            hq_unit θ, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        have hnn' : ∀ θ : ℝ, 0 ≤ (Complex.exp (-Complex.I * ((d + 1 - 2 : ℕ) : ℂ) * (θ : ℂ)) *
            (H'.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re := by
          refine nonneg_of_continuous_avoiding_finite (by fun_prop)
            ((Set.finite_singleton (starRingEnd ℂ r)).insert r) ?_
          intro t ht
          have hp_ne : (p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (t : ℂ))) ≠ 0 := by
            rw [hp_map, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
            exact mul_ne_zero (sub_ne_zero.mpr ht.1) (sub_ne_zero.mpr ht.2)
          have hpos : 0 < ‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
          have hprod := hnn t; rw [hfactor_re t] at hprod
          exact nonneg_of_mul_nonneg_right hprod hpos
        obtain ⟨G', hG'deg, hG'eq⟩ := ih (d + 1 - 2) (by omega) H' hpal' hnn'
        refine ⟨p * G', ?_, fun θ ↦ ?_⟩
        · calc (p * G').natDegree ≤ p.natDegree + G'.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 2 + (d + 1 - 2) := Nat.add_le_add (le_of_eq hp_deg) hG'deg
            _ = d + 1 := by omega
        · rw [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, hG'eq θ, hfactor_re θ]

/-- Real trigonometric completion: given $P \in \mathbb{R}[X]$ of degree $\le d$, parity
$d \bmod 2$, and $|P(a)| \le 1$ on $[-1, 1]$, there exist real polynomials $C, B \in \mathbb{R}[X]$
of degrees $\le d, d - 1$ and parities $d, d - 1 \bmod 2$ with $P^2 + C^2 + (1 - X^2) B^2 = 1$. -/
theorem exists_real_qsp_completion {d : ℕ} (P : ℝ[X])
    (hdeg : P.natDegree ≤ d) (hpar : HasParity d P)
    (hbdd : ∀ a ∈ Set.Icc (-1 : ℝ) 1, |P.eval a| ≤ 1) :
    ∃ C_poly B_poly : ℝ[X],
      C_poly.natDegree ≤ d ∧ HasParity d C_poly ∧
      (d = 0 → B_poly = 0) ∧
      (0 < d → B_poly.natDegree ≤ d - 1 ∧ HasParity (d - 1) B_poly) ∧
      P ^ 2 + C_poly ^ 2 + (1 - X ^ 2) * B_poly ^ 2 = 1 := by
  let F : ℝ[X] := 1 - P ^ 2
  have hF_deg : F.natDegree ≤ 2 * d := by
    calc F.natDegree ≤ max (1 : ℝ[X]).natDegree (P ^ 2).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ 2 * d := by
          have hp2 : (P ^ 2).natDegree ≤ 2 * d :=
            Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hdeg)
          simp only [Polynomial.natDegree_one]; omega
  have hF_even : HasParity 0 F := by
    rw [hasParity_iff_eval_neg_real]
    intro x
    have hPneg := hasParity_iff_eval_neg_real.mp hpar x
    simp only [F, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, hPneg,
      pow_zero, one_mul, mul_pow]
    have hsq : ((-1 : ℝ) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsq, one_mul]
  have hF_nn : ∀ a ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ F.eval a := by
    intro a ha
    have h2 : (P.eval a) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hbdd a ha)]
    simp only [F, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]; linarith
  let H : ℝ[X] := ∑ m ∈ Finset.range (d + 1),
    C (F.coeff (2 * m) * ((4 : ℝ) ^ m)⁻¹) * (X + 1) ^ (2 * m) * X ^ (d - m)
  have hH_eval : ∀ θ : ℝ,
      Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
        (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
      ((F.eval (Real.cos (θ / 2)) : ℝ) : ℂ) := by
    intro θ
    set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hwd : Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) = (w ^ d)⁻¹ := by
      simp only [w, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
    have hcos_sq : (w + 1) ^ 2 / (4 * w) = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
      set u : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
      have hhalf : u * u = w := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hu_cos : (u + u⁻¹) / 2 = (Real.cos (θ / 2) : ℂ) := by
        have : Complex.cos ((θ / 2 : ℝ) : ℂ) = (u + u⁻¹) / 2 := by
          rw [Complex.cos]; simp only [u, ← Complex.exp_neg]; congr 1; ring_nf
        rw [← this, Complex.ofReal_cos]
      rw [← hhalf]
      calc (u * u + 1) ^ 2 / (4 * (u * u))
          = ((u + u⁻¹) / 2) ^ 2 := by field_simp [hu_ne]; ring
        _ = ((Real.cos (θ / 2) : ℂ)) ^ 2 := by rw [hu_cos]
        _ = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hF_sum : F.eval (Real.cos (θ / 2)) =
        ∑ m ∈ Finset.range (d + 1), F.coeff (2 * m) * (Real.cos (θ / 2) ^ 2) ^ m := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hF_deg)]
      have hsplit : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n + 1),
          F.coeff k * Real.cos (θ / 2) ^ k =
          ∑ m ∈ Finset.range (n + 1), F.coeff (2 * m) * (Real.cos (θ / 2) ^ 2) ^ m := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have h1 : 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 := by omega
          have hodd : F.coeff (2 * n + 1) = 0 := hF_even (2 * n + 1) (by omega)
          have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
          conv_rhs => rw [Finset.sum_range_succ]
          rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ihn, hodd, zero_mul, add_zero,
            h2, pow_mul]
      exact hsplit d
    rw [hF_sum, Complex.ofReal_sum, hwd]
    simp only [H, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow : (w ^ d)⁻¹ * w ^ (d - m) = (w ^ m)⁻¹ := by
      have hd_eq : w ^ d = w ^ m * w ^ (d - m) := by rw [← pow_add, Nat.add_sub_of_le hm_le]
      rw [hd_eq, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw_ne), mul_one]
    calc (w ^ d)⁻¹ * (((F.coeff (2 * m) : ℂ) * ((4 : ℂ) ^ m)⁻¹) * (w + 1) ^ (2 * m) * w ^ (d - m))
        = (F.coeff (2 * m) : ℂ) * (((4 : ℂ) ^ m)⁻¹ * (w + 1) ^ (2 * m) *
            ((w ^ d)⁻¹ * w ^ (d - m))) := by ring
      _ = (F.coeff (2 * m) : ℂ) * (((w + 1) ^ 2 / (4 * w)) ^ m) := by
            rw [hpow, pow_mul, div_pow, mul_pow, div_eq_mul_inv, mul_inv]; ring
      _ = (F.coeff (2 * m) : ℂ) * (((Real.cos (θ / 2) : ℂ) ^ 2) ^ m) := by
            rw [hcos_sq]; push_cast; rfl
  have hH_pal : IsPalindromic d H := by
    have hterm_deg : ∀ m ∈ Finset.range (d + 1),
        (C (F.coeff (2 * m) * ((4 : ℝ) ^ m)⁻¹) * (X + 1) ^ (2 * m) * X ^ (d - m)).natDegree ≤
          2 * d := by
      intro m hm
      have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by
        calc (X + 1 : ℝ[X]).natDegree ≤ max (X : ℝ[X]).natDegree (1 : ℝ[X]).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp
      calc (C (F.coeff (2 * m) * ((4 : ℝ) ^ m)⁻¹) * (X + 1) ^ (2 * m) * X ^ (d - m)).natDegree
          ≤ (C (F.coeff (2 * m) * ((4 : ℝ) ^ m)⁻¹) * (X + 1) ^ (2 * m)).natDegree +
              (X ^ (d - m) : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((X + 1) ^ (2 * m) : ℝ[X]).natDegree + (d - m) := by
              have := Polynomial.natDegree_C_mul_le (F.coeff (2 * m) * ((4 : ℝ) ^ m)⁻¹)
                ((X + 1) ^ (2 * m))
              simp only [Polynomial.natDegree_X_pow]; omega
        _ ≤ 2 * m * (X + 1 : ℝ[X]).natDegree + (d - m) := by
              have := Polynomial.natDegree_pow_le (p := (X + 1 : ℝ[X])) (n := 2 * m); omega
        _ ≤ 2 * m * 1 + (d - m) := Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
        _ ≤ 2 * d := by omega
    refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg, ?_⟩
    have hterm_pal : ∀ m ≤ d, ∀ k ≤ 2 * d,
        ((X + 1 : ℝ[X]) ^ (2 * m) * X ^ (d - m)).coeff k =
        ((X + 1 : ℝ[X]) ^ (2 * m) * X ^ (d - m)).coeff (2 * d - k) := by
      intro m hm k hk
      rw [mul_comm, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
      have hbin : ∀ j, ((X + 1 : ℝ[X]) ^ (2 * m)).coeff j = (Nat.choose (2 * m) j : ℝ) := by
        intro j; rw [add_comm, Polynomial.coeff_one_add_X_pow]
      split_ifs with h1 h2 h2
      · rw [hbin, hbin]
        by_cases hle : k - (d - m) ≤ 2 * m
        · have hsym : 2 * m - (k - (d - m)) = 2 * d - k - (d - m) := by omega
          rw [← Nat.choose_symm hle, hsym]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      · rw [hbin, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · rw [hbin, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · rfl
    intro k hk
    simp only [H, Polynomial.finsetSum_coeff, mul_assoc, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hterm_pal m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) k hk]
  have hH_nn : ∀ θ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))).re := by
    intro θ; rw [hH_eval θ, Complex.ofReal_re]
    exact hF_nn (Real.cos (θ / 2)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  obtain ⟨G, hGdeg, hGeq⟩ := exists_real_palindromic_fejer_riesz d H hH_pal hH_nn
  let C_poly : ℝ[X] := ∑ k ∈ Finset.range (d + 1),
    C (G.coeff k) * Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - (d : ℤ))
  let B_poly : ℝ[X] := ∑ k ∈ Finset.range (d + 1),
    C (G.coeff k) * Polynomial.Chebyshev.U ℝ (2 * (k : ℤ) - (d : ℤ) - 1)
  have hC_deg : C_poly.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (C (G.coeff k) * Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - (d : ℤ))).natDegree
        ≤ (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - (d : ℤ))).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ = (2 * (k : ℤ) - (d : ℤ)).natAbs := Polynomial.Chebyshev.natDegree_T ℝ _
      _ ≤ d := by omega
  have hC_par : HasParity d C_poly := by
    rw [hasParity_iff_eval_neg_real]
    intro x
    simp only [C_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_eval_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : ((2 * (k : ℤ) - (d : ℤ)).negOnePow : ℝ) = (-1 : ℝ) ^ d := by
      have h1 : (2 * (k : ℤ) - (d : ℤ)).negOnePow = (d : ℤ).negOnePow := by
        rw [show 2 * (k : ℤ) - (d : ℤ) = (d : ℤ) + 2 * ((k : ℤ) - (d : ℤ)) by ring,
          Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
      rw [h1, Int.negOnePow_def]; simp
    rw [hpow]; ring
  have hB0 : d = 0 → B_poly = 0 := by
    intro hd0; subst hd0; simp [B_poly, Polynomial.Chebyshev.U_neg_one]
  have hB_pos : 0 < d → B_poly.natDegree ≤ d - 1 ∧ HasParity (d - 1) B_poly := by
    intro hd
    refine ⟨?_, ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc (C (G.coeff k) * Polynomial.Chebyshev.U ℝ (2 * (k : ℤ) - (d : ℤ) - 1)).natDegree
          ≤ (Polynomial.Chebyshev.U ℝ (2 * (k : ℤ) - (d : ℤ) - 1)).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ = (2 * (k : ℤ) - (d : ℤ) - 1 + 1).natAbs - 1 := Polynomial.Chebyshev.natDegree_U ℝ _
        _ ≤ d - 1 := by omega
    · rw [hasParity_iff_eval_neg_real]
      intro x
      simp only [B_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hUneg : ∀ m : ℤ, (Polynomial.Chebyshev.U ℝ (m - 1)).eval (-x) =
          (m - 1).negOnePow * (Polynomial.Chebyshev.U ℝ (m - 1)).eval x := by
        intro m
        rcases lt_trichotomy m 0 with hm | rfl | hm
        · lift (-m) to ℕ using (by omega) with n hn
          have hm_eq : m = -(n : ℤ) := by omega
          rw [hm_eq, Polynomial.Chebyshev.U_neg_sub_one, Polynomial.eval_neg, Polynomial.eval_neg]
          have hU := Polynomial.Chebyshev.U_eval_neg (R := ℝ) (n - 1) x
          rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hU
          rw [hU]
          have hp : (-(n : ℤ) - 1).negOnePow = ((n : ℤ) - 1).negOnePow := by
            rw [show -(n : ℤ) - 1 = ((n : ℤ) - 1) + 2 * (-(n : ℤ)) by ring,
              Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
          rw [hp]; ring
        · simp [Polynomial.Chebyshev.U_neg_one]
        · lift (m - 1) to ℕ using (by omega) with n hn
          exact Polynomial.Chebyshev.U_eval_neg (R := ℝ) n x
      rw [hUneg (2 * (k : ℤ) - (d : ℤ))]
      have hpow : ((2 * (k : ℤ) - (d : ℤ) - 1).negOnePow : ℝ) = (-1 : ℝ) ^ (d - 1) := by
        have h1 : (2 * (k : ℤ) - (d : ℤ) - 1).negOnePow = ((d - 1 : ℕ) : ℤ).negOnePow := by
          rw [show 2 * (k : ℤ) - (d : ℤ) - 1 =
              ((d - 1 : ℕ) : ℤ) + 2 * ((k : ℤ) - (d : ℤ)) by omega,
            Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
        rw [h1, Int.negOnePow_def]; simp
      rw [hpow]; ring
  have heval_cos : ∀ θ : ℝ,
      (P.eval (Real.cos θ)) ^ 2 + (C_poly.eval (Real.cos θ)) ^ 2 +
        (1 - (Real.cos θ) ^ 2) * (B_poly.eval (Real.cos θ)) ^ 2 = 1 := by
    intro θ
    let z : ℂ := Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
      (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (2 * Complex.I * (θ : ℂ)))
    have hz_sum : z = ∑ k ∈ Finset.range (d + 1),
        (G.coeff k : ℂ) *
          Complex.exp (Complex.I * ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      simp only [z]
      have hGdegC : (G.map (algebraMap ℝ ℂ)).natDegree ≤ d :=
        Polynomial.natDegree_map_le.trans hGdeg
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hGdegC), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_map, Complex.coe_algebraMap, ← Complex.exp_nat_mul]
      calc Complex.exp (-Complex.I * ↑d * ↑θ) *
            ((G.coeff k : ℂ) * Complex.exp ((k : ℂ) * (2 * Complex.I * ↑θ)))
          = (G.coeff k : ℂ) * (Complex.exp (-Complex.I * ↑d * ↑θ) *
              Complex.exp ((k : ℂ) * (2 * Complex.I * ↑θ))) := by
              ring
        _ = (G.coeff k : ℂ) *
              Complex.exp (Complex.I * ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℂ) * ↑θ) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hz_re : z.re = C_poly.eval (Real.cos θ) := by
      rw [hz_sum, Complex.re_sum]
      simp only [C_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.Chebyshev.T_real_cos]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Complex.exp (Complex.I * ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp ((((2 * (k : ℤ) - (d : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    have hz_im : z.im = B_poly.eval (Real.cos θ) * Real.sin θ := by
      rw [hz_sum, Complex.im_sum]
      simp only [B_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Complex.exp (Complex.I * ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp ((((2 * (k : ℤ) - (d : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp, mul_assoc, Polynomial.Chebyshev.U_real_cos, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      congr 2; push_cast; ring
    have hz_norm : ‖z‖ ^ 2 = 1 - (P.eval (Real.cos θ)) ^ 2 := by
      have hexp_norm : ‖Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ))‖ = 1 := by
        have : -Complex.I * (d : ℂ) * (θ : ℂ) = ((-(d : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hG2 := hGeq (2 * θ)
      rw [hH_eval (2 * θ), Complex.ofReal_re, show (2 * θ) / 2 = θ by ring] at hG2
      have hexp2 : Complex.exp (2 * Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by congr 1; push_cast; ring
      simp only [z, norm_mul, hexp_norm, one_mul, hexp2, hG2, F, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow]
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsin2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsin2, show (Real.sin θ) ^ 2 * (B_poly.eval (Real.cos θ)) ^ 2 =
        (B_poly.eval (Real.cos θ) * Real.sin θ) ^ 2 by ring, ← hz_re, ← hz_im]
    linarith [hnorm_sq, hz_norm]
  have hpoly_id : P ^ 2 + C_poly ^ 2 + (1 - X ^ 2) * B_poly ^ 2 = 1 := by
    set D : ℝ[X] := P ^ 2 + C_poly ^ 2 + (1 - X ^ 2) * B_poly ^ 2 - 1
    suffices hD : D = 0 by exact sub_eq_zero.mp hD
    by_contra hne
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ (D.roots.toFinset : Set ℝ) := by
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, D, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, sub_eq_zero]
      have := heval_cos (Real.arccos x)
      rwa [Real.cos_arccos hx.1 hx.2] at this
    exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
      ((D.roots.toFinset.finite_toSet).subset hsub)
  exact ⟨C_poly, B_poly, hC_deg, hC_par, hB0, hB_pos, hpoly_id⟩

end Papers.arxiv_2510_06837
