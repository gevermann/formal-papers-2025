module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "Three
   combinatorial sums involving central binomial coefficients", arXiv:2505.09636,
   https://arxiv.org/abs/2505.09636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RStirling
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2505_09636.Preliminaries

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gould Identities, Exponential Derivatives, and Harmonic Binomial Sums

This module formalizes the exponential generating derivative identities for Stirling and
$r$-Stirling numbers of the second kind, Gould's polynomial identity and its reciprocal inversion,
the complex derivative of generalized binomial coefficients `Ring.choose`, and the resulting
families of harmonic binomial identities from Section 4 of *Three combinatorial sums involving
central binomial coefficients* (`arXiv:2505.09636`).

## Main declarations

* `Papers.arxiv_2505_09636.sum_neg_one_pow_choose_mul_add_pow`,
  `Papers.arxiv_2505_09636.sum_neg_one_pow_choose_mul_pow`: alternating binomial power-sum
  evaluations in terms of `Nat.rStirlingSecond` and `Nat.stirlingSecond`.
* `Papers.arxiv_2505_09636.iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero`,
  `Papers.arxiv_2505_09636.iteratedDeriv_one_sub_exp_pow_at_zero`,
  `Papers.arxiv_2505_09636.real_iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero`,
  `Papers.arxiv_2505_09636.real_iteratedDeriv_one_sub_exp_pow_at_zero`: complex and real
  iterated derivatives of `(1 - exp x) ^ k * exp (v * x)` and `(1 - exp x) ^ k` at `x = 0`.
* `Papers.arxiv_2505_09636.gould_poly_identity`,
  `Papers.arxiv_2505_09636.gould_inv_identity`: Gould's polynomial identity and its reciprocal
  counterpart over any field of characteristic zero.
* `Papers.arxiv_2505_09636.hasDerivAt_ringChoose`,
  `Papers.arxiv_2505_09636.hasDerivAt_ringChoose_sub`: complex derivatives of `Ring.choose z k`
  and `Ring.choose (n - z) k` away from integers in terms of `harmonicExt`.
* `Papers.arxiv_2505_09636.sum_neg_one_pow_mul_pow_ringChoose`,
  `Papers.arxiv_2505_09636.sum_gould_harmonicExt`,
  `Papers.arxiv_2505_09636.sum_gould_harmonicExt_of_le`,
  `Papers.arxiv_2505_09636.sum_gould_harmonicExt_zero`,
  `Papers.arxiv_2505_09636.sum_gould_harmonicExt_one`,
  `Papers.arxiv_2505_09636.sum_gould_harmonicExt_two`,
  `Papers.arxiv_2505_09636.sum_gould_harmonicExt_three`: $r$-Stirling harmonic binomial sum
  identity and its $r = 0, 1, 2, 3$ specializations.
* `Papers.arxiv_2505_09636.sum_neg_one_pow_ringChoose_sub_mul_pow`,
  `Papers.arxiv_2505_09636.sum_gould_rev_harmonicExt`,
  `Papers.arxiv_2505_09636.sum_gould_rev_harmonicExt_of_le`,
  `Papers.arxiv_2505_09636.sum_gould_symm_harmonicExt`,
  `Papers.arxiv_2505_09636.sum_gould_symm_harmonicExt_of_le`: reversed and symmetric Stirling
  harmonic binomial identities.

## Source correspondence

* `main.tex`, Section 4:
  - Lemma `\ref{stirling2}` (`\eqref{eq.r33yojo}`, `\eqref{eq.vompp34}`):
    `sum_neg_one_pow_choose_mul_add_pow`, `sum_neg_one_pow_choose_mul_pow`,
    `iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero`, `iteratedDeriv_one_sub_exp_pow_at_zero`,
    `real_iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero`,
    `real_iteratedDeriv_one_sub_exp_pow_at_zero`.
  - `\eqref{gould110}` and `\eqref{eq.zzq9wz8}`: `gould_poly_identity`, `gould_inv_identity`.
  - Theorem `\ref{thm.id}` (`\eqref{id}`): `hasDerivAt_ringChoose`, `hasDerivAt_ringChoose_sub`,
    `sum_neg_one_pow_mul_pow_ringChoose`, `sum_gould_harmonicExt`, `sum_gould_harmonicExt_of_le`.
  - Proposition `\ref{prop.m30jt31}`: `sum_gould_harmonicExt_zero`, `sum_gould_harmonicExt_one`,
    `sum_gould_harmonicExt_two`, `sum_gould_harmonicExt_three`.
  - `\eqref{eq.zha71dp}`: `sum_neg_one_pow_ringChoose_sub_mul_pow`, `sum_gould_rev_harmonicExt`,
    `sum_gould_rev_harmonicExt_of_le`.
  - `\eqref{eq.z15r0vl}`: `sum_gould_symm_harmonicExt`, `sum_gould_symm_harmonicExt_of_le`.

## Formalization Notes

None. (The nonnegative lower-index domain `k ≤ n` / `r ≤ n` for `n - k` in `\eqref{id}`,
`\eqref{eq.zha71dp}`, `\eqref{eq.z15r0vl}`, and Proposition `\ref{prop.m30jt31}` is recorded in
`README.md#formalization-notes` §2 via `min r n`, `_of_le`, and `hn : r ≤ n`.)
-/

@[expose] public section

namespace Papers.arxiv_2505_09636

open Finset

/-! ### Alternating Sums and Exponential Iterated Derivatives -/

/-- Alternating binomial sum evaluation for `Nat.rStirlingSecond`:
`∑_{p=0}^k (-1)^p C(k, p) (v + p)^r = (-1)^k k! {r + v \brace k + v}_v`. -/
theorem sum_neg_one_pow_choose_mul_add_pow (k r v : ℕ) :
    ∑ p ∈ Finset.range (k + 1), (-1 : ℤ) ^ p * (k.choose p : ℤ) * ((v + p : ℕ) : ℤ) ^ r =
      (-1 : ℤ) ^ k * (k.factorial : ℤ) * (Nat.rStirlingSecond v (r + v) (k + v) : ℤ) := by
  have h := congr_arg ((-1 : ℤ) ^ k * ·)
    (Nat.factorial_mul_rStirlingSecond_eq_alternating_sum v r k)
  rw [Finset.mul_sum] at h
  have hlhs :
      (-1 : ℤ) ^ k * ((k.factorial * Nat.rStirlingSecond v (r + v) (k + v) : ℕ) : ℤ) =
        (-1 : ℤ) ^ k * (k.factorial : ℤ) * (Nat.rStirlingSecond v (r + v) (k + v) : ℤ) := by
    push_cast; ring
  have hrhs :
      ∑ p ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ k * ((-1 : ℤ) ^ (k - p) * (k.choose p : ℤ) * ((p + v : ℕ) : ℤ) ^ r) =
        ∑ p ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ p * (k.choose p : ℤ) * ((v + p : ℕ) : ℤ) ^ r := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hpow : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k - p) = (-1 : ℤ) ^ p := by
      rw [← pow_add, show k + (k - p) = 2 * (k - p) + p by omega, pow_add, pow_mul]
      norm_num
    rw [show p + v = v + p by omega]
    calc
      (-1 : ℤ) ^ k * ((-1 : ℤ) ^ (k - p) * (k.choose p : ℤ) * ((v + p : ℕ) : ℤ) ^ r)
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ (k - p)) * (k.choose p : ℤ) * ((v + p : ℕ) : ℤ) ^ r := by
            ring
      _ = (-1 : ℤ) ^ p * (k.choose p : ℤ) * ((v + p : ℕ) : ℤ) ^ r := by rw [hpow]
  rw [hlhs, hrhs] at h
  exact h.symm

/-- Alternating binomial sum evaluation for `Nat.stirlingSecond`:
`∑_{p=0}^k (-1)^p C(k, p) p^r = (-1)^k k! {r \brace k}`. -/
theorem sum_neg_one_pow_choose_mul_pow (k r : ℕ) :
    ∑ p ∈ Finset.range (k + 1), (-1 : ℤ) ^ p * (k.choose p : ℤ) * (p : ℤ) ^ r =
      (-1 : ℤ) ^ k * (k.factorial : ℤ) * (Nat.stirlingSecond r k : ℤ) := by
  simpa [Nat.rStirlingSecond_zero_left] using sum_neg_one_pow_choose_mul_add_pow k r 0

/-- Complex `r`-th derivative of `(1 - exp x)^k * exp (v * x)` at `x = 0`. -/
theorem iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero (k r v : ℕ) :
    iteratedDeriv r (fun x : ℂ ↦ (1 - Complex.exp x) ^ k * Complex.exp ((v : ℂ) * x)) 0 =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond v (r + v) (k + v) : ℂ) := by
  have hexpand :
      (fun x : ℂ ↦ (1 - Complex.exp x) ^ k * Complex.exp ((v : ℂ) * x)) =
        fun x : ℂ ↦ ∑ p ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ p * (k.choose p : ℂ) * Complex.exp (((v + p : ℕ) : ℂ) * x) := by
    ext x
    rw [sub_eq_neg_add, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((p : ℂ) * x) * Complex.exp ((v : ℂ) * x) =
        Complex.exp (((v + p : ℕ) : ℂ) * x) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (-1 : ℂ) ^ p * Complex.exp ((p : ℂ) * x) * (k.choose p : ℂ) * Complex.exp ((v : ℂ) * x)
        = (-1 : ℂ) ^ p * (k.choose p : ℂ) *
            (Complex.exp ((p : ℂ) * x) * Complex.exp ((v : ℂ) * x)) := by ring
      _ = (-1 : ℂ) ^ p * (k.choose p : ℂ) * Complex.exp (((v + p : ℕ) : ℂ) * x) := by
            rw [hexp]
  have hcont : ∀ p ∈ Finset.range (k + 1), ContDiffAt ℂ r
      (fun x : ℂ ↦ (-1 : ℂ) ^ p * (k.choose p : ℂ) * Complex.exp (((v + p : ℕ) : ℂ) * x)) 0 :=
    fun p _ ↦ (ContDiff.mul contDiff_const
      ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).contDiffAt
  rw [hexpand, iteratedDeriv_fun_sum hcont]
  have hterm :
      ∑ p ∈ Finset.range (k + 1),
          iteratedDeriv r
            (fun x : ℂ ↦ (-1 : ℂ) ^ p * (k.choose p : ℂ) * Complex.exp (((v + p : ℕ) : ℂ) * x)) 0 =
        ∑ p ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ p * (k.choose p : ℂ) * ((v + p : ℕ) : ℂ) ^ r := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
    simp
  rw [hterm]
  have hcast := congr_arg (Int.cast : ℤ → ℂ) (sum_neg_one_pow_choose_mul_add_pow k r v)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] at hcast
  exact hcast

/-- Complex `r`-th derivative of `(1 - exp x)^k` at `x = 0`. -/
theorem iteratedDeriv_one_sub_exp_pow_at_zero (k r : ℕ) :
    iteratedDeriv r (fun x : ℂ ↦ (1 - Complex.exp x) ^ k) 0 =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) := by
  simpa [Nat.rStirlingSecond_zero_left] using
    iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero k r 0

/-- Real `r`-th derivative of `(1 - exp x)^k * exp (v * x)` at `x = 0`. -/
theorem real_iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero (k r v : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ (1 - Real.exp x) ^ k * Real.exp ((v : ℝ) * x)) 0 =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * (Nat.rStirlingSecond v (r + v) (k + v) : ℝ) := by
  have hexpand :
      (fun x : ℝ ↦ (1 - Real.exp x) ^ k * Real.exp ((v : ℝ) * x)) =
        fun x : ℝ ↦ ∑ p ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ p * (k.choose p : ℝ) * Real.exp (((v + p : ℕ) : ℝ) * x) := by
    ext x
    rw [sub_eq_neg_add, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp ((p : ℝ) * x) * Real.exp ((v : ℝ) * x) =
        Real.exp (((v + p : ℕ) : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc
      (-1 : ℝ) ^ p * Real.exp ((p : ℝ) * x) * (k.choose p : ℝ) * Real.exp ((v : ℝ) * x)
        = (-1 : ℝ) ^ p * (k.choose p : ℝ) *
            (Real.exp ((p : ℝ) * x) * Real.exp ((v : ℝ) * x)) := by ring
      _ = (-1 : ℝ) ^ p * (k.choose p : ℝ) * Real.exp (((v + p : ℕ) : ℝ) * x) := by
            rw [hexp]
  have hcont : ∀ p ∈ Finset.range (k + 1), ContDiffAt ℝ r
      (fun x : ℝ ↦ (-1 : ℝ) ^ p * (k.choose p : ℝ) * Real.exp (((v + p : ℕ) : ℝ) * x)) 0 :=
    fun p _ ↦ (ContDiff.mul contDiff_const
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).contDiffAt
  rw [hexpand, iteratedDeriv_fun_sum hcont]
  have hterm :
      ∑ p ∈ Finset.range (k + 1),
          iteratedDeriv r
            (fun x : ℝ ↦ (-1 : ℝ) ^ p * (k.choose p : ℝ) * Real.exp (((v + p : ℕ) : ℝ) * x)) 0 =
        ∑ p ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ p * (k.choose p : ℝ) * ((v + p : ℕ) : ℝ) ^ r := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
    simp
  rw [hterm]
  have hcast := congr_arg (Int.cast : ℤ → ℝ) (sum_neg_one_pow_choose_mul_add_pow k r v)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] at hcast
  exact hcast

/-- Real `r`-th derivative of `(1 - exp x)^k` at `x = 0`. -/
theorem real_iteratedDeriv_one_sub_exp_pow_at_zero (k r : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ (1 - Real.exp x) ^ k) 0 =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * (Nat.stirlingSecond r k : ℝ) := by
  simpa [Nat.rStirlingSecond_zero_left] using
    real_iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero k r 0

/-! ### Gould's Polynomial Identities -/

private lemma smeval_descPochhammer_eq_eval {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (descPochhammer ℤ k).smeval x = (descPochhammer R k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      pow_one, pow_zero, nsmul_one]

/-- Gould's polynomial identity over any field `R` of characteristic zero:
`∑_{k=0}^n (-1)^k C(t, k) x^k = ∑_{k=0}^n C(n - t, k) (1 - x)^{n - k} x^k`. -/
theorem gould_poly_identity {R : Type*} [Field R] [CharZero R] (n : ℕ) (t x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose t k * x ^ k =
      ∑ k ∈ Finset.range (n + 1), Ring.choose (↑n - t) k * (1 - x) ^ (n - k) * x ^ k := by
  classical
  let lhsPoly : Polynomial R :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : R) ^ k * (k.factorial : R)⁻¹ * x ^ k) * descPochhammer R k
  let rhsPoly : Polynomial R :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((k.factorial : R)⁻¹ * (1 - x) ^ (n - k) * x ^ k) *
        (descPochhammer R k).comp (Polynomial.C (n : R) - Polynomial.X)
  have heval_lhs (s : R) :
      lhsPoly.eval s = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose s k * x ^ k := by
    change Polynomial.evalRingHom s lhsPoly = _
    simp only [lhsPoly, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Ring.choose_eq_smul, smeval_descPochhammer_eq_eval, smul_eq_mul]; ring
  have heval_rhs (s : R) :
      rhsPoly.eval s =
        ∑ k ∈ Finset.range (n + 1), Ring.choose (↑n - s) k * (1 - x) ^ (n - k) * x ^ k := by
    change Polynomial.evalRingHom s rhsPoly = _
    simp only [rhsPoly, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Ring.choose_eq_smul, smeval_descPochhammer_eq_eval, smul_eq_mul]; ring
  have hdeg_lhs : lhsPoly.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((descPochhammer_natDegree R k).le.trans hkn)
  have hdeg_rhs : rhsPoly.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcomp : ((descPochhammer R k).comp
        (Polynomial.C (n : R) - Polynomial.X)).natDegree ≤ k := by
      refine Polynomial.natDegree_comp_le.trans ?_
      rw [descPochhammer_natDegree]
      have hlin : (Polynomial.C (n : R) - Polynomial.X).natDegree ≤ 1 := by
        simpa [sub_eq_add_neg] using
          (Polynomial.natDegree_add_le (Polynomial.C (n : R)) (-Polynomial.X)).trans (by simp)
      exact (Nat.mul_le_mul_left k hlin).trans (by rw [mul_one])
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hcomp.trans hkn)
  have hdeg_sub : (lhsPoly - rhsPoly).natDegree ≤ n := by
    simpa [sub_eq_add_neg] using
      (Polynomial.natDegree_add_le lhsPoly (-rhsPoly)).trans (by
        rw [Polynomial.natDegree_neg]; exact max_le hdeg_lhs hdeg_rhs)
  have hroots : ∀ m ∈ Finset.range (n + 1), (lhsPoly - rhsPoly).eval (m : R) = 0 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Polynomial.eval_sub, sub_eq_zero, heval_lhs, heval_rhs]
    have hl :
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose (m : R) k * x ^ k =
          (1 - x) ^ m := by
      have hsub :
          ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (m.choose k : R) * x ^ k =
            ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * (m.choose k : R) * x ^ k := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ hk ↦ ?_
        have hmk : m < k :=
          Nat.lt_of_not_ge (fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
        rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, mul_zero, zero_mul]
      calc
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose (m : R) k * x ^ k
          = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (m.choose k : R) * x ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Ring.choose_natCast]
        _ = ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * (m.choose k : R) * x ^ k := hsub
        _ = (-x + 1) ^ m := by
              rw [add_pow]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
        _ = (1 - x) ^ m := by ring
    have hr :
        ∑ k ∈ Finset.range (n + 1), Ring.choose ((n : R) - (m : R)) k * (1 - x) ^ (n - k) * x ^ k =
          (1 - x) ^ m := by
      have hnm : (n : R) - (m : R) = ((n - m : ℕ) : R) := by rw [Nat.cast_sub hmn]
      have hsub :
          ∑ k ∈ Finset.range (n + 1),
              ((n - m).choose k : R) * (1 - x) ^ (n - k) * x ^ k =
            ∑ k ∈ Finset.range (n - m + 1),
              ((n - m).choose k : R) * (1 - x) ^ (n - k) * x ^ k := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
        have hmk : n - m < k :=
          Nat.lt_of_not_ge (fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
        rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, zero_mul, zero_mul]
      calc
        ∑ k ∈ Finset.range (n + 1), Ring.choose ((n : R) - (m : R)) k * (1 - x) ^ (n - k) * x ^ k
          = ∑ k ∈ Finset.range (n + 1),
              ((n - m).choose k : R) * (1 - x) ^ (n - k) * x ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hnm, Ring.choose_natCast]
        _ = ∑ k ∈ Finset.range (n - m + 1),
              ((n - m).choose k : R) * (1 - x) ^ (n - k) * x ^ k := hsub
        _ = (1 - x) ^ m *
              ∑ k ∈ Finset.range (n - m + 1),
                x ^ k * (1 - x) ^ (n - m - k) * ((n - m).choose k : R) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hknm : k ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [show n - k = m + (n - m - k) by omega, pow_add]; ring
        _ = (1 - x) ^ m * (x + (1 - x)) ^ (n - m) := by rw [← add_pow]
        _ = (1 - x) ^ m := by simp
    rw [hl, hr]
  have hzero : lhsPoly - rhsPoly = 0 := by
    by_contra hne
    let S : Finset R := (Finset.range (n + 1)).image (Nat.cast : ℕ → R)
    have hcard_S : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub_roots : S.val ≤ (lhsPoly - rhsPoly).roots := by
      rw [Finset.val_le_iff_val_subset]
      intro a ha
      change a ∈ S at ha
      rw [Finset.mem_image] at ha
      rcases ha with ⟨m, hm, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hroots m hm)
    have hcard_le := (Multiset.card_le_card hsub_roots).trans (Polynomial.card_roots' _)
    rw [Finset.card_val, hcard_S] at hcard_le
    omega
  have hpeq : lhsPoly = rhsPoly := sub_eq_zero.mp hzero
  have hteq := congr_arg (Polynomial.eval t) hpeq
  rwa [heval_lhs, heval_rhs] at hteq

/-- Reciprocal form of Gould's polynomial identity over any field `R` of characteristic zero:
`∑_{k=0}^n (-1)^k C(t, n - k) x^k = ∑_{k=0}^n (-1)^{n - k} C(n - t, n - k) (1 - x)^k`. -/
theorem gould_inv_identity {R : Type*} [Field R] [CharZero R] (n : ℕ) (t x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose t (n - k) * x ^ k =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (1 - x) ^ k := by
  by_cases hx : x = 0
  · subst hx
    have hlhs :
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose t (n - k) * (0 : R) ^ k =
          Ring.choose t n := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_mul, mul_one, zero_pow (Nat.succ_ne_zero _),
        mul_zero, Finset.sum_const_zero, zero_add]
    have hrhs :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (1 - (0 : R)) ^ k =
          ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose (↑n - t) k * (1 : R) ^ k := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ (-1 : R) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (1 - (0 : R)) ^ k) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
      simp
    have hg := gould_poly_identity n (↑n - t) 1
    have hsub1 :
        ∑ k ∈ Finset.range (n + 1), Ring.choose (↑n - (↑n - t)) k * (1 - (1 : R)) ^ (n - k) *
            (1 : R) ^ k =
          Ring.choose t n := by
      rw [Finset.sum_range_succ]
      have hlow :
          ∑ k ∈ Finset.range n, Ring.choose (↑n - (↑n - t)) k * (1 - (1 : R)) ^ (n - k) *
              (1 : R) ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rw [sub_self, zero_pow (by omega), mul_zero, zero_mul]
      rw [hlow, zero_add, Nat.sub_self, pow_zero, one_pow, mul_one, mul_one, sub_sub_cancel]
    rw [hsub1] at hg
    rw [hlhs, hrhs, hg]
  · have hg := congr_arg ((-1 : R) ^ n * x ^ n * ·) (gould_poly_identity n t x⁻¹)
    rw [Finset.mul_sum, Finset.mul_sum] at hg
    have hlhs :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ n * x ^ n * ((-1 : R) ^ k * Ring.choose t k * (x⁻¹) ^ k) =
          ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * Ring.choose t (n - k) * x ^ k := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ (-1 : R) ^ k * Ring.choose t (n - k) * x ^ k) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn_eq : n = (n - k) + k := by omega
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
      have hpow1 : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
        conv_lhs => rw [hn_eq]
        rw [pow_add, mul_assoc, ← mul_pow]; norm_num
      have hpowx : x ^ n * (x⁻¹) ^ k = x ^ (n - k) := by
        conv_lhs => rw [hn_eq]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
      calc
        (-1 : R) ^ n * x ^ n * ((-1 : R) ^ k * Ring.choose t k * (x⁻¹) ^ k)
          = ((-1 : R) ^ n * (-1 : R) ^ k) * Ring.choose t k * (x ^ n * (x⁻¹) ^ k) := by ring
        _ = (-1 : R) ^ (n - k) * Ring.choose t k * x ^ (n - k) := by rw [hpow1, hpowx]
    have hrhs :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ n * x ^ n * (Ring.choose (↑n - t) k * (1 - x⁻¹) ^ (n - k) * (x⁻¹) ^ k) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (1 - x) ^ k := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ (-1 : R) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (1 - x) ^ k) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn_eq : n = (n - k) + k := by omega
      have hn_eq' : n = k + (n - k) := by omega
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
      have hpowx :
          x ^ n * (1 - x⁻¹) ^ (n - k) * (x⁻¹) ^ k = (-1 : R) ^ (n - k) * (1 - x) ^ (n - k) := by
        have hxn : x ^ n = x ^ (n - k) * x ^ k := by conv_lhs => rw [hn_eq, pow_add]
        rw [hxn]
        calc
          x ^ (n - k) * x ^ k * (1 - x⁻¹) ^ (n - k) * (x⁻¹) ^ k
            = (x * (1 - x⁻¹)) ^ (n - k) * (x * x⁻¹) ^ k := by rw [mul_pow, mul_pow]; ring
          _ = (x - 1) ^ (n - k) * 1 ^ k := by
                rw [mul_sub, mul_one, mul_inv_cancel₀ hx]
          _ = ((-1 : R) * (1 - x)) ^ (n - k) := by rw [one_pow, mul_one]; congr 1; ring
          _ = (-1 : R) ^ (n - k) * (1 - x) ^ (n - k) := by rw [mul_pow]
      have hpow1 : (-1 : R) ^ n * (-1 : R) ^ (n - k) = (-1 : R) ^ k := by
        have hn1 : (-1 : R) ^ n = (-1 : R) ^ k * (-1 : R) ^ (n - k) := by
          conv_lhs => rw [hn_eq', pow_add]
        rw [hn1, mul_assoc, ← mul_pow]; norm_num
      calc
        (-1 : R) ^ n * x ^ n * (Ring.choose (↑n - t) k * (1 - x⁻¹) ^ (n - k) * (x⁻¹) ^ k)
          = (-1 : R) ^ n * Ring.choose (↑n - t) k *
              (x ^ n * (1 - x⁻¹) ^ (n - k) * (x⁻¹) ^ k) := by ring
        _ = ((-1 : R) ^ n * (-1 : R) ^ (n - k)) * Ring.choose (↑n - t) k * (1 - x) ^ (n - k) := by
              rw [hpowx]; ring
        _ = (-1 : R) ^ k * Ring.choose (↑n - t) k * (1 - x) ^ (n - k) := by rw [hpow1]
    rw [hlhs, hrhs] at hg
    exact hg

/-! ### Complex Derivatives of Generalized Binomial Coefficients -/

private lemma ringChoose_complex_succ (z : ℂ) (k : ℕ) :
    Ring.choose z (k + 1) = (z - (k : ℂ)) / ((k : ℂ) + 1) * Ring.choose z k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
  push_cast
  simp only [smul_eq_mul]
  field_simp

/-- Complex derivative of `z ↦ Ring.choose z k` at any non-integer `t : ℂ`. -/
theorem hasDerivAt_ringChoose (k : ℕ) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    HasDerivAt (fun z : ℂ ↦ Ring.choose z k)
      (Ring.choose t k * (harmonicExt t - harmonicExt (t - k))) t := by
  induction k with
  | zero =>
    have hconst : (fun z : ℂ ↦ Ring.choose z 0) = fun _ ↦ 1 :=
      funext fun z ↦ Ring.choose_zero_right z
    rw [hconst]
    simpa using hasDerivAt_const t (1 : ℂ)
  | succ k ih =>
    have hfun : (fun z : ℂ ↦ Ring.choose z (k + 1)) =
        fun z ↦ (z - (k : ℂ)) / ((k : ℂ) + 1) * Ring.choose z k :=
      funext fun z ↦ ringChoose_complex_succ z k
    have hlin : HasDerivAt (fun z : ℂ ↦ (z - (k : ℂ)) / ((k : ℂ) + 1)) (1 / ((k : ℂ) + 1)) t :=
      ((hasDerivAt_id' t).sub_const (k : ℂ)).div_const ((k : ℂ) + 1)
    have hprod := hlin.mul ih
    have htk : t - (k : ℂ) ≠ 0 := fun h ↦ ht k (by linear_combination h)
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hhar :
        harmonicExt t - harmonicExt (t - ((k + 1 : ℕ) : ℂ)) =
          (harmonicExt t - harmonicExt (t - (k : ℂ))) + (t - (k : ℂ))⁻¹ := by
      rw [harmonicExt_sub_harmonicExt_sub_nat ht (k + 1),
        harmonicExt_sub_harmonicExt_sub_nat ht k, Finset.sum_range_succ]
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [ringChoose_complex_succ, hhar]
    field_simp [htk, hk1]
    ring

/-- Complex derivative of `z ↦ Ring.choose (n - z) k` at any non-integer `t : ℂ`. -/
theorem hasDerivAt_ringChoose_sub (n k : ℕ) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    HasDerivAt (fun z : ℂ ↦ Ring.choose ((n : ℂ) - z) k)
      (Ring.choose ((n : ℂ) - t) k * (harmonicExt ((n : ℂ) - t - k) - harmonicExt ((n : ℂ) - t)))
      t := by
  have hnt : ∀ m : ℤ, (n : ℂ) - t ≠ m := fun m hm ↦
    ht ((n : ℤ) - m) (by push_cast; linear_combination -hm)
  have hcomp := (hasDerivAt_ringChoose k hnt).comp t ((hasDerivAt_id' t).const_sub (n : ℂ))
  refine hcomp.congr_deriv ?_
  ring

/-! ### Harmonic Binomial Identities via Differentiation -/

/-- Non-differentiated Gould-$r$-Stirling identity over `ℂ`:
`∑_{k=0}^n (-1)^k k^r C(t, k) = ∑_{k=0}^{min r n} (-1)^k k! {r+n-k \brace n}_{n-k} C(n-t, n-k)`. -/
theorem sum_neg_one_pow_mul_pow_ringChoose (n r : ℕ) (t : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k =
      ∑ k ∈ Finset.range (min r n + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) *
          (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) * Ring.choose (↑n - t) (n - k) := by
  have hfun :
      (fun x : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * Ring.choose t k * Complex.exp ((k : ℂ) * x)) =
        fun x : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
          Ring.choose (↑n - t) (n - k) *
            ((1 - Complex.exp x) ^ k * Complex.exp (((n - k : ℕ) : ℂ) * x)) := by
    ext x
    have hg := gould_poly_identity n t (Complex.exp x)
    have hlhs :
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * Ring.choose t k * (Complex.exp x) ^ k =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * Ring.choose t k * Complex.exp ((k : ℂ) * x) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.exp_nat_mul]
    have hrhs :
        ∑ k ∈ Finset.range (n + 1),
            Ring.choose (↑n - t) k * (1 - Complex.exp x) ^ (n - k) * (Complex.exp x) ^ k =
          ∑ k ∈ Finset.range (n + 1),
            Ring.choose (↑n - t) (n - k) *
              ((1 - Complex.exp x) ^ k * Complex.exp (((n - k : ℕ) : ℂ) * x)) := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ Ring.choose (↑n - t) (n - k) *
          ((1 - Complex.exp x) ^ k * Complex.exp (((n - k : ℕ) : ℂ) * x))) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega,
        Complex.exp_nat_mul]
      ring
    rw [← hlhs, ← hrhs, hg]
  have hderiv := congr_arg (fun f : ℂ → ℂ ↦ iteratedDeriv r f 0) hfun
  have hcontL : ∀ k ∈ Finset.range (n + 1), ContDiffAt ℂ r
      (fun x : ℂ ↦ (-1 : ℂ) ^ k * Ring.choose t k * Complex.exp ((k : ℂ) * x)) 0 :=
    fun k _ ↦ (ContDiff.mul contDiff_const
      (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have hcontR : ∀ k ∈ Finset.range (n + 1), ContDiffAt ℂ r
      (fun x : ℂ ↦ Ring.choose (↑n - t) (n - k) *
        ((1 - Complex.exp x) ^ k * Complex.exp (((n - k : ℕ) : ℂ) * x))) 0 :=
    fun k _ ↦ (ContDiff.mul contDiff_const
      (((contDiff_const.sub Complex.contDiff_exp).pow k).mul
        (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).contDiffAt
  rw [iteratedDeriv_fun_sum hcontL, iteratedDeriv_fun_sum hcontR] at hderiv
  have hlhs_eval :
      ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv r (fun x : ℂ ↦ (-1 : ℂ) ^ k * Ring.choose t k * Complex.exp ((k : ℂ) * x))
            0 =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
    simp; ring
  have hrhs_eval :
      ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv r
            (fun x : ℂ ↦ Ring.choose (↑n - t) (n - k) *
              ((1 - Complex.exp x) ^ k * Complex.exp (((n - k : ℕ) : ℂ) * x))) 0 =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose (↑n - t) (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_one_sub_exp_pow_mul_exp_at_zero k r (n - k),
      show r + (n - k) = r + n - k by omega, show k + (n - k) = n by omega]
    ring
  have hrhs_trunc :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose (↑n - t) (n - k) =
        ∑ k ∈ Finset.range (min r n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose (↑n - t) (n - k) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right r n))) ?_
    intro k hk hknot
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrk : r < k := by
      have : min r n < k :=
        Nat.lt_of_not_ge (fun h ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      omega
    rw [Nat.rStirlingSecond_eq_zero_of_lt (by omega : r + n - k < n), Nat.cast_zero, mul_zero,
      zero_mul]
  rw [hlhs_eval, hrhs_eval, hrhs_trunc] at hderiv
  exact hderiv

/-- Gould-$r$-Stirling harmonic binomial identity for arbitrary `n r : ℕ` and non-integer `t : ℂ`:
`∑_{k=0}^n (-1)^k k^r C(t, k) (H_t - H_{t-k}) =`
`∑_{k=0}^{min r n} (-1)^k k! {r+n-k \brace n}_{n-k} C(n-t, n-k) (H_{k-t} - H_{n-t})`. -/
theorem sum_gould_harmonicExt (n r : ℕ) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k * (harmonicExt t - harmonicExt (t - k)) =
      ∑ k ∈ Finset.range (min r n + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
          Ring.choose (↑n - t) (n - k) * (harmonicExt (k - t) - harmonicExt (n - t)) := by
  have heq :
      (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose z k) =
        fun z : ℂ ↦ ∑ k ∈ Finset.range (min r n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose (↑n - z) (n - k) :=
    funext fun z ↦ sum_neg_one_pow_mul_pow_ringChoose n r z
  have hdL :
      HasDerivAt
        (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose z k)
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k * (harmonicExt t - harmonicExt (t - k)))
        t := by
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
      (hasDerivAt_ringChoose k ht).const_mul ((-1 : ℂ) ^ k * (k : ℂ) ^ r)
    refine h.congr_deriv ?_
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdR :
      HasDerivAt
        (fun z : ℂ ↦ ∑ k ∈ Finset.range (min r n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose (↑n - z) (n - k))
        (∑ k ∈ Finset.range (min r n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose (↑n - t) (n - k) * (harmonicExt (k - t) - harmonicExt (n - t)))
        t := by
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (min r n + 1)) ↦
      (hasDerivAt_ringChoose_sub n (n - k) ht).const_mul
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ))
    refine h.congr_deriv ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right r n)
    rw [show (n : ℂ) - t - ((n - k : ℕ) : ℂ) = (k : ℂ) - t by rw [Nat.cast_sub hkn]; ring]
    ring
  rw [heq] at hdL
  exact hdL.unique hdR

/-- Gould-$r$-Stirling harmonic binomial identity when `r ≤ n`, with RHS summed to `r`. -/
theorem sum_gould_harmonicExt_of_le {n r : ℕ} (hrn : r ≤ n) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k * (harmonicExt t - harmonicExt (t - k)) =
      ∑ k ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
          Ring.choose (↑n - t) (n - k) * (harmonicExt (k - t) - harmonicExt (n - t)) := by
  simpa [Nat.min_eq_left hrn] using sum_gould_harmonicExt n r ht

private lemma rStirlingSecondAux_two_one (m : ℕ) :
    Nat.rStirlingSecondAux m 2 1 = 2 * m + 1 := by
  rw [Nat.rStirlingSecondAux_succ_succ, Nat.rStirlingSecondAux_self,
    Nat.rStirlingSecondAux_zero_right]
  ring

private lemma rStirlingSecond_add_two_succ (m : ℕ) :
    Nat.rStirlingSecond m (m + 2) (m + 1) = 2 * m + 1 := by
  rw [show m + 2 = 2 + m by omega, show m + 1 = 1 + m by omega, Nat.rStirlingSecond_add_add]
  exact rStirlingSecondAux_two_one m

private lemma rStirlingSecond_add_three_succ (m : ℕ) :
    Nat.rStirlingSecond m (m + 3) (m + 1) = 3 * m ^ 2 + 3 * m + 1 := by
  rw [show m + 3 = 3 + m by omega, show m + 1 = 1 + m by omega, Nat.rStirlingSecond_add_add,
    Nat.rStirlingSecondAux_succ_succ, rStirlingSecondAux_two_one,
    Nat.rStirlingSecondAux_zero_right]
  ring

private lemma rStirlingSecond_add_three_add_two (m : ℕ) :
    Nat.rStirlingSecond m (m + 3) (m + 2) = 3 * m + 3 := by
  rw [show m + 3 = 3 + m by omega, show m + 2 = 2 + m by omega, Nat.rStirlingSecond_add_add,
    Nat.rStirlingSecondAux_succ_succ, Nat.rStirlingSecondAux_self, rStirlingSecondAux_two_one]
  ring

/-- `r = 0` specialization of the Gould-$r$-Stirling harmonic binomial identity. -/
theorem sum_gould_harmonicExt_zero (n : ℕ) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * Ring.choose t k * (harmonicExt t - harmonicExt (t - k)) =
      Ring.choose (↑n - t) n * (harmonicExt (-t) - harmonicExt (n - t)) := by
  have h := sum_gould_harmonicExt_of_le (Nat.zero_le n) ht
  simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_add, Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.rStirlingSecond_self_self, Finset.range_one,
    Finset.sum_singleton, zero_sub] at h
  exact h

/-- `r = 1` specialization of the Gould-$r$-Stirling harmonic binomial identity for `1 ≤ n`. -/
theorem sum_gould_harmonicExt_one {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k : ℂ) * Ring.choose t k * (harmonicExt t - harmonicExt (t - k)) =
      -Ring.choose (↑n - t) (n - 1) * (harmonicExt (1 - t) - harmonicExt (n - t)) +
        ↑n * Ring.choose (↑n - t) n * (harmonicExt (-t) - harmonicExt (n - t)) := by
  have h := sum_gould_harmonicExt_of_le hn ht
  conv_rhs at h => rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Nat.rStirlingSecond n (1 + n) n = n := by
    simpa [Nat.add_sub_cancel] using
      Nat.rStirlingSecond_self_left_eq_pow (show n ≤ 1 + n by omega)
  have h1 : Nat.rStirlingSecond (n - 1) (1 + n - 1) n = 1 := by
    rw [show 1 + n - 1 = n by omega]
    exact Nat.rStirlingSecond_self_of_le (by omega)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, tsub_zero, h0, Nat.cast_zero, zero_sub,
    one_mul, pow_one, Nat.factorial_one, h1, mul_one, neg_mul] at h
  simpa only [pow_one] using h.trans (by ring)

/-- `r = 2` specialization of the Gould-$r$-Stirling harmonic binomial identity for `2 ≤ n`. -/
theorem sum_gould_harmonicExt_two {n : ℕ} (hn : 2 ≤ n) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k : ℂ) ^ 2 * Ring.choose t k * (harmonicExt t - harmonicExt (t - k)) =
      2 * Ring.choose (↑n - t) (n - 2) * (harmonicExt (2 - t) - harmonicExt (n - t)) -
        (2 * ↑n - 1) * Ring.choose (↑n - t) (n - 1) * (harmonicExt (1 - t) - harmonicExt (n - t)) +
        ↑n ^ 2 * Ring.choose (↑n - t) n * (harmonicExt (-t) - harmonicExt (n - t)) := by
  have h := sum_gould_harmonicExt_of_le hn ht
  conv_rhs at h => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Nat.rStirlingSecond n (2 + n) n = n ^ 2 := by
    simpa [Nat.add_sub_cancel] using
      Nat.rStirlingSecond_self_left_eq_pow (show n ≤ 2 + n by omega)
  have h1 : Nat.rStirlingSecond (n - 1) (2 + n - 1) n = 2 * (n - 1) + 1 := by
    simpa [show n - 1 + 2 = 2 + n - 1 by omega, show n - 1 + 1 = n by omega] using
      rStirlingSecond_add_two_succ (n - 1)
  have h2 : Nat.rStirlingSecond (n - 2) (2 + n - 2) n = 1 := by
    rw [show 2 + n - 2 = n by omega]
    exact Nat.rStirlingSecond_self_of_le (by omega)
  simp only [tsub_zero] at h
  rw [h0, h1, h2] at h
  have h1c : ((2 * (n - 1) + 1 : ℕ) : ℂ) = 2 * (n : ℂ) - 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
    zero_sub, pow_one, Nat.factorial_one, neg_mul, h1c, Nat.cast_pow, Nat.cast_ofNat] at h
  norm_num [Nat.factorial] at h
  exact h.trans (by ring)

/-- `r = 3` specialization of the Gould-$r$-Stirling harmonic binomial identity for `3 ≤ n`. -/
theorem sum_gould_harmonicExt_three {n : ℕ} (hn : 3 ≤ n) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (k : ℂ) ^ 3 * Ring.choose t k * (harmonicExt t - harmonicExt (t - k)) =
      -6 * Ring.choose (↑n - t) (n - 3) * (harmonicExt (3 - t) - harmonicExt (n - t)) +
        6 * (↑n - 1) * Ring.choose (↑n - t) (n - 2) *
          (harmonicExt (2 - t) - harmonicExt (n - t)) -
        (3 * ↑n ^ 2 - 3 * ↑n + 1) * Ring.choose (↑n - t) (n - 1) *
          (harmonicExt (1 - t) - harmonicExt (n - t)) +
        ↑n ^ 3 * Ring.choose (↑n - t) n * (harmonicExt (-t) - harmonicExt (n - t)) := by
  have h := sum_gould_harmonicExt_of_le hn ht
  conv_rhs at h =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Nat.rStirlingSecond n (3 + n) n = n ^ 3 := by
    simpa [Nat.add_sub_cancel] using
      Nat.rStirlingSecond_self_left_eq_pow (show n ≤ 3 + n by omega)
  have h1 : Nat.rStirlingSecond (n - 1) (3 + n - 1) n = 3 * (n - 1) ^ 2 + 3 * (n - 1) + 1 := by
    simpa [show n - 1 + 3 = 3 + n - 1 by omega, show n - 1 + 1 = n by omega] using
      rStirlingSecond_add_three_succ (n - 1)
  have h2 : Nat.rStirlingSecond (n - 2) (3 + n - 2) n = 3 * (n - 2) + 3 := by
    simpa [show n - 2 + 3 = 3 + n - 2 by omega, show n - 2 + 2 = n by omega] using
      rStirlingSecond_add_three_add_two (n - 2)
  have h3 : Nat.rStirlingSecond (n - 3) (3 + n - 3) n = 1 := by
    rw [show 3 + n - 3 = n by omega]
    exact Nat.rStirlingSecond_self_of_le (by omega)
  simp only [tsub_zero] at h
  rw [h0, h1, h2, h3] at h
  have h1c :
      ((3 * (n - 1) ^ 2 + 3 * (n - 1) + 1 : ℕ) : ℂ) = 3 * (n : ℂ) ^ 2 - 3 * (n : ℂ) + 1 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  have h2c : ((3 * (n - 2) + 3 : ℕ) : ℂ) = 3 * ((n : ℂ) - 1) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast; ring
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
    zero_sub, pow_one, Nat.factorial_one, neg_mul, h1c, h2c, Nat.cast_pow, Nat.cast_ofNat] at h
  norm_num [Nat.factorial] at h
  exact h.trans (by ring)

/-- Non-differentiated reversed Gould-Stirling identity over `ℂ`:
`∑_{k=0}^n (-1)^k C(t, n - k) k^r = (-1)^n ∑_{k=0}^{min r n} k! {r \brace k} C(n - t, n - k)`. -/
theorem sum_neg_one_pow_ringChoose_sub_mul_pow (n r : ℕ) (t : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r =
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k) := by
  have hfun :
      (fun x : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * Ring.choose t (n - k) * Complex.exp ((k : ℂ) * x)) =
        fun x : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (1 - Complex.exp x) ^ k := by
    ext x
    have hg := gould_inv_identity n t (Complex.exp x)
    have hlhs :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * Ring.choose t (n - k) * (Complex.exp x) ^ k =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * Ring.choose t (n - k) * Complex.exp ((k : ℂ) * x) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.exp_nat_mul]
    rw [← hlhs, hg]
  have hderiv := congr_arg (fun f : ℂ → ℂ ↦ iteratedDeriv r f 0) hfun
  have hcontL : ∀ k ∈ Finset.range (n + 1), ContDiffAt ℂ r
      (fun x : ℂ ↦ (-1 : ℂ) ^ k * Ring.choose t (n - k) * Complex.exp ((k : ℂ) * x)) 0 :=
    fun k _ ↦ (ContDiff.mul contDiff_const
      (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have hcontR : ∀ k ∈ Finset.range (n + 1), ContDiffAt ℂ r
      (fun x : ℂ ↦ (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (1 - Complex.exp x) ^ k)
      0 :=
    fun k _ ↦ (ContDiff.mul contDiff_const
      ((contDiff_const.sub Complex.contDiff_exp).pow k)).contDiffAt
  rw [iteratedDeriv_fun_sum hcontL, iteratedDeriv_fun_sum hcontR] at hderiv
  have hlhs_eval :
      ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv r
            (fun x : ℂ ↦ (-1 : ℂ) ^ k * Ring.choose t (n - k) * Complex.exp ((k : ℂ) * x)) 0 =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
    simp
  have hrhs_eval :
      ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv r
            (fun x : ℂ ↦ (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) *
              (1 - Complex.exp x) ^ k) 0 =
        (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_one_sub_exp_pow_at_zero k r]
    have hpow : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    calc
      (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) *
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ))
        = ((-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k) *
            ((k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k)) := by
            ring
      _ = (-1 : ℂ) ^ n *
            ((k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k)) := by
            rw [hpow]
  have hrhs_trunc :
      ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k) =
        ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right r n))) ?_
    intro k hk hknot
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrk : r < k := by
      have : min r n < k :=
        Nat.lt_of_not_ge (fun h ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hrk, Nat.cast_zero, mul_zero, zero_mul]
  rw [hlhs_eval, hrhs_eval, hrhs_trunc] at hderiv
  exact hderiv

/-- Reversed Stirling harmonic binomial identity for arbitrary `n r : ℕ` and non-integer `t : ℂ`:
`∑_{k=0}^n (-1)^k C(t, n - k) k^r (H_t - H_{t-n+k}) =`
`(-1)^n ∑_{k=0}^{min r n} k! {r \brace k} C(n-t, n-k) (H_{k-t} - H_{n-t})`. -/
theorem sum_gould_rev_harmonicExt (n r : ℕ) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r *
          (harmonicExt t - harmonicExt (t - n + k)) =
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k) *
          (harmonicExt (k - t) - harmonicExt (n - t)) := by
  have heq :
      (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * Ring.choose z (n - k) * (k : ℂ) ^ r) =
        fun z : ℂ ↦ (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - z) (n - k) :=
    funext fun z ↦ sum_neg_one_pow_ringChoose_sub_mul_pow n r z
  have hdL :
      HasDerivAt
        (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * Ring.choose z (n - k) * (k : ℂ) ^ r)
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r *
            (harmonicExt t - harmonicExt (t - n + k)))
        t := by
    have hfun :
        (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * Ring.choose z (n - k) * (k : ℂ) ^ r) =
          fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ k * (k : ℂ) ^ r) * Ring.choose z (n - k) := by
      ext z
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
      (hasDerivAt_ringChoose (n - k) ht).const_mul ((-1 : ℂ) ^ k * (k : ℂ) ^ r)
    refine h.congr_deriv ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show t - ((n - k : ℕ) : ℂ) = t - (n : ℂ) + (k : ℂ) by rw [Nat.cast_sub hkn]; ring]
    ring
  have hdR :
      HasDerivAt
        (fun z : ℂ ↦ (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - z) (n - k))
        ((-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k) *
            (harmonicExt (k - t) - harmonicExt (n - t)))
        t := by
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (min r n + 1)) ↦
      (hasDerivAt_ringChoose_sub n (n - k) ht).const_mul
        ((k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ))
    refine (hsum.const_mul ((-1 : ℂ) ^ n)).congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right r n)
    rw [show (n : ℂ) - t - ((n - k : ℕ) : ℂ) = (k : ℂ) - t by rw [Nat.cast_sub hkn]; ring]
    ring
  rw [heq] at hdL
  exact hdL.unique hdR

/-- Reversed Stirling harmonic binomial identity when `r ≤ n`, with RHS summed to `r`. -/
theorem sum_gould_rev_harmonicExt_of_le {n r : ℕ} (hrn : r ≤ n) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * Ring.choose t (n - k) * (k : ℂ) ^ r *
          (harmonicExt t - harmonicExt (t - n + k)) =
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (r + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - t) (n - k) *
          (harmonicExt (k - t) - harmonicExt (n - t)) := by
  simpa [Nat.min_eq_left hrn] using sum_gould_rev_harmonicExt n r ht

/-- Symmetric counterpart to the reversed Stirling harmonic binomial identity for arbitrary
`n r : ℕ` and non-integer `t : ℂ`:
`∑_{k=0}^n (-1)^{n-k} C(n-t, n-k) k^r (H_{k-t} - H_{n-t}) =`
`∑_{k=0}^{min r n} k! {r \brace k} C(t, n-k) (H_t - H_{t-n+k})`. -/
theorem sum_gould_symm_harmonicExt (n r : ℕ) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (k : ℂ) ^ r *
          (harmonicExt (k - t) - harmonicExt (n - t)) =
      ∑ k ∈ Finset.range (min r n + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose t (n - k) *
          (harmonicExt t - harmonicExt (t - n + k)) := by
  have hnt : ∀ m : ℤ, (n : ℂ) - t ≠ m := fun m hm ↦
    ht ((n : ℤ) - m) (by push_cast; linear_combination -hm)
  have hrev := congr_arg (-((-1 : ℂ) ^ n) * ·) (sum_gould_rev_harmonicExt n r hnt)
  rw [Finset.mul_sum] at hrev
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
          -((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ k * Ring.choose (↑n - t) (n - k) * (k : ℂ) ^ r *
            (harmonicExt (↑n - t) - harmonicExt (↑n - t - ↑n + ↑k))) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (k : ℂ) ^ r *
            (harmonicExt (k - t) - harmonicExt (n - t)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hn_eq : n = (n - k) + k := by omega
    have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
      conv_lhs => rw [hn_eq]
      rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    rw [show (n : ℂ) - t - (n : ℂ) + (k : ℂ) = (k : ℂ) - t by ring]
    calc
      -((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ k * Ring.choose (↑n - t) (n - k) * (k : ℂ) ^ r *
          (harmonicExt (↑n - t) - harmonicExt ((k : ℂ) - t)))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * Ring.choose (↑n - t) (n - k) * (k : ℂ) ^ r *
            (harmonicExt (k - t) - harmonicExt (n - t)) := by ring
      _ = (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (k : ℂ) ^ r *
            (harmonicExt (k - t) - harmonicExt (n - t)) := by rw [hpow]
  have hrhs :
      -((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (↑n - (↑n - t)) (n - k) *
            (harmonicExt (k - (↑n - t)) - harmonicExt (↑n - (↑n - t)))) =
        ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose t (n - k) *
            (harmonicExt t - harmonicExt (t - n + k)) := by
    have hsq : -((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = -1 := by
      rw [neg_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← mul_assoc, hsq, neg_one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (n : ℂ) - ((n : ℂ) - t) = t by ring,
      show (k : ℂ) - ((n : ℂ) - t) = t - (n : ℂ) + (k : ℂ) by ring]
    ring
  rw [hlhs, hrhs] at hrev
  exact hrev

/-- Symmetric counterpart to the reversed Stirling harmonic binomial identity when `r ≤ n`,
with RHS summed to `r`. -/
theorem sum_gould_symm_harmonicExt_of_le {n r : ℕ} (hrn : r ≤ n) {t : ℂ} (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - k) * Ring.choose (↑n - t) (n - k) * (k : ℂ) ^ r *
          (harmonicExt (k - t) - harmonicExt (n - t)) =
      ∑ k ∈ Finset.range (r + 1),
        (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose t (n - k) *
          (harmonicExt t - harmonicExt (t - n + k)) := by
  simpa [Nat.min_eq_left hrn] using sum_gould_symm_harmonicExt n r ht

end Papers.arxiv_2505_09636
