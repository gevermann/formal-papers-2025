module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2503_07793.Defs

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Factorial Divisibility, Eventual Squares, and Cubic Schinzel Identity

This module establishes the three algebraic and analytic pillars of Section 3 of Cung and
Duong Hong (`arXiv:2503.07793v1`), proved completely from first principles under standard Lean
axioms:

1. **Product-divides-factorial criterion**: if $P_1, \dots, P_m \in \mathbb{Z}[X]$ are nonzero
   polynomials of degree at most $d$ and $Q \in \mathbb{Z}[X]$ has positive leading coefficient
   and degree at least $d + 1$, then $\prod_{i=1}^m P_i(n) \mid Q(n)!$ for all sufficiently large
   $n \in \mathbb{N}$.
2. **Eventually square-valued integer polynomials**: if a nonconstant polynomial
   $P \in \mathbb{Z}[X]$ takes perfect-square values $P(n) = y_n^2$ for all sufficiently large
   $n \in \mathbb{N}$, then $P = Q^2$ for some $Q \in \mathbb{Z}[X]$, proved via iterated forward
   differences, the real mean value theorem on $x \mapsto \sqrt{P(x)}$, Newton interpolation, and
   polynomial content.
3. **Explicit cubic Schinzel composition factorization**: for any $a, b, c, d, k \in \mathbb{Z}$,
   composing $a X^3 + b X^2 + c X + d$ with the quadratic polynomial
   `cubicSchinzelInner a b c d k` factors in $\mathbb{Z}[X]$ into the product of two explicit
   cubic polynomials `cubicSchinzelFactor a b c d k` and `cubicSchinzelCofactor a b c d k`, both
   of which have degree $3$ and strictly positive leading coefficients for all sufficiently large
   $k \in \mathbb{N}$ whenever $a > 0$.

## Main declarations

- `Papers.arxiv_2503_07793.prod_eval_dvd_eval_factorial_of_natDegree_le`: Finset version of the
  polynomial-product-divides-factorial criterion.
- `Papers.arxiv_2503_07793.list_prod_eval_dvd_eval_factorial_of_natDegree_le`: List version of
  the polynomial-product-divides-factorial criterion.
- `Papers.arxiv_2503_07793.exists_sq_of_eventually_isSquare_eval`: a nonconstant integer
  polynomial eventually taking square values at natural numbers is the square of an integer
  polynomial.
- `Papers.arxiv_2503_07793.cubicSchinzelInner`,
  `Papers.arxiv_2503_07793.cubicSchinzelFactor`,
  `Papers.arxiv_2503_07793.cubicSchinzelCofactor`: explicit quadratic inner polynomial and cubic
  factors for the degree-$3$ Schinzel composition identity.
- `Papers.arxiv_2503_07793.cubic_comp_schinzel_eq_mul`: exact factorization identity in
  $\mathbb{Z}[X]$.

## Source correspondence

- `main.tex`, Lemma 3.1 (lines 104–130):
  `prod_eval_dvd_eval_factorial_of_natDegree_le`,
  `list_prod_eval_dvd_eval_factorial_of_natDegree_le`,
  `const_mul_prod_eval_dvd_eval_factorial_of_natDegree_le`.
- `main.tex`, Lemma 3.5 (lines 193–195):
  `exists_sq_of_eventually_isSquare_eval`.
- `main.tex`, Section 3.2 (lines 160–177):
  `cubicSchinzelInner`, `cubicSchinzelFactor`, `cubicSchinzelCofactor`,
  `cubic_comp_schinzel_eq_mul`, and degree/leading-coefficient positivity lemmas.

## Formalization notes

- In `arXiv:2503.07793v1`, Section 3.2 (lines 167–176), the displayed formula for the cubic factor
  $R(x)$ omits the powers of $2a$ coming from Schinzel's substitution: writing $a_r$ and $b_r$ as
  in lines 173–174, the genuine integer factor dividing $(a X^3 + b X^2 + c X + d) \circ Q(X)$ in
  $\mathbb{Z}[X]$ is $R(x) = 4 a^2 a_r x^3 + 4 a^2 b_r x^2 + 2 a (6 a k + b) x - 1$ rather than
  $a_r x^3 + b_r x^2 + (3 k + 2 a b) x - 1$ (for $a = b = c = d = k = 1$, $Q(x) = 26 x^2 - 19 x +
  2$ gives $P(Q(1)) = P(9) = 820$, whereas the unscaled expression evaluates to $11 \nmid 820$).
  Using `cubicSchinzelFactor` restores an exact identity in $\mathbb{Z}[X]$ with no rational
  scaling needed.
-/

open scoped BigOperators Polynomial
open Polynomial Finset

namespace Papers.arxiv_2503_07793

/-! ### 1. Polynomial Growth Bounds and Factorial Divisibility -/

/-- Any integer polynomial with strictly positive leading coefficient takes strictly positive
values at all sufficiently large natural numbers. -/
private lemma exists_nat_forall_ge_eval_pos {Q : ℤ[X]} (hlead : 0 < Q.leadingCoeff) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < Q.eval (n : ℤ) := by
  set m := Q.natDegree
  set B : ℤ := ∑ j ∈ Finset.range m, |Q.coeff j|
  refine ⟨B.toNat + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_B : B < (n : ℤ) := by
    have h1 : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    have h2 : (B.toNat : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
    linarith
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have hlow : -((n : ℤ) ^ m) < ∑ j ∈ Finset.range m, Q.coeff j * (n : ℤ) ^ j := by
    have habs : |∑ j ∈ Finset.range m, Q.coeff j * (n : ℤ) ^ j| ≤ B * (n : ℤ) ^ (m - 1) := by
      calc |∑ j ∈ Finset.range m, Q.coeff j * (n : ℤ) ^ j|
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j * (n : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range m, |Q.coeff j| * (n : ℤ) ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hn_pos.le j)]
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j| * (n : ℤ) ^ (m - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ m - 1 := by
            have := Finset.mem_range.mp hj
            omega
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hj_le) (abs_nonneg _)
        _ = B * (n : ℤ) ^ (m - 1) := by rw [← Finset.sum_mul]
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]
      simp
    · have hm_eq : m = (m - 1) + 1 := by omega
      have hpow_gt : B * (n : ℤ) ^ (m - 1) < (n : ℤ) ^ m := by
        conv_rhs => rw [hm_eq, pow_succ']
        exact mul_lt_mul_of_pos_right hn_gt_B (pow_pos hn_pos (m - 1))
      linarith [(abs_le.mp habs).1]
  have htop : (n : ℤ) ^ m ≤ Q.leadingCoeff * (n : ℤ) ^ m := by
    have h1 : (1 : ℤ) ≤ Q.leadingCoeff := hlead
    nlinarith [pow_pos hn_pos m]
  change -((n : ℤ) ^ m) < _ at hlow
  change 0 < (∑ x ∈ Finset.range m, Q.coeff x * (n : ℤ) ^ x) + Q.leadingCoeff * (n : ℤ) ^ m
  linarith

/-- Any nonzero integer polynomial is nonzero at all sufficiently large natural numbers. -/
private lemma exists_nat_forall_ge_eval_ne_zero {P : ℤ[X]} (hP : P ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, P.eval (n : ℤ) ≠ 0 := by
  have hlead_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  rcases lt_or_gt_of_ne hlead_ne with hlt | hgt
  · have hneg : 0 < (-P).leadingCoeff := by simp [hlt]
    obtain ⟨N, hN⟩ := exists_nat_forall_ge_eval_pos hneg
    refine ⟨N, fun n hn h0 ↦ ?_⟩
    have hpos := hN n hn
    simp [h0] at hpos
  · obtain ⟨N, hN⟩ := exists_nat_forall_ge_eval_pos hgt
    exact ⟨N, fun n hn ↦ (hN n hn).ne'⟩

/-- If `0 < Q.leadingCoeff` and `m ≤ Q.natDegree`, then `C 2 * Q - X ^ m` also has strictly
positive leading coefficient. -/
private lemma leadingCoeff_C_two_mul_sub_X_pow_pos {Q : ℤ[X]} (hlead : 0 < Q.leadingCoeff)
    {m : ℕ} (hm : m ≤ Q.natDegree) :
    0 < (C (2 : ℤ) * Q - X ^ m).leadingCoeff := by
  set R : ℤ[X] := C (2 : ℤ) * Q - X ^ m
  have hR_le : R.natDegree ≤ Q.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
    rw [natDegree_X_pow]
    exact hm
  have hR_pos : 0 < R.coeff Q.natDegree := by
    have h1 : 1 ≤ Q.coeff Q.natDegree := hlead
    simp only [R, coeff_sub, coeff_C_mul, coeff_X_pow]
    split_ifs <;> linarith
  have hR_deg : R.natDegree = Q.natDegree :=
    le_antisymm hR_le (le_natDegree_of_ne_zero hR_pos.ne')
  rw [leadingCoeff, hR_deg]
  exact hR_pos

/-- Upper bound on `|(P.eval (n : ℤ))|` for `1 ≤ n` when `P.natDegree ≤ d`. -/
private lemma natAbs_eval_le_sum_coeff_mul_pow {P : ℤ[X]} {d n : ℕ} (hdeg : P.natDegree ≤ d)
    (hn : 1 ≤ n) :
    (P.eval (n : ℤ)).natAbs ≤ (∑ j ∈ Finset.range (d + 1), (P.coeff j).natAbs) * n ^ d := by
  have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  have habs : |P.eval (n : ℤ)| ≤
      (∑ j ∈ Finset.range (d + 1), |(P.coeff j)|) * (n : ℤ) ^ d := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    calc |∑ j ∈ Finset.range (d + 1), P.coeff j * (n : ℤ) ^ j|
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j * (n : ℤ) ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (d + 1), |P.coeff j| * (n : ℤ) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hn_nn j)]
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j| * (n : ℤ) ^ d := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by exact_mod_cast hn) hj_le) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (d + 1), |P.coeff j|) * (n : ℤ) ^ d := by rw [← Finset.sum_mul]
  have hcast : ((P.eval (n : ℤ)).natAbs : ℤ) ≤
      (((∑ j ∈ Finset.range (d + 1), (P.coeff j).natAbs) * n ^ d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    refine habs.trans (le_of_eq ?_)
    push_cast
    rfl
  exact Int.ofNat_le.mp hcast

/-- Exponential growth beats polynomial growth along scaled integer quotients `n / A`. -/
private lemma exists_nat_mul_pow_lt_two_pow_div (C A d : ℕ) (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∃ N : ℕ, ∀ n ≥ N, C * n ^ d < 2 ^ (n / A) := by
  set B : ℕ := C * (2 * A) ^ d + 1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have htend : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d / (2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr hB_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨max A (A * M), fun n hn ↦ ?_⟩
  set m : ℕ := n / A
  have hm_ge_one : 1 ≤ m :=
    (Nat.le_div_iff_mul_le hA).mpr (by omega)
  have hm_ge_M : M ≤ m := by
    have hAM : M * A ≤ n := by
      have := le_of_max_le_right hn
      linarith
    exact (Nat.le_div_iff_mul_le hA).mpr hAM
  have hn_le : n ≤ 2 * A * m := by
    have hlt : n < A * (m + 1) := Nat.lt_mul_div_succ n hA
    nlinarith
  have hBm : B * m ^ d < 2 ^ m := by
    have hreal : (m : ℝ) ^ d / (2 : ℝ) ^ m < ((B : ℝ))⁻¹ := hM m hm_ge_M
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_lt_iff₀ h2pos, inv_eq_one_div, div_mul_eq_mul_div, lt_div_iff₀ hB_pos] at hreal
    have hcast : ((B * m ^ d : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  calc C * n ^ d
    _ ≤ C * (2 * A * m) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn_le d)
    _ = C * (2 * A) ^ d * m ^ d := by ring
    _ ≤ B * m ^ d := Nat.mul_le_mul_right (m ^ d) (Nat.le_succ _)
    _ < 2 ^ m := hBm

/-- Elementary lower bound `m / p ≤ (m !).factorization p` for any prime `p`. -/
private lemma div_le_factorization_factorial {m p : ℕ} (hp : p.Prime) :
    m / p ≤ m.factorial.factorization p := by
  set q := m / p
  have hdvd : (p * q).factorial ∣ m.factorial :=
    Nat.factorial_dvd_factorial (Nat.mul_div_le m p)
  have hle : (p * q).factorial.factorization ≤ m.factorial.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hdvd
  have hval := hle p
  rw [Nat.factorization_factorial_mul hp] at hval
  omega

private lemma list_getD_mem {α : Type*} :
    ∀ (xs : List α) (d : α) {i : ℕ}, i < xs.length → xs.getD i d ∈ xs
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => List.mem_cons_self
  | x :: xs, d, _ + 1, hi =>
    List.mem_cons_of_mem x (list_getD_mem xs d (Nat.lt_of_succ_lt_succ hi))

private lemma prod_range_eval_getD_eq_list_prod (x : ℤ) :
    ∀ (Ps : List ℤ[X]),
      (∏ i ∈ Finset.range Ps.length, (Ps.getD i 1).eval x) =
        (Ps.map fun P ↦ P.eval x).prod
  | [] => by simp
  | P :: Ps => by
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
    exact congrArg (P.eval x * ·) (prod_range_eval_getD_eq_list_prod x Ps)

private lemma natAbs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, ih]

public section

/-- Given finitely many nonzero integer polynomials `P i` (`i ∈ s`) of degree at most `d` and an
integer polynomial `Q` of degree at least `d + 1` with positive leading coefficient, for all
sufficiently large `n : ℕ` one has `0 < Q(n)` and `(∏ i ∈ s, P_i(n)) ∣ |Q(n)|!` in `ℤ`. -/
theorem prod_eval_dvd_eval_factorial_of_natDegree_le {ι : Type*} (s : Finset ι)
    (P : ι → ℤ[X]) (d : ℕ) (hP : ∀ i ∈ s, P i ≠ 0 ∧ (P i).natDegree ≤ d)
    {Q : ℤ[X]} (hQ_lead : 0 < Q.leadingCoeff) (hQ_deg : d + 1 ≤ Q.natDegree) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < Q.eval (n : ℤ) ∧
      (∏ i ∈ s, (P i).eval (n : ℤ)) ∣ ((Q.eval (n : ℤ)).natAbs.factorial : ℤ) := by
  classical
  have hex_ne : ∀ i : ι, ∃ N : ℕ, i ∈ s → ∀ n ≥ N, (P i).eval (n : ℤ) ≠ 0 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨N, hN⟩ := exists_nat_forall_ge_eval_ne_zero (hP i hi).1
      exact ⟨N, fun _ ↦ hN⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose N_P hN_P using hex_ne
  obtain ⟨N_Q, hN_Q⟩ := exists_nat_forall_ge_eval_pos
    (leadingCoeff_C_two_mul_sub_X_pow_pos hQ_lead hQ_deg)
  set C : ℕ := s.sup (fun i ↦ ∑ j ∈ Finset.range (d + 1), ((P i).coeff j).natAbs) + 1
  have hC : 1 ≤ C := Nat.le_add_left 1 _
  set A : ℕ := 2 * C * (s.card + 1)
  have hA : 1 ≤ A := by
    have : 1 ≤ 2 * C := by omega
    have : 1 ≤ s.card + 1 := Nat.le_add_left 1 _
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨N_exp, hN_exp⟩ := exists_nat_mul_pow_lt_two_pow_div C A d hC hA
  set N : ℕ := max (max 1 N_Q) (max (s.sup N_P) N_exp)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left 1 N_Q) (le_max_left _ _)) hn
  have hnQ : N_Q ≤ n := le_trans (le_trans (le_max_right 1 N_Q) (le_max_left _ _)) hn
  have hnP_sup : s.sup N_P ≤ n :=
    le_trans (le_trans (le_max_left (s.sup N_P) N_exp) (le_max_right _ _)) hn
  have hn_exp : N_exp ≤ n :=
    le_trans (le_trans (le_max_right (s.sup N_P) N_exp) (le_max_right _ _)) hn
  have hQ_dom : (n : ℤ) ^ (d + 1) < 2 * Q.eval (n : ℤ) := by
    have h := hN_Q n hnQ
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
    linarith
  have hn_pow_pos : (0 : ℤ) < (n : ℤ) ^ (d + 1) :=
    pow_pos (by exact_mod_cast hn1) (d + 1)
  have hQ_pos : 0 < Q.eval (n : ℤ) := by linarith
  refine ⟨hQ_pos, ?_⟩
  set M : ℕ := (Q.eval (n : ℤ)).natAbs
  have hM_bound : n ^ (d + 1) ≤ 2 * M := by
    have hM_cast : (M : ℤ) = Q.eval (n : ℤ) := Int.natAbs_of_nonneg hQ_pos.le
    have hcast : ((n ^ (d + 1) : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.mp hcast
  set m : ι → ℕ := fun i ↦ ((P i).eval (n : ℤ)).natAbs
  have hm_ne : ∀ i ∈ s, m i ≠ 0 := by
    intro i hi
    have hni : N_P i ≤ n := le_trans (Finset.le_sup hi) hnP_sup
    exact Int.natAbs_ne_zero.mpr (hN_P i hi n hni)
  have hm_le : ∀ i ∈ s, m i ≤ C * n ^ d := by
    intro i hi
    have h1 := natAbs_eval_le_sum_coeff_mul_pow (hP i hi).2 hn1
    have h2 : ∑ j ∈ Finset.range (d + 1), ((P i).coeff j).natAbs ≤ C :=
      le_trans (Finset.le_sup (f := fun i ↦ ∑ j ∈ Finset.range (d + 1), ((P i).coeff j).natAbs) hi)
        (Nat.le_succ _)
    exact h1.trans (Nat.mul_le_mul_right (n ^ d) h2)
  suffices hdvd_nat : (∏ i ∈ s, m i) ∣ M.factorial by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, natAbs_finset_prod]
    exact hdvd_nat
  have hprod_ne : (∏ i ∈ s, m i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hm_ne
  rw [← Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_ne_zero M)]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_prod_apply hm_ne]
    by_cases hsum0 : ∑ i ∈ s, (m i).factorization p = 0
    · omega
    · obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
      have hp_le : p ≤ C * n ^ d := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ ((m i₀).factorization p) :=
            Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hi₀_ne)
          _ ≤ m i₀ := Nat.ordProj_le p (hm_ne i₀ hi₀_mem)
          _ ≤ C * n ^ d := hm_le i₀ hi₀_mem
      have he_le : ∀ i ∈ s, (m i).factorization p ≤ n / A := by
        intro i hi
        have h2pow : 2 ^ ((m i).factorization p) < 2 ^ (n / A) := by
          calc 2 ^ ((m i).factorization p)
            _ ≤ p ^ ((m i).factorization p) :=
              Nat.pow_le_pow_left hp.two_le _
            _ ≤ m i := Nat.ordProj_le p (hm_ne i hi)
            _ ≤ C * n ^ d := hm_le i hi
            _ < 2 ^ (n / A) := hN_exp n hn_exp
        exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2pow)
      have hsum_le_card : ∑ i ∈ s, (m i).factorization p ≤ s.card * (n / A) := by
        calc ∑ i ∈ s, (m i).factorization p
          _ ≤ ∑ _i ∈ s, (n / A) := Finset.sum_le_sum he_le
          _ = s.card * (n / A) := by simp
      have hcard_le_div : s.card * (n / A) ≤ n / (2 * C) := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * C)).mpr ?_
        calc s.card * (n / A) * (2 * C)
          _ ≤ (s.card + 1) * (n / A) * (2 * C) := by gcongr; omega
          _ = n / A * A := by ring
          _ ≤ n := Nat.div_mul_le_self n A
      have hCnd_pos : 0 < C * n ^ d := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hdiv_le_M : n / (2 * C) ≤ M / (C * n ^ d) := by
        refine (Nat.le_div_iff_mul_le hCnd_pos).mpr ?_
        have hmul2 : 2 * (n / (2 * C) * (C * n ^ d)) ≤ 2 * M := by
          calc 2 * (n / (2 * C) * (C * n ^ d))
            _ = (n / (2 * C) * (2 * C)) * n ^ d := by ring
            _ ≤ n * n ^ d := Nat.mul_le_mul_right (n ^ d) (Nat.div_mul_le_self n (2 * C))
            _ = n ^ (d + 1) := by rw [pow_succ']
            _ ≤ 2 * M := hM_bound
        omega
      have hM_le_p : M / (C * n ^ d) ≤ M / p := Nat.div_le_div_left hp_le hp.pos
      exact hsum_le_card.trans
        (hcard_le_div.trans (hdiv_le_M.trans (hM_le_p.trans (div_le_factorization_factorial hp))))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Polynomial-evaluation reformulation of `prod_eval_dvd_eval_factorial_of_natDegree_le`:
`(∏ i ∈ s, P i).eval (n : ℤ)` divides `(Q.eval (n : ℤ)).natAbs.factorial` for all sufficiently
large `n`. -/
theorem eval_prod_dvd_eval_factorial_of_natDegree_le {ι : Type*} (s : Finset ι)
    (P : ι → ℤ[X]) (d : ℕ) (hP : ∀ i ∈ s, P i ≠ 0 ∧ (P i).natDegree ≤ d)
    {Q : ℤ[X]} (hQ_lead : 0 < Q.leadingCoeff) (hQ_deg : d + 1 ≤ Q.natDegree) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < Q.eval (n : ℤ) ∧
      (∏ i ∈ s, P i).eval (n : ℤ) ∣ ((Q.eval (n : ℤ)).natAbs.factorial : ℤ) := by
  obtain ⟨N, hN⟩ := prod_eval_dvd_eval_factorial_of_natDegree_le s P d hP hQ_lead hQ_deg
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Polynomial.eval_prod]
  exact hN n hn

/-- List version of `prod_eval_dvd_eval_factorial_of_natDegree_le`: for a list `Ps : List ℤ[X]`
of nonzero polynomials of degree at most `d` and `Q : ℤ[X]` with `0 < Q.leadingCoeff` and
`d + 1 ≤ Q.natDegree`, `(Ps.map fun P ↦ P.eval (n : ℤ)).prod` divides
`((Q.eval (n : ℤ)).natAbs.factorial : ℤ)` for all sufficiently large `n : ℕ`. -/
theorem list_prod_eval_dvd_eval_factorial_of_natDegree_le (Ps : List ℤ[X]) (d : ℕ)
    (hPs : ∀ P ∈ Ps, P ≠ 0 ∧ P.natDegree ≤ d)
    {Q : ℤ[X]} (hQ_lead : 0 < Q.leadingCoeff) (hQ_deg : d + 1 ≤ Q.natDegree) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < Q.eval (n : ℤ) ∧
      (Ps.map fun P ↦ P.eval (n : ℤ)).prod ∣ ((Q.eval (n : ℤ)).natAbs.factorial : ℤ) := by
  have hget : ∀ i ∈ Finset.range Ps.length,
      Ps.getD i 1 ≠ 0 ∧ (Ps.getD i 1).natDegree ≤ d :=
    fun i hi ↦ hPs (Ps.getD i 1) (list_getD_mem Ps 1 (Finset.mem_range.mp hi))
  obtain ⟨N, hN⟩ := prod_eval_dvd_eval_factorial_of_natDegree_le
    (Finset.range Ps.length) (fun i ↦ Ps.getD i 1) d hget hQ_lead hQ_deg
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hdvd⟩ := hN n hn
  rw [prod_range_eval_getD_eq_list_prod] at hdvd
  exact ⟨hpos, hdvd⟩

/-- Variant of `list_prod_eval_dvd_eval_factorial_of_natDegree_le` stated for `Ps.prod.eval`. -/
theorem eval_list_prod_dvd_eval_factorial_of_natDegree_le (Ps : List ℤ[X]) (d : ℕ)
    (hPs : ∀ P ∈ Ps, P ≠ 0 ∧ P.natDegree ≤ d)
    {Q : ℤ[X]} (hQ_lead : 0 < Q.leadingCoeff) (hQ_deg : d + 1 ≤ Q.natDegree) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < Q.eval (n : ℤ) ∧
      Ps.prod.eval (n : ℤ) ∣ ((Q.eval (n : ℤ)).natAbs.factorial : ℤ) := by
  obtain ⟨N, hN⟩ := list_prod_eval_dvd_eval_factorial_of_natDegree_le Ps d hPs hQ_lead hQ_deg
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Polynomial.eval_list_prod]
  exact hN n hn

/-- Including a nonzero constant factor `c : ℤ` preserves eventual factorial divisibility. -/
theorem const_mul_prod_eval_dvd_eval_factorial_of_natDegree_le {ι : Type*} (s : Finset ι)
    (P : ι → ℤ[X]) (d : ℕ) {c : ℤ} (hc : c ≠ 0)
    (hP : ∀ i ∈ s, P i ≠ 0 ∧ (P i).natDegree ≤ d)
    {Q : ℤ[X]} (hQ_lead : 0 < Q.leadingCoeff) (hQ_deg : d + 1 ≤ Q.natDegree) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < Q.eval (n : ℤ) ∧
      c * (∏ i ∈ s, (P i).eval (n : ℤ)) ∣ ((Q.eval (n : ℤ)).natAbs.factorial : ℤ) := by
  set Ps : List ℤ[X] := C c :: s.toList.map P
  have hPs : ∀ R ∈ Ps, R ≠ 0 ∧ R.natDegree ≤ d := by
    intro R hR
    simp only [Ps, List.mem_cons, List.mem_map, Finset.mem_toList] at hR
    rcases hR with rfl | ⟨i, hi, rfl⟩
    · exact ⟨C_ne_zero.mpr hc, by simp⟩
    · exact hP i hi
  obtain ⟨N, hN⟩ := list_prod_eval_dvd_eval_factorial_of_natDegree_le Ps d hPs hQ_lead hQ_deg
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hdvd⟩ := hN n hn
  refine ⟨hpos, ?_⟩
  simpa [Ps, List.map_map, Function.comp_def, Finset.prod_map_toList] using hdvd

end

/-! ### 2. Eventually Square-Valued Integer Polynomials Are Squares -/

/-- Real polynomial positivity for large real arguments when `0 < R.leadingCoeff`. -/
private lemma exists_real_forall_ge_eval_pos {R : ℝ[X]} (hlead : 0 < R.leadingCoeff) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x ≥ X₀, 0 < R.eval x := by
  set m := R.natDegree
  set B : ℝ := ∑ j ∈ Finset.range m, |R.coeff j|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set X₀ : ℝ := max 1 ((B + 1) / R.leadingCoeff)
  refine ⟨X₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := by linarith
  have hx_lead : B + 1 ≤ R.leadingCoeff * x := by
    have hdiv : (B + 1) / R.leadingCoeff ≤ x := le_trans (le_max_right _ _) hx
    rw [div_le_iff₀ hlead] at hdiv
    linarith
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hm0' : R.natDegree = 0 := hm0
    rw [hm0']
    simpa [leadingCoeff, hm0'] using hlead
  · have habs : |∑ j ∈ Finset.range m, R.coeff j * x ^ j| ≤ B * x ^ (m - 1) := by
      calc |∑ j ∈ Finset.range m, R.coeff j * x ^ j|
        _ ≤ ∑ j ∈ Finset.range m, |R.coeff j * x ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range m, |R.coeff j| * x ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le j)]
        _ ≤ ∑ j ∈ Finset.range m, |R.coeff j| * x ^ (m - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ m - 1 := by
            have := Finset.mem_range.mp hj
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hj_le) (abs_nonneg _)
        _ = B * x ^ (m - 1) := by rw [← Finset.sum_mul]
    have hm_eq : m = (m - 1) + 1 := by omega
    have htop : (B + 1) * x ^ (m - 1) ≤ R.leadingCoeff * x ^ m := by
      conv_rhs => rw [hm_eq, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx_lead (pow_nonneg hx_pos.le (m - 1))
    have hpow_pos : 0 < x ^ (m - 1) := pow_pos hx_pos (m - 1)
    have hlow := (abs_le.mp habs).1
    change -(B * x ^ (m - 1)) ≤ ∑ j ∈ Finset.range m, R.coeff j * x ^ j at hlow
    change 0 < (∑ j ∈ Finset.range m, R.coeff j * x ^ j) + R.leadingCoeff * x ^ m
    nlinarith

/-- Real polynomial upper bound for `1 ≤ x` when `R.natDegree ≤ D`. -/
private lemma abs_eval_le_sum_coeff_mul_pow {R : ℝ[X]} {D : ℕ} (hdeg : R.natDegree ≤ D)
    {x : ℝ} (hx : 1 ≤ x) :
    |R.eval x| ≤ (∑ j ∈ Finset.range (D + 1), |R.coeff j|) * x ^ D := by
  have hx0 : 0 ≤ x := by linarith
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc |∑ j ∈ Finset.range (D + 1), R.coeff j * x ^ j|
    _ ≤ ∑ j ∈ Finset.range (D + 1), |R.coeff j * x ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (D + 1), |R.coeff j| * x ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 j)]
    _ ≤ ∑ j ∈ Finset.range (D + 1), |R.coeff j| * x ^ D := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hj_le) (abs_nonneg _)
    _ = (∑ j ∈ Finset.range (D + 1), |R.coeff j|) * x ^ D := by rw [← Finset.sum_mul]

/-- Numerator polynomials `Q_j` for the `j`-th derivative `Q_j(x) / (√p(x))^(2j+1)` of `√p(x)`. -/
private noncomputable def sqrtDerivNum (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | j + 1 =>
    (sqrtDerivNum p j).derivative * p -
      C ((2 * (j : ℝ) + 1) / 2) * sqrtDerivNum p j * p.derivative

private lemma natDegree_sqrtDerivNum_le {p : ℝ[X]} (hd : 1 ≤ p.natDegree) :
    ∀ j : ℕ, (sqrtDerivNum p j).natDegree ≤ p.natDegree + j * (p.natDegree - 1)
  | 0 => by simp [sqrtDerivNum]
  | j + 1 => by
    have ih := natDegree_sqrtDerivNum_le hd j
    dsimp only [sqrtDerivNum]
    set Q := sqrtDerivNum p j
    rw [Nat.succ_mul]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · by_cases hQ' : Q.derivative = 0
      · simp [hQ']
      · have hQ1 : 1 ≤ Q.natDegree := by
          by_contra hlt
          have h0 : Q.natDegree = 0 := by omega
          exact hQ' (derivative_of_natDegree_zero h0)
        have hd1 : Q.derivative.natDegree ≤ Q.natDegree - 1 := natDegree_derivative_le Q
        have hdm : (Q.derivative * p).natDegree ≤ Q.derivative.natDegree + p.natDegree :=
          natDegree_mul_le
        omega
    · have hcQ : (C ((2 * (j : ℝ) + 1) / 2) * Q).natDegree ≤ Q.natDegree := natDegree_C_mul_le _ _
      have hp' : p.derivative.natDegree ≤ p.natDegree - 1 := natDegree_derivative_le p
      have hdm : (C ((2 * (j : ℝ) + 1) / 2) * Q * p.derivative).natDegree ≤
          (C ((2 * (j : ℝ) + 1) / 2) * Q).natDegree + p.derivative.natDegree :=
        natDegree_mul_le
      omega

/-- Explicit `j`-th derivative function `Q_j(x) / (√p(x))^(2j+1)` on `{x | 0 < p(x)}`. -/
private noncomputable def sqrtDerivFun (p : ℝ[X]) (j : ℕ) (x : ℝ) : ℝ :=
  (sqrtDerivNum p j).eval x / (Real.sqrt (p.eval x)) ^ (2 * j + 1)

private lemma sqrtDerivFun_zero_of_pos {p : ℝ[X]} {x : ℝ} (hx : 0 < p.eval x) :
    sqrtDerivFun p 0 x = Real.sqrt (p.eval x) := by
  have hs_ne : Real.sqrt (p.eval x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  simp only [sqrtDerivFun, sqrtDerivNum, mul_zero, zero_add, pow_one]
  rw [div_eq_iff hs_ne]
  exact (Real.mul_self_sqrt hx.le).symm

private lemma hasDerivAt_sqrtDerivFun {p : ℝ[X]} (j : ℕ) {x : ℝ} (hx : 0 < p.eval x) :
    HasDerivAt (sqrtDerivFun p j) (sqrtDerivFun p (j + 1) x) x := by
  set s : ℝ → ℝ := fun t ↦ Real.sqrt (p.eval t)
  have hs_pos : 0 < s x := Real.sqrt_pos.mpr hx
  have hs_ne : s x ≠ 0 := hs_pos.ne'
  have hp_deriv : HasDerivAt (fun t ↦ p.eval t) (p.derivative.eval x) x := p.hasDerivAt x
  have hs_deriv : HasDerivAt s ((1 / (2 * s x)) * p.derivative.eval x) x :=
    (Real.hasDerivAt_sqrt hx.ne').comp x hp_deriv
  set m : ℕ := 2 * j + 1
  have hpow_deriv : HasDerivAt (fun t ↦ (s t) ^ m)
      ((m : ℝ) * (s x) ^ (m - 1) * ((1 / (2 * s x)) * p.derivative.eval x)) x :=
    hs_deriv.pow m
  have hQ_deriv : HasDerivAt (fun t ↦ (sqrtDerivNum p j).eval t)
      ((sqrtDerivNum p j).derivative.eval x) x :=
    (sqrtDerivNum p j).hasDerivAt x
  have hdiv := hQ_deriv.div hpow_deriv (pow_ne_zero m hs_ne)
  refine hdiv.congr_deriv ?_
  have hm_sub : m - 1 = 2 * j := by omega
  have hm_cast : (m : ℝ) = 2 * (j : ℝ) + 1 := by
    simp [m]
  have hp_sq : p.eval x = (s x) ^ 2 := (Real.sq_sqrt hx.le).symm
  simp only [sqrtDerivFun, sqrtDerivNum, eval_sub, eval_mul, eval_C]
  change ((sqrtDerivNum p j).derivative.eval x * (s x) ^ m -
      (sqrtDerivNum p j).eval x *
        ((m : ℝ) * (s x) ^ (m - 1) * (1 / (2 * s x) * p.derivative.eval x))) /
      ((s x) ^ m) ^ 2 =
    ((sqrtDerivNum p j).derivative.eval x * p.eval x -
      (2 * (j : ℝ) + 1) / 2 * (sqrtDerivNum p j).eval x * p.derivative.eval x) /
      (s x) ^ (2 * (j + 1) + 1)
  rw [hm_sub, hm_cast, hp_sq]
  have hm_eq : m = 2 * j + 1 := rfl
  rw [hm_eq]
  have hpow1 : (s x) ^ (2 * j + 1) = (s x) ^ (2 * j) * s x := by ring
  have hpow2 : (s x) ^ (2 * (j + 1) + 1) = (s x) ^ (2 * j) * (s x) ^ 3 := by ring
  rw [hpow1, hpow2]
  field_simp [hs_ne]

/-- Iterated forward difference of step `1` commutes with differentiation on `[a, ∞)`. -/
private lemma hasDerivAt_fwdDiff_iter {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ a, HasDerivAt f (f' x) x) :
    ∀ (r : ℕ) {x : ℝ}, x ≥ a →
      HasDerivAt ((fwdDiff (1 : ℝ))^[r] f) (((fwdDiff (1 : ℝ))^[r] f') x) x
  | 0, x, hx => hf x hx
  | r + 1, x, hx => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : HasDerivAt ((fwdDiff (1 : ℝ))^[r] f) (((fwdDiff (1 : ℝ))^[r] f') x) x :=
      hasDerivAt_fwdDiff_iter hf r hx
    have h2 : HasDerivAt (fun y : ℝ ↦ ((fwdDiff (1 : ℝ))^[r] f) (y + 1))
        (((fwdDiff (1 : ℝ))^[r] f') (x + 1)) x := by
      have hc := (hasDerivAt_fwdDiff_iter hf r (x := x + 1) (by linarith)).comp x
        ((hasDerivAt_id x).add_const (1 : ℝ))
      rw [mul_one] at hc
      exact hc
    exact h2.sub h1

/-- Iterated mean value bound: if `g j` has derivative `g (j + 1)` on `[a, ∞)` for `j < k` and
`|g k x| ≤ M` on `[a, ∞)`, then `|((fwdDiff 1)^[k] (g 0)) x| ≤ M` on `[a, ∞)`. -/
private lemma abs_fwdDiff_iter_le_of_hasDerivAt {a M : ℝ} :
    ∀ (k : ℕ) (g : ℕ → ℝ → ℝ),
      (∀ j < k, ∀ x ≥ a, HasDerivAt (g j) (g (j + 1) x) x) →
      (∀ x ≥ a, |g k x| ≤ M) →
      ∀ x ≥ a, |((fwdDiff (1 : ℝ))^[k] (g 0)) x| ≤ M
  | 0, g, _, hM, x, hx => hM x hx
  | k + 1, g, hg, hM, x, hx => by
    set F : ℝ → ℝ := (fwdDiff (1 : ℝ))^[k] (g 0)
    set F' : ℝ → ℝ := (fwdDiff (1 : ℝ))^[k] (g 1)
    have hF_deriv : ∀ y ≥ a, HasDerivAt F (F' y) y :=
      fun y hy ↦ hasDerivAt_fwdDiff_iter (hg 0 (Nat.zero_lt_succ k)) k hy
    have hcont : ContinuousOn F (Set.Icc x (x + 1)) := by
      intro y hy
      exact (hF_deriv y (le_trans hx hy.1)).continuousAt.continuousWithinAt
    have hderiv_oo : ∀ y ∈ Set.Ioo x (x + 1), HasDerivAt F (F' y) y :=
      fun y hy ↦ hF_deriv y (le_trans hx (le_of_lt hy.1))
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope F F' (by linarith : x < x + 1) hcont hderiv_oo
    have hstep : ((fwdDiff (1 : ℝ))^[k + 1] (g 0)) x = F' ξ := by
      rw [Function.iterate_succ_apply']
      simp only [fwdDiff]
      have h1 : (x + 1) - x = 1 := by ring
      rw [h1, div_one] at hslope
      exact hslope.symm
    rw [hstep]
    exact abs_fwdDiff_iter_le_of_hasDerivAt k (fun j ↦ g (j + 1))
      (fun j hj y hy ↦ hg (j + 1) (Nat.succ_lt_succ hj) y hy)
      hM ξ (le_trans hx (le_of_lt hξ.1))

/-- Falling-factorial identity `(j! * t.choose j : ℤ) = ∏ i ∈ range j, (t - i)` for all `t, j`. -/
private lemma natCast_factorial_mul_choose_eq_prod (t j : ℕ) :
    ((j.factorial * t.choose j : ℕ) : ℤ) = ∏ i ∈ Finset.range j, ((t : ℤ) - (i : ℤ)) := by
  rcases lt_or_ge t j with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, Nat.cast_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)).symm
  · rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ t := le_trans (le_of_lt (Finset.mem_range.mp hi)) hge
    exact Nat.cast_sub hi_le

/-- If `R ^ 2 = C ((m : ℤ) ^ 2) * P` in `ℤ[X]` with `m ≠ 0` and `0 < P.leadingCoeff`, then `P` is
a square in `ℤ[X]`. -/
private lemma exists_sq_of_sq_eq_C_sq_mul {P R : ℤ[X]} {m : ℕ} (hm : m ≠ 0)
    (hlead : 0 < P.leadingCoeff) (heq : R ^ 2 = C ((m : ℤ) ^ 2) * P) :
    ∃ Q : ℤ[X], P = Q ^ 2 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hlead
  have hP_cont_ne : P.content ≠ 0 := mt content_eq_zero_iff.mp hP0
  have hP_cont_nn : 0 ≤ P.content := by
    by_contra hneg
    push Not at hneg
    have hnorm := normalize_content (p := P)
    rw [Int.normalize_of_nonpos hneg.le] at hnorm
    linarith
  have hassoc1 : Associated (R ^ 2).content (R.content * R.content) := by
    rw [sq]
    exact associated_content_mul R R
  have hassoc2 : Associated (C ((m : ℤ) ^ 2) * P).content ((m : ℤ) ^ 2 * P.content) :=
    associated_content_C_mul ((m : ℤ) ^ 2) P
  have hnat_eq : R.content.natAbs ^ 2 = m ^ 2 * P.content.natAbs := by
    have h1 := Int.associated_iff_natAbs.mp hassoc1
    have h2 := Int.associated_iff_natAbs.mp hassoc2
    rw [heq] at h1
    rw [h1] at h2
    simpa [sq, Int.natAbs_mul, Int.natAbs_pow] using h2
  have hm_dvd : m ∣ R.content.natAbs := by
    by_cases hk0 : R.content.natAbs = 0
    · rw [hk0]
      exact dvd_zero m
    · rw [← Nat.factorization_le_iff_dvd hm hk0]
      intro p
      have hdvd_sq : m ^ 2 ∣ R.content.natAbs ^ 2 := by
        rw [hnat_eq]
        exact dvd_mul_right (m ^ 2) _
      have hle :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm) (pow_ne_zero 2 hk0)).mpr hdvd_sq p
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
      omega
  obtain ⟨q, hq⟩ := hm_dvd
  have hPq : P.content.natAbs = q ^ 2 := by
    have hmul : m ^ 2 * q ^ 2 = m ^ 2 * P.content.natAbs := by
      calc m ^ 2 * q ^ 2 = (m * q) ^ 2 := by ring
        _ = R.content.natAbs ^ 2 := by rw [← hq]
        _ = m ^ 2 * P.content.natAbs := hnat_eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.pos_of_ne_zero hm)) hmul.symm
  have hP_cont_eq : P.content = (q : ℤ) ^ 2 := by
    have hcast : P.content = (P.content.natAbs : ℤ) := (Int.natAbs_of_nonneg hP_cont_nn).symm
    rw [hcast, hPq, Nat.cast_pow]
  have hR_cont_sq : R.content ^ 2 = (m : ℤ) ^ 2 * P.content := by
    have habs : R.content ^ 2 = (R.content.natAbs : ℤ) ^ 2 := (Int.natAbs_pow_two R.content).symm
    rw [habs, hq, hP_cont_eq]
    push_cast
    ring
  have hprim_sq : R.primPart ^ 2 = P.primPart := by
    have hR_decomp := eq_C_content_mul_primPart R
    have hP_decomp := eq_C_content_mul_primPart P
    have heq' : C (R.content ^ 2) * R.primPart ^ 2 =
        C ((m : ℤ) ^ 2 * P.content) * P.primPart := by
      calc C (R.content ^ 2) * R.primPart ^ 2
        _ = (C R.content * R.primPart) ^ 2 := by rw [mul_pow, ← C_pow]
        _ = R ^ 2 := by rw [← hR_decomp]
        _ = C ((m : ℤ) ^ 2) * P := heq
        _ = C ((m : ℤ) ^ 2) * (C P.content * P.primPart) := by rw [← hP_decomp]
        _ = C ((m : ℤ) ^ 2 * P.content) * P.primPart := by rw [← mul_assoc, ← C_mul]
    rw [hR_cont_sq] at heq'
    have hscalar_ne : C ((m : ℤ) ^ 2 * P.content) ≠ 0 :=
      C_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm)) hP_cont_ne)
    exact mul_left_cancel₀ hscalar_ne heq'
  refine ⟨C (q : ℤ) * R.primPart, ?_⟩
  calc P = C P.content * P.primPart := eq_C_content_mul_primPart P
    _ = C ((q : ℤ) ^ 2) * R.primPart ^ 2 := by rw [hP_cont_eq, hprim_sq]
    _ = (C (q : ℤ) * R.primPart) ^ 2 := by rw [mul_pow, ← C_pow]

public section

/-- If a nonzero integer polynomial `P` satisfies `0 ≤ P.eval (n : ℤ)` for all sufficiently large
`n : ℕ`, then `0 < P.leadingCoeff`. -/
theorem leadingCoeff_pos_of_eventually_nonneg_eval {P : ℤ[X]} (hP : P ≠ 0)
    (hnn : ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 ≤ P.eval (n : ℤ)) :
    0 < P.leadingCoeff := by
  obtain ⟨N₀, hN₀⟩ := hnn
  have hne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : 0 < (-P).leadingCoeff := by simp [hlt]
    obtain ⟨N₁, hN₁⟩ := exists_nat_forall_ge_eval_pos hneg
    have h1 := hN₀ (max N₀ N₁) (le_max_left _ _)
    have h2 := hN₁ (max N₀ N₁) (le_max_right _ _)
    rw [eval_neg] at h2
    linarith
  · exact hgt

/-- If a nonconstant polynomial `P : ℤ[X]` takes perfect-square values `IsSquare (P.eval (n : ℤ))`
for all sufficiently large `n : ℕ`, then `P = Q ^ 2` for some `Q : ℤ[X]`. -/
theorem exists_sq_of_eventually_isSquare_eval {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree)
    (hsq : ∃ N₀ : ℕ, ∀ n ≥ N₀, IsSquare (P.eval (n : ℤ))) :
    ∃ Q : ℤ[X], P = Q ^ 2 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hdeg
  obtain ⟨N₀, hN₀⟩ := hsq
  have hlead : 0 < P.leadingCoeff := by
    refine leadingCoeff_pos_of_eventually_nonneg_eval hP0 ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨r, hr⟩ := hN₀ n hn
    rw [hr]
    exact mul_self_nonneg r
  set d : ℕ := P.natDegree
  set k : ℕ := d + 1
  set p : ℝ[X] := P.map (algebraMap ℤ ℝ)
  have hp_deg : p.natDegree = d := P.natDegree_map_eq_of_injective Int.cast_injective
  have hp_lead : 0 < p.leadingCoeff := by
    rw [leadingCoeff_map_of_injective Int.cast_injective, eq_intCast]
    exact_mod_cast hlead
  have h2P_pos : 0 < (C (2 : ℤ) * P - X ^ d).leadingCoeff :=
    leadingCoeff_C_two_mul_sub_X_pow_pos hlead le_rfl
  have h2p_pos : 0 < (C (2 : ℝ) * p - X ^ d).leadingCoeff := by
    have hmap : (C (2 : ℤ) * P - X ^ d).map (algebraMap ℤ ℝ) = C (2 : ℝ) * p - X ^ d := by
      simp only [p, map_ofNat, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_pow, Polynomial.map_X]
    rw [← hmap, leadingCoeff_map_of_injective Int.cast_injective, eq_intCast]
    exact_mod_cast h2P_pos
  obtain ⟨X₀, hX₀_one, hX₀⟩ := exists_real_forall_ge_eval_pos h2p_pos
  set X₁ : ℝ := max 2 X₀
  have hp_lower : ∀ x ≥ X₁, 1 ≤ p.eval x ∧ x ^ d / 2 ≤ p.eval x := by
    intro x hx
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : X₀ ≤ x := le_trans (le_max_right _ _) hx
    have hsub := hX₀ x hx0
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hsub
    have hxd_ge_two : (2 : ℝ) ≤ x ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ x ^ 1 := pow_le_pow_left₀ (by norm_num) hx2 1
        _ ≤ x ^ d := pow_le_pow_right₀ (by linarith) hdeg
    constructor <;> linarith
  set D_num : ℕ := d + k * (d - 1)
  have hQk_deg : (sqrtDerivNum p k).natDegree ≤ D_num := by
    have h := natDegree_sqrtDerivNum_le (by omega : 1 ≤ p.natDegree) k
    rwa [hp_deg] at h
  set C_num : ℝ := ∑ j ∈ Finset.range (D_num + 1), |(sqrtDerivNum p k).coeff j|
  have hC_num_nn : 0 ≤ C_num := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set B_const : ℝ := (C_num + 1) * (2 : ℝ) ^ k
  have hB_pos : 0 < B_const := by positivity
  set X₂ : ℝ := max X₁ (2 * B_const)
  have hgk_bound : ∀ x ≥ X₂, |sqrtDerivFun p k x| ≤ (1 : ℝ) / 2 := by
    intro x hx
    have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) hx
    have hxB : 2 * B_const ≤ x := le_trans (le_max_right _ _) hx
    have hx_ge1 : 1 ≤ x := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_trans (le_max_left _ _) hx1)
    have hx_pos : 0 < x := by linarith
    obtain ⟨hp1, hp_half⟩ := hp_lower x hx1
    have hs_ge1 : 1 ≤ Real.sqrt (p.eval x) := Real.one_le_sqrt.mpr hp1
    have hden_ge : x ^ (d * k) / (2 : ℝ) ^ k ≤ (Real.sqrt (p.eval x)) ^ (2 * k + 1) := by
      calc x ^ (d * k) / (2 : ℝ) ^ k
        _ = (x ^ d / 2) ^ k := by rw [div_pow, ← pow_mul]
        _ ≤ (p.eval x) ^ k := pow_le_pow_left₀ (by positivity) hp_half k
        _ = ((Real.sqrt (p.eval x)) ^ 2) ^ k * 1 := by rw [Real.sq_sqrt (by linarith), mul_one]
        _ ≤ ((Real.sqrt (p.eval x)) ^ 2) ^ k * Real.sqrt (p.eval x) :=
          mul_le_mul_of_nonneg_left hs_ge1 (by positivity)
        _ = (Real.sqrt (p.eval x)) ^ (2 * k + 1) := by ring
    have hnum_le : |(sqrtDerivNum p k).eval x| ≤ (C_num + 1) * x ^ D_num := by
      have h1 := abs_eval_le_sum_coeff_mul_pow hQk_deg hx_ge1
      have h2 : C_num * x ^ D_num ≤ (C_num + 1) * x ^ D_num :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact h1.trans h2
    have hexp_eq : d * k = D_num + 1 := by
      dsimp only [k, D_num]
      zify [hdeg]
      ring
    have hden_pos : 0 < (Real.sqrt (p.eval x)) ^ (2 * k + 1) := by positivity
    have hlow_pos : 0 < x ^ (d * k) / (2 : ℝ) ^ k := by positivity
    simp only [sqrtDerivFun, abs_div, abs_of_pos hden_pos]
    calc |(sqrtDerivNum p k).eval x| / (Real.sqrt (p.eval x)) ^ (2 * k + 1)
      _ ≤ ((C_num + 1) * x ^ D_num) / (x ^ (d * k) / (2 : ℝ) ^ k) :=
        div_le_div₀ (by positivity) hnum_le hlow_pos hden_ge
      _ = (B_const * x ^ D_num) / (x ^ D_num * x) := by
        rw [hexp_eq, pow_succ]
        simp only [B_const]
        field_simp [hx_pos.ne']
      _ = B_const / x := by
        rw [mul_comm (x ^ D_num) x, mul_div_mul_right _ _ (pow_ne_zero _ hx_pos.ne')]
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hx_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
  have hmvt : ∀ x ≥ X₂, |((fwdDiff (1 : ℝ))^[k] (sqrtDerivFun p 0)) x| ≤ 1 / 2 :=
    abs_fwdDiff_iter_le_of_hasDerivAt k (sqrtDerivFun p)
      (fun j _ y hy ↦
        hasDerivAt_sqrtDerivFun j (lt_of_lt_of_le zero_lt_one
          (hp_lower y (le_trans (le_max_left _ _) hy)).1))
      hgk_bound
  have hex_y : ∀ n : ℕ, ∃ r : ℕ, N₀ ≤ n → P.eval (n : ℤ) = (r : ℤ) ^ 2 := by
    intro n
    by_cases hn : N₀ ≤ n
    · obtain ⟨z, hz⟩ := hN₀ n hn
      exact ⟨z.natAbs, fun _ ↦ by rw [hz, ← sq, Int.natAbs_pow_two]⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose r hr using hex_y
  set y : ℕ → ℤ := fun n ↦ (r n : ℤ)
  set N : ℕ := max N₀ (Nat.ceil X₂)
  have hy_real : ∀ m ≥ N, (y m : ℝ) = sqrtDerivFun p 0 (m : ℝ) := by
    intro m hm
    have hm0 : N₀ ≤ m := le_trans (le_max_left _ _) hm
    have hmX₂ : X₂ ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil X₂) (by exact_mod_cast le_trans (le_max_right _ _) hm)
    have hp_pos : 0 < p.eval (m : ℝ) :=
      lt_of_lt_of_le zero_lt_one (hp_lower (m : ℝ) (le_trans (le_max_left _ _) hmX₂)).1
    have hpeval : p.eval (m : ℝ) = (y m : ℝ) ^ 2 := by
      have h1 : p.eval (m : ℝ) = ((P.eval (m : ℤ) : ℤ) : ℝ) := by
        simp [p]
      rw [h1, hr m hm0]
      push_cast
      rfl
    have hy_nn : (0 : ℝ) ≤ (y m : ℝ) := by
      dsimp only [y]
      positivity
    rw [sqrtDerivFun_zero_of_pos hp_pos, hpeval]
    exact (Real.sqrt_sq hy_nn).symm
  have hdiff_zero : ∀ n ≥ N, ((fwdDiff (1 : ℕ))^[k] y) n = 0 := by
    intro n hn
    have hnX₂ : X₂ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil X₂) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hcast_eq :
        ((((fwdDiff (1 : ℕ))^[k] y) n : ℤ) : ℝ) =
          ((fwdDiff (1 : ℝ))^[k] (sqrtDerivFun p 0)) (n : ℝ) := by
      rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnj : N ≤ n + j := by omega
      have hy_nj := hy_real (n + j) hnj
      simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_natCast]
      congr 1
      simpa [Nat.cast_add] using hy_nj
    have habs_lt : |((((fwdDiff (1 : ℕ))^[k] y) n : ℤ) : ℝ)| < 1 := by
      rw [hcast_eq]
      exact lt_of_le_of_lt (hmvt (n : ℝ) hnX₂) (by norm_num)
    have habs_int : |((fwdDiff (1 : ℕ))^[k] y) n| < 1 := by exact_mod_cast habs_lt
    have ⟨_, _⟩ := abs_lt.mp habs_int
    omega
  set g : ℕ → ℤ := fun t ↦ y (N + t)
  have hg_diff_k : (fwdDiff (1 : ℕ))^[k] g = 0 := by
    ext t
    simp only [Pi.zero_apply]
    have hg_eq : g = fun r ↦ y (r + N) := funext fun r ↦ congrArg y (Nat.add_comm N r)
    rw [hg_eq, fwdDiff_iter_comp_add (h := (1 : ℕ)) y N k t, Nat.add_comm t N]
    exact hdiff_zero (N + t) (Nat.le_add_right N t)
  have hg_diff_ge : ∀ j ≥ k, ((fwdDiff (1 : ℕ))^[j] g) 0 = 0 := by
    intro j hj
    have hj_eq : j = (j - k) + k := (Nat.sub_add_cancel hj).symm
    rw [hj_eq, Function.iterate_add_apply, hg_diff_k, fwdDiff_iter_eq_sum_shift]
    simp
  have hg_newton :
      ∀ t : ℕ, g t = ∑ j ∈ Finset.range k, (t.choose j : ℤ) * ((fwdDiff (1 : ℕ))^[j] g) 0 := by
    intro t
    have hshift := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ)) g t 0
    simp only [zero_add, smul_eq_mul, mul_one] at hshift
    rw [hshift]
    have hsub1 : Finset.range (t + 1) ⊆ Finset.range (max (t + 1) k) :=
      Finset.range_mono (le_max_left _ _)
    have hsub2 : Finset.range k ⊆ Finset.range (max (t + 1) k) :=
      Finset.range_mono (le_max_right _ _)
    have h1 :
        (∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * ((fwdDiff (1 : ℕ))^[j] g) 0) =
          ∑ j ∈ Finset.range (max (t + 1) k), (t.choose j : ℤ) * ((fwdDiff (1 : ℕ))^[j] g) 0 := by
      refine Finset.sum_subset hsub1 fun j _ hj_not ↦ ?_
      have hgt : t < j := by
        rw [Finset.mem_range, not_lt] at hj_not
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    have h2 :
        (∑ j ∈ Finset.range k, (t.choose j : ℤ) * ((fwdDiff (1 : ℕ))^[j] g) 0) =
          ∑ j ∈ Finset.range (max (t + 1) k), (t.choose j : ℤ) * ((fwdDiff (1 : ℕ))^[j] g) 0 := by
      refine Finset.sum_subset hsub2 fun j _ hj_not ↦ ?_
      have hge : k ≤ j := by
        rw [Finset.mem_range, not_lt] at hj_not
        exact hj_not
      simp [hg_diff_ge j hge]
    exact h1.trans h2.symm
  set R₀ : ℤ[X] := ∑ j ∈ Finset.range k,
    C (((k.factorial / j.factorial : ℕ) : ℤ) * ((fwdDiff (1 : ℕ))^[j] g) 0) *
      ∏ i ∈ Finset.range j, (X - C (i : ℤ))
  set R : ℤ[X] := R₀.comp (X - C (N : ℤ))
  have hR_eval : ∀ t : ℕ, R.eval ((N + t : ℕ) : ℤ) = (k.factorial : ℤ) * y (N + t) := by
    intro t
    have hsub_N : ((N + t : ℕ) : ℤ) - (N : ℤ) = (t : ℤ) := by
      push_cast
      ring
    simp only [R, eval_comp, eval_sub, eval_X, eval_C, hsub_N]
    rw [← coe_evalRingHom]
    dsimp only [R₀]
    rw [map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [show y (N + t) = g t from rfl, hg_newton t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
    have hfact_eq : k.factorial = (k.factorial / j.factorial) * j.factorial :=
      (Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj_le)).symm
    have hprod_eq := natCast_factorial_mul_choose_eq_prod t j
    rw [← hprod_eq]
    conv_rhs => rw [hfact_eq]
    push_cast
    ring
  have hR_sq_eq : R ^ 2 = C ((k.factorial : ℤ) ^ 2) * P := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have hinf : (Set.Ici N).Infinite := Set.Ici_infinite N
    refine (hinf.image (Nat.cast_injective (R := ℤ)).injOn).mono ?_
    rintro x ⟨n, hn, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_pow, eval_mul, eval_C]
    have hn_eq : n = N + (n - N) := (Nat.add_sub_of_le hn).symm
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    rw [hn_eq, hR_eval (n - N), ← hn_eq]
    have hy_sq : y n ^ 2 = P.eval (n : ℤ) := (hr n hn0).symm
    calc ((k.factorial : ℤ) * y n) ^ 2
      _ = (k.factorial : ℤ) ^ 2 * y n ^ 2 := by ring
      _ = (k.factorial : ℤ) ^ 2 * P.eval (n : ℤ) := by rw [hy_sq]
  exact exists_sq_of_sq_eq_C_sq_mul (Nat.factorial_ne_zero k) hlead
    (by simpa using hR_sq_eq)

end

/-! ### 3. Explicit Schinzel $d = 3$ Algebraic Factorization -/

private lemma natDegree_quadratic_of_ne_zero {c₂ c₁ c₀ : ℤ} (hc₂ : c₂ ≠ 0) :
    (C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree = 2 := by
  compute_degree!

private lemma natDegree_cubic_of_ne_zero {c₃ c₂ c₁ c₀ : ℤ} (hc₃ : c₃ ≠ 0) :
    (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree = 3 := by
  compute_degree!

public section

/-- Leading-coefficient polynomial $a_r(a, b, c, d, k)$ in the degree-$3$ Schinzel quadratic
substitution $Q(X) = a_r X^2 + b_r X + 2k$. -/
def cubicSchinzelLeadCoeff (a b c d k : ℤ) : ℤ :=
  16 * a ^ 4 * k ^ 3 + 8 * a ^ 3 * b * k ^ 2 + 16 * a ^ 3 * c * k -
    4 * a ^ 2 * b ^ 2 * k - 16 * a ^ 3 * d + 8 * a ^ 2 * b * c - 2 * a * b ^ 3

/-- Definitional unfolding of `cubicSchinzelLeadCoeff`. -/
theorem cubicSchinzelLeadCoeff_def (a b c d k : ℤ) :
    cubicSchinzelLeadCoeff a b c d k =
      16 * a ^ 4 * k ^ 3 + 8 * a ^ 3 * b * k ^ 2 + 16 * a ^ 3 * c * k -
        4 * a ^ 2 * b ^ 2 * k - 16 * a ^ 3 * d + 8 * a ^ 2 * b * c - 2 * a * b ^ 3 := by
  rfl

/-- Linear-coefficient polynomial $b_r(a, b, c, k)$ in the degree-$3$ Schinzel quadratic
substitution $Q(X) = a_r X^2 + b_r X + 2k$. -/
def cubicSchinzelLinCoeff (a b c k : ℤ) : ℤ :=
  -(12 * a ^ 2 * k ^ 2 + 4 * a * b * k + 4 * a * c - b ^ 2)

/-- Definitional unfolding of `cubicSchinzelLinCoeff`. -/
theorem cubicSchinzelLinCoeff_def (a b c k : ℤ) :
    cubicSchinzelLinCoeff a b c k = -(12 * a ^ 2 * k ^ 2 + 4 * a * b * k + 4 * a * c - b ^ 2) := by
  rfl

/-- Quadratic inner polynomial $Q(X) = a_r X^2 + b_r X + 2k$ for Schinzel's degree-$3$
composition factorization. -/
noncomputable def cubicSchinzelInner (a b c d k : ℤ) : ℤ[X] :=
  C (cubicSchinzelLeadCoeff a b c d k) * X ^ 2 + C (cubicSchinzelLinCoeff a b c k) * X + C (2 * k)

/-- Definitional unfolding of `cubicSchinzelInner`. -/
theorem cubicSchinzelInner_def (a b c d k : ℤ) :
    cubicSchinzelInner a b c d k =
      C (cubicSchinzelLeadCoeff a b c d k) * X ^ 2 +
        C (cubicSchinzelLinCoeff a b c k) * X + C (2 * k) := by
  rfl

/-- Fully expanded polynomial expression for `cubicSchinzelInner`. -/
theorem cubicSchinzelInner_eq (a b c d k : ℤ) :
    cubicSchinzelInner a b c d k =
      C (16 * a ^ 4 * k ^ 3 + 8 * a ^ 3 * b * k ^ 2 + 16 * a ^ 3 * c * k -
          4 * a ^ 2 * b ^ 2 * k - 16 * a ^ 3 * d + 8 * a ^ 2 * b * c - 2 * a * b ^ 3) * X ^ 2 +
        C (-(12 * a ^ 2 * k ^ 2 + 4 * a * b * k + 4 * a * c - b ^ 2)) * X + C (2 * k) := by
  rfl

@[simp]
theorem cubicSchinzelInner_eval (a b c d k x : ℤ) :
    (cubicSchinzelInner a b c d k).eval x =
      cubicSchinzelLeadCoeff a b c d k * x ^ 2 + cubicSchinzelLinCoeff a b c k * x + 2 * k := by
  simp [cubicSchinzelInner]

theorem cubicSchinzelInner_eval_zero (a b c d k : ℤ) :
    (cubicSchinzelInner a b c d k).eval 0 = 2 * k := by
  simp [cubicSchinzelInner]

@[simp]
theorem cubicSchinzelInner_coeff_two (a b c d k : ℤ) :
    (cubicSchinzelInner a b c d k).coeff 2 = cubicSchinzelLeadCoeff a b c d k := by
  simp only [cubicSchinzelInner, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

@[simp]
theorem cubicSchinzelInner_coeff_one (a b c d k : ℤ) :
    (cubicSchinzelInner a b c d k).coeff 1 = cubicSchinzelLinCoeff a b c k := by
  simp only [cubicSchinzelInner, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

@[simp]
theorem cubicSchinzelInner_coeff_zero (a b c d k : ℤ) :
    (cubicSchinzelInner a b c d k).coeff 0 = 2 * k := by
  simp only [cubicSchinzelInner, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Primary cubic factor $R(X) = 4 a^2 a_r X^3 + 4 a^2 b_r X^2 + 2 a (6 a k + b) X - 1$ dividing
$(a X^3 + b X^2 + c X + d) \circ Q(X)$ in $\mathbb{Z}[X]$. -/
noncomputable def cubicSchinzelFactor (a b c d k : ℤ) : ℤ[X] :=
  C (4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k) * X ^ 3 +
    C (4 * a ^ 2 * cubicSchinzelLinCoeff a b c k) * X ^ 2 +
    C (2 * a * (6 * a * k + b)) * X - 1

/-- Definitional unfolding of `cubicSchinzelFactor`. -/
theorem cubicSchinzelFactor_def (a b c d k : ℤ) :
    cubicSchinzelFactor a b c d k =
      C (4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k) * X ^ 3 +
        C (4 * a ^ 2 * cubicSchinzelLinCoeff a b c k) * X ^ 2 +
        C (2 * a * (6 * a * k + b)) * X - 1 := by
  rfl

@[simp]
theorem cubicSchinzelFactor_eval (a b c d k x : ℤ) :
    (cubicSchinzelFactor a b c d k).eval x =
      4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k * x ^ 3 +
        4 * a ^ 2 * cubicSchinzelLinCoeff a b c k * x ^ 2 +
        2 * a * (6 * a * k + b) * x - 1 := by
  simp [cubicSchinzelFactor]

@[simp]
theorem cubicSchinzelFactor_coeff_three (a b c d k : ℤ) :
    (cubicSchinzelFactor a b c d k).coeff 3 = 4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k := by
  simp only [cubicSchinzelFactor, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_one]
  norm_num

@[simp]
theorem cubicSchinzelFactor_coeff_two (a b c d k : ℤ) :
    (cubicSchinzelFactor a b c d k).coeff 2 = 4 * a ^ 2 * cubicSchinzelLinCoeff a b c k := by
  simp only [cubicSchinzelFactor, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_one]
  norm_num

@[simp]
theorem cubicSchinzelFactor_coeff_one (a b c d k : ℤ) :
    (cubicSchinzelFactor a b c d k).coeff 1 = 2 * a * (6 * a * k + b) := by
  simp only [cubicSchinzelFactor, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_one]
  norm_num

@[simp]
theorem cubicSchinzelFactor_coeff_zero (a b c d k : ℤ) :
    (cubicSchinzelFactor a b c d k).coeff 0 = -1 := by
  simp only [cubicSchinzelFactor, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
    coeff_one]
  norm_num

/-- Complementary cubic cofactor $S(X) \in \mathbb{Z}[X]$ in the factorization
$(a X^3 + b X^2 + c X + d) \circ Q(X) = R(X) S(X)$. -/
noncomputable def cubicSchinzelCofactor (a b c d k : ℤ) : ℤ[X] :=
  let ar0 := 8 * a ^ 3 * k ^ 3 + 4 * a ^ 2 * b * k ^ 2 + 8 * a ^ 2 * c * k -
    2 * a * b ^ 2 * k - 8 * a ^ 2 * d + 4 * a * b * c - b ^ 3
  let br := cubicSchinzelLinCoeff a b c k
  let s0 := -(8 * a * k ^ 3 + 4 * b * k ^ 2 + 2 * c * k + d)
  let s1 := 2 * a * (6 * a * k + b) * s0 - (12 * a * k ^ 2 + 4 * b * k + c) * br
  C (a * ar0 ^ 2) * X ^ 3 + C (ar0 * br) * X ^ 2 + C s1 * X + C s0

/-- Definitional unfolding of `cubicSchinzelCofactor`. -/
theorem cubicSchinzelCofactor_def (a b c d k : ℤ) :
    cubicSchinzelCofactor a b c d k =
      let ar0 := 8 * a ^ 3 * k ^ 3 + 4 * a ^ 2 * b * k ^ 2 + 8 * a ^ 2 * c * k -
        2 * a * b ^ 2 * k - 8 * a ^ 2 * d + 4 * a * b * c - b ^ 3
      let br := cubicSchinzelLinCoeff a b c k
      let s0 := -(8 * a * k ^ 3 + 4 * b * k ^ 2 + 2 * c * k + d)
      let s1 := 2 * a * (6 * a * k + b) * s0 - (12 * a * k ^ 2 + 4 * b * k + c) * br
      C (a * ar0 ^ 2) * X ^ 3 + C (ar0 * br) * X ^ 2 + C s1 * X + C s0 := by
  rfl

@[simp]
theorem cubicSchinzelCofactor_coeff_three (a b c d k : ℤ) :
    (cubicSchinzelCofactor a b c d k).coeff 3 =
      a * (8 * a ^ 3 * k ^ 3 + 4 * a ^ 2 * b * k ^ 2 + 8 * a ^ 2 * c * k -
        2 * a * b ^ 2 * k - 8 * a ^ 2 * d + 4 * a * b * c - b ^ 3) ^ 2 := by
  simp only [cubicSchinzelCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

@[simp]
theorem cubicSchinzelCofactor_coeff_two (a b c d k : ℤ) :
    (cubicSchinzelCofactor a b c d k).coeff 2 =
      (8 * a ^ 3 * k ^ 3 + 4 * a ^ 2 * b * k ^ 2 + 8 * a ^ 2 * c * k -
        2 * a * b ^ 2 * k - 8 * a ^ 2 * d + 4 * a * b * c - b ^ 3) *
        cubicSchinzelLinCoeff a b c k := by
  simp only [cubicSchinzelCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

@[simp]
theorem cubicSchinzelCofactor_coeff_one (a b c d k : ℤ) :
    (cubicSchinzelCofactor a b c d k).coeff 1 =
      -(2 * a * (6 * a * k + b) * (8 * a * k ^ 3 + 4 * b * k ^ 2 + 2 * c * k + d) +
        (12 * a * k ^ 2 + 4 * b * k + c) * cubicSchinzelLinCoeff a b c k) := by
  simp only [cubicSchinzelCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

@[simp]
theorem cubicSchinzelCofactor_coeff_zero (a b c d k : ℤ) :
    (cubicSchinzelCofactor a b c d k).coeff 0 =
      -(8 * a * k ^ 3 + 4 * b * k ^ 2 + 2 * c * k + d) := by
  simp only [cubicSchinzelCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Exact Schinzel degree-$3$ composition factorization in $\mathbb{Z}[X]$:
$(a X^3 + b X^2 + c X + d) \circ Q(X) = R(X) S(X)$. -/
theorem cubic_comp_schinzel_eq_mul (a b c d k : ℤ) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).comp (cubicSchinzelInner a b c d k) =
      cubicSchinzelFactor a b c d k * cubicSchinzelCofactor a b c d k := by
  apply Polynomial.eq_of_infinite_eval_eq
  convert (Set.infinite_univ : (Set.univ : Set ℤ).Infinite) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, cubicSchinzelInner, cubicSchinzelFactor,
    cubicSchinzelCofactor, cubicSchinzelLeadCoeff, cubicSchinzelLinCoeff, eval_comp, eval_mul,
    eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- Every `cubicSchinzelInner a b c d k` with `cubicSchinzelLeadCoeff a b c d k ≠ 0` has degree `2`
and leading coefficient `cubicSchinzelLeadCoeff a b c d k`. -/
theorem natDegree_cubicSchinzelInner {a b c d k : ℤ}
    (har : cubicSchinzelLeadCoeff a b c d k ≠ 0) :
    (cubicSchinzelInner a b c d k).natDegree = 2 :=
  natDegree_quadratic_of_ne_zero har

theorem leadingCoeff_cubicSchinzelInner {a b c d k : ℤ}
    (har : cubicSchinzelLeadCoeff a b c d k ≠ 0) :
    (cubicSchinzelInner a b c d k).leadingCoeff = cubicSchinzelLeadCoeff a b c d k := by
  rw [leadingCoeff, natDegree_cubicSchinzelInner har, cubicSchinzelInner_coeff_two]

/-- When `a ≠ 0` and `cubicSchinzelLeadCoeff a b c d k ≠ 0`, `cubicSchinzelFactor a b c d k` has
degree `3` and leading coefficient `4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k`. -/
theorem natDegree_cubicSchinzelFactor {a b c d k : ℤ} (ha : a ≠ 0)
    (har : cubicSchinzelLeadCoeff a b c d k ≠ 0) :
    (cubicSchinzelFactor a b c d k).natDegree = 3 := by
  have h3 : 4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) har
  have heq : cubicSchinzelFactor a b c d k =
      C (4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k) * X ^ 3 +
        C (4 * a ^ 2 * cubicSchinzelLinCoeff a b c k) * X ^ 2 +
        C (2 * a * (6 * a * k + b)) * X + C (-1) := by
    simp [cubicSchinzelFactor, sub_eq_add_neg]
  rw [heq]
  exact natDegree_cubic_of_ne_zero h3

theorem leadingCoeff_cubicSchinzelFactor {a b c d k : ℤ} (ha : a ≠ 0)
    (har : cubicSchinzelLeadCoeff a b c d k ≠ 0) :
    (cubicSchinzelFactor a b c d k).leadingCoeff =
      4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k := by
  rw [leadingCoeff, natDegree_cubicSchinzelFactor ha har, cubicSchinzelFactor_coeff_three]

/-- When `a ≠ 0` and `cubicSchinzelLeadCoeff a b c d k ≠ 0`, `cubicSchinzelCofactor a b c d k` has
degree `3`. -/
theorem natDegree_cubicSchinzelCofactor {a b c d k : ℤ} (ha : a ≠ 0)
    (har : cubicSchinzelLeadCoeff a b c d k ≠ 0) :
    (cubicSchinzelCofactor a b c d k).natDegree = 3 := by
  set ar0 := 8 * a ^ 3 * k ^ 3 + 4 * a ^ 2 * b * k ^ 2 + 8 * a ^ 2 * c * k -
    2 * a * b ^ 2 * k - 8 * a ^ 2 * d + 4 * a * b * c - b ^ 3
  have har_eq : cubicSchinzelLeadCoeff a b c d k = 2 * a * ar0 := by
    simp only [cubicSchinzelLeadCoeff, ar0]
    ring
  have har0 : ar0 ≠ 0 := fun h0 ↦ har (by rw [har_eq, h0, mul_zero])
  exact natDegree_cubic_of_ne_zero (mul_ne_zero ha (pow_ne_zero 2 har0))

theorem leadingCoeff_cubicSchinzelCofactor_pos {a b c d k : ℤ} (ha : 0 < a)
    (har : cubicSchinzelLeadCoeff a b c d k ≠ 0) :
    0 < (cubicSchinzelCofactor a b c d k).leadingCoeff := by
  set ar0 := 8 * a ^ 3 * k ^ 3 + 4 * a ^ 2 * b * k ^ 2 + 8 * a ^ 2 * c * k -
    2 * a * b ^ 2 * k - 8 * a ^ 2 * d + 4 * a * b * c - b ^ 3
  have har_eq : cubicSchinzelLeadCoeff a b c d k = 2 * a * ar0 := by
    simp only [cubicSchinzelLeadCoeff, ar0]
    ring
  have har0 : ar0 ≠ 0 := fun h0 ↦ har (by rw [har_eq, h0, mul_zero])
  rw [leadingCoeff, natDegree_cubicSchinzelCofactor ha.ne' har,
    cubicSchinzelCofactor_coeff_three]
  exact mul_pos ha (pow_two_pos_of_ne_zero har0)

/-- For `0 < a` and all sufficiently large `k : ℕ`, `cubicSchinzelLeadCoeff a b c d k > 0`,
`cubicSchinzelLinCoeff a b c k < 0`, `cubicSchinzelInner` has degree `2` and positive leading
coefficient, and both `cubicSchinzelFactor` and `cubicSchinzelCofactor` have degree `3` and
positive leading coefficients. -/
theorem exists_nat_forall_ge_cubicSchinzel_pos {a b c d : ℤ} (ha : 0 < a) :
    ∃ K : ℕ, ∀ k ≥ K,
      0 < cubicSchinzelLeadCoeff a b c d (k : ℤ) ∧
      cubicSchinzelLinCoeff a b c (k : ℤ) < 0 ∧
      (cubicSchinzelInner a b c d (k : ℤ)).natDegree = 2 ∧
      0 < (cubicSchinzelInner a b c d (k : ℤ)).leadingCoeff ∧
      (cubicSchinzelFactor a b c d (k : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelFactor a b c d (k : ℤ)).leadingCoeff ∧
      (cubicSchinzelCofactor a b c d (k : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelCofactor a b c d (k : ℤ)).leadingCoeff := by
  set pA : ℤ[X] := C (16 * a ^ 4) * X ^ 3 + C (8 * a ^ 3 * b) * X ^ 2 +
    C (16 * a ^ 3 * c - 4 * a ^ 2 * b ^ 2) * X +
    C (-16 * a ^ 3 * d + 8 * a ^ 2 * b * c - 2 * a * b ^ 3)
  have hpA_deg : pA.natDegree = 3 :=
    natDegree_cubic_of_ne_zero (by positivity)
  have hpA_lead : 0 < pA.leadingCoeff := by
    rw [leadingCoeff, hpA_deg]
    simp only [pA, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
    positivity
  set pB : ℤ[X] := C (12 * a ^ 2) * X ^ 2 + C (4 * a * b) * X + C (4 * a * c - b ^ 2)
  have hpB_deg : pB.natDegree = 2 :=
    natDegree_quadratic_of_ne_zero (by positivity)
  have hpB_lead : 0 < pB.leadingCoeff := by
    rw [leadingCoeff, hpB_deg]
    simp only [pB, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
    positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_forall_ge_eval_pos hpA_lead
  obtain ⟨K₂, hK₂⟩ := exists_nat_forall_ge_eval_pos hpB_lead
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have har_pos : 0 < cubicSchinzelLeadCoeff a b c d (k : ℤ) := by
    have h := hK₁ k (le_trans (le_max_left _ _) hk)
    have hev : pA.eval (k : ℤ) = cubicSchinzelLeadCoeff a b c d (k : ℤ) := by
      simp only [pA, cubicSchinzelLeadCoeff, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    rwa [← hev]
  have hbr_neg : cubicSchinzelLinCoeff a b c (k : ℤ) < 0 := by
    have h := hK₂ k (le_trans (le_max_right _ _) hk)
    have hev : -pB.eval (k : ℤ) = cubicSchinzelLinCoeff a b c (k : ℤ) := by
      simp only [pB, cubicSchinzelLinCoeff, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    linarith
  refine ⟨har_pos, hbr_neg,
    natDegree_cubicSchinzelInner har_pos.ne',
    by rw [leadingCoeff_cubicSchinzelInner har_pos.ne']; exact har_pos,
    natDegree_cubicSchinzelFactor ha.ne' har_pos.ne',
    by rw [leadingCoeff_cubicSchinzelFactor ha.ne' har_pos.ne']; positivity,
    natDegree_cubicSchinzelCofactor ha.ne' har_pos.ne',
    leadingCoeff_cubicSchinzelCofactor_pos ha har_pos.ne'⟩

end

end Papers.arxiv_2503_07793
