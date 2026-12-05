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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Coefficient-Positivity Shift Reduction

This module defines the polynomial family $\mathcal{P}$ studied in Cung and Duong Hong
(`arXiv:2503.07793v1`), stated directly on Mathlib's canonical `Polynomial ℤ` and
`Nat.maxPrimeFac` ($P^+(m)$) carriers:

1. `Papers.arxiv_2503_07793.InFactorialSet` ($\mathcal{P}$): the family of integer polynomials
   $P(x) \in \mathbb{Z}[x]$ such that $P(n) \mid n!$ in $\mathbb{Z}$ for infinitely many
   $n \in \mathbb{N}$.
2. Closure of $\mathcal{P}$ under negation, polynomial divisibility, positive integer powers, and
   nonnegative integer shifts $x \mapsto x + y$, together with the upper bound $P^+(|P(n)|) \le n$
   for infinitely many $n \ge 1$ whenever $P \in \mathcal{P}$.
3. `Papers.arxiv_2503_07793.HasPositiveCoeffs` and
   `Papers.arxiv_2503_07793.exists_shift_hasPositiveCoeffs`: the Section 3 reduction normalizing
   any nonconstant polynomial $P(x) \in \mathbb{Z}[x]$ (up to sign and a shift $x \mapsto x + y$)
   to have strictly positive coefficients in all degrees $0 \le i \le \deg P$.

## Main declarations

- `Papers.arxiv_2503_07793.InFactorialSet`: membership $P \in \mathcal{P}$ defined by
  `Set.Infinite {n : ℕ | P.eval (n : ℤ) ∣ (n.factorial : ℤ)}`.
- `Papers.arxiv_2503_07793.inFactorialSet_of_dvd`: closure of $\mathcal{P}$ under polynomial
  divisibility in $\mathbb{Z}[X]$.
- `Papers.arxiv_2503_07793.inFactorialSet_of_shift`: if $P(X + C(y : ℤ)) \in \mathcal{P}$ for
  some $y \in \mathbb{N}$, then $P \in \mathcal{P}$.
- `Papers.arxiv_2503_07793.inFactorialSet_imp_maxPrimeFac_le`: every $P \in \mathcal{P}$ has
  infinitely many $n \ge 1$ with $P(n) \ne 0$ and `Nat.maxPrimeFac (P.eval n).natAbs ≤ n`.
- `Papers.arxiv_2503_07793.HasPositiveCoeffs`: predicate asserting $P \ne 0$ and
  $0 < P.\mathrm{coeff}\ i$ for all $i \le P.\mathrm{natDegree}$.
- `Papers.arxiv_2503_07793.exists_shift_hasPositiveCoeffs`: existence of $y \in \mathbb{N}$ such
  that $P(X + C(y : ℤ))$ has strictly positive coefficients when $P.\mathrm{leadingCoeff} > 0$.

## Source correspondence

- `main.tex`, Abstract & Section 1 (lines 38, 46, 50):
  `Nat.maxPrimeFac` ($P^+(m)$) and `InFactorialSet` ($\mathcal{P}$).
- `main.tex`, Section 3 (lines 96–102):
  `inFactorialSet_neg_iff`, `inFactorialSet_of_shift`, `HasPositiveCoeffs`, and
  `exists_shift_hasPositiveCoeffs`.
-/

open scoped BigOperators Polynomial
open Polynomial Finset

namespace Papers.arxiv_2503_07793

/-! ### 1. Real-Valued Upper Bound Bridge for `Nat.maxPrimeFac` -/

@[expose] public section

/-- For `m ≠ 0` and a real bound `1 < B`, `(Nat.maxPrimeFac m : ℝ) < B` if and only if every
prime divisor `p` of `m` satisfies `(p : ℝ) < B`. -/
theorem maxPrimeFac_cast_lt_iff {m : ℕ} {B : ℝ} (hm : m ≠ 0) (hB : 1 < B) :
    (Nat.maxPrimeFac m : ℝ) < B ↔ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < B := by
  constructor
  · intro hlt p hp hdvd
    have hle : (p : ℝ) ≤ (Nat.maxPrimeFac m : ℝ) :=
      Nat.cast_le.mpr (Nat.le_maxPrimeFac hm hp hdvd)
    exact lt_of_le_of_lt hle hlt
  · intro hall
    by_cases hm1 : m = 1
    · subst hm1; simpa using hB
    · have hm2 : 1 < m := by omega
      exact hall _ (Nat.prime_maxPrimeFac_of_one_lt hm2) Nat.maxPrimeFac_dvd

/-! ### 2. The Set $\mathcal{P}$ of Polynomials Dividing Factorials Infinitely Often -/

/-- The family $\mathcal{P}$ of integer polynomials $P(x) \in \mathbb{Z}[x]$ for which there exist
infinitely many $n \in \mathbb{N}$ such that $P(n) \mid n!$ in $\mathbb{Z}$. -/
def InFactorialSet (P : ℤ[X]) : Prop :=
  Set.Infinite {n : ℕ | P.eval (n : ℤ) ∣ (n.factorial : ℤ)}

/-- Definitional unfolding of `InFactorialSet`. -/
theorem inFactorialSet_def (P : ℤ[X]) :
    InFactorialSet P ↔ Set.Infinite {n : ℕ | P.eval (n : ℤ) ∣ (n.factorial : ℤ)} :=
  Iff.rfl

/-- Characterization of `InFactorialSet P` via unbounded natural witnesses `n ≥ N`. -/
theorem inFactorialSet_iff_forall_exists (P : ℤ[X]) :
    InFactorialSet P ↔ ∀ N : ℕ, ∃ n ≥ N, P.eval (n : ℤ) ∣ (n.factorial : ℤ) := by
  rw [inFactorialSet_def, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨n, hn, hgt⟩ := h N
    exact ⟨n, le_of_lt hgt, hn⟩
  · intro h N
    obtain ⟨n, hn, hdvd⟩ := h (N + 1)
    exact ⟨n, hdvd, by omega⟩

/-- The zero polynomial does not belong to $\mathcal{P}$. -/
theorem not_inFactorialSet_zero : ¬ InFactorialSet 0 := by
  rw [inFactorialSet_def]
  have hemp : {n : ℕ | (0 : ℤ[X]).eval (n : ℤ) ∣ (n.factorial : ℤ)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, eval_zero, zero_dvd_iff, Nat.cast_eq_zero,
      Nat.factorial_ne_zero, Set.mem_empty_iff_false]
  rw [hemp]
  exact Set.finite_empty.not_infinite

/-- Negating a polynomial preserves membership in $\mathcal{P}$. -/
@[simp]
theorem inFactorialSet_neg_iff (P : ℤ[X]) :
    InFactorialSet (-P) ↔ InFactorialSet P := by
  simp only [inFactorialSet_def, eval_neg, neg_dvd]

/-- If `P ∣ Q` in `ℤ[X]` and `Q ∈ 𝒫`, then `P ∈ 𝒫`. -/
theorem inFactorialSet_of_dvd {P Q : ℤ[X]} (hdvd : P ∣ Q) (hQ : InFactorialSet Q) :
    InFactorialSet P := by
  refine hQ.mono fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  exact dvd_trans (eval_dvd hdvd) hn

/-- If `P(X + C (y : ℤ)) ∈ 𝒫` for some shift `y : ℕ`, then `P ∈ 𝒫`, because
`P(n + y) ∣ n! ∣ (n + y)!`. -/
theorem inFactorialSet_of_shift {P : ℤ[X]} (y : ℕ)
    (hshift : InFactorialSet (P.comp (X + C (y : ℤ)))) :
    InFactorialSet P := by
  rw [inFactorialSet_iff_forall_exists] at hshift ⊢
  intro N
  obtain ⟨n, hnN, hdvd⟩ := hshift N
  refine ⟨n + y, by omega, ?_⟩
  simp only [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add] at hdvd
  exact dvd_trans hdvd (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (by omega)))

/-- Any polynomial `P ∈ 𝒫` has infinitely many positive natural arguments `n ≥ 1` where
`0 < |P(n)|` and `Nat.maxPrimeFac (P.eval n).natAbs ≤ n`. -/
theorem inFactorialSet_imp_maxPrimeFac_le {P : ℤ[X]} (hP : InFactorialSet P) :
    Set.Infinite
      {n : ℕ | 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧ Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs ≤ n} := by
  refine (hP.sdiff (Set.finite_singleton 0)).mono fun n hn ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
  obtain ⟨hdvd, hn0⟩ := hn
  have hne : P.eval (n : ℤ) ≠ 0 := by
    rintro h0
    rw [h0, zero_dvd_iff, Nat.cast_eq_zero] at hdvd
    exact Nat.factorial_ne_zero n hdvd
  refine ⟨by omega, hne, ?_⟩
  by_cases habs1 : (P.eval (n : ℤ)).natAbs = 1
  · rw [habs1, Nat.maxPrimeFac_one]
    omega
  · have hm2 : 1 < (P.eval (n : ℤ)).natAbs := by
      have := Int.natAbs_ne_zero.mpr hne
      omega
    have hp : (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs).Prime :=
      Nat.prime_maxPrimeFac_of_one_lt hm2
    have hpdvd : Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs ∣ n.factorial :=
      dvd_trans Nat.maxPrimeFac_dvd (Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hdvd))
    exact (Nat.Prime.dvd_factorial hp).mp hpdvd

/-- If `n ≥ 2` is composite (`¬ n.Prime`) and `P(n) ∣ n!`, then
`Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n`. -/
theorem maxPrimeFac_lt_of_dvd_factorial_of_not_prime {P : ℤ[X]} {n : ℕ} (hn2 : 2 ≤ n)
    (hnp : ¬ n.Prime) (hdvd : P.eval (n : ℤ) ∣ (n.factorial : ℤ)) :
    Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n := by
  have hne : P.eval (n : ℤ) ≠ 0 := by
    rintro h0
    rw [h0, zero_dvd_iff, Nat.cast_eq_zero] at hdvd
    exact Nat.factorial_ne_zero n hdvd
  by_cases habs1 : (P.eval (n : ℤ)).natAbs = 1
  · rw [habs1, Nat.maxPrimeFac_one]
    omega
  · have hm2 : 1 < (P.eval (n : ℤ)).natAbs := by
      have := Int.natAbs_ne_zero.mpr hne
      omega
    have hp : (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs).Prime :=
      Nat.prime_maxPrimeFac_of_one_lt hm2
    have hpdvd : Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs ∣ n.factorial :=
      dvd_trans Nat.maxPrimeFac_dvd (Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hdvd))
    have hle : Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs ≤ n :=
      (Nat.Prime.dvd_factorial hp).mp hpdvd
    have hne_n : Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs ≠ n := fun heq ↦ hnp (heq ▸ hp)
    omega

/-! ### 3. Coefficient Positivity Under Polynomial Shifts -/

/-- A nonzero polynomial `P : ℤ[X]` has strictly positive coefficients if `0 < P.coeff i` for
every index `i ≤ P.natDegree`. -/
def HasPositiveCoeffs (P : ℤ[X]) : Prop :=
  P ≠ 0 ∧ ∀ i ≤ P.natDegree, 0 < P.coeff i

/-- Every coefficient `0 ≤ i ≤ P.natDegree` of a polynomial with positive coefficients is at least
`1`. -/
theorem HasPositiveCoeffs.one_le_coeff {P : ℤ[X]} (hP : HasPositiveCoeffs P) {i : ℕ}
    (hi : i ≤ P.natDegree) : 1 ≤ P.coeff i :=
  hP.2 i hi

/-- The leading coefficient of a polynomial with positive coefficients is strictly positive. -/
theorem HasPositiveCoeffs.leadingCoeff_pos {P : ℤ[X]} (hP : HasPositiveCoeffs P) :
    0 < P.leadingCoeff :=
  hP.2 P.natDegree le_rfl

/-- Evaluation of a polynomial with positive coefficients at any positive integer is strictly
positive. -/
theorem HasPositiveCoeffs.eval_pos {P : ℤ[X]} (hP : HasPositiveCoeffs P) {x : ℤ} (hx : 0 < x) :
    0 < P.eval x := by
  rw [eval_eq_sum_range]
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hi_le : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_pos (hP.2 i hi_le) (pow_pos hx i)

end

/-- Any polynomial `Q : ℤ[X]` with `0 < Q.leadingCoeff` satisfies `0 < Q.eval (y : ℤ)` for all
sufficiently large `y : ℕ`. -/
private lemma exists_nat_forall_ge_eval_pos {Q : ℤ[X]} (hlead : 0 < Q.leadingCoeff) :
    ∃ Y : ℕ, ∀ y ≥ Y, 0 < Q.eval (y : ℤ) := by
  set m := Q.natDegree
  set B : ℤ := ∑ j ∈ Finset.range m, |Q.coeff j|
  refine ⟨B.toNat + 1, fun y hy ↦ ?_⟩
  have hy_pos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast (by omega : 0 < y)
  have hy_gt_B : B < (y : ℤ) := by
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
    have h2 : (B.toNat : ℤ) + 1 ≤ (y : ℤ) := by exact_mod_cast hy
    linarith
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have hlow : -((y : ℤ) ^ m) < ∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j := by
    have habs : |∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j| ≤ B * (y : ℤ) ^ (m - 1) := by
      calc |∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j|
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j * (y : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range m, |Q.coeff j| * (y : ℤ) ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hy_pos.le j)]
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j| * (y : ℤ) ^ (m - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ m - 1 := by
            have := Finset.mem_range.mp hj
            omega
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y)) hj_le) (abs_nonneg _)
        _ = B * (y : ℤ) ^ (m - 1) := by rw [← Finset.sum_mul]
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]
      simp
    · have hm_eq : m = (m - 1) + 1 := by omega
      have hpow_gt : B * (y : ℤ) ^ (m - 1) < (y : ℤ) ^ m := by
        conv_rhs => rw [hm_eq, pow_succ']
        exact mul_lt_mul_of_pos_right hy_gt_B (pow_pos hy_pos (m - 1))
      linarith [(abs_le.mp habs).1]
  have htop : (y : ℤ) ^ m ≤ Q.leadingCoeff * (y : ℤ) ^ m := by
    have h1 : (1 : ℤ) ≤ Q.leadingCoeff := hlead
    nlinarith [pow_pos hy_pos m]
  change -((y : ℤ) ^ m) < _ at hlow
  change 0 < (∑ x ∈ Finset.range m, Q.coeff x * (y : ℤ) ^ x) + Q.leadingCoeff * (y : ℤ) ^ m
  linarith

@[expose] public section

/-- For any polynomial `P : ℤ[X]` with strictly positive leading coefficient, shifting by a
sufficiently large natural number `y` produces `P(X + C (y : ℤ))` with strictly positive
coefficients in all degrees `0 ≤ i ≤ P.natDegree`. -/
theorem exists_shift_hasPositiveCoeffs {P : ℤ[X]} (hlead : 0 < P.leadingCoeff) :
    ∃ y : ℕ, HasPositiveCoeffs (P.comp (X + C (y : ℤ))) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hlead
  set d := P.natDegree
  have hcoeff_ev : ∀ (i : ℕ) (t : ℤ),
      (P.comp (X + C t)).coeff i = (hasseDeriv i P).eval t := by
    intro i t
    rw [← taylor_coeff, taylor_apply, add_comm]
  have hhd_deg : ∀ i ≤ d, (hasseDeriv i P).natDegree = d - i := by
    intro i hi
    refine le_antisymm (natDegree_hasseDeriv_le P i) (le_natDegree_of_ne_zero ?_)
    rw [hasseDeriv_coeff, Nat.sub_add_cancel hi]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne') hlead.ne'
  have hhd_lead : ∀ i ≤ d, 0 < (hasseDeriv i P).leadingCoeff := by
    intro i hi
    rw [leadingCoeff, hhd_deg i hi, hasseDeriv_coeff, Nat.sub_add_cancel hi]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) hlead
  have hex_i : ∀ i : ℕ, ∃ Y : ℕ, i ≤ d → ∀ y ≥ Y, 0 < (hasseDeriv i P).eval (y : ℤ) := by
    intro i
    by_cases hi : i ≤ d
    · obtain ⟨Y, hY⟩ := exists_nat_forall_ge_eval_pos (hhd_lead i hi)
      exact ⟨Y, fun _ ↦ hY⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose Y hY using hex_i
  let Ymax : ℕ := (Finset.range (d + 1)).sup Y
  have hcomp_deg : (P.comp (X + C (Ymax : ℤ))).natDegree = d := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hcomp_ne : P.comp (X + C (Ymax : ℤ)) ≠ 0 := by
    intro h0
    have hpos := hY d le_rfl Ymax (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self d)))
    rw [← hcoeff_ev d (Ymax : ℤ), h0, coeff_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨Ymax, hcomp_ne, fun i hi ↦ ?_⟩
  rw [hcomp_deg] at hi
  rw [hcoeff_ev]
  exact hY i hi Ymax (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

end

end Papers.arxiv_2503_07793
