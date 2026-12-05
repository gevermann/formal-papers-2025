module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Povolotsky, "Recurrence
   Relations for k-Fold Nested Power Sums", arXiv:2511.15729, https://arxiv.org/abs/2511.15729v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Definitions, Closed Form, and Boundary Cases for `k`-Fold Nested Power Sums

This module formalizes the `k`-fold nested sum of `m`-th powers of positive integers `F(n, m, k)`,
its iterated partial-sum characterization, its closed-form binomial kernel representation, the
elementary discrete accumulation / difference identity between adjacent nesting levels, the
Faulhaber Bernoulli polynomial formula at `k = 1`, the `m = 0` hockey-stick and multichoose
boundary formulas, and the correspondence with the nested power sum `S_k(n)` of Butler and Karasik.

## Main declarations

* `Papers.arxiv_2511_15729.nestedPowerSum`: the `k`-fold nested sum `F(n, m, k)` of `m`-th powers
  up to `n`.
* `Papers.arxiv_2511_15729.nestedPartialSum`,
  `Papers.arxiv_2511_15729.nestedPowerSum_succ_eq_iterate_partialSum`, and
  `Papers.arxiv_2511_15729.nestedPowerSum_eq_iterate_partialSum`: discrete partial-sum operator
  and iterated partial-sum characterization `F(n, m, k) = (nestedPartialSum^[k] (fun i ↦ i ^ m)) n`.
* `Papers.arxiv_2511_15729.nestedPowerSum_rec`: recursive characterization
  `F(n, m, k) = ∑ t ∈ Finset.Icc 1 n, F(t, m, k - 1)` for `2 ≤ k`.
* `Papers.arxiv_2511_15729.nestedPowerSum_eq_sum_choose`: closed-form representation
  `F(n, m, k) = ∑ r ∈ Finset.Icc 1 n, (n - r + k - 1).choose (k - 1) * r ^ m` for `1 ≤ k`.
* `Papers.arxiv_2511_15729.nestedPowerSum_one_eq_bernoulli_sub`: Faulhaber evaluation at `k = 1`
  via Bernoulli polynomials (`Polynomial.bernoulli` and `_root_.bernoulli`).
* `Papers.arxiv_2511_15729.nestedPowerSum_zero_pow` and
  `Papers.arxiv_2511_15729.nestedPowerSum_zero_pow_eq_multichoose`: hockey-stick and multichoose
  evaluations `F(n, 0, k) = (n + k - 1).choose k = Nat.multichoose n k` for `1 ≤ k`.
* `Papers.arxiv_2511_15729.nestedPowerSum_zero_pow_recurrence`: Pascal recurrence
  `F(n, 0, k) = F(n - 1, 0, k) + F(n, 0, k - 1)` for `1 ≤ n` and `2 ≤ k`.
* `Papers.arxiv_2511_15729.nestedPowerSum_sub_pred`: discrete difference identity
  `F(n, m, k) - F(n - 1, m, k) = F(n, m, k - 1)` in `ℤ` for `1 ≤ n` and `2 ≤ k`.
* `Papers.arxiv_2511_15729.butlerKarasikSum` and
  `Papers.arxiv_2511_15729.butlerKarasikSum_eq_nestedPowerSum`: Butler–Karasik formulation
  `S_k(n)` and its equality with `F(n, m, k)`.

## Source correspondence

* `nested_sums.tex` (`arXiv:2511.15729v1`):
  - Lines 19–23: recursive definition and iterated partial-sum characterization of `F(n, m, k)`
    (`nestedPowerSum`, `nestedPartialSum`, `nestedPowerSum_one`, `nestedPowerSum_rec`,
    `nestedPowerSum_succ_eq_iterate_partialSum`, `nestedPowerSum_eq_iterate_partialSum`).
  - Lines 24–27: closed-form binomial representation (`nestedPowerSum_eq_sum_choose`).
  - Lines 28–39: Bernoulli-polynomial Faulhaber formula at `k = 1`
    (`nestedPowerSum_one_eq_bernoulli_sub`).
  - Lines 56–64: boundary case `m = 0` (`nestedPowerSum_zero_pow_eq_sum_choose`,
    `nestedPowerSum_zero_pow`, `nestedPowerSum_zero_pow_eq_multichoose`,
    `nestedPowerSum_zero_pow_recurrence`, `nestedPowerSum_zero_pow_one`,
    `nestedPowerSum_zero_zero_left`).
  - Lines 66–73: Butler–Karasik nested sum `S_k(n)` (`butlerKarasikSum`,
    `butlerKarasikSum_one`, `butlerKarasikSum_rec`, `butlerKarasikSum_eq_nestedPowerSum`).
  - Lines 86–88: elementary difference identity (`nestedPowerSum_add_pred_level`,
    `nestedPowerSum_sub_pred`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15729

/-! ### Recursive definition and basic API -/

/-- The `k`-fold nested sum of `m`-th powers of positive integers up to `n`, denoted `F(n, m, k)`.
For `k = 1`, `F(n, m, 1) = ∑ i ∈ Finset.Icc 1 n, i ^ m`; for `k ≥ 2`, `F(n, m, k)` is the sum of
`F(t, m, k - 1)` for `1 ≤ t ≤ n`. At the out-of-domain index `k = 0`, it defaults to `0`. -/
def nestedPowerSum (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => ∑ i ∈ Finset.Icc 1 n, i ^ m
  | k + 2 => ∑ t ∈ Finset.Icc 1 n, nestedPowerSum t m (k + 1)

/-- Unfolded pattern-match equation for `nestedPowerSum`. -/
theorem nestedPowerSum_def (n m k : ℕ) :
    nestedPowerSum n m k =
      match k with
      | 0 => 0
      | 1 => ∑ i ∈ Finset.Icc 1 n, i ^ m
      | k' + 2 => ∑ t ∈ Finset.Icc 1 n, nestedPowerSum t m (k' + 1) := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ k'' => rfl

@[simp]
theorem nestedPowerSum_zero_right (n m : ℕ) : nestedPowerSum n m 0 = 0 := by
  rfl

/-- Base nesting level `k = 1`: `F(n, m, 1) = ∑ i ∈ Finset.Icc 1 n, i ^ m`. -/
@[simp]
theorem nestedPowerSum_one (n m : ℕ) :
    nestedPowerSum n m 1 = ∑ i ∈ Finset.Icc 1 n, i ^ m := by
  rfl

@[simp]
theorem nestedPowerSum_succ_succ (n m k : ℕ) :
    nestedPowerSum n m (k + 2) = ∑ t ∈ Finset.Icc 1 n, nestedPowerSum t m (k + 1) := by
  rfl

/-- Recursive step for nesting level `2 ≤ k`:
`F(n, m, k) = ∑ t ∈ Finset.Icc 1 n, F(t, m, k - 1)`. -/
theorem nestedPowerSum_rec (n m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    nestedPowerSum n m k = ∑ t ∈ Finset.Icc 1 n, nestedPowerSum t m (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

@[simp]
theorem nestedPowerSum_zero_left (m k : ℕ) : nestedPowerSum 0 m k = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' <;> simp

/-- At upper summation limit `n = 1`, `F(1, m, k) = 1` for every `m` and every `1 ≤ k`. -/
theorem nestedPowerSum_one_left (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPowerSum 1 m k = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 + 1 = d + 2 by omega, nestedPowerSum_succ_succ, Finset.Icc_self,
      Finset.sum_singleton, ih (by omega)]

/-! ### Discrete accumulation and difference identity -/

/-- Forward step in `n` for nesting level `2 ≤ k`:
`F(n + 1, m, k) = F(n, m, k) + F(n + 1, m, k - 1)`. -/
theorem nestedPowerSum_succ_left (n m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    nestedPowerSum (n + 1) m k = nestedPowerSum n m k + nestedPowerSum (n + 1) m (k - 1) := by
  rw [nestedPowerSum_rec (n + 1) m hk, nestedPowerSum_rec n m hk,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- Additive accumulation relation `F(n - 1, m, k) + F(n, m, k - 1) = F(n, m, k)` for `1 ≤ n`
and `2 ≤ k`. -/
theorem nestedPowerSum_add_pred_level {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (m : ℕ) :
    nestedPowerSum (n - 1) m k + nestedPowerSum n m (k - 1) = nestedPowerSum n m k := by
  conv_rhs => rw [← Nat.sub_add_cancel hn]
  rw [nestedPowerSum_succ_left (n - 1) m hk, Nat.sub_add_cancel hn]

/-- Elementary discrete difference identity between adjacent nesting levels: for `1 ≤ n` and
`2 ≤ k`, `(F(n, m, k) : ℤ) - F(n - 1, m, k) = F(n, m, k - 1)`. -/
theorem nestedPowerSum_sub_pred {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (m : ℕ) :
    (nestedPowerSum n m k : ℤ) - nestedPowerSum (n - 1) m k = nestedPowerSum n m (k - 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (nestedPowerSum_add_pred_level hn hk m)
  push_cast at h
  omega

/-! ### Closed-form binomial representation -/

private lemma sum_Icc_choose_step (n r d : ℕ) (hr : r ≤ n) :
    ∑ t ∈ Finset.Icc r n, (t - r + d).choose d = (n - r + d + 1).choose (d + 1) := by
  have hbij :
      ∑ t ∈ Finset.Icc r n, (t - r + d).choose d =
        ∑ j ∈ Finset.range (n - r + 1), (j + d).choose d := by
    refine Finset.sum_bij (fun t _ ↦ t - r) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_Icc] at ht₁ ht₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨r + j, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro _ _
      rfl
  rw [hbij, Nat.sum_range_add_choose]

private lemma sum_Icc_triangular_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ t ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 t, f t r =
      ∑ r ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc r n, f t r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) (fun r ↦ f (n + 1) r),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) (fun r ↦ ∑ t ∈ Finset.Icc r (n + 1), f t r),
      Finset.Icc_self, Finset.sum_singleton]
    have hsplit :
        ∑ r ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc r (n + 1), f t r =
          (∑ r ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc r n, f t r) +
            ∑ r ∈ Finset.Icc 1 n, f (n + 1) r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      exact Finset.sum_Icc_succ_top (by omega : r ≤ n + 1) (fun t ↦ f t r)
    rw [hsplit, add_assoc]

/-- Closed-form binomial kernel representation of the `k`-fold nested power sum: for `1 ≤ k`,
`F(n, m, k) = ∑ r ∈ Finset.Icc 1 n, (n - r + k - 1).choose (k - 1) * r ^ m`. -/
theorem nestedPowerSum_eq_sum_choose (n m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPowerSum n m k = ∑ r ∈ Finset.Icc 1 n, (n - r + k - 1).choose (k - 1) * r ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 + 1 = d + 2 by omega, nestedPowerSum_succ_succ]
    have hstep :
        ∑ t ∈ Finset.Icc 1 n, nestedPowerSum t m (d + 1) =
          ∑ t ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 t, (t - r + d).choose d * r ^ m := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simpa using ih t (by omega)
    rw [hstep, sum_Icc_triangular_swap]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [← Finset.sum_mul, sum_Icc_choose_step n r d hr.2]
    have hidx : n - r + d + 1 = n - r + (d + 2) - 1 := by omega
    rw [hidx]
    rfl

/-! ### Boundary case `m = 0` -/

/-- At `m = 0`, the closed-form representation simplifies to the unweighted binomial sum
`F(n, 0, k) = ∑ r ∈ Finset.Icc 1 n, (n - r + k - 1).choose (k - 1)` for `1 ≤ k`. -/
theorem nestedPowerSum_zero_pow_eq_sum_choose (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPowerSum n 0 k = ∑ r ∈ Finset.Icc 1 n, (n - r + k - 1).choose (k - 1) := by
  rw [nestedPowerSum_eq_sum_choose n 0 hk]
  simp

/-- Hockey-stick evaluation of the boundary case `m = 0`: for `1 ≤ k`,
`F(n, 0, k) = (n + k - 1).choose k`. -/
theorem nestedPowerSum_zero_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPowerSum n 0 k = (n + k - 1).choose k := by
  rw [nestedPowerSum_zero_pow_eq_sum_choose n hk]
  cases n with
  | zero =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp [Nat.choose_succ_self]
  | succ n =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hbij :
        ∑ r ∈ Finset.Icc 1 (n + 1), (n + 1 - r + (d + 1) - 1).choose (d + 1 - 1) =
          ∑ j ∈ Finset.range (n + 1), (j + d).choose d := by
      refine Finset.sum_bij (fun r _ ↦ n + 1 - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_Icc] at hr₁ hr₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨n + 1 - j, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        have h1 : n + 1 - r + (d + 1) - 1 = n + 1 - r + d := by omega
        rw [h1]
        rfl
    rw [hbij, Nat.sum_range_add_choose]
    have htop : n + d + 1 = n + 1 + (d + 1) - 1 := by omega
    rw [htop]

/-- Pascal-type boundary recurrence at `m = 0`: for `1 ≤ n` and `2 ≤ k`,
`F(n, 0, k) = F(n - 1, 0, k) + F(n, 0, k - 1)`. -/
theorem nestedPowerSum_zero_pow_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    nestedPowerSum n 0 k = nestedPowerSum (n - 1) 0 k + nestedPowerSum n 0 (k - 1) :=
  (nestedPowerSum_add_pred_level hn hk 0).symm

/-- Boundary value `F(n, 0, 1) = n` for all `n`. -/
theorem nestedPowerSum_zero_pow_one (n : ℕ) : nestedPowerSum n 0 1 = n := by
  simp

/-- Boundary value `F(0, 0, k) = 0` for all `k`. -/
theorem nestedPowerSum_zero_zero_left (k : ℕ) : nestedPowerSum 0 0 k = 0 :=
  nestedPowerSum_zero_left 0 k

/-! ### Correspondence with Butler and Karasik's `S_k(n)` -/

/-- The nested power sum `S_k(n)` at fixed exponent `m` as formulated by Butler and Karasik (2010),
defined by `S_1(n) = ∑ i ∈ Finset.Icc 1 n, i ^ m` and `S_k(n) = ∑ i ∈ Finset.Icc 1 n, S_{k - 1}(i)`
for `k ≥ 2` (with out-of-domain default `0` at `k = 0`). -/
def butlerKarasikSum (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, n => ∑ i ∈ Finset.Icc 1 n, i ^ m
  | k + 2, n => ∑ i ∈ Finset.Icc 1 n, butlerKarasikSum m (k + 1) i

/-- Unfolded pattern-match equation for `butlerKarasikSum`. -/
theorem butlerKarasikSum_def (m k n : ℕ) :
    butlerKarasikSum m k n =
      match k with
      | 0 => 0
      | 1 => ∑ i ∈ Finset.Icc 1 n, i ^ m
      | k' + 2 => ∑ i ∈ Finset.Icc 1 n, butlerKarasikSum m (k' + 1) i := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ k'' => rfl

@[simp]
theorem butlerKarasikSum_zero (m n : ℕ) : butlerKarasikSum m 0 n = 0 := by
  rfl

/-- Base case `S_1(n) = ∑ i ∈ Finset.Icc 1 n, i ^ m` of Butler and Karasik's recursion. -/
@[simp]
theorem butlerKarasikSum_one (m n : ℕ) :
    butlerKarasikSum m 1 n = ∑ i ∈ Finset.Icc 1 n, i ^ m := by
  rfl

@[simp]
theorem butlerKarasikSum_succ_succ (m k n : ℕ) :
    butlerKarasikSum m (k + 2) n = ∑ i ∈ Finset.Icc 1 n, butlerKarasikSum m (k + 1) i := by
  rfl

/-- Recursive step `S_k(n) = ∑ i ∈ Finset.Icc 1 n, S_{k - 1}(i)` for `2 ≤ k`. -/
theorem butlerKarasikSum_rec (m : ℕ) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    butlerKarasikSum m k n = ∑ i ∈ Finset.Icc 1 n, butlerKarasikSum m (k - 1) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Equivalence between Butler and Karasik's `S_k(n)` (at exponent `m`) and `F(n, m, k)`. -/
theorem butlerKarasikSum_eq_nestedPowerSum (m k n : ℕ) :
    butlerKarasikSum m k n = nestedPowerSum n m k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [butlerKarasikSum_succ_succ, nestedPowerSum_succ_succ]
      exact Finset.sum_congr rfl fun i _ ↦ ih i

/-! ### Iterated partial sums, Faulhaber evaluation, and multichoose -/

/-- Discrete partial-sum operator `(Σ f)(n) = ∑ t ∈ Finset.Icc 1 n, f t`. -/
def nestedPartialSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 n, f t

/-- Unapplied defining equation for `nestedPartialSum`. -/
theorem nestedPartialSum_def :
    nestedPartialSum = fun (f : ℕ → ℕ) (n : ℕ) ↦ ∑ t ∈ Finset.Icc 1 n, f t := by
  rfl

/-- Evaluation of `nestedPartialSum` as a sum over `Finset.Icc 1 n`. -/
@[simp]
theorem nestedPartialSum_apply (f : ℕ → ℕ) (n : ℕ) :
    nestedPartialSum f n = ∑ t ∈ Finset.Icc 1 n, f t := by
  rfl

/-- Characterization of `F(n, m, k + 1)` as the `k`-fold iterate of `nestedPartialSum` applied to
`t ↦ F(t, m, 1)`. -/
theorem nestedPowerSum_succ_eq_iterate_partialSum (n m k : ℕ) :
    nestedPowerSum n m (k + 1) = (nestedPartialSum^[k] (fun t ↦ nestedPowerSum t m 1)) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by omega, nestedPowerSum_succ_succ,
      Function.iterate_succ_apply', nestedPartialSum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ ih t

/-- Characterization of `F(n, m, k)` for `1 ≤ k` as the `k`-fold iterate of `nestedPartialSum`
applied to the `m`-th power sequence `i ↦ i ^ m`. -/
theorem nestedPowerSum_eq_iterate_partialSum (n m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPowerSum n m k = (nestedPartialSum^[k] (fun i ↦ i ^ m)) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [nestedPowerSum_succ_eq_iterate_partialSum, Function.iterate_succ_apply]
  congr 2

/-- Faulhaber Bernoulli polynomial evaluation of `F(n, m, 1)` for `1 ≤ m`:
`((m + 1 : ℚ) * F(n, m, 1)) =
  (Polynomial.bernoulli (m + 1)).eval ((n : ℚ) + 1) - _root_.bernoulli (m + 1)`. -/
theorem nestedPowerSum_one_eq_bernoulli_sub (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℚ) * nestedPowerSum n m 1) =
      (Polynomial.bernoulli (m + 1)).eval ((n : ℚ) + 1) - _root_.bernoulli (m + 1) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ m = (nestedPowerSum n m 1 : ℚ) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (by omega : m ≠ 0), add_zero,
      nestedPowerSum_one, Nat.cast_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨i - 1, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro k _
      push_cast
      rfl
  rw [← hsum]
  simpa [Nat.cast_add_one] using Polynomial.sum_range_pow_eq_bernoulli_sub (n + 1) m

/-- Multichoose evaluation of the boundary case `m = 0`: for `1 ≤ k`,
`F(n, 0, k) = Nat.multichoose n k`. -/
theorem nestedPowerSum_zero_pow_eq_multichoose (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPowerSum n 0 k = Nat.multichoose n k := by
  rw [nestedPowerSum_zero_pow n hk, Nat.multichoose_eq]

end Papers.arxiv_2511_15729
