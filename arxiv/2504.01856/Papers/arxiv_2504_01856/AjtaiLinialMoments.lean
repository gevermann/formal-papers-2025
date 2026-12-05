module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Mohit Gurumukhani,
   Noam Ringach, Rocco A. Servedio, "Improved Bounds for Coin Flipping, Leader Election, and
   Random Selection", arXiv:2504.01856, https://arxiv.org/abs/2504.01856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments, Permutation Bounds, and Tribes Tails for Ajtai–Linial

This module develops the combinatorial, moment, and `Tribes`-tail machinery underlying the
self-contained Ajtai–Linial (1993) resilient function construction in `AjtaiLinial.lean`:
* exact 2nd and 4th moments of independent centered sums on finite product spaces and an
  elementary 4th-moment lower tail;
* permutation subset inclusion bounds proved via `Equiv.swap` double-counting;
* `tribesN` embedded on `T * w ≤ n` coordinates with `n - T * w` free bits, exact probabilities
  under all-`true` and all-`false` coalition assignments, and a conditional Hamming-weight lower
  tail given `tribesN y = false`.

## Main definitions

* `Papers.arxiv_2504_01856.tribeSet`, `Papers.arxiv_2504_01856.tribesN`: embedded
  `Tribes_{w, T}` clauses on `Fin n`.
* `Papers.arxiv_2504_01856.hammingWt`, `Papers.arxiv_2504_01856.stdVec`: Hamming weight and
  canonical weight-`m` bitstrings.

## Main results

* `Papers.arxiv_2504_01856.expect_pi_sum_sq`: variance of independent centered product sums.
* `Papers.arxiv_2504_01856.prob_perm_mapsTo_le`: uniform permutation subset inclusion bound.
* `Papers.arxiv_2504_01856.prob_wt_ge_and_tribesN_false_ge`: conditional Hamming weight lower
  tail given `tribesN y = false`.
-/

public section

namespace Papers.arxiv_2504_01856

open Finset
open scoped BigOperators
open scoped BigOperators

/-! ### Elementary algebraic, combinatorial, and moment helpers -/

/-- For `0 ≤ b i ≤ a i`, the product difference `∏ a - ∏ b` is bounded by the first-order sum
`∑ j, (a j - b j) * ∏_{i ≠ j} a i`. -/
theorem prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) (hb0 : ∀ i ∈ s, 0 ≤ b i) (hba : ∀ i ∈ s, b i ≤ a i) :
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ ∑ j ∈ s, (a j - b j) * ∏ i ∈ s.erase j, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx, erase_insert hx]
    have ha0 : ∀ i ∈ s, 0 ≤ a i := fun i hi =>
      (hb0 i (mem_insert_of_mem hi)).trans (hba i (mem_insert_of_mem hi))
    have hax : 0 ≤ a x := (hb0 x (mem_insert_self x s)).trans (hba x (mem_insert_self x s))
    have hbx : 0 ≤ b x := hb0 x (mem_insert_self x s)
    have hsub : b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤
        b x * ∑ j ∈ s, (a j - b j) * ∏ i ∈ s.erase j, a i :=
      mul_le_mul_of_nonneg_left
        (ih (fun i hi => hb0 i (mem_insert_of_mem hi)) (fun i hi => hba i (mem_insert_of_mem hi)))
        hbx
    have hsum : b x * ∑ j ∈ s, (a j - b j) * ∏ i ∈ s.erase j, a i ≤
        ∑ j ∈ s, (a j - b j) * ∏ i ∈ (insert x s).erase j, a i := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hxj : x ≠ j := fun h => hx (h ▸ hj)
      rw [erase_insert_of_ne hxj, prod_insert (fun h => hx (mem_of_mem_erase h))]
      have hterm0 : 0 ≤ (a j - b j) * ∏ i ∈ s.erase j, a i :=
        mul_nonneg (sub_nonneg.mpr (hba j (mem_insert_of_mem hj)))
          (prod_nonneg fun i hi => ha0 i (mem_of_mem_erase hi))
      calc b x * ((a j - b j) * ∏ i ∈ s.erase j, a i)
          ≤ a x * ((a j - b j) * ∏ i ∈ s.erase j, a i) :=
            mul_le_mul_of_nonneg_right (hba x (mem_insert_self x s)) hterm0
        _ = (a j - b j) * (a x * ∏ i ∈ s.erase j, a i) := by ring
    linarith

/-- Elementary binomial coefficient upper bound `n.choose k ≤ n ^ k`. -/
theorem choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
    have h1 : n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : n.choose k * (n - k) ≤ n ^ k * n := Nat.mul_le_mul ih (Nat.sub_le n k)
    rw [pow_succ]
    omega

/-- The middle binomial coefficient `n.choose (n / 2)` maximizes `n.choose k` over all `k`. -/
theorem choose_le_choose_half (n k : ℕ) : n.choose k ≤ n.choose (n / 2) := by
  have hmono : ∀ a b, a ≤ b → b ≤ n / 2 → n.choose a ≤ n.choose b := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hrec := Nat.choose_succ_right_eq n m
      have hle : m + 1 ≤ n - m := by omega
      have h1 : n.choose m * (m + 1) ≤ n.choose m * (n - m) := Nat.mul_le_mul_left _ hle
      have hstep : n.choose m ≤ n.choose (m + 1) := by
        rw [← hrec] at h1
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      exact (ih (by omega)).trans hstep
  by_cases hk : k ≤ n / 2
  · exact hmono k (n / 2) hk le_rfl
  · by_cases hkn : k ≤ n
    · rw [← Nat.choose_symm hkn]
      exact hmono (n - k) (n / 2) (by omega) le_rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

/-- Elementary bound `Real.exp u - 1 ≤ 2 * u` for `0 ≤ u ≤ 1 / 2`. -/
theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := Real.one_sub_le_exp_neg u
  have h2 : 0 < 1 - u := by linarith
  have h3 : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- For `n ≥ 1` and `m ≥ 1`, `Real.log n ≤ m * n ^ (1 / m)`. -/
theorem log_le_mul_rpow_inv {x : ℝ} (hx : 0 < x) {m : ℝ} (hm : 0 < m) :
    Real.log x ≤ m * x ^ (1 / m) := by
  have h1 : Real.log (x ^ (1 / m)) ≤ x ^ (1 / m) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hm.le
  have heq : m * (1 / m * Real.log x) = Real.log x := by field_simp [hm.ne']
  linarith

/-- Elementary polynomial identity: for `u ≥ 0` and `t > 0`, `u² ≤ (2/3) t u + u⁴ / (3 t²)`. -/
private theorem sq_le_two_thirds_mul_add_pow_four {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    u ^ 2 ≤ (2 / 3 : ℝ) * t * u + u ^ 4 / (3 * t ^ 2) := by
  have hnn : 0 ≤ u * (u - t) ^ 2 * (u + 2 * t) / (3 * t ^ 2) := by positivity
  have heq : u * (u - t) ^ 2 * (u + 2 * t) / (3 * t ^ 2) =
      (2 / 3 : ℝ) * t * u + u ^ 4 / (3 * t ^ 2) - u ^ 2 := by
    field_simp [ht.ne']; ring
  linarith

/-- Elementary 4th-moment lower tail: if `𝔼[S] = 0`, `V = 𝔼[S²] > 0`, and `𝔼[S⁴] ≤ 4 V²`, then
`Pr[S > √V / 8] ≥ 1 / 64`. -/
private theorem prob_gt_sqrt_var_div_eight_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Ω → ℝ) (hmean : 𝔼 ω, S ω = 0)
    (hvar_pos : 0 < 𝔼 ω, S ω ^ 2)
    (h4 : 𝔼 ω, S ω ^ 4 ≤ 4 * (𝔼 ω, S ω ^ 2) ^ 2) :
    (1 / 64 : ℝ) ≤ 𝔼 ω, if √(𝔼 x, S x ^ 2) / 8 < S ω then (1 : ℝ) else 0 := by
  set V : ℝ := 𝔼 ω, S ω ^ 2
  set sV : ℝ := √V
  have hsV_pos : 0 < sV := Real.sqrt_pos.mpr hvar_pos
  have hsV_sq : sV ^ 2 = V := Real.sq_sqrt hvar_pos.le
  -- Step 1: `𝔼[|S|] ≥ √V / 2` via `u² ≤ (2/3) t u + u⁴ / (3 t²)` at `t = 2 √V`.
  have habs_ge : sV / 2 ≤ 𝔼 ω, |S ω| := by
    have hpt (ω : Ω) : S ω ^ 2 ≤ (2 / 3 : ℝ) * (2 * sV) * |S ω| + S ω ^ 4 / (3 * (2 * sV) ^ 2) := by
      have h := sq_le_two_thirds_mul_add_pow_four (abs_nonneg (S ω)) (by positivity : 0 < 2 * sV)
      simpa [sq_abs, show |S ω| ^ 4 = S ω ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] using h
    have hexp := expect_le_expect fun ω (_ : ω ∈ univ) => hpt ω
    rw [expect_add_distrib, ← mul_expect, ← expect_div] at hexp
    have hden : 3 * (2 * sV) ^ 2 = 12 * V := by nlinarith [hsV_sq]
    rw [hden] at hexp
    have h4div : (𝔼 ω, S ω ^ 4) / (12 * V) ≤ V / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1 : (2 / 3 : ℝ) * V ≤ (4 / 3 : ℝ) * sV * (𝔼 ω, |S ω|) := by
      change V ≤ _ at hexp
      linarith
    have h2 : (2 / 3 : ℝ) * (sV * sV) ≤ (4 / 3 : ℝ) * sV * (𝔼 ω, |S ω|) := by
      rwa [show sV * sV = V by nlinarith [hsV_sq]]
    nlinarith
  -- Step 2: `S_+ := max S 0 = (|S| + S) / 2` satisfies `𝔼[S_+] ≥ √V / 4`.
  have hpos_ge : sV / 4 ≤ 𝔼 ω, max (S ω) 0 := by
    have hpt (ω : Ω) : max (S ω) 0 = (|S ω| + S ω) / 2 := by
      rcases le_total 0 (S ω) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have heq : 𝔼 ω, max (S ω) 0 = (𝔼 ω, |S ω|) / 2 := by
      simp_rw [hpt]
      rw [← expect_div, expect_add_distrib, hmean, add_zero]
    linarith
  -- Step 3: pointwise `S_+ ≤ a + c * 1_{S > a} + S² / (4 c)` at `a = √V / 8`, `c = 4 √V`.
  set a : ℝ := sV / 8
  set c : ℝ := 4 * sV
  have hpt2 (ω : Ω) :
      max (S ω) 0 ≤ a + c * (if a < S ω then (1 : ℝ) else 0) + S ω ^ 2 / (4 * c) := by
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    by_cases hgt : a < S ω
    · rw [ite_eq_left hgt, mul_one, max_eq_left (by linarith : 0 ≤ S ω)]
      have hsq : 0 ≤ (S ω - 2 * c) ^ 2 / (4 * c) := by positivity
      have heq : (S ω - 2 * c) ^ 2 / (4 * c) = c + S ω ^ 2 / (4 * c) - S ω := by
        field_simp [(by positivity : (0 : ℝ) < c).ne']; ring
      linarith
    · rw [ite_eq_right hgt, mul_zero, add_zero]
      have hmax : max (S ω) 0 ≤ a := max_le (not_lt.mp hgt) (by positivity)
      have hsq : 0 ≤ S ω ^ 2 / (4 * c) := by positivity
      linarith
  have hexp2 := expect_le_expect fun ω (_ : ω ∈ univ) => hpt2 ω
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect,
    ← expect_div] at hexp2
  have hVdiv : V / (4 * c) = sV / 16 := by
    dsimp [c]
    rw [← hsV_sq]
    field_simp [hsV_pos.ne']
    norm_num
  change 𝔼 ω, max (S ω) 0 ≤ a + c * (𝔼 ω, if a < S ω then 1 else 0) + V / (4 * c) at hexp2
  rw [hVdiv] at hexp2
  dsimp only [a, c] at hexp2 ⊢
  nlinarith

/-! ### Exact 2nd and 4th moments of independent centered sums on finite product spaces -/

/-- Product representation of a 4-fold product of coordinate functions on `∀ i, α i`. -/
private theorem mul4_eq_prod_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (f : ∀ i, α i → ℝ) (a b c d : ι) (y : ∀ i, α i) :
    f a (y a) * f b (y b) * f c (y c) * f d (y d) =
      ∏ i : ι, f i (y i) ^ ((if i = a then 1 else 0) + (if i = b then 1 else 0) +
        (if i = c then 1 else 0) + (if i = d then 1 else 0)) := by
  have h1 (u : ι) : f u (y u) = ∏ i : ι, f i (y i) ^ (if i = u then 1 else 0) := by
    have h : ∀ i : ι, f i (y i) ^ (if i = u then 1 else 0) = if i = u then f i (y i) else 1 := by
      intro i; split_ifs <;> simp
    simp_rw [h]
    simp
  conv_lhs => rw [h1 a, h1 b, h1 c, h1 d]
  simp_rw [← prod_mul_distrib, ← pow_add]

/-- Variance of a sum of independent centered random variables on `∀ i, α i`. -/
theorem expect_pi_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (f : ∀ i, α i → ℝ) (h0 : ∀ i, 𝔼 x, f i x = 0) :
    (𝔼 y : ∀ i, α i, (∑ i, f i (y i)) ^ 2) = ∑ i, 𝔼 x, f i x ^ 2 := by
  have hsq (y : ∀ i, α i) :
      (∑ i, f i (y i)) ^ 2 = ∑ a, ∑ b, f a (y a) * f b (y b) := by
    rw [sq, sum_mul_sum]
  simp_rw [hsq, expect_sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · simp_rw [← sq]
    have h1 (y : ∀ i, α i) : f a (y a) ^ 2 = ∏ i : ι, if i = a then f i (y i) ^ 2 else 1 := by
      simp
    simp_rw [h1]
    rw [← Fintype.prod_expect (g := fun i x => if i = a then f i x ^ 2 else 1)]
    have h2 (i : ι) : (𝔼 x : α i, if i = a then f i x ^ 2 else (1 : ℝ)) =
        if i = a then 𝔼 x, f i x ^ 2 else 1 := by
      by_cases hi : i = a <;> simp [hi]
    simp_rw [h2]; simp
  · intro b _ hba
    have h1 (y : ∀ i, α i) :
        f a (y a) * f b (y b) =
          ∏ i : ι, if i = a then f i (y i) else if i = b then f i (y i) else 1 := by
      rw [← mul_prod_erase univ _ (mem_univ a), ite_eq_left rfl,
        ← mul_prod_erase (univ.erase a) _ (mem_erase.mpr ⟨hba, mem_univ b⟩),
        ite_eq_right hba, ite_eq_left rfl]
      have hrest : ∏ i ∈ (univ.erase a).erase b,
          (if i = a then f i (y i) else if i = b then f i (y i) else (1 : ℝ)) = 1 :=
        prod_eq_one fun i hi => by
          rw [ite_eq_right (mem_erase.mp (mem_of_mem_erase hi)).1,
            ite_eq_right (mem_erase.mp hi).1]
      rw [hrest, mul_one]
    simp_rw [h1]
    rw [← Fintype.prod_expect (g := fun i x => if i = a then f i x else if i = b then f i x else 1)]
    exact prod_eq_zero (mem_univ a) (by simp [h0 a])
  · intro ha; exact absurd (mem_univ a) ha

/-- Fourth-moment bound for a sum of independent centered random variables on `∀ i, α i`:
`𝔼[(∑ f_i)⁴] ≤ ∑ 𝔼[f_i⁴] + 3 (∑ 𝔼[f_i²])²`. -/
private theorem expect_pi_sum_pow_four_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (f : ∀ i, α i → ℝ) (h0 : ∀ i, 𝔼 x, f i x = 0) :
    (𝔼 y : ∀ i, α i, (∑ i, f i (y i)) ^ 4) ≤
      (∑ i, 𝔼 x, f i x ^ 4) + 3 * (∑ i, 𝔼 x, f i x ^ 2) ^ 2 := by
  have h4 (y : ∀ i, α i) :
      (∑ i, f i (y i)) ^ 4 =
        ∑ a, ∑ b, ∑ c, ∑ d, f a (y a) * f b (y b) * f c (y c) * f d (y d) := by
    have h2 : (∑ i, f i (y i)) ^ 2 = ∑ a, ∑ b, f a (y a) * f b (y b) := by
      rw [sq, sum_mul_sum]
    have h3 : (∑ i, f i (y i)) ^ 3 = ∑ a, ∑ b, ∑ c, f a (y a) * f b (y b) * f c (y c) := by
      rw [pow_succ, h2]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [pow_succ, h3]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hterm (a b c d : ι) :
      (𝔼 y : ∀ i, α i, f a (y a) * f b (y b) * f c (y c) * f d (y d)) =
        (if a = b ∧ b = c ∧ c = d then 𝔼 x, f a x ^ 4 else 0) +
        (if a = b ∧ c = d ∧ a ≠ c then (𝔼 x, f a x ^ 2) * (𝔼 x, f c x ^ 2) else 0) +
        (if a = c ∧ b = d ∧ a ≠ b then (𝔼 x, f a x ^ 2) * (𝔼 x, f b x ^ 2) else 0) +
        (if a = d ∧ b = c ∧ a ≠ b then (𝔼 x, f a x ^ 2) * (𝔼 x, f b x ^ 2) else 0) := by
    simp_rw [mul4_eq_prod_pow f a b c d]
    set m : ι → ℕ := fun i =>
      (if i = a then 1 else 0) + (if i = b then 1 else 0) +
      (if i = c then 1 else 0) + (if i = d then 1 else 0)
    rw [← Fintype.prod_expect (g := fun i x => f i x ^ m i)]
    have hzero_of_one (u : ι) (hu : m u = 1) :
        ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 0 :=
      prod_eq_zero (mem_univ u) (by rw [hu]; simp [h0 u])
    have heval1 (u : ι) (hu : m u = 4) (hother : ∀ i, i ≠ u → m i = 0) :
        ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 𝔼 x, f u x ^ 4 := by
      rw [prod_eq_single u]
      · rw [hu]
      · intro i _ hi; rw [hother i hi]; simp
      · intro h; exact absurd (mem_univ u) h
    have heval2 (u v : ι) (huv : u ≠ v) (hu : m u = 2) (hv : m v = 2)
        (hother : ∀ i, i ≠ u → i ≠ v → m i = 0) :
        ∏ i : ι, 𝔼 x : α i, f i x ^ m i = (𝔼 x, f u x ^ 2) * (𝔼 x, f v x ^ 2) := by
      rw [← mul_prod_erase univ _ (mem_univ u),
        ← mul_prod_erase (univ.erase u) _ (mem_erase.mpr ⟨huv.symm, mem_univ v⟩), hu, hv]
      have hrest : ∏ i ∈ (univ.erase u).erase v, 𝔼 x : α i, f i x ^ m i = 1 :=
        prod_eq_one fun i hi => by
          rw [hother i (mem_erase.mp (mem_of_mem_erase hi)).1 (mem_erase.mp hi).1]
          simp
      rw [hrest, mul_one]
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · subst hcd
        by_cases hac : a = c
        · subst hac
          simp only [true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
          exact heval1 a (by simp [m]) (fun i hi => by simp [m, hi])
        · simp only [hac, false_and, and_false, true_and, ne_eq, not_false_eq_true, ↓reduceIte,
            zero_add, add_zero]
          exact heval2 a c hac (by simp [m, hac]) (by simp [m, Ne.symm hac])
            (fun i hi1 hi2 => by simp [m, hi1, hi2])
      · by_cases hac : a = c
        · subst hac
          have h0' : ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 0 :=
            hzero_of_one d (by simp [m, Ne.symm hcd])
          rw [h0']; simp [hcd]
        · have h0' : ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 0 :=
            hzero_of_one c (by simp [m, Ne.symm hac, hcd])
          rw [h0']; simp [hac, hcd]
    · by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd
          simp only [hab, false_and, true_and, ne_eq, not_false_eq_true, ↓reduceIte, zero_add,
            add_zero]
          exact heval2 a b hab (by simp [m, hab]) (by simp [m, Ne.symm hab])
            (fun i hi1 hi2 => by simp [m, hi1, hi2])
        · by_cases had : a = d
          · subst had
            have h0' : ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 0 :=
              hzero_of_one b (by simp [m, Ne.symm hab])
            rw [h0']; simp [hab, Ne.symm hab]
          · have h0' : ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 0 :=
              hzero_of_one d (by simp [m, Ne.symm had, Ne.symm hbd])
            rw [h0']; simp [hab, had, hbd]
      · by_cases had : a = d
        · subst had
          by_cases hbc : b = c
          · subst hbc
            simp only [hab, false_and, true_and, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
            exact heval2 a b hab (by simp [m, hab]) (by simp [m, Ne.symm hab])
              (fun i hi1 hi2 => by simp [m, hi1, hi2])
          · have h0' : ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 0 :=
              hzero_of_one b (by simp [m, Ne.symm hab, hbc])
            rw [h0']; simp [hab, hac, hbc, Ne.symm hab]
        · have h0' : ∏ i : ι, 𝔼 x : α i, f i x ^ m i = 0 :=
            hzero_of_one a (by simp [m, hab, hac, had])
          rw [h0']; simp [hab, hac, had]
  simp_rw [h4, expect_sum_comm, hterm]
  simp_rw [sum_add_distrib]
  have hs1 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = b ∧ b = c ∧ c = d then 𝔼 x, f a x ^ 4 else (0 : ℝ)) = ∑ a : ι, 𝔼 x, f a x ^ 4 := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a _ (fun h => absurd (mem_univ a) h)]
    · rw [sum_eq_single a _ (fun h => absurd (mem_univ a) h)]
      · rw [sum_eq_single a _ (fun h => absurd (mem_univ a) h)]
        · simp
        · intro d _ hda; simp [Ne.symm hda]
      · intro c _ hca; exact sum_eq_zero fun d _ => by simp [Ne.symm hca]
    · intro b _ hba; exact sum_eq_zero fun c _ => sum_eq_zero fun d _ => by simp [Ne.symm hba]
  have hs2 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = b ∧ c = d ∧ a ≠ c then (𝔼 x, f a x ^ 2) * (𝔼 x, f c x ^ 2) else (0 : ℝ)) ≤
      (∑ i : ι, 𝔼 x, f i x ^ 2) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [sum_eq_single a _ (fun h => absurd (mem_univ a) h)]
    · refine sum_le_sum fun c _ => ?_
      rw [sum_eq_single c _ (fun h => absurd (mem_univ c) h)]
      · by_cases hac : a = c
        · simp only [hac, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          exact mul_nonneg (expect_nonneg fun _ _ => sq_nonneg _)
            (expect_nonneg fun _ _ => sq_nonneg _)
        · simp [hac]
      · intro d _ hdc; simp [Ne.symm hdc]
    · intro b _ hba; exact sum_eq_zero fun c _ => sum_eq_zero fun d _ => by simp [Ne.symm hba]
  have hs3 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = c ∧ b = d ∧ a ≠ b then (𝔼 x, f a x ^ 2) * (𝔼 x, f b x ^ 2) else (0 : ℝ)) ≤
      (∑ i : ι, 𝔼 x, f i x ^ 2) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [sum_eq_single a _ (fun h => absurd (mem_univ a) h)]
    · rw [sum_eq_single b _ (fun h => absurd (mem_univ b) h)]
      · by_cases hab : a = b
        · simp only [hab, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          exact mul_nonneg (expect_nonneg fun _ _ => sq_nonneg _)
            (expect_nonneg fun _ _ => sq_nonneg _)
        · simp [hab]
      · intro d _ hdb; simp [Ne.symm hdb]
    · intro c _ hca; exact sum_eq_zero fun d _ => by simp [Ne.symm hca]
  have hs4 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = d ∧ b = c ∧ a ≠ b then (𝔼 x, f a x ^ 2) * (𝔼 x, f b x ^ 2) else (0 : ℝ)) ≤
      (∑ i : ι, 𝔼 x, f i x ^ 2) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [sum_eq_single b _ (fun h => absurd (mem_univ b) h)]
    · rw [sum_eq_single a _ (fun h => absurd (mem_univ a) h)]
      · by_cases hab : a = b
        · simp only [hab, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          exact mul_nonneg (expect_nonneg fun _ _ => sq_nonneg _)
            (expect_nonneg fun _ _ => sq_nonneg _)
        · simp [hab]
      · intro d _ hda; simp [Ne.symm hda]
    · intro c _ hcb; exact sum_eq_zero fun d _ => by simp [Ne.symm hcb]
  linarith

/-! ### Permutation subset inclusion bound via `Equiv.swap` double-counting -/

/-- Exact one-element recurrence for the number of permutations mapping a set into `Q`, proved by
double-counting via `Equiv.swap`. -/
private theorem card_perm_insert_mapsTo_le {n : ℕ} (Q A : Finset (Fin n)) {x : Fin n} (hx : x ∉ A) :
    n * #{π : Equiv.Perm (Fin n) | ∀ y ∈ insert x A, π y ∈ Q} ≤
      #Q * #{π : Equiv.Perm (Fin n) | ∀ y ∈ A, π y ∈ Q} := by
  set FA : Finset (Equiv.Perm (Fin n)) := univ.filter fun π => ∀ y ∈ A, π y ∈ Q
  set FxA : Finset (Equiv.Perm (Fin n)) := univ.filter fun π => ∀ y ∈ insert x A, π y ∈ Q
  by_cases hFA : FA = ∅
  · have hFxA : FxA = ∅ := subset_empty.mp (hFA ▸ fun π hπ =>
      mem_filter.mpr ⟨mem_univ π, fun y hy => (mem_filter.mp hπ).2 y (mem_insert_of_mem hy)⟩)
    simp [hFA, hFxA]
  · obtain ⟨π₀, hπ₀⟩ := nonempty_iff_ne_empty.mpr hFA
    have hAQ : #A ≤ #Q := by
      have hsub : A.image π₀ ⊆ Q := by
        intro q hq; obtain ⟨y, hy, rfl⟩ := mem_image.mp hq; exact (mem_filter.mp hπ₀).2 y hy
      calc #A = #(A.image π₀) := (card_image_of_injective A π₀.injective).symm
        _ ≤ #Q := card_le_card hsub
    have hAn : #A < n := by
      have h1 : #(insert x A) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
      rw [card_insert_of_notMem hx] at h1; omega
    have hQn : #Q ≤ n := (card_le_univ Q).trans_eq (Fintype.card_fin n)
    -- Double-count `∑ π ∈ FA, #{z ∈ univ \ A | π z ∈ Q}`.
    have hlhs : ∑ π ∈ FA, #{z ∈ univ \ A | π z ∈ Q} = #FA * (#Q - #A) := by
      have hconst (π : Equiv.Perm (Fin n)) (hπ : π ∈ FA) :
          #{z ∈ univ \ A | π z ∈ Q} = #Q - #A := by
        have himg : ({z ∈ univ \ A | π z ∈ Q}).image π = Q \ A.image π := by
          ext q
          simp only [mem_image, mem_filter, mem_sdiff, mem_univ, true_and]
          constructor
          · rintro ⟨z, ⟨hzA, hzq⟩, rfl⟩
            refine ⟨hzq, fun hmem => ?_⟩
            obtain ⟨y, hyA, hyz⟩ := hmem
            exact hzA (π.injective hyz ▸ hyA)
          · rintro ⟨hqQ, hqnot⟩
            refine ⟨π.symm q, ⟨fun hmem => hqnot ⟨π.symm q, hmem, π.apply_symm_apply q⟩,
              by simpa using hqQ⟩, π.apply_symm_apply q⟩
        have hsub : A.image π ⊆ Q := by
          intro q hq; obtain ⟨y, hy, rfl⟩ := mem_image.mp hq; exact (mem_filter.mp hπ).2 y hy
        calc #{z ∈ univ \ A | π z ∈ Q} = #(({z ∈ univ \ A | π z ∈ Q}).image π) :=
              (card_image_of_injective _ π.injective).symm
          _ = #(Q \ A.image π) := by rw [himg]
          _ = #Q - #(A.image π) := card_sdiff_of_subset hsub
          _ = #Q - #A := by rw [card_image_of_injective A π.injective]
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
    have hrhs : ∑ π ∈ FA, #{z ∈ univ \ A | π z ∈ Q} = (n - #A) * #FxA := by
      have hswap : ∑ π ∈ FA, #{z ∈ univ \ A | π z ∈ Q} =
          ∑ z ∈ univ \ A, #{π ∈ FA | π z ∈ Q} := by
        simp_rw [card_filter]
        exact sum_comm
      rw [hswap]
      have hfiber (z : Fin n) (hz : z ∈ univ \ A) : #{π ∈ FA | π z ∈ Q} = #FxA := by
        have hzA : z ∉ A := (mem_sdiff.mp hz).2
        refine Finset.card_bij (fun π _ => π * Equiv.swap x z) ?_ ?_ ?_
        · intro π hπ
          simp only [mem_filter, mem_univ, true_and, FA, FxA] at hπ ⊢
          intro y hy
          rcases mem_insert.mp hy with rfl | hyA
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hπ.2]
          · have hyx : y ≠ x := fun h => hx (h ▸ hyA)
            have hyz : y ≠ z := fun h => hzA (h ▸ hyA)
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyz, hπ.1 y hyA]
        · intro π₁ _ π₂ _ h
          exact mul_right_cancel h
        · intro π hπ
          refine ⟨π * Equiv.swap x z, ?_, by simp [mul_assoc]⟩
          simp only [mem_filter, mem_univ, true_and, FA, FxA] at hπ ⊢
          refine ⟨fun y hyA => ?_, ?_⟩
          · have hyx : y ≠ x := fun h => hx (h ▸ hyA)
            have hyz : y ≠ z := fun h => hzA (h ▸ hyA)
            simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyx hyz]
              using hπ y (mem_insert_of_mem hyA)
          · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
              using hπ x (mem_insert_self x A)
      rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ A),
        card_univ, Fintype.card_fin]
    have heq : (n - #A) * #FxA = #FA * (#Q - #A) := hrhs.symm.trans hlhs
    have hmul : (n - #A) * (n * #FxA) ≤ (n - #A) * (#Q * #FA) := by
      have h1 : (n - #A) * (n * #FxA) = n * ((n - #A) * #FxA) := by ring
      rw [h1, heq]
      have h2 : n * (#Q - #A) ≤ (n - #A) * #Q := by
        zify [hAQ, hAn.le, hQn]
        nlinarith
      calc n * (#FA * (#Q - #A)) = #FA * (n * (#Q - #A)) := by ring
        _ ≤ #FA * ((n - #A) * #Q) := Nat.mul_le_mul_left _ h2
        _ = (n - #A) * (#Q * #FA) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- For any `A, Q ⊆ Fin n` (`n ≥ 1`), the probability over a uniform random permutation `π` that
`π(A) ⊆ Q` is at most `(#Q / n) ^ #A`. -/
theorem prob_perm_mapsTo_le {n : ℕ} (hn : 1 ≤ n) (Q A : Finset (Fin n)) :
    (𝔼 π : Equiv.Perm (Fin n), if ∀ x ∈ A, π x ∈ Q then (1 : ℝ) else 0) ≤
      ((#Q : ℝ) / (n : ℝ)) ^ #A := by
  have hnat : n ^ #A * #{π : Equiv.Perm (Fin n) | ∀ x ∈ A, π x ∈ Q} ≤
      #Q ^ #A * Fintype.card (Equiv.Perm (Fin n)) := by
    induction A using Finset.induction with
    | empty => simp
    | insert x A hx ih =>
      rw [card_insert_of_notMem hx, pow_succ, pow_succ]
      have hstep := card_perm_insert_mapsTo_le Q A hx
      calc n ^ #A * n * #{π : Equiv.Perm (Fin n) | ∀ y ∈ insert x A, π y ∈ Q}
          = n ^ #A * (n * #{π : Equiv.Perm (Fin n) | ∀ y ∈ insert x A, π y ∈ Q}) := by ring
        _ ≤ n ^ #A * (#Q * #{π : Equiv.Perm (Fin n) | ∀ y ∈ A, π y ∈ Q}) :=
            Nat.mul_le_mul_left _ hstep
        _ = #Q * (n ^ #A * #{π : Equiv.Perm (Fin n) | ∀ y ∈ A, π y ∈ Q}) := by ring
        _ ≤ #Q * (#Q ^ #A * Fintype.card (Equiv.Perm (Fin n))) := Nat.mul_le_mul_left _ ih
        _ = #Q ^ #A * #Q * Fintype.card (Equiv.Perm (Fin n)) := by ring
  have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [expect_eq_sum_div_card, card_univ, div_pow, div_le_div_iff₀ hcard_pos (pow_pos hn_pos #A)]
  have hsum : (∑ π : Equiv.Perm (Fin n), if ∀ x ∈ A, π x ∈ Q then (1 : ℝ) else 0) =
      (#{π : Equiv.Perm (Fin n) | ∀ x ∈ A, π x ∈ Q} : ℝ) := by simp
  rw [hsum, mul_comm]
  exact_mod_cast hnat

/-! ### `Tribes` embedded in `Fin n` with `n - T * w` free bits -/

/-- Equivalence splitting `Fin n` into `T` disjoint tribes of width `w` plus `n - T * w` free
coordinates. -/
private def splitFin (n w T : ℕ) (hTw : T * w ≤ n) :
    ((Fin T × Fin w) ⊕ Fin (n - T * w)) ≃ Fin n where
  toFun
    | Sum.inl (j, i) => ⟨j.1 * w + i.1, by nlinarith [j.isLt, i.isLt]⟩
    | Sum.inr r => ⟨T * w + r.1, by omega⟩
  invFun x :=
    if hx : x.1 < T * w then
      have hw : 0 < w := by
        by_contra h0; push Not at h0
        have : w = 0 := by omega
        subst this; simp at hx
      Sum.inl (⟨x.1 / w, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨x.1 % w, Nat.mod_lt _ hw⟩)
    else
      Sum.inr ⟨x.1 - T * w, by omega⟩
  left_inv s := by
    rcases s with ⟨j, i⟩ | r
    · have hw : 0 < w := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
      have hlt : j.1 * w + i.1 < T * w := by nlinarith [j.isLt, i.isLt]
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      have hdiv : (j.1 * w + i.1) / w = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt i.isLt, zero_add]
      have hmod : (j.1 * w + i.1) % w = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      exact ⟨hdiv, hmod⟩
    · have hnot : ¬(T * w + r.1 < T * w) := by omega
      simp [hnot]
  right_inv x := by
    by_cases hx : x.1 < T * w
    · simp only [hx, ↓reduceDIte]
      ext; dsimp only
      have := Nat.div_add_mod x.1 w
      rw [mul_comm]; exact this
    · simp only [hx, ↓reduceDIte]
      ext; dsimp only; omega

/-- The `j`-th tribe (`w` coordinates) inside `Fin n` when `T * w ≤ n`. -/
def tribeSet (n w T : ℕ) (hTw : T * w ≤ n) (j : Fin T) : Finset (Fin n) :=
  univ.map ⟨fun i : Fin w => splitFin n w T hTw (Sum.inl (j, i)),
    fun i₁ i₂ h => by
      have h' := (splitFin n w T hTw).injective h
      exact (Prod.mk.inj (Sum.inl.inj h')).2⟩

theorem card_tribeSet (n w T : ℕ) (hTw : T * w ≤ n) (j : Fin T) :
    #(tribeSet n w T hTw j) = w := by
  rw [tribeSet, card_map, card_univ, Fintype.card_fin]

theorem disjoint_tribeSet (n w T : ℕ) (hTw : T * w ≤ n) {j₁ j₂ : Fin T} (hne : j₁ ≠ j₂) :
    Disjoint (tribeSet n w T hTw j₁) (tribeSet n w T hTw j₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i₁, -, rfl⟩ := mem_map.mp hx₁
  obtain ⟨i₂, -, heq⟩ := mem_map.mp hx₂
  have h' := (splitFin n w T hTw).injective heq
  exact hne (Prod.mk.inj (Sum.inl.inj h')).1.symm

/-- Equivalence splitting `Fin n → Bool` into `T` blocks of `w` bits and `n - T * w` free bits. -/
private def splitBits (n w T : ℕ) (hTw : T * w ≤ n) :
    ((Fin T → Fin w → Bool) × (Fin (n - T * w) → Bool)) ≃ (Fin n → Bool) :=
  ((Equiv.curry (Fin T) (Fin w) Bool).symm.prodCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans
      ((splitFin n w T hTw).arrowCongr (Equiv.refl Bool)))

private theorem splitBits_inl (n w T : ℕ) (hTw : T * w ≤ n)
    (y : Fin T → Fin w → Bool) (z : Fin (n - T * w) → Bool) (j : Fin T) (i : Fin w) :
    splitBits n w T hTw (y, z) (splitFin n w T hTw (Sum.inl (j, i))) = y j i := by
  simp [splitBits, Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow]

private theorem splitBits_inr (n w T : ℕ) (hTw : T * w ≤ n)
    (y : Fin T → Fin w → Bool) (z : Fin (n - T * w) → Bool) (r : Fin (n - T * w)) :
    splitBits n w T hTw (y, z) (splitFin n w T hTw (Sum.inr r)) = z r := by
  simp [splitBits, Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow]

/-- `Tribes_{w, T}` embedded on the first `T * w` bits of `Fin n`. -/
def tribesN (n w T : ℕ) (hTw : T * w ≤ n) (x : Fin n → Bool) : Bool :=
  decide (∃ j : Fin T, ∀ i : Fin w, x (splitFin n w T hTw (Sum.inl (j, i))) = true)

theorem monotone_tribesN (n w T : ℕ) (hTw : T * w ≤ n) : Monotone (tribesN n w T hTw) := by
  intro x y hxy
  cases hx : tribesN n w T hTw x
  · exact Bool.false_le _
  · simp only [tribesN, decide_eq_true_eq] at hx ⊢
    obtain ⟨j, hj⟩ := hx
    exact (decide_eq_true ⟨j, fun i =>
      le_antisymm (Bool.le_true _) (hj i ▸ hxy _)⟩).ge

/-- Exact probability that `tribesN (Q.piecewise true x) = false`: each tribe `j` contributes
`1 - 2 ^ (#(tribeSet j ∩ Q)) * 2 ^ (-w)`. -/
theorem expect_tribesN_piecewise_true_false (n w T : ℕ) (hTw : T * w ≤ n)
    (Q : Finset (Fin n)) :
    (𝔼 x : Fin n → Bool, if tribesN n w T hTw (Q.piecewise (fun _ => true) x) = false
      then (1 : ℝ) else 0) =
      ∏ j : Fin T, (1 - (2 : ℝ) ^ #(tribeSet n w T hTw j ∩ Q) * (2⁻¹ : ℝ) ^ w) := by
  rw [Fintype.expect_equiv (splitBits n w T hTw).symm _
    (fun p => if tribesN n w T hTw (Q.piecewise (fun _ => true) (splitBits n w T hTw p)) = false
      then (1 : ℝ) else 0)
    (fun x => by simp [Equiv.apply_symm_apply]),
    Fintype.expect_prod_type]
  have hindep (y : Fin T → Fin w → Bool) (z : Fin (n - T * w) → Bool) :
      (if tribesN n w T hTw (Q.piecewise (fun _ => true) (splitBits n w T hTw (y, z))) = false
        then (1 : ℝ) else 0) =
      ∏ j : Fin T,
        if ¬∀ i : Fin w, splitFin n w T hTw (Sum.inl (j, i)) ∉ Q → y j i = true
        then (1 : ℝ) else 0 := by
    have hiff : tribesN n w T hTw (Q.piecewise (fun _ => true) (splitBits n w T hTw (y, z))) =
        false ↔
        ∀ j : Fin T, ¬∀ i : Fin w, splitFin n w T hTw (Sum.inl (j, i)) ∉ Q → y j i = true := by
      simp only [tribesN, decide_eq_false_iff_not, not_exists]
      refine forall_congr' fun j => not_congr <| forall_congr' fun i => ?_
      by_cases hmem : splitFin n w T hTw (Sum.inl (j, i)) ∈ Q
      · simp [hmem]
      · simp [hmem, splitBits_inl]
    rw [if_congr hiff rfl rfl]
    by_cases h : ∀ j : Fin T,
        ¬∀ i : Fin w, splitFin n w T hTw (Sum.inl (j, i)) ∉ Q → y j i = true
    · rw [ite_eq_left h]
      symm
      exact prod_eq_one fun j _ => ite_eq_left (h j)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj⟩ := h
      symm
      exact prod_eq_zero (mem_univ j) (ite_eq_right (not_not.mpr hj))
  simp_rw [hindep]
  simp_rw [Fintype.expect_const]
  rw [← Fintype.prod_expect (g := fun (j : Fin T) (z : Fin w → Bool) =>
    if ¬∀ i : Fin w, splitFin n w T hTw (Sum.inl (j, i)) ∉ Q → z i = true
    then (1 : ℝ) else 0)]
  refine prod_congr rfl fun j _ => ?_
  set U : Finset (Fin w) := univ.filter fun i => splitFin n w T hTw (Sum.inl (j, i)) ∉ Q
  set V : Finset (Fin w) := univ.filter fun i => splitFin n w T hTw (Sum.inl (j, i)) ∈ Q
  have hV_eq : #V = #(tribeSet n w T hTw j ∩ Q) := by
    refine Finset.card_bij (fun i _ => splitFin n w T hTw (Sum.inl (j, i))) ?_ ?_ ?_
    · intro i hi
      exact mem_inter.mpr ⟨mem_map.mpr ⟨i, mem_univ i, rfl⟩, (mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h
      exact (Prod.mk.inj (Sum.inl.inj ((splitFin n w T hTw).injective h))).2
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx1
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hx2⟩, rfl⟩
  have hUV : #U + #V = w := by
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin w)))
      (fun i => splitFin n w T hTw (Sum.inl (j, i)) ∈ Q)
    rw [card_univ, Fintype.card_fin] at hsum
    change #V + #U = w at hsum
    omega
  have hcomp : (𝔼 z : Fin w → Bool, if ¬∀ i ∈ U, z i = true then (1 : ℝ) else 0) =
      1 - (𝔼 z : Fin w → Bool, if ∀ i ∈ U, z i = true then (1 : ℝ) else 0) := by
    have hpt (z : Fin w → Bool) :
        (if ¬∀ i ∈ U, z i = true then (1 : ℝ) else 0) =
          1 - if ∀ i ∈ U, z i = true then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    simp_rw [hpt, expect_sub_distrib, Fintype.expect_const]
  have hfilt : (𝔼 z : Fin w → Bool, if ∀ i ∈ U, z i = true then (1 : ℝ) else 0) =
      (2⁻¹ : ℝ) ^ #U := by
    have hpt (z : Fin w → Bool) :
        (if ∀ i ∈ U, z i = true then (1 : ℝ) else 0) =
          ∏ i : Fin w, if i ∈ U then (if z i = true then (1 : ℝ) else 0) else 1 := by
      by_cases hz : ∀ i ∈ U, z i = true
      · rw [ite_eq_left hz]
        symm
        exact prod_eq_one fun i _ => by by_cases hi : i ∈ U <;> simp [hi, hz]
      · rw [ite_eq_right hz]
        push Not at hz
        obtain ⟨i, hiU, hzi⟩ := hz
        symm
        exact prod_eq_zero (mem_univ i) (by simp [hiU, hzi])
    simp_rw [hpt]
    rw [← Fintype.prod_expect (g := fun (i : Fin w) (b : Bool) =>
      if i ∈ U then (if b = true then (1 : ℝ) else 0) else 1)]
    have hcoord (i : Fin w) :
        (𝔼 b : Bool, if i ∈ U then (if b = true then (1 : ℝ) else 0) else 1) =
          if i ∈ U then (2⁻¹ : ℝ) else 1 := by
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte, expect_eq_sum_div_card, card_univ, Fintype.card_bool,
          Fintype.sum_bool]
        norm_num
      · simp [hi]
    simp_rw [hcoord]
    simp
  have hpow : (2⁻¹ : ℝ) ^ #U = (2 : ℝ) ^ #V * (2⁻¹ : ℝ) ^ w := by
    have h2 : (2⁻¹ : ℝ) ^ w = (2⁻¹ : ℝ) ^ (#U + #V) := congrArg ((2⁻¹ : ℝ) ^ ·) hUV.symm
    rw [h2, pow_add, inv_pow, inv_pow]
    field_simp
  have hiff2 (z : Fin w → Bool) :
      (¬∀ i : Fin w, splitFin n w T hTw (Sum.inl (j, i)) ∉ Q → z i = true) ↔
        ¬∀ i ∈ U, z i = true := by
    simp [U]
  simp_rw [if_congr (hiff2 _) rfl rfl]
  rw [hcomp, hfilt, hpow, hV_eq]

/-- Exact probability that `tribesN x = false` is `(1 - 2⁻¹ ^ w) ^ T`. -/
theorem expect_tribesN_false (n w T : ℕ) (hTw : T * w ≤ n) :
    (𝔼 x : Fin n → Bool, if tribesN n w T hTw x = false then (1 : ℝ) else 0) =
      (1 - (2⁻¹ : ℝ) ^ w) ^ T := by
  have h := expect_tribesN_piecewise_true_false n w T hTw ∅
  simp only [piecewise_empty, inter_empty, card_empty, pow_zero, one_mul, prod_const, card_univ,
    Fintype.card_fin] at h
  exact h

/-- Exact probability that `tribesN (Q.piecewise false x) = false`: every tribe meeting `Q` is
forced to `false`, so the probability is `(1 - 2⁻¹ ^ w) ^ (T - #{j | (tribeSet j ∩ Q).Nonempty})`.
-/
theorem expect_tribesN_piecewise_false_false (n w T : ℕ) (hTw : T * w ≤ n)
    (Q : Finset (Fin n)) :
    (𝔼 x : Fin n → Bool, if tribesN n w T hTw (Q.piecewise (fun _ => false) x) = false
      then (1 : ℝ) else 0) =
      (1 - (2⁻¹ : ℝ) ^ w) ^ #{j : Fin T | Disjoint (tribeSet n w T hTw j) Q} := by
  rw [Fintype.expect_equiv (splitBits n w T hTw).symm _
    (fun p => if tribesN n w T hTw (Q.piecewise (fun _ => false) (splitBits n w T hTw p)) = false
      then (1 : ℝ) else 0)
    (fun x => by simp [Equiv.apply_symm_apply]),
    Fintype.expect_prod_type]
  have hindep (y : Fin T → Fin w → Bool) (z : Fin (n - T * w) → Bool) :
      (if tribesN n w T hTw (Q.piecewise (fun _ => false) (splitBits n w T hTw (y, z))) = false
        then (1 : ℝ) else 0) =
      ∏ j : Fin T,
        if Disjoint (tribeSet n w T hTw j) Q then
          (if ¬∀ i : Fin w, y j i = true then (1 : ℝ) else 0)
        else 1 := by
    have hiff : tribesN n w T hTw (Q.piecewise (fun _ => false) (splitBits n w T hTw (y, z))) =
        false ↔
        ∀ j : Fin T, Disjoint (tribeSet n w T hTw j) Q → ¬∀ i : Fin w, y j i = true := by
      simp only [tribesN, decide_eq_false_iff_not, not_exists]
      refine forall_congr' fun j => ?_
      by_cases hdisj : Disjoint (tribeSet n w T hTw j) Q
      · simp only [hdisj, true_imp_iff]
        refine not_congr <| forall_congr' fun i => ?_
        have hnot : splitFin n w T hTw (Sum.inl (j, i)) ∉ Q :=
          disjoint_left.mp hdisj (mem_map.mpr ⟨i, mem_univ i, rfl⟩)
        simp [hnot, splitBits_inl]
      · simp only [hdisj, false_imp_iff, iff_true]
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨x, hx1, hx2⟩ := hdisj
        obtain ⟨i, -, rfl⟩ := mem_map.mp hx1
        intro hall
        have h := hall i
        change splitFin n w T hTw (Sum.inl (j, i)) ∈ Q at hx2
        rw [Finset.piecewise_eq_of_mem _ _ _ hx2] at h
        exact Bool.false_ne_true h
    rw [if_congr hiff rfl rfl]
    by_cases h : ∀ j : Fin T, Disjoint (tribeSet n w T hTw j) Q → ¬∀ i : Fin w, y j i = true
    · rw [ite_eq_left h]
      symm
      exact prod_eq_one fun j _ => by by_cases hd : Disjoint (tribeSet n w T hTw j) Q <;> simp [hd,
        h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hd, hj⟩ := h
      symm
      exact prod_eq_zero (mem_univ j) (by simp [hd, hj])
  simp_rw [hindep]
  simp_rw [Fintype.expect_const]
  rw [← Fintype.prod_expect (g := fun (j : Fin T) (z : Fin w → Bool) =>
    if Disjoint (tribeSet n w T hTw j) Q then
      (if ¬∀ i : Fin w, z i = true then (1 : ℝ) else 0)
    else 1)]
  have hcoord (j : Fin T) :
      (𝔼 z : Fin w → Bool,
        if Disjoint (tribeSet n w T hTw j) Q then
          (if ¬∀ i : Fin w, z i = true then (1 : ℝ) else 0)
        else 1) =
        if Disjoint (tribeSet n w T hTw j) Q then 1 - (2⁻¹ : ℝ) ^ w else 1 := by
    by_cases hd : Disjoint (tribeSet n w T hTw j) Q
    · simp only [hd, ↓reduceIte]
      have h1 (z : Fin w → Bool) :
          (if ¬∀ i : Fin w, z i = true then (1 : ℝ) else 0) =
            1 - if ∀ i : Fin w, z i = true then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      simp_rw [h1, expect_sub_distrib, Fintype.expect_const]
      congr 1
      have h2 (z : Fin w → Bool) :
          (if ∀ i : Fin w, z i = true then (1 : ℝ) else 0) =
            ∏ i : Fin w, if z i = true then (1 : ℝ) else 0 := by
        by_cases hz : ∀ i : Fin w, z i = true
        · rw [ite_eq_left hz]
          symm
          exact prod_eq_one fun i _ => ite_eq_left (hz i)
        · rw [ite_eq_right hz]
          push Not at hz
          obtain ⟨i, hi⟩ := hz
          symm
          exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
      simp_rw [h2]
      rw [← Fintype.prod_expect (g := fun (_ : Fin w) (b : Bool) =>
        if b = true then (1 : ℝ) else 0)]
      simp
    · simp [hd]
  simp_rw [hcoord]
  simp [prod_ite]

/-! ### Conditional Hamming weight lower tail given `tribesN y = false` -/

/-- Hamming weight of a bitstring. -/
@[expose] def hammingWt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #{i : Fin n | x i = true}

/-- Standard bitstring of Hamming weight `m`: `true` on `{0, ..., m - 1}` and `false` elsewhere. -/
@[expose] def stdVec (n m : ℕ) : Fin n → Bool :=
  fun i => decide (i.1 < m)

theorem stdVec_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : stdVec n m₁ ≤ stdVec n m₂ := by
  intro i
  dsimp only [stdVec]
  by_cases h1 : i.1 < m₁
  · rw [decide_eq_true h1, decide_eq_true (h1.trans_le hm)]
  · rw [decide_eq_false h1]; exact Bool.false_le _

theorem hammingWt_not {n : ℕ} (x : Fin n → Bool) :
    hammingWt (fun i => !x i) = n - hammingWt x := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
  rw [card_univ, Fintype.card_fin] at h
  have heq : #{i : Fin n | (!x i) = true} = #{i : Fin n | ¬x i = true} :=
    congrArg Finset.card (Finset.filter_congr fun i _ => by cases x i <;> simp)
  dsimp only [hammingWt]
  rw [heq]; omega

theorem hammingWt_cast_eq_sum {n : ℕ} (x : Fin n → Bool) :
    (hammingWt x : ℝ) = ∑ i : Fin n, if x i = true then (1 : ℝ) else 0 := by
  simp [hammingWt]

/-- Every bitstring `x` is equivalent under a coordinate permutation to `stdVec n (hammingWt x)`. -/
theorem exists_perm_comp_eq_stdVec {n : ℕ} (x : Fin n → Bool) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = stdVec n (hammingWt x) := by
  set S : Finset (Fin n) := univ.filter fun i => x i = true
  set M : Finset (Fin n) := univ.filter fun i => i.1 < #S
  have hMS : #M = #S := by
    have hSn : #S ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
    have hbij : #M = #(Finset.range #S) := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        have hlt := mem_range.mp hk
        exact ⟨⟨k, hlt.trans_le hSn⟩, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
    rw [hbij, card_range]
  have hSc : #(univ \ M) = #(univ \ S) := by
    rw [card_sdiff_of_subset (subset_univ M), card_sdiff_of_subset (subset_univ S), hMS]
  let e₁ : ↥M ≃ ↥S := Fintype.equivOfCardEq (by simp [hMS])
  let e₂ : ↥(univ \ M) ≃ ↥(univ \ S) := Fintype.equivOfCardEq (by simp [hMS])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if h : i ∈ M then (e₁ ⟨i, h⟩).1 else (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i,
      h⟩⟩).1
      invFun := fun j => if h : j ∈ S then (e₁.symm ⟨j, h⟩).1 else (e₂.symm ⟨j,
        mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ M
        · simp only [h, ↓reduceDIte]
          have hS : (e₁ ⟨i, h⟩).1 ∈ S := (e₁ ⟨i, h⟩).2
          simp only [hS, ↓reduceDIte]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨i, h⟩)
        · simp only [h, ↓reduceDIte]
          have hnotS : (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).1 ∉ S :=
            (mem_sdiff.mp (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩).2).2
          simp only [hnotS, ↓reduceDIte]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩)
      right_inv := fun j => by
        by_cases h : j ∈ S
        · simp only [h, ↓reduceDIte]
          have hM : (e₁.symm ⟨j, h⟩).1 ∈ M := (e₁.symm ⟨j, h⟩).2
          simp only [hM, ↓reduceDIte]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨j, h⟩)
        · simp only [h, ↓reduceDIte]
          have hnotM : (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).1 ∉ M :=
            (mem_sdiff.mp (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩).2).2
          simp only [hnotM, ↓reduceDIte]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨j, mem_sdiff.mpr ⟨mem_univ j, h⟩⟩) }
  refine ⟨σ, funext fun i => ?_⟩
  dsimp only [Function.comp_apply, stdVec, hammingWt]
  by_cases hi : i.1 < #S
  · have hM : i ∈ M := mem_filter.mpr ⟨mem_univ i, hi⟩
    have hS : σ i ∈ S := by simp only [σ, Equiv.coe_fn_mk, hM, ↓reduceDIte]; exact (e₁ ⟨i, hM⟩).2
    rw [decide_eq_true hi]
    exact (mem_filter.mp hS).2
  · have hM : i ∉ M := fun hm => hi (mem_filter.mp hm).2
    have hnotS : σ i ∉ S := by
      simp only [σ, Equiv.coe_fn_mk, hM, ↓reduceDIte]
      exact (mem_sdiff.mp (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, hM⟩⟩).2).2
    rw [decide_eq_false hi]
    have hne : x (σ i) ≠ true := fun ht => hnotS (mem_filter.mpr ⟨mem_univ _, ht⟩)
    exact Bool.eq_false_iff.mpr hne

/-- Average Hamming weight over non-all-`true` strings of length `w ≥ 1`. -/
private theorem expect_hammingWt_erase_allTrue {w : ℕ} (hw : 1 ≤ w) :
    let U : Finset (Fin w → Bool) := univ.erase (fun _ => true)
    (𝔼 u : ↥U, (hammingWt u.1 : ℝ)) = (w : ℝ) / 2 - (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1)) := by
  intro U
  have hU_card : #U = 2 ^ w - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have h2w : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hw
    exact_mod_cast this
  have hsum_all : ∑ x : Fin w → Bool, (hammingWt x : ℝ) = (w : ℝ) * (2 : ℝ) ^ w / 2 := by
    have h1 (x : Fin w → Bool) :
        (hammingWt x : ℝ) = ∑ i : Fin w, if x i = true then (1 : ℝ) else 0 := by
      simp [hammingWt]
    simp_rw [h1]
    rw [sum_comm]
    have hcoord (i : Fin w) :
        (∑ x : Fin w → Bool, if x i = true then (1 : ℝ) else 0) = (2 : ℝ) ^ w / 2 := by
      have hexp : (𝔼 x : Fin w → Bool, if x i = true then (1 : ℝ) else 0) = 1 / 2 := by
        have h2 (x : Fin w → Bool) :
            (if x i = true then (1 : ℝ) else 0) =
              ∏ j : Fin w, if j = i then (if x j = true then (1 : ℝ) else 0) else 1 := by simp
        simp_rw [h2]
        rw [← Fintype.prod_expect (g := fun j b =>
          if j = i then (if b = true then (1 : ℝ) else 0) else 1)]
        have hc (j : Fin w) :
            (𝔼 b : Bool, if j = i then (if b = true then (1 : ℝ) else 0) else 1) =
              if j = i then 1 / 2 else 1 := by
          by_cases hj : j = i
          · simp only [hj, ↓reduceIte, expect_eq_sum_div_card, card_univ, Fintype.card_bool,
              Fintype.sum_bool]
            norm_num
          · simp [hj]
        simp_rw [hc]; simp
      rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat] at hexp
      have hpos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      rw [div_eq_iff hpos.ne'] at hexp
      linarith
    simp [hcoord]; ring
  have hsum_U : ∑ u : ↥U, (hammingWt u.1 : ℝ) = (w : ℝ) * (2 : ℝ) ^ w / 2 - (w : ℝ) := by
    rw [sum_coe_sort U (fun x => (hammingWt x : ℝ))]
    have hadd := add_sum_erase univ (fun x : Fin w → Bool => (hammingWt x : ℝ))
      (mem_univ (fun _ => true))
    have hallTrue : (hammingWt (fun _ : Fin w => true) : ℝ) = (w : ℝ) := by
      simp [hammingWt]
    linarith
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_coe, hU_card, hsum_U]
  have hcast : ((2 ^ w - 1 : ℕ) : ℝ) = (2 : ℝ) ^ w - 1 := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]; norm_num
  rw [hcast]
  have hne : (2 : ℝ) ^ w - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Conditional lower tail on Hamming weight given `tribesN y = false`: for `n ≥ 2^60` and our
parameters `w, T`, `Pr_y[hammingWt y ≥ n / 2 + ⌊√n / 200⌋ ∧ tribesN y = false] ≥ q / 64`. -/
theorem prob_wt_ge_and_tribesN_false_ge {n w T : ℕ} (hn : 2 ^ 60 ≤ n)
    (hw : 1 ≤ w) (hTw : T * w ≤ n) (hfree : n ≤ 4 * (n - T * w))
    (hD : (T : ℝ) * (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1)) ≤ √(n : ℝ) / 200)
    (hTw4 : (T : ℝ) * (w : ℝ) ^ 4 + (n : ℝ) ≤ (n : ℝ) ^ 2 / 256) :
    let q : ℝ := (1 - (2⁻¹ : ℝ) ^ w) ^ T
    q / 64 ≤ 𝔼 y : Fin n → Bool,
      if n / 2 + Nat.floor (√(n : ℝ) / 200) ≤ hammingWt y ∧ tribesN n w T hTw y = false
      then (1 : ℝ) else 0 := by
  intro q
  set m_free : ℕ := n - T * w
  set U : Finset (Fin w → Bool) := univ.erase (fun _ => true)
  have hU_card : #U = 2 ^ w - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hU_ne : Nonempty ↥U := ⟨⟨fun _ => false, mem_erase.mpr ⟨by
    intro h; have := congrFun h ⟨0, hw⟩; simp at this, mem_univ _⟩⟩⟩
  let ι := Fin T ⊕ Fin m_free
  let α : ι → Type := fun a => match a with | Sum.inl _ => ↥U | Sum.inr _ => Bool
  let : ∀ a : ι, Fintype (α a) := fun a => match a with
    | Sum.inl _ => inferInstanceAs (Fintype ↥U)
    | Sum.inr _ => inferInstanceAs (Fintype Bool)
  have : ∀ a : ι, Nonempty (α a) := fun a => match a with
    | Sum.inl _ => hU_ne
    | Sum.inr _ => inferInstanceAs (Nonempty Bool)
  -- Convert the joint event on `Fin n → Bool` into `q * 𝔼_{ω : ∀ a, α a}[...]`.
  let toBits (ω : ∀ a : ι, α a) : Fin n → Bool :=
    splitBits n w T hTw (fun j => (ω (Sum.inl j)).1, fun r => ω (Sum.inr r))
  have htoBits_wt (ω : ∀ a : ι, α a) :
      hammingWt (toBits ω) =
        (∑ j : Fin T, hammingWt (ω (Sum.inl j)).1) +
        (∑ r : Fin m_free, if ω (Sum.inr r) = true then 1 else 0) := by
    simp only [hammingWt]
    have hcard : #{x : Fin n | toBits ω x = true} =
        #{s : (Fin T × Fin w) ⊕ Fin m_free | toBits ω (splitFin n w T hTw s) = true} := by
      refine Finset.card_bij (fun x _ => (splitFin n w T hTw).symm x) ?_ ?_ ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _,
          by simpa [Equiv.apply_symm_apply] using (mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact (splitFin n w T hTw).symm.injective h
      · intro s hs
        exact ⟨splitFin n w T hTw s, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩,
          (splitFin n w T hTw).symm_apply_apply s⟩
    rw [hcard]
    have hsplit_sum (P : (Fin T × Fin w) ⊕ Fin m_free → Prop) [DecidablePred P] :
        #{s | P s} = #{p : Fin T × Fin w | P (Sum.inl p)} + #{r : Fin m_free | P (Sum.inr r)} := by
      simp_rw [card_filter, Fintype.sum_sum_type]
    rw [hsplit_sum]
    have hL : #{p : Fin T × Fin w | toBits ω (splitFin n w T hTw (Sum.inl p)) = true} =
        ∑ j : Fin T, #{i : Fin w | (ω (Sum.inl j)).1 i = true} := by
      simp_rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [show toBits ω (splitFin n w T hTw (Sum.inl (j, i))) = (ω (Sum.inl j)).1 i from
        splitBits_inl n w T hTw _ _ j i]
    have hR : #{r : Fin m_free | toBits ω (splitFin n w T hTw (Sum.inr r)) = true} =
        ∑ r : Fin m_free, if ω (Sum.inr r) = true then 1 else 0 := by
      simp_rw [card_filter]
      refine sum_congr rfl fun r _ => ?_
      rw [show toBits ω (splitFin n w T hTw (Sum.inr r)) = ω (Sum.inr r) from
        splitBits_inr n w T hTw _ _ r]
    rw [hL, hR]
  have hcond_eq (P : (Fin n → Bool) → Prop) [DecidablePred P] :
      (𝔼 y : Fin n → Bool, if P y ∧ tribesN n w T hTw y = false then (1 : ℝ) else 0) =
        q * (𝔼 ω : ∀ a : ι, α a, if P (toBits ω) then (1 : ℝ) else 0) := by
    have hsum_eq :
        (∑ y : Fin n → Bool, if P y ∧ tribesN n w T hTw y = false then (1 : ℝ) else 0) =
          ∑ ω : ∀ a : ι, α a, if P (toBits ω) then (1 : ℝ) else 0 := by
      rw [Fintype.sum_equiv (splitBits n w T hTw).symm _
        (fun p => if P (splitBits n w T hTw p) ∧ tribesN n w T hTw (splitBits n w T hTw p) = false
          then (1 : ℝ) else 0)
        (fun y => by simp [Equiv.apply_symm_apply])]
      let eProd : (∀ a : ι, α a) ≃ (Fin T → ↥U) × (Fin m_free → Bool) :=
        { toFun := fun ω => (fun j => ω (Sum.inl j), fun r => ω (Sum.inr r))
          invFun := fun p a => match a with | Sum.inl j => p.1 j | Sum.inr r => p.2 r
          left_inv := fun ω => funext fun a => by cases a <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      conv_rhs =>
        rw [Fintype.sum_equiv eProd (fun ω => if P (toBits ω) then (1 : ℝ) else 0)
          (fun p => if P (splitBits n w T hTw (fun j => (p.1 j).1, p.2)) then (1 : ℝ) else 0)
          (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      have htribes (y : Fin T → Fin w → Bool) :
          tribesN n w T hTw (splitBits n w T hTw (y, z)) = false ↔ ∀ j : Fin T, y j ∈ U := by
        simp only [tribesN, decide_eq_false_iff_not, not_exists, U, mem_erase, mem_univ, and_true]
        refine forall_congr' fun j => ?_
        simp only [splitBits_inl, ne_eq, funext_iff]
      simp_rw [htribes]
      have hfilt : (∑ y : Fin T → Fin w → Bool,
          if P (splitBits n w T hTw (y, z)) ∧ ∀ j : Fin T, y j ∈ U then (1 : ℝ) else 0) =
          ∑ y ∈ univ.filter (fun y : Fin T → Fin w → Bool => ∀ j, y j ∈ U),
            if P (splitBits n w T hTw (y, z)) then (1 : ℝ) else 0 := by
        rw [sum_filter]
        refine sum_congr rfl fun y _ => by by_cases h : ∀ j, y j ∈ U <;> simp [h]
      rw [hfilt]
      symm
      refine sum_nbij (fun y j => (y j).1) ?_ ?_ ?_ ?_
      · intro y _; exact mem_filter.mpr ⟨mem_univ _, fun j => (y j).2⟩
      · intro y₁ _ y₂ _ h
        funext j; exact Subtype.ext (congrFun h j)
      · intro y hy
        have hmem := (mem_filter.mp hy).2
        exact ⟨fun j => ⟨y j, hmem j⟩, mem_univ _, rfl⟩
      · intro y _; rfl
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, hsum_eq, card_univ, card_univ]
    have hcard_Ω : (Fintype.card (∀ a : ι, α a) : ℝ) = q * (Fintype.card (Fin n → Bool) : ℝ) := by
      have hcard_pi : Fintype.card (∀ a : ι, α a) = (2 ^ w - 1) ^ T * 2 ^ m_free := by
        rw [Fintype.card_pi, Fintype.prod_sum_type]
        have h1 : (∏ _j : Fin T, Fintype.card ↥U) = (2 ^ w - 1) ^ T := by
          simp [Fintype.card_coe, hU_card]
        have h2 : (∏ _r : Fin m_free, Fintype.card Bool) = 2 ^ m_free := by
          simp [Fintype.card_bool]
        exact congrArg₂ (· * ·) h1 h2
      rw [hcard_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      have hcast : ((2 ^ w - 1 : ℕ) : ℝ) = (2 : ℝ) ^ w - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
      rw [hcast]
      have hpow_n : (2 : ℝ) ^ n = ((2 : ℝ) ^ w) ^ T * (2 : ℝ) ^ m_free := by
        rw [← pow_mul, ← pow_add, mul_comm w T, show T * w + m_free = n by omega]
      rw [hpow_n]
      dsimp [q]
      rw [← mul_assoc, ← mul_pow]
      congr 2
      rw [sub_mul, one_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
    have hpos_B : (0 : ℝ) < Fintype.card (Fin n → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    have hq_pos : (0 : ℝ) < q := by
      dsimp [q]; refine pow_pos ?_ T
      have h1 : (2⁻¹ : ℝ) ^ w ≤ (2⁻¹ : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      linarith
    rw [hcard_Ω]
    field_simp [hq_pos.ne', hpos_B.ne']
  -- Define centered independent summands `Z_a` on `∀ a : ι, α a`.
  set μ_tr : ℝ := (w : ℝ) / 2 - (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1))
  let Z : ∀ a : ι, α a → ℝ
    | Sum.inl _, u => (hammingWt u.1 : ℝ) - μ_tr
    | Sum.inr _, b => (if b = true then (1 : ℝ) else 0) - 1 / 2
  have hZ0 (a : ι) : 𝔼 x : α a, Z a x = 0 := by
    rcases a with j | r
    · change (𝔼 u : ↥U, ((hammingWt u.1 : ℝ) - μ_tr)) = 0
      rw [expect_sub_distrib, Fintype.expect_const, expect_hammingWt_erase_allTrue hw, sub_self]
    · change (𝔼 b : Bool, ((if b = true then (1 : ℝ) else 0) - 1 / 2)) = 0
      rw [expect_sub_distrib, Fintype.expect_const, expect_eq_sum_div_card, card_univ,
        Fintype.card_bool, Fintype.sum_bool]
      norm_num
  let S (ω : ∀ a : ι, α a) : ℝ := ∑ a : ι, Z a (ω a)
  have hS_mean : 𝔼 ω, S ω = 0 := by
    dsimp [S]
    rw [expect_sum_comm]
    refine sum_eq_zero fun a _ => ?_
    have h1 (ω : ∀ i : ι, α i) : Z a (ω a) = ∏ i : ι, if i = a then Z i (ω i) else 1 := by simp
    simp_rw [h1]
    rw [← Fintype.prod_expect (g := fun i x => if i = a then Z i x else 1)]
    exact prod_eq_zero (mem_univ a) (by simp [hZ0 a])
  have hS_var : 𝔼 ω, S ω ^ 2 = ∑ a : ι, 𝔼 x : α a, Z a x ^ 2 := expect_pi_sum_sq Z hZ0
  have hVar_ge : (n : ℝ) / 16 ≤ 𝔼 ω, S ω ^ 2 := by
    rw [hS_var, Fintype.sum_sum_type]
    have hL : 0 ≤ ∑ j : Fin T, 𝔼 u : α (Sum.inl j), Z (Sum.inl j) u ^ 2 :=
      sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
    have hR : ∑ r : Fin m_free, 𝔼 b : α (Sum.inr r), Z (Sum.inr r) b ^ 2 = (m_free : ℝ) / 4 := by
      have h1 (r : Fin m_free) : (𝔼 b : α (Sum.inr r), Z (Sum.inr r) b ^ 2) = 1 / 4 := by
        change (𝔼 b : Bool, ((if b = true then (1 : ℝ) else 0) - 1 / 2) ^ 2) = 1 / 4
        rw [expect_eq_sum_div_card, card_univ, Fintype.card_bool, Fintype.sum_bool]
        norm_num
      simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hm_free : (n : ℝ) / 4 ≤ (m_free : ℝ) := by
      have h2 : (n : ℝ) ≤ 4 * (m_free : ℝ) := by exact_mod_cast hfree
      linarith only [h2]
    calc (n : ℝ) / 16 ≤ 0 + (m_free : ℝ) / 4 := by linarith only [hm_free]
      _ ≤ (∑ j : Fin T, 𝔼 u : α (Sum.inl j), Z (Sum.inl j) u ^ 2) +
          (∑ r : Fin m_free, 𝔼 b : α (Sum.inr r), Z (Sum.inr r) b ^ 2) :=
          add_le_add hL hR.ge
  have hVar_pos : 0 < 𝔼 ω, S ω ^ 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    linarith
  have h4_le : 𝔼 ω, S ω ^ 4 ≤ 4 * (𝔼 ω, S ω ^ 2) ^ 2 := by
    refine (expect_pi_sum_pow_four_le Z hZ0).trans ?_
    rw [← hS_var]
    have hsum4 : ∑ a : ι, 𝔼 x : α a, Z a x ^ 4 ≤ (n : ℝ) ^ 2 / 256 := by
      rw [Fintype.sum_sum_type]
      have hL : ∑ j : Fin T, 𝔼 u : α (Sum.inl j), Z (Sum.inl j) u ^ 4 ≤
          (T : ℝ) * (w : ℝ) ^ 4 := by
        have hpt (j : Fin T) (u : ↥U) : Z (Sum.inl j) u ^ 4 ≤ (w : ℝ) ^ 4 := by
          dsimp [Z]
          have hwt0 : (0 : ℝ) ≤ hammingWt u.1 := Nat.cast_nonneg _
          have hwt_le : (hammingWt u.1 : ℝ) ≤ (w : ℝ) := by
            exact_mod_cast ((card_le_univ _).trans_eq (Fintype.card_fin w))
          have h2w : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
            exact_mod_cast (Nat.pow_le_pow_right two_pos hw : 2 ^ 1 ≤ 2 ^ w)
          have hμ0 : 0 ≤ μ_tr := by
            dsimp [μ_tr]
            have h1 : (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1)) ≤ (w : ℝ) / 2 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg w) two_pos (by linarith)
            linarith
          have hμw : μ_tr ≤ (w : ℝ) := by
            dsimp [μ_tr]
            have : 0 ≤ (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1)) :=
              div_nonneg (Nat.cast_nonneg w) (by linarith)
            linarith
          have habs : |(hammingWt u.1 : ℝ) - μ_tr| ≤ (w : ℝ) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hsq : ((hammingWt u.1 : ℝ) - μ_tr) ^ 2 ≤ (w : ℝ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          have h4' : (((hammingWt u.1 : ℝ) - μ_tr) ^ 2) ^ 2 ≤ ((w : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hsq 2
          linarith [show (((hammingWt u.1 : ℝ) - μ_tr) ^ 2) ^ 2 =
            ((hammingWt u.1 : ℝ) - μ_tr) ^ 4 by ring,
            show ((w : ℝ) ^ 2) ^ 2 = (w : ℝ) ^ 4 by ring]
        calc ∑ j : Fin T, 𝔼 u : α (Sum.inl j), Z (Sum.inl j) u ^ 4
            ≤ ∑ _j : Fin T, (w : ℝ) ^ 4 := sum_le_sum fun j _ =>
              expect_le univ_nonempty fun u _ => hpt j u
          _ = (T : ℝ) * (w : ℝ) ^ 4 := by simp
      have hR : ∑ r : Fin m_free, 𝔼 b : α (Sum.inr r), Z (Sum.inr r) b ^ 4 ≤ (n : ℝ) := by
        have h1 (r : Fin m_free) : (𝔼 b : α (Sum.inr r), Z (Sum.inr r) b ^ 4) = 1 / 16 := by
          change (𝔼 b : Bool, ((if b = true then (1 : ℝ) else 0) - 1 / 2) ^ 4) = 1 / 16
          rw [expect_eq_sum_div_card, card_univ, Fintype.card_bool, Fintype.sum_bool]
          norm_num
        simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm_le : (m_free : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (T * w)
        linarith
      exact (add_le_add hL hR).trans hTw4
    have hVsq : (n : ℝ) ^ 2 / 256 ≤ (𝔼 ω, S ω ^ 2) ^ 2 := by
      have : ((n : ℝ) / 16) ^ 2 ≤ (𝔼 ω, S ω ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hVar_ge 2
      linarith
    linarith
  have htail := prob_gt_sqrt_var_div_eight_ge S hS_mean hVar_pos h4_le
  -- Connect `S ω > √V / 8` to `n / 2 + ⌊√n / 200⌋ ≤ hammingWt (toBits ω)`.
  have himp (ω : ∀ a : ι, α a) (hgt : √(𝔼 x, S x ^ 2) / 8 < S ω) :
      n / 2 + Nat.floor (√(n : ℝ) / 200) ≤ hammingWt (toBits ω) := by
    have hS_eq : S ω = (hammingWt (toBits ω) : ℝ) -
        ((n : ℝ) / 2 - (T : ℝ) * (w : ℝ) / (2 * ((2 : ℝ) ^ w - 1))) := by
      dsimp [S]
      rw [Fintype.sum_sum_type, htoBits_wt]
      simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      dsimp [μ_tr]
      have hn_eq : (n : ℝ) = (T : ℝ) * (w : ℝ) + (m_free : ℝ) := by
        exact_mod_cast (show n = T * w + m_free by omega)
      rw [hn_eq]; ring
    have hsV_ge : √(n : ℝ) / 4 ≤ √(𝔼 x, S x ^ 2) := by
      calc √(n : ℝ) / 4 = √((n : ℝ) / 16) := by
            rw [Real.sqrt_div (Nat.cast_nonneg n), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ √(𝔼 x, S x ^ 2) := Real.sqrt_le_sqrt hVar_ge
    have hfl : (Nat.floor (√(n : ℝ) / 200) : ℝ) ≤ √(n : ℝ) / 200 := Nat.floor_le (by positivity)
    have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hreal : ((n / 2 + Nat.floor (√(n : ℝ) / 200) : ℕ) : ℝ) ≤ (hammingWt (toBits ω) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  rw [hcond_eq]
  have hmono : (1 / 64 : ℝ) ≤
      𝔼 ω : ∀ a : ι, α a, if n / 2 + Nat.floor (√(n : ℝ) / 200) ≤ hammingWt (toBits ω)
        then (1 : ℝ) else 0 := by
    refine htail.trans (expect_le_expect fun ω _ => ?_)
    by_cases h : √(𝔼 x, S x ^ 2) / 8 < S ω
    · rw [ite_eq_left h, ite_eq_left (himp ω h)]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have hq0 : 0 ≤ q := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) T
  calc q / 64 = q * (1 / 64) := by ring
    _ ≤ q * (𝔼 ω : ∀ a : ι, α a,
          if n / 2 + Nat.floor (√(n : ℝ) / 200) ≤ hammingWt (toBits ω) then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hmono hq0

/-! ### Binomial middle-slice lower bound (`Pr[hammingWt x ≤ n / 2 + ⌊√n / 200⌋] ≥ 1/2 + 1/1500`) -/

/-- Exact number of `n`-bit strings of Hamming weight `k` is `n.choose k`. -/
theorem card_hammingWt_eq (n k : ℕ) :
    #{x : Fin n → Bool | hammingWt x = k} = n.choose k := by
  have hbij : #{x : Fin n →
    Bool | hammingWt x = k} = #(powersetCard k (univ : Finset (Fin n))) := by
    refine Finset.card_bij (fun x _ => univ.filter fun i => x i = true) ?_ ?_ ?_
    · intro x hx; exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h
      funext i
      have hi : (x₁ i = true) ↔ (x₂ i = true) := by
        simpa [Finset.ext_iff] using congrArg (fun s => i ∈ s) h
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp only [hammingWt, decide_eq_true_eq]
        convert (mem_powersetCard.mp hS).2 using 2
        ext i; simp
      · ext i; simp
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

end Papers.arxiv_2504_01856
