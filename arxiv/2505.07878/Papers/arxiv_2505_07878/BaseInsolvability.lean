module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "The sufficient
   conditions for insolvability of some Diophantine equations of $n$-th degree",
   arXiv:2505.07878 (arXiv:2505.07878v1), https://arxiv.org/abs/2505.07878. Original paper
   copyright (c) 2025 Eteri Samsonadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2505_07878.Preliminaries

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insolvability Criteria for Base Power-Sum Equations

Formalization of Section 3 of Eteri Samsonadze, *The sufficient conditions for insolvability of
some Diophantine equations of $n$-th degree* (`arXiv:2505.07878v1`,
<https://arxiv.org/abs/2505.07878>), establishing gap-interval and modular obstructions to
nonnegative integer solutions of $\sum_{i=1}^m x_i^n = b$.

## Main declarations

* **Interval gap criterion**: `mul_pow_add_one_le_succ_pow_sub_one_of_lt`,
  `not_exists_powerSum_eq_of_mem_Icc_pow`, `not_exists_powerSum_eq_of_lt_two_pow`.
* **Modular `{0, 1}` criteria**: `not_exists_powerSum_eq_of_modEq_zero_or_one`,
  `not_exists_powerSum_totient_mul_eq_of_lt_mod`,
  `not_exists_powerSum_two_even_of_mod_four`,
  `exists_powerSum_two_two_iff`,
  `mod_four_ne_three_of_even_padicValNat`,
  `not_exists_powerSum_two_pow_mul_eq_of_lt_mod`.
* **Modular `{0, 1, -1}` criteria**: `not_exists_powerSum_eq_of_zmod_cases`,
  `not_exists_powerSum_totient_div_two_mul_eq`,
  `not_exists_powerSum_totient_div_two_dvd_eq`.
* **Concrete examples**: `not_exists_powerSum_12_32015`, `not_exists_powerSum_6_7028`,
  `not_exists_powerSum_3_9005`, `not_exists_powerSum_two_6_45399`,
  `not_exists_powerSum_127_15_23607`.

## Source correspondence

`main.tex` (`arXiv:2505.07878v1`), Section 3 (ll. 376–480):

* `\label{thm-3}`, `\eqref{eq-3-1}`: `mul_pow_add_one_le_succ_pow_sub_one_of_lt`,
  `not_exists_powerSum_eq_of_mem_Icc_pow`, `not_exists_powerSum_eq_of_lt_two_pow`.
* `\label{lem-3-1}`: `not_exists_powerSum_eq_of_modEq_zero_or_one`.
* `\label{thm-4}`, `\eqref{eq-3-2}`: `not_exists_powerSum_totient_mul_eq_of_lt_mod`.
* `\label{thm-5}`, `\eqref{eq-3-3}`, `\eqref{eq-3-4}` (ll. 418–432):
  `not_exists_powerSum_two_even_of_mod_four`, `exists_powerSum_two_two_iff`,
  `mod_four_ne_three_of_even_padicValNat`.
* `\label{thm-6}`: `not_exists_powerSum_two_pow_mul_eq_of_lt_mod`.
* `\label{lem-3-2}`: `not_exists_powerSum_eq_of_zmod_cases`.
* `\label{thm-7}`, `\eqref{eq-3-5}`: `not_exists_powerSum_totient_div_two_mul_eq`,
  `not_exists_powerSum_totient_div_two_dvd_eq`.
* Unnumbered example (ll. 466–480, items 1–5): `not_exists_powerSum_12_32015`,
  `not_exists_powerSum_6_7028`, `not_exists_powerSum_3_9005`,
  `not_exists_powerSum_two_6_45399`, `not_exists_powerSum_127_15_23607`.
-/

public section

namespace Papers.arxiv_2505_07878

section IntervalObstructions

/-- For `1 ≤ l`, the rational inequality `(m : ℚ) < (1 + 1 / (l : ℚ)) ^ n - 1` guarantees that
the interval `[m * l ^ n + 1, (l + 1) ^ n - 1]` is nonempty. -/
theorem mul_pow_add_one_le_succ_pow_sub_one_of_lt {m n l : ℕ}
    (hl : 1 ≤ l) (hm : (m : ℚ) < (1 + 1 / (l : ℚ)) ^ n - 1) :
    m * l ^ n + 1 ≤ (l + 1) ^ n - 1 := by
  have hlq : (0 : ℚ) < l := by positivity
  have hdiv : (1 + 1 / (l : ℚ)) = ((l + 1 : ℕ) : ℚ) / (l : ℚ) := by
    push_cast
    rw [add_div, div_self hlq.ne']
  have hlt1 : (m : ℚ) + 1 < ((l + 1 : ℕ) : ℚ) ^ n / (l : ℚ) ^ n := by
    rw [hdiv, div_pow] at hm
    exact add_lt_of_lt_sub_right hm
  have hlnq : (0 : ℚ) < (l : ℚ) ^ n := by positivity
  have hlt2 : ((m + 1 : ℕ) : ℚ) * (l : ℚ) ^ n < ((l + 1 : ℕ) : ℚ) ^ n := by
    have hmul := (lt_div_iff₀ hlnq).mp hlt1
    push_cast at hmul ⊢
    exact hmul
  have hnat : (m + 1) * l ^ n < (l + 1) ^ n := by exact_mod_cast hlt2
  have hlpow : 1 ≤ l ^ n := Nat.one_le_pow n l hl
  have hmul_le : m * l ^ n + 1 ≤ (m + 1) * l ^ n := by
    rw [add_mul, one_mul]
    omega
  omega

/-- If `m * l ^ n + 1 ≤ b` and `b ≤ (l + 1) ^ n - 1`, then `∑ i : Fin m, x i ^ n = b` has no
solution in nonnegative integers. -/
theorem not_exists_powerSum_eq_of_mem_Icc_pow {m n l b : ℕ}
    (hlo : m * l ^ n + 1 ≤ b) (hhi : b ≤ (l + 1) ^ n - 1) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b := by
  rintro ⟨x, hx⟩
  by_cases hall : ∀ i : Fin m, x i ≤ l
  · have hsum_le : powerSum m n x ≤ m * l ^ n := by
      rw [powerSum_def]
      calc
        ∑ i : Fin m, x i ^ n ≤ ∑ _i : Fin m, l ^ n :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hall i) n
        _ = m * l ^ n := by simp
    omega
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hpow_ge : (l + 1) ^ n ≤ x i₀ ^ n := Nat.pow_le_pow_left hi₀ n
    have hle_sum : x i₀ ^ n ≤ powerSum m n x := by
      rw [powerSum_def]
      exact Finset.single_le_sum (f := fun j ↦ x j ^ n) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀)
    have hsucc_pos : 1 ≤ (l + 1) ^ n := Nat.one_le_pow n (l + 1) (by omega)
    omega

/-- If `m + 1 ≤ b` and `b ≤ 2 ^ n - 1`, then `∑ i : Fin m, x i ^ n = b` has no solution in
nonnegative integers. -/
theorem not_exists_powerSum_eq_of_lt_two_pow {m n b : ℕ}
    (hlo : m + 1 ≤ b) (hhi : b ≤ 2 ^ n - 1) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b := by
  simpa using not_exists_powerSum_eq_of_mem_Icc_pow (m := m) (n := n) (l := 1) (b := b)
    (by simpa using hlo) (by simpa using hhi)

end IntervalObstructions

section ModularZeroOneObstructions

private theorem modEq_finset_sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- If `x ^ n ≡ 0` or `1 [MOD c]` for every `x : ℕ`, `m < c - 1`, and `m < b % c`, then
`∑ i : Fin m, x i ^ n = b` has no nonnegative integer solution. -/
theorem not_exists_powerSum_eq_of_modEq_zero_or_one {m n b c : ℕ}
    (hcong : ∀ x : ℕ, x ^ n ≡ 0 [MOD c] ∨ x ^ n ≡ 1 [MOD c])
    (hm : m < c - 1) (hr : m < b % c) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b := by
  rintro ⟨x, hx⟩
  have hsum_mod : powerSum m n x ≡ ∑ i : Fin m, (if x i ^ n ≡ 0 [MOD c] then 0 else 1) [MOD c] := by
    rw [powerSum_def]
    refine modEq_finset_sum Finset.univ fun i _ ↦ ?_
    split_ifs with h0
    · exact h0
    · exact (hcong (x i)).resolve_left h0
  set r : ℕ := ∑ i : Fin m, (if x i ^ n ≡ 0 [MOD c] then 0 else 1)
  have hr_le : r ≤ m := by
    calc
      r ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      _ = m := by simp
  have hr_lt_c : r < c := by omega
  have hmod_eq : b % c = r := by
    calc
      b % c = powerSum m n x % c := by rw [hx]
      _ = r % c := hsum_mod
      _ = r := Nat.mod_eq_of_lt hr_lt_c
  omega

/-- For prime `p`, `1 ≤ k`, `1 ≤ l`, `m < p ^ k - 1`, and `m < b % p ^ k`, the equation
`∑ i : Fin m, x i ^ ((p ^ k).totient * l) = b` has no nonnegative integer solution. -/
theorem not_exists_powerSum_totient_mul_eq_of_lt_mod {m p k l b : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : m < p ^ k - 1) (hr : m < b % p ^ k) :
    ¬ ∃ x : Fin m → ℕ, powerSum m ((p ^ k).totient * l) x = b := by
  refine not_exists_powerSum_eq_of_modEq_zero_or_one (fun x ↦ ?_) hm hr
  by_cases hx : p ∣ x
  · left
    have h0 := (modEq_pow_totient_zero_of_dvd hp hk hx).pow l
    simpa [pow_mul, zero_pow (by omega : l ≠ 0)] using h0
  · right
    have h1 := (modEq_pow_totient_one_of_not_dvd hp hk hx).pow l
    simpa [pow_mul, one_pow] using h1

/-- For `1 ≤ n` and `b % 4 = 3`, the equation `x₀ ^ (2 * n) + x₁ ^ (2 * n) = b` has no
nonnegative integer solution. -/
theorem not_exists_powerSum_two_even_of_mod_four {n b : ℕ} (hn : 1 ≤ n) (hb : b % 4 = 3) :
    ¬ ∃ x : Fin 2 → ℕ, powerSum 2 (2 * n) x = b := by
  have htot : (2 ^ 2).totient = 2 := by decide
  rw [← htot]
  exact not_exists_powerSum_totient_mul_eq_of_lt_mod (m := 2) (p := 2) (k := 2) (l := n) (b := b)
    Nat.prime_two (by decide) hn (by decide) (by omega)

/-- Solvability criterion for `x₀ ^ 2 + x₁ ^ 2 = b`: `powerSum 2 2 x = b` has a nonnegative
integer solution if and only if every prime factor `q ≡ 3 [MOD 4]` of `b` has even `q`-adic
valuation `padicValNat q b`. -/
theorem exists_powerSum_two_two_iff {b : ℕ} :
    (∃ x : Fin 2 → ℕ, powerSum 2 2 x = b) ↔
      ∀ q ∈ b.primeFactors, q % 4 = 3 → Even (padicValNat q b) := by
  rw [← Nat.eq_sq_add_sq_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x 0, x 1, by rw [← hx, powerSum_two]⟩,
    fun ⟨x₀, x₁, hb⟩ ↦ ⟨![x₀, x₁], by simp [powerSum_two, hb]⟩⟩

/-- If every prime `q ≡ 3 [MOD 4]` dividing `b` has even `q`-adic valuation `padicValNat q b`,
then `b % 4 ≠ 3`. -/
theorem mod_four_ne_three_of_even_padicValNat {b : ℕ}
    (h : ∀ q ∈ b.primeFactors, q % 4 = 3 → Even (padicValNat q b)) :
    b % 4 ≠ 3 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · decide
  have hprod : ∏ q ∈ b.primeFactors, q ^ b.factorization q = b :=
    (Nat.prod_primeFactors_pow_factorization hb0).symm
  by_cases h2 : 2 ∈ b.primeFactors
  · have h2dvd : 2 ∣ b := Nat.dvd_of_mem_primeFactors h2
    obtain ⟨t, rfl⟩ := h2dvd
    omega
  · have hodd_prod : ∀ q ∈ b.primeFactors, (q ^ b.factorization q) % 4 = 1 := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq2 : q ≠ 2 := fun hq_eq ↦ h2 (hq_eq ▸ hq)
      have hqodd : q % 4 = 1 ∨ q % 4 = 3 := by
        have := hqp.eq_two_or_odd
        omega
      rcases hqodd with hq1 | hq3
      · have hmod : q ^ b.factorization q % 4 = (q % 4) ^ b.factorization q % 4 := by
          simp [Nat.pow_mod]
        rw [hmod, hq1, one_pow]
        decide
      · have heven_val : Even (padicValNat q b) := h q hq hq3
        have heven_fac : Even (b.factorization q) := by
          rw [Nat.factorization_def b hqp, ← Nat.padicValNat_def]
          exact heven_val
        obtain ⟨r, hr⟩ := heven_fac
        have hsq : q ^ 2 % 4 = 1 := by
          have hmod : q ^ 2 % 4 = (q % 4) ^ 2 % 4 := by simp [Nat.pow_mod]
          rw [hmod, hq3]
          decide
        have hpow : q ^ (r + r) = (q ^ 2) ^ r := by
          rw [← two_mul, pow_mul]
        rw [hr, hpow]
        have hmod : (q ^ 2) ^ r % 4 = ((q ^ 2) % 4) ^ r % 4 := by simp [Nat.pow_mod]
        rw [hmod, hsq, one_pow]
        decide
    have hprod_mod : (∏ q ∈ b.primeFactors, q ^ b.factorization q) % 4 = 1 := by
      refine Finset.prod_induction (fun q ↦ q ^ b.factorization q) (fun x ↦ x % 4 = 1)
        (fun x y hx hy ↦ by rw [Nat.mul_mod, hx, hy]) rfl hodd_prod
    rw [hprod] at hprod_mod
    omega

/-- For `2 ≤ k`, `1 ≤ l`, `m < 2 ^ (k + 2) - 1`, and `m < b % 2 ^ (k + 2)`, the equation
`∑ i : Fin m, x i ^ (2 ^ k * l) = b` has no nonnegative integer solution. -/
theorem not_exists_powerSum_two_pow_mul_eq_of_lt_mod {m k l b : ℕ}
    (hk : 2 ≤ k) (hl : 1 ≤ l) (hm : m < 2 ^ (k + 2) - 1) (hr : m < b % 2 ^ (k + 2)) :
    ¬ ∃ x : Fin m → ℕ, powerSum m (2 ^ k * l) x = b := by
  refine not_exists_powerSum_eq_of_modEq_zero_or_one (fun x ↦ ?_) hm hr
  by_cases hx : 2 ∣ x
  · left
    have h0 := (two_pow_modEq_zero_of_dvd hk hx).pow l
    simpa [pow_mul, zero_pow (by omega : l ≠ 0)] using h0
  · right
    have h1 := (two_pow_modEq_one_of_not_dvd (by omega : 1 ≤ k) hx).pow l
    simpa [pow_mul, one_pow] using h1

end ModularZeroOneObstructions

section ModularSignedObstructions

/-- If `(x : ZMod c) ^ n ∈ {0, 1, -1}` for all `x : ℕ`, `m + 1 ≤ b % c`, and
`b % c ≤ c - m - 1`, then `∑ i : Fin m, x i ^ n = b` has no nonnegative integer solution. -/
theorem not_exists_powerSum_eq_of_zmod_cases {m n b c : ℕ}
    (hcong : ∀ x : ℕ, (x : ZMod c) ^ n = 0 ∨ (x : ZMod c) ^ n = 1 ∨ (x : ZMod c) ^ n = -1)
    (hr_lo : m + 1 ≤ b % c) (hr_hi : b % c ≤ c - m - 1) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b := by
  rintro ⟨x, hx⟩
  let d : Fin m → ℤ := fun i ↦
    if (x i : ZMod c) ^ n = 0 then 0 else if (x i : ZMod c) ^ n = 1 then 1 else -1
  have hd_cast : ∀ i : Fin m, ((d i : ℤ) : ZMod c) = (x i : ZMod c) ^ n := by
    intro i
    dsimp only [d]
    split_ifs with h0 h1
    · simp [h0]
    · simp [h1]
    · simp [((hcong (x i)).resolve_left h0).resolve_left h1]
  have hd_bound : ∀ i : Fin m, -1 ≤ d i ∧ d i ≤ 1 := by
    intro i
    dsimp only [d]
    split_ifs <;> omega
  let S : ℤ := ∑ i : Fin m, d i
  have hS_lo : -(m : ℤ) ≤ S := by
    calc
      -(m : ℤ) = ∑ _i : Fin m, (-1 : ℤ) := by simp
      _ ≤ ∑ i : Fin m, d i := Finset.sum_le_sum fun i _ ↦ (hd_bound i).1
  have hS_hi : S ≤ (m : ℤ) := by
    calc
      ∑ i : Fin m, d i ≤ ∑ _i : Fin m, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ (hd_bound i).2
      _ = (m : ℤ) := by simp
  have hS_zmod : (S : ZMod c) = (b : ZMod c) := by
    rw [← hx, powerSum_def]
    push_cast [S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hd_cast i
  have hzero_zmod : (((b : ℤ) - S : ℤ) : ZMod c) = 0 := by
    push_cast
    rw [hS_zmod, sub_self]
  have hdvd : (c : ℤ) ∣ (b : ℤ) - S := (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp hzero_zmod
  have hbmod_eq : ((b : ℤ) - ((b % c : ℕ) : ℤ)) = (c : ℤ) * ((b / c : ℕ) : ℤ) := by
    have hdiv := Nat.div_add_mod b c
    omega
  have hdvd_rem : (c : ℤ) ∣ ((b % c : ℕ) : ℤ) - S := by
    have hrew : ((b % c : ℕ) : ℤ) - S = ((b : ℤ) - S) - (c : ℤ) * ((b / c : ℕ) : ℤ) := by
      omega
    rw [hrew]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := hdvd_rem
  have hdiff_pos : 0 < ((b % c : ℕ) : ℤ) - S := by omega
  have hdiff_lt : ((b % c : ℕ) : ℤ) - S < (c : ℤ) := by omega
  have hk_pos : 0 < k := by
    by_contra hk_le
    have hle : (c : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have hk_ge : 1 ≤ k := by omega
  have hck : (c : ℤ) ≤ (c : ℤ) * k := le_mul_of_one_le_right (by omega) hk_ge
  omega

/-- For a prime `p ≥ 3`, `1 ≤ k`, `1 ≤ l`, and `m + 1 ≤ b % p ^ k ≤ p ^ k - m - 1`, the equation
`∑ i : Fin m, x i ^ ((p ^ k).totient / 2 * l) = b` has no nonnegative integer solution. -/
theorem not_exists_powerSum_totient_div_two_dvd_eq {m p k l b : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hr_lo : m + 1 ≤ b % p ^ k) (hr_hi : b % p ^ k ≤ p ^ k - m - 1) :
    ¬ ∃ x : Fin m → ℕ, powerSum m ((p ^ k).totient / 2 * l) x = b := by
  refine not_exists_powerSum_eq_of_zmod_cases (fun x ↦ ?_) hr_lo hr_hi
  rw [pow_mul]
  by_cases hx : p ∣ x
  · left
    rw [zmod_pow_totient_div_two_of_dvd hp hp3 hk hx, zero_pow (by omega : l ≠ 0)]
  · rcases zmod_pow_totient_div_two_of_not_dvd hp hp3 hk hx with h1 | hm1
    · right; left
      rw [h1, one_pow]
    · rw [hm1]
      rcases Nat.even_or_odd l with heven | hodd
      · right; left
        exact heven.neg_one_pow
      · right; right
        exact hodd.neg_one_pow

/-- For a prime `p ≥ 3`, `1 ≤ k`, odd `l`, and `m + 1 ≤ b % p ^ k ≤ p ^ k - m - 1`, the equation
`∑ i : Fin m, x i ^ ((p ^ k).totient * l / 2) = b` has no nonnegative integer solution. -/
theorem not_exists_powerSum_totient_div_two_mul_eq {m p k l b : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) (hl : Odd l)
    (hr_lo : m + 1 ≤ b % p ^ k) (hr_hi : b % p ^ k ≤ p ^ k - m - 1) :
    ¬ ∃ x : Fin m → ℕ, powerSum m ((p ^ k).totient * l / 2) x = b := by
  have hpk : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega : k ≠ 0) p)
  have heven : Even (p ^ k).totient := even_totient_prime_pow hp hpk hk
  have heq : (p ^ k).totient * l / 2 = (p ^ k).totient / 2 * l :=
    (Nat.div_mul_right_comm heven.two_dvd l).symm
  rw [heq]
  exact not_exists_powerSum_totient_div_two_dvd_eq hp hp3 hk hl.pos hr_lo hr_hi

end ModularSignedObstructions

section ConcreteExamples

/-- For `m ≤ 14`, `∑ i : Fin m, x i ^ 12 = 32015` has no nonnegative integer solution. -/
theorem not_exists_powerSum_12_32015 {m : ℕ} (hm : m ≤ 14) :
    ¬ ∃ x : Fin m → ℕ, powerSum m 12 x = 32015 := by
  have hpow : 2 ^ (2 + 2) = 16 := by decide
  have hrem : 32015 % 2 ^ (2 + 2) = 15 := by decide
  simpa using not_exists_powerSum_two_pow_mul_eq_of_lt_mod (m := m) (k := 2) (l := 3) (b := 32015)
    (le_refl 2) (by decide) (by omega) (by omega)

/-- For `m ≤ 7`, `∑ i : Fin m, x i ^ 6 = 7028` has no nonnegative integer solution. -/
theorem not_exists_powerSum_6_7028 {m : ℕ} (hm : m ≤ 7) :
    ¬ ∃ x : Fin m → ℕ, powerSum m 6 x = 7028 := by
  have htot : (3 ^ 2).totient * 1 = 6 := by decide
  have hpow : 3 ^ 2 = 9 := by decide
  have hrem : 7028 % 3 ^ 2 = 8 := by decide
  rw [← htot]
  exact not_exists_powerSum_totient_mul_eq_of_lt_mod (m := m) (p := 3) (k := 2) (l := 1) (b := 7028)
    Nat.prime_three (by decide) (le_refl 1) (by omega) (by omega)

/-- For `m ≤ 3`, `∑ i : Fin m, x i ^ 3 = 9005` has no nonnegative integer solution. -/
theorem not_exists_powerSum_3_9005 {m : ℕ} (hm : m ≤ 3) :
    ¬ ∃ x : Fin m → ℕ, powerSum m 3 x = 9005 := by
  have htot : (3 ^ 2).totient * 1 / 2 = 3 := by decide
  have hpow : 3 ^ 2 = 9 := by decide
  have hrem : 9005 % 3 ^ 2 = 5 := by decide
  rw [← htot]
  exact not_exists_powerSum_totient_div_two_mul_eq (m := m) (p := 3) (k := 2) (l := 1) (b := 9005)
    Nat.prime_three (le_refl 3) (by decide) odd_one (by omega) (by omega)

/-- The equation `x₀ ^ 6 + x₁ ^ 6 = 45399` has no nonnegative integer solution. -/
theorem not_exists_powerSum_two_6_45399 :
    ¬ ∃ x : Fin 2 → ℕ, powerSum 2 6 x = 45399 := by
  simpa using not_exists_powerSum_two_even_of_mod_four (n := 3) (b := 45399) (by decide) (by decide)

/-- The equation `∑ i : Fin 127, x i ^ 15 = 23607` has no nonnegative integer solution. -/
theorem not_exists_powerSum_127_15_23607 :
    ¬ ∃ x : Fin 127 → ℕ, powerSum 127 15 x = 23607 :=
  not_exists_powerSum_eq_of_lt_two_pow (m := 127) (n := 15) (b := 23607)
    (by decide) (by decide)

end ConcreteExamples

end Papers.arxiv_2505_07878
