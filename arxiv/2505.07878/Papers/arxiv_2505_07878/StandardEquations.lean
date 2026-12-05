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

public import Papers.arxiv_2505_07878.Preliminaries

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_07878.BaseInsolvability
import Papers.arxiv_2505_07878.InvarianceExamples
import Papers.arxiv_2505_07878.SolutionInvariance

/-!
# Insolvability Criteria for Standard and Exponential Power-Sum Equations

Formalization of Section 4 of Eteri Samsonadze, *The sufficient conditions for insolvability of
some Diophantine equations of $n$-th degree* (`arXiv:2505.07878v1`,
<https://arxiv.org/abs/2505.07878>), covering standard power-sum equations, nonnegative and
strictly positive solution criteria, elementary proof of `x₁ⁿ + x₂ⁿ ≠ (pˢ)ⁿ` for `n ≥ 3`,
twisting by `φ`-divisors, and all numerical families and examples of Section 4.

## Main declarations

* **Standard equations and nonnegative insolvability**:
  `IsStandardPowerSum`, `isStandardPowerSum_def`, `isStandardPowerSum_iff`,
  `isStandardPowerSum_prod_pow`, `isStandardPowerSum_of_totient_dvd`,
  `isStandardPowerSum_two_even`, `isStandardPowerSum_two_6_6`,
  `not_isStandardPowerSum_three_6_5`, `not_isStandardPowerSum_four_6_2`,
  `powerSumSolCount_eq_of_isStandardPowerSum`,
  `exists_powerSum_mul_pow_iff_of_isStandardPowerSum`,
  `not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum`,
  `not_exists_powerSum_mul_pow_of_mem_Icc_two_pow`,
  `not_exists_powerSum_mul_pow_of_totient_dvd`,
  `not_exists_powerSum_mul_pow_of_two_pow_dvd`,
  `not_exists_powerSum_mul_pow_of_totient_div_two_dvd`.
* **Section 4 Example 4**:
  `isStandardPowerSum_two_even_two_three`,
  `not_exists_powerSum_two_even_mul_two_three_of_mod_four`,
  `not_exists_powerSum_two_even_mul_two_three_of_mem_Icc`,
  `isStandardPowerSum_12_three_five_seven`, `not_exists_powerSum_12_mul_three_five_seven`,
  `isStandardPowerSum_30_two_seven_eleven`, `not_exists_powerSum_30_mul_two_seven_eleven`.
* **Positive solution criteria and prime-power Fermat results**:
  `exists_mul_eq_of_powerSumSolCount_eq`, `powerSumPosSolCount_eq_of_solCount_eq`,
  `powerSumPosSolCount_eq_of_isStandardPowerSum`,
  `exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum`,
  `not_exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum`,
  `not_exists_pos_powerSum_of_lt`, `not_exists_pos_powerSum_mul_pow_of_lt`,
  `not_exists_pos_powerSum_pow_of_isStandardPowerSum`,
  `not_exists_pos_powerSum_two_even_pow_two_three`,
  `not_exists_pos_powerSum_two_prime_pow`,
  `not_exists_pos_powerSum_two_even_mul_prime_pow`,
  `not_exists_pos_powerSum_two_even_two_three_prime`.
* **Final Section 4 Examples**:
  `not_exists_pos_powerSum_two_pow_mul`, `not_exists_pos_powerSum_two_mul_three_pow_mul`,
  `not_exists_pos_powerSum_four_mul_five_pow_mul`,
  `not_exists_pos_powerSum_two_even_two_three_lt`,
  `not_exists_pos_powerSum_four_mul_two_five`, `not_exists_pos_powerSum_120_mul_primes`,
  `not_exists_pos_powerSum_36_mul_primes`, `not_exists_pos_powerSum_two_30_mul_primes`.

## Source correspondence

`main.tex` (`arXiv:2505.07878v1`), Section 4 (ll. 482–645):

* `\label{defn-2}` and two-variable remark (ll. 490–496): `IsStandardPowerSum`,
  `isStandardPowerSum_prod_pow`, `isStandardPowerSum_of_totient_dvd`,
  `isStandardPowerSum_two_even`.
* `\label{prop-3}`: `powerSumSolCount_eq_of_isStandardPowerSum`.
* `\label{thm-8}`: `exists_powerSum_mul_pow_iff_of_isStandardPowerSum`,
  `not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum`.
* `\label{thm-9}` (parts 1–4): `not_exists_powerSum_mul_pow_of_mem_Icc_two_pow`,
  `not_exists_powerSum_mul_pow_of_totient_dvd`,
  `not_exists_powerSum_mul_pow_of_two_pow_dvd`,
  `not_exists_powerSum_mul_pow_of_totient_div_two_dvd`.
* `\label{ex-4}` (`\eqref{eq-4-2}`, items 1–3): `isStandardPowerSum_two_even_two_three`,
  `not_exists_powerSum_two_even_mul_two_three_of_mod_four`,
  `not_exists_powerSum_two_even_mul_two_three_of_mem_Icc`,
  `isStandardPowerSum_12_three_five_seven`, `not_exists_powerSum_12_mul_three_five_seven`,
  `isStandardPowerSum_30_two_seven_eleven`, `not_exists_powerSum_30_mul_two_seven_eleven`.
* `\eqref{eq-4-3}`–`\eqref{eq-4-5}` and `\label{prop-4}` (ll. 546–563):
  `exists_mul_eq_of_powerSumSolCount_eq`, `powerSumPosSolCount_eq_of_solCount_eq`.
* `\label{thm-10}`: `powerSumPosSolCount_eq_of_isStandardPowerSum`,
  `exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum`,
  `not_exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum`.
* `\label{thm-11}`, `\eqref{eq-4-6}`: `not_exists_pos_powerSum_mul_pow_of_lt`,
  `not_exists_pos_powerSum_pow_of_isStandardPowerSum`.
* `\eqref{eq-4-8}` (ll. 586–590): `not_exists_pos_powerSum_two_even_pow_two_three`.
* `\label{thm-12}`, `\eqref{eq-4-9}`: `not_exists_pos_powerSum_two_prime_pow`.
* `\label{thm-13}`, `\eqref{eq-4-10}`, `\eqref{eq-4-11}`:
  `not_exists_pos_powerSum_two_even_mul_prime_pow`,
  `not_exists_pos_powerSum_two_even_two_three_prime`.
* Final unnumbered example (ll. 625–645, items 1–8): `not_exists_pos_powerSum_two_pow_mul`
  through `not_exists_pos_powerSum_two_30_mul_primes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_07878

section StandardPowerSum

/-- The equation `∑ i : Fin m, x i ^ n = b * c ^ n` is standard if `2 ≤ m`, `0 < n`, `Even n`,
`0 < c`, and every prime factor `q` of `c` is a `φ`-divisor of `n` satisfying
`m ≤ q ^ phiDivisorDeg n q - 1`. -/
def IsStandardPowerSum (m n c : ℕ) : Prop :=
  2 ≤ m ∧ 0 < n ∧ Even n ∧ 0 < c ∧
    ∀ q : ℕ, q.Prime → q ∣ c → IsPhiDivisor n q ∧ m ≤ q ^ phiDivisorDeg n q - 1

/-- Definitional unfolding of `IsStandardPowerSum`. -/
theorem isStandardPowerSum_def (m n c : ℕ) :
    IsStandardPowerSum m n c =
      (2 ≤ m ∧ 0 < n ∧ Even n ∧ 0 < c ∧
        ∀ q : ℕ, q.Prime → q ∣ c → IsPhiDivisor n q ∧ m ≤ q ^ phiDivisorDeg n q - 1) := by
  rfl

/-- Characterization of `IsStandardPowerSum`. -/
@[simp, grind =]
theorem isStandardPowerSum_iff {m n c : ℕ} :
    IsStandardPowerSum m n c ↔
      2 ≤ m ∧ 0 < n ∧ Even n ∧ 0 < c ∧
        ∀ q : ℕ, q.Prime → q ∣ c → IsPhiDivisor n q ∧ m ≤ q ^ phiDivisorDeg n q - 1 := by
  rfl

/-- A product `∏ i : Fin l, p i ^ e i` of powers of `φ`-divisors of `n` satisfying
`m ≤ p i ^ phiDivisorDeg n (p i) - 1` defines a standard equation whenever `2 ≤ m` and `n` is a
positive even natural number. -/
theorem isStandardPowerSum_prod_pow {m n l : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (heven : Even n)
    (p e : Fin l → ℕ) (hphi : ∀ i : Fin l, IsPhiDivisor n (p i))
    (hbound : ∀ i : Fin l, m ≤ p i ^ phiDivisorDeg n (p i) - 1) :
    IsStandardPowerSum m n (∏ i : Fin l, p i ^ e i) := by
  refine ⟨hm, hn, heven, Finset.prod_pos fun i _ ↦ pow_pos (hphi i).prime.pos _, fun q hq hdvd ↦ ?_⟩
  have hex : ∀ S : Finset (Fin l), q ∣ ∏ i ∈ S, p i ^ e i → ∃ i ∈ S, q ∣ p i ^ e i := by
    classical
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty] at hS
      exact absurd hS hq.not_dvd_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hS
      rcases hq.dvd_mul.mp hS with hqa | hqs
      · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
      · obtain ⟨i, hi, hqi⟩ := ih hqs
        exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
  obtain ⟨i, _, hq_pow⟩ := hex Finset.univ hdvd
  have hq_pi : q = p i :=
    (Nat.prime_dvd_prime_iff_eq hq (hphi i).prime).mp (hq.dvd_of_dvd_pow hq_pow)
  subst hq_pi
  exact ⟨hphi i, hbound i⟩

/-- Construct `IsStandardPowerSum` directly from explicit exponents `k i` satisfying
`φ(p i ^ k i) ∣ n` and `m ≤ p i ^ k i - 1`. -/
theorem isStandardPowerSum_of_totient_dvd {m n l : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (heven : Even n)
    (p k e : Fin l → ℕ) (hp : ∀ i, (p i).Prime) (hk : ∀ i, 1 ≤ k i)
    (hpk : ∀ i, 3 ≤ p i ^ k i) (hdvd : ∀ i, (p i ^ k i).totient ∣ n)
    (hbound : ∀ i, m ≤ p i ^ k i - 1) :
    IsStandardPowerSum m n (∏ i : Fin l, p i ^ e i) := by
  refine isStandardPowerSum_prod_pow hm hn heven p e
    (fun i ↦ (isPhiDivisor_iff_exists hn).mpr ⟨hp i, k i, hk i, hpk i, hdvd i⟩)
    (fun i ↦ ?_)
  have hpi : IsPhiDivisor n (p i) :=
    (isPhiDivisor_iff_exists hn).mpr ⟨hp i, k i, hk i, hpk i, hdvd i⟩
  have hdeg := (phiDivisorDeg_spec hpi).2.2.2 (k i) (hk i) (hpk i) (hdvd i)
  have hpow : p i ^ k i ≤ p i ^ phiDivisorDeg n (p i) := Nat.pow_le_pow_right (hp i).pos hdeg
  have hbi := hbound i
  omega

private theorem isStandardPowerSum_of_le_bound {m mHi n l : ℕ} (hm : 2 ≤ m) (hmHi : m ≤ mHi)
    (hn : 0 < n) (heven : Even n) (p k e : Fin l → ℕ)
    (htab : ∀ i : Fin l, (p i).Prime ∧ 1 ≤ k i ∧ 3 ≤ p i ^ k i ∧
      (p i ^ k i).totient ∣ n ∧ mHi ≤ p i ^ k i - 1) :
    IsStandardPowerSum m n (∏ i : Fin l, p i ^ e i) :=
  isStandardPowerSum_of_totient_dvd hm hn heven p k e
    (fun i ↦ (htab i).1) (fun i ↦ (htab i).2.1) (fun i ↦ (htab i).2.2.1)
    (fun i ↦ (htab i).2.2.2.1) (fun i ↦ le_trans hmHi (htab i).2.2.2.2)

/-- For `1 ≤ n` and any family `p : Fin l → ℕ` of `φ`-divisors of `2 * n`, the product
`∏ i : Fin l, p i ^ e i` satisfies `IsStandardPowerSum 2 (2 * n)`. -/
theorem isStandardPowerSum_two_even {n l : ℕ} (hn : 1 ≤ n) (p e : Fin l → ℕ)
    (hphi : ∀ i : Fin l, IsPhiDivisor (2 * n) (p i)) :
    IsStandardPowerSum 2 (2 * n) (∏ i : Fin l, p i ^ e i) := by
  refine isStandardPowerSum_prod_pow (le_refl 2) (by omega) ⟨n, by ring⟩ p e hphi fun i ↦ ?_
  have hpk := (phiDivisorDeg_spec (hphi i)).2.1
  omega

/-- Positive witness for `IsStandardPowerSum`: `x₁⁶ + x₂⁶ = b · 6⁶` is standard. -/
theorem isStandardPowerSum_two_6_6 : IsStandardPowerSum 2 6 6 := by
  have h6 : (6 : ℕ) = ∏ i : Fin 2, (![2, 3] i) ^ (![1, 1] i) := by
    norm_num [Fin.prod_univ_two]
  rw [h6]
  refine isStandardPowerSum_two_even (n := 3) (by decide) ![2, 3] ![1, 1] fun i ↦ ?_
  fin_cases i
  · exact isPhiDivisor_two_of_even (by decide) (by decide)
  · exact isPhiDivisor_three_of_even (by decide) (by decide)

/-- Negative witness for `IsStandardPowerSum`: `5` is not a `φ`-divisor of `6`, so
`x₁⁶ + x₂⁶ + x₃⁶ = b · 5⁶` is not standard. -/
theorem not_isStandardPowerSum_three_6_5 : ¬ IsStandardPowerSum 3 6 5 := by
  rintro ⟨_, _, _, _, hfac⟩
  have hphi5 : IsPhiDivisor 6 5 := (hfac 5 (by decide) (dvd_refl 5)).1
  obtain ⟨_, k, hk, _, hdvd⟩ := (isPhiDivisor_iff_exists (by decide)).mp hphi5
  rcases Nat.exists_eq_add_of_le' hk with ⟨r, rfl⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_five r] at hdvd
  have h4 : 4 ∣ 6 := (dvd_mul_left 4 (5 ^ r)).trans hdvd
  norm_num at h4

/-- Negative witness for `IsStandardPowerSum`: `phiDivisorDeg 6 2 = 2` gives `2² - 1 = 3 < 4`,
so `∑_{i=1}^4 x_i⁶ = b · 2⁶` is not standard. -/
theorem not_isStandardPowerSum_four_6_2 : ¬ IsStandardPowerSum 4 6 2 := by
  rintro ⟨_, _, _, _, hfac⟩
  have hle := (hfac 2 Nat.prime_two (dvd_refl 2)).2
  rw [phiDivisorDeg_6_two] at hle
  norm_num at hle

/-- If `IsStandardPowerSum m n c`, then
`powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b` for all `b`. -/
theorem powerSumSolCount_eq_of_isStandardPowerSum {m n c : ℕ}
    (h : IsStandardPowerSum m n c) (b : ℕ) :
    powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b := by
  rw [isStandardPowerSum_iff] at h
  exact powerSumSolCount_mul_factor_phiDivisor_eq h.2.2.2.1 h.2.2.2.2

/-- Under `IsStandardPowerSum m n c`, `powerSum m n x = b * c ^ n` has a nonnegative integer
solution if and only if `powerSum m n x = b` does. -/
theorem exists_powerSum_mul_pow_iff_of_isStandardPowerSum {m n c : ℕ}
    (h : IsStandardPowerSum m n c) (b : ℕ) :
    (∃ x : Fin m → ℕ, powerSum m n x = b * c ^ n) ↔
      (∃ x : Fin m → ℕ, powerSum m n x = b) := by
  have hn : 1 ≤ n := (isStandardPowerSum_iff.mp h).2.1
  rw [← pos_powerSumSolCount_iff hn, powerSumSolCount_eq_of_isStandardPowerSum h b,
    pos_powerSumSolCount_iff hn]

/-- Under `IsStandardPowerSum m n c`, `powerSum m n x = b * c ^ n` has no nonnegative integer
solution if and only if `powerSum m n x = b` has none. -/
theorem not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum {m n c : ℕ}
    (h : IsStandardPowerSum m n c) (b : ℕ) :
    (¬ ∃ x : Fin m → ℕ, powerSum m n x = b * c ^ n) ↔
      (¬ ∃ x : Fin m → ℕ, powerSum m n x = b) :=
  not_congr (exists_powerSum_mul_pow_iff_of_isStandardPowerSum h b)

/-- If `IsStandardPowerSum m n c`, `m + 1 ≤ b`, and `b ≤ 2 ^ n - 1`, then
`powerSum m n x = b * c ^ n` has no nonnegative integer solution. -/
theorem not_exists_powerSum_mul_pow_of_mem_Icc_two_pow {m n c b : ℕ}
    (h : IsStandardPowerSum m n c) (hlo : m + 1 ≤ b) (hhi : b ≤ 2 ^ n - 1) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b * c ^ n :=
  (not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum h b).mpr
    (not_exists_powerSum_eq_of_lt_two_pow hlo hhi)

private theorem exists_pos_mul_of_dvd {a n : ℕ} (hn : 0 < n) (hdvd : a ∣ n) :
    ∃ l : ℕ, 1 ≤ l ∧ n = a * l := by
  obtain ⟨l, rfl⟩ := hdvd
  exact ⟨l, Nat.pos_of_mul_pos_left hn, rfl⟩

/-- If `IsStandardPowerSum m n c`, `p` is prime, `1 ≤ k`, `(p ^ k).totient ∣ n`,
`m < p ^ k - 1`, and `m < b % p ^ k`, then `powerSum m n x = b * c ^ n` has no nonnegative integer
solution. -/
theorem not_exists_powerSum_mul_pow_of_totient_dvd {m n c p k b : ℕ}
    (h : IsStandardPowerSum m n c) (hp : p.Prime) (hk : 1 ≤ k)
    (hdvd : (p ^ k).totient ∣ n) (hm : m < p ^ k - 1) (hr : m < b % p ^ k) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b * c ^ n := by
  obtain ⟨l, hl, rfl⟩ := exists_pos_mul_of_dvd (isStandardPowerSum_iff.mp h).2.1 hdvd
  exact (not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum h b).mpr
    (not_exists_powerSum_totient_mul_eq_of_lt_mod hp hk hl hm hr)

/-- If `IsStandardPowerSum m n c`, `2 ≤ k`, `2 ^ k ∣ n`, `m < 2 ^ (k + 2) - 1`, and
`m < b % 2 ^ (k + 2)`, then `powerSum m n x = b * c ^ n` has no nonnegative integer solution. -/
theorem not_exists_powerSum_mul_pow_of_two_pow_dvd {m n c k b : ℕ}
    (h : IsStandardPowerSum m n c) (hk : 2 ≤ k) (hdvd : 2 ^ k ∣ n)
    (hm : m < 2 ^ (k + 2) - 1) (hr : m < b % 2 ^ (k + 2)) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b * c ^ n := by
  obtain ⟨l, hl, rfl⟩ := exists_pos_mul_of_dvd (isStandardPowerSum_iff.mp h).2.1 hdvd
  exact (not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum h b).mpr
    (not_exists_powerSum_two_pow_mul_eq_of_lt_mod hk hl hm hr)

/-- If `IsStandardPowerSum m n c`, `p` is prime with `3 ≤ p`, `1 ≤ k`,
`(p ^ k).totient / 2 ∣ n`, `m + 1 ≤ b % p ^ k`, and `b % p ^ k ≤ p ^ k - m - 1`, then
`powerSum m n x = b * c ^ n` has no nonnegative integer solution. -/
theorem not_exists_powerSum_mul_pow_of_totient_div_two_dvd {m n c p k b : ℕ}
    (h : IsStandardPowerSum m n c) (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    (hdvd : (p ^ k).totient / 2 ∣ n)
    (hr_lo : m + 1 ≤ b % p ^ k) (hr_hi : b % p ^ k ≤ p ^ k - m - 1) :
    ¬ ∃ x : Fin m → ℕ, powerSum m n x = b * c ^ n := by
  obtain ⟨l, hl, rfl⟩ := exists_pos_mul_of_dvd (isStandardPowerSum_iff.mp h).2.1 hdvd
  exact (not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum h b).mpr
    (not_exists_powerSum_totient_div_two_dvd_eq hp hp3 hk hl hr_lo hr_hi)

/-- For `1 ≤ n` and any `s₁ s₂ : ℕ`, `IsStandardPowerSum 2 (2 * n) (2 ^ s₁ * 3 ^ s₂)` holds. -/
theorem isStandardPowerSum_two_even_two_three {n s₁ s₂ : ℕ} (hn : 1 ≤ n) :
    IsStandardPowerSum 2 (2 * n) (2 ^ s₁ * 3 ^ s₂) := by
  have hprod : 2 ^ s₁ * 3 ^ s₂ = ∏ i : Fin 2, (![2, 3] i) ^ (![s₁, s₂] i) := by
    simp [Fin.prod_univ_two]
  rw [hprod]
  refine isStandardPowerSum_two_even hn ![2, 3] ![s₁, s₂] fun i ↦ ?_
  fin_cases i
  · exact isPhiDivisor_two_of_even (by omega) ⟨n, by ring⟩
  · exact isPhiDivisor_three_of_even (by omega) ⟨n, by ring⟩

/-- For `1 ≤ n` and `b % 4 = 3`, `powerSum 2 (2 * n) x = b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n)` has no
nonnegative integer solution. -/
theorem not_exists_powerSum_two_even_mul_two_three_of_mod_four {n s₁ s₂ b : ℕ}
    (hn : 1 ≤ n) (hb : b % 4 = 3) :
    ¬ ∃ x : Fin 2 → ℕ, powerSum 2 (2 * n) x = b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n) := by
  have htot : (2 ^ 2).totient ∣ 2 * n := ⟨n, by
    rw [Nat.totient_prime_pow Nat.prime_two (by decide)]
    norm_num⟩
  exact not_exists_powerSum_mul_pow_of_totient_dvd
    (isStandardPowerSum_two_even_two_three hn) Nat.prime_two (by decide : 1 ≤ 2) htot
    (by decide) (by omega)

/-- For `1 ≤ n`, `3 ≤ b`, and `b ≤ 4 ^ n - 1`,
`powerSum 2 (2 * n) x = b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n)` has no nonnegative integer solution. -/
theorem not_exists_powerSum_two_even_mul_two_three_of_mem_Icc {n s₁ s₂ b : ℕ}
    (hn : 1 ≤ n) (hlo : 3 ≤ b) (hhi : b ≤ 4 ^ n - 1) :
    ¬ ∃ x : Fin 2 → ℕ, powerSum 2 (2 * n) x = b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n) := by
  have hpow : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  exact not_exists_powerSum_mul_pow_of_mem_Icc_two_pow
    (isStandardPowerSum_two_even_two_three hn) hlo (by rwa [hpow])

/-- For `2 ≤ m ≤ 4` and any `s₁ s₂ s₃ : ℕ`,
`IsStandardPowerSum m 12 (3 ^ s₁ * 5 ^ s₂ * 7 ^ s₃)` holds. -/
theorem isStandardPowerSum_12_three_five_seven {m s₁ s₂ s₃ : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :
    IsStandardPowerSum m 12 (3 ^ s₁ * 5 ^ s₂ * 7 ^ s₃) := by
  have hprod : 3 ^ s₁ * 5 ^ s₂ * 7 ^ s₃ =
      ∏ i : Fin 3, (![3, 5, 7] i) ^ (![s₁, s₂, s₃] i) := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod]
  refine isStandardPowerSum_of_le_bound hm2 hm4 (by decide) (by decide)
    ![3, 5, 7] ![2, 1, 1] ![s₁, s₂, s₃] fun i ↦ by fin_cases i <;> decide

/-- For `2 ≤ m ≤ 4`, `powerSum m 12 x = b * (3 ^ s₁ * 5 ^ s₂ * 7 ^ s₃) ^ 12` has no nonnegative
integer solution when `m + 1 ≤ b ≤ 2 ^ 12 - 1`, `m < b % 3 ^ 2`, `m < b % 7`, `m < b % 13`, or
`m < b % 2 ^ 4`. -/
theorem not_exists_powerSum_12_mul_three_five_seven {m s₁ s₂ s₃ b : ℕ}
    (hm2 : 2 ≤ m) (hm4 : m ≤ 4)
    (hcase : (m + 1 ≤ b ∧ b ≤ 2 ^ 12 - 1) ∨ m < b % 3 ^ 2 ∨ m < b % 7 ∨ m < b % 13 ∨
      m < b % 2 ^ 4) :
    ¬ ∃ x : Fin m → ℕ, powerSum m 12 x = b * (3 ^ s₁ * 5 ^ s₂ * 7 ^ s₃) ^ 12 := by
  have hstd := isStandardPowerSum_12_three_five_seven (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hm2 hm4
  rcases hcase with ⟨hlo, hhi⟩ | hr9 | hr7 | hr13 | hr16
  · exact not_exists_powerSum_mul_pow_of_mem_Icc_two_pow hstd hlo hhi
  · exact not_exists_powerSum_mul_pow_of_totient_dvd (p := 3) hstd Nat.prime_three
      (by decide : 1 ≤ 2) (by decide) (by omega) hr9
  · exact not_exists_powerSum_mul_pow_of_totient_dvd (p := 7) hstd (by decide) (le_refl 1)
      (by decide) (by omega) hr7
  · exact not_exists_powerSum_mul_pow_of_totient_dvd (p := 13) hstd (by decide) (le_refl 1)
      (by decide) (by omega) hr13
  · exact not_exists_powerSum_mul_pow_of_two_pow_dvd hstd (le_refl 2) (by decide)
      (by omega) hr16

/-- For `2 ≤ m ≤ 3` and any `s₁ s₂ s₃ : ℕ`,
`IsStandardPowerSum m 30 (2 ^ s₁ * 7 ^ s₂ * 11 ^ s₃)` holds. -/
theorem isStandardPowerSum_30_two_seven_eleven {m s₁ s₂ s₃ : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    IsStandardPowerSum m 30 (2 ^ s₁ * 7 ^ s₂ * 11 ^ s₃) := by
  have hprod : 2 ^ s₁ * 7 ^ s₂ * 11 ^ s₃ =
      ∏ i : Fin 3, (![2, 7, 11] i) ^ (![s₁, s₂, s₃] i) := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod]
  refine isStandardPowerSum_of_le_bound hm2 hm3 (by decide) (by decide)
    ![2, 7, 11] ![2, 1, 1] ![s₁, s₂, s₃] fun i ↦ by fin_cases i <;> decide

/-- For `2 ≤ m ≤ 3`, `powerSum m 30 x = b * (2 ^ s₁ * 7 ^ s₂ * 11 ^ s₃) ^ 30` has no nonnegative
integer solution when `m + 1 ≤ b ≤ 2 ^ 30 - 1`, `m < b % 3 ^ 2`, `m < b % 7`, `m < b % 11`,
`m + 1 ≤ b % 5 ^ 2 ≤ 25 - m - 1`, or `m < b % 31`. -/
theorem not_exists_powerSum_30_mul_two_seven_eleven {m s₁ s₂ s₃ b : ℕ}
    (hm2 : 2 ≤ m) (hm3 : m ≤ 3)
    (hcase : (m + 1 ≤ b ∧ b ≤ 2 ^ 30 - 1) ∨ m < b % 3 ^ 2 ∨ m < b % 7 ∨ m < b % 11 ∨
      (m + 1 ≤ b % 5 ^ 2 ∧ b % 5 ^ 2 ≤ 25 - m - 1) ∨ m < b % 31) :
    ¬ ∃ x : Fin m → ℕ, powerSum m 30 x = b * (2 ^ s₁ * 7 ^ s₂ * 11 ^ s₃) ^ 30 := by
  have hstd := isStandardPowerSum_30_two_seven_eleven (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) hm2 hm3
  rcases hcase with ⟨hlo, hhi⟩ | hr9 | hr7 | hr11 | ⟨hr25_lo, hr25_hi⟩ | hr31
  · exact not_exists_powerSum_mul_pow_of_mem_Icc_two_pow hstd hlo hhi
  · exact not_exists_powerSum_mul_pow_of_totient_dvd (p := 3) hstd Nat.prime_three
      (by decide : 1 ≤ 2) (by decide) (by omega) hr9
  · exact not_exists_powerSum_mul_pow_of_totient_dvd (p := 7) hstd (by decide) (le_refl 1)
      (by decide) (by omega) hr7
  · exact not_exists_powerSum_mul_pow_of_totient_dvd (p := 11) hstd (by decide) (le_refl 1)
      (by decide) (by omega) hr11
  · exact not_exists_powerSum_mul_pow_of_totient_div_two_dvd hstd Nat.prime_five
      (by decide : 3 ≤ 5) (by decide : 1 ≤ 2) (by decide) hr25_lo hr25_hi
  · exact not_exists_powerSum_mul_pow_of_totient_dvd (p := 31) hstd (by decide) (le_refl 1)
      (by decide) (by omega) hr31

end StandardPowerSum

section PositiveSolutions

private def scaleSolMap (m n b c : ℕ) :
    {x : Fin m → ℕ // powerSum m n x = b} → {y : Fin m → ℕ // powerSum m n y = b * c ^ n} :=
  fun x ↦ ⟨fun i ↦ c * x.1 i, by rw [powerSum_smul, x.2, mul_comm]⟩

private theorem scaleSolMap_injective {m n b c : ℕ} (hc : 1 ≤ c) :
    Function.Injective (scaleSolMap m n b c) := by
  intro x₁ x₂ h
  refine Subtype.ext (funext fun i ↦ Nat.mul_left_cancel (by omega : 0 < c) ?_)
  exact congr_fun (congrArg Subtype.val h) i

/-- When `1 ≤ n`, `1 ≤ c`, and `powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b`,
every solution `y` of `powerSum m n y = b * c ^ n` satisfies `y = fun i ↦ c * x i` for some
solution `x` of `powerSum m n x = b`. -/
theorem exists_mul_eq_of_powerSumSolCount_eq {m n c b : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (heq : powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b)
    {y : Fin m → ℕ} (hy : powerSum m n y = b * c ^ n) :
    ∃ x : Fin m → ℕ, powerSum m n x = b ∧ y = fun i ↦ c * x i := by
  have : Finite {y : Fin m → ℕ // powerSum m n y = b * c ^ n} :=
    finite_powerSum_sol m hn (b * c ^ n)
  have hcard : Nat.card {y : Fin m → ℕ // powerSum m n y = b * c ^ n} ≤
      Nat.card {x : Fin m → ℕ // powerSum m n x = b} := by
    rw [← solCount_def, ← powerSumSolCount_def, ← solCount_def, ← powerSumSolCount_def, heq]
  have hbij : Function.Bijective (scaleSolMap m n b c) :=
    (scaleSolMap_injective hc).bijective_of_nat_card_le hcard
  obtain ⟨⟨x, hx⟩, hxy⟩ := hbij.2 ⟨y, hy⟩
  exact ⟨x, hx, (congrArg Subtype.val hxy).symm⟩

/-- If `1 ≤ n`, `1 ≤ c`, and `powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b`,
then `powerSumPosSolCount m n (b * c ^ n) = powerSumPosSolCount m n b`. -/
theorem powerSumPosSolCount_eq_of_solCount_eq {m n c b : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (heq : powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b) :
    powerSumPosSolCount m n (b * c ^ n) = powerSumPosSolCount m n b := by
  have : Finite {y : Fin m → ℕ // powerSum m n y = b * c ^ n} :=
    finite_powerSum_sol m hn (b * c ^ n)
  have hcard : Nat.card {y : Fin m → ℕ // powerSum m n y = b * c ^ n} ≤
      Nat.card {x : Fin m → ℕ // powerSum m n x = b} := by
    rw [← solCount_def, ← powerSumSolCount_def, ← solCount_def, ← powerSumSolCount_def, heq]
  have hbij : Function.Bijective (scaleSolMap m n b c) :=
    (scaleSolMap_injective hc).bijective_of_nat_card_le hcard
  let posEquiv : {x : Fin m → ℕ // (∀ i, 0 < x i) ∧ powerSum m n x = b} ≃
      {y : Fin m → ℕ // (∀ i, 0 < y i) ∧ powerSum m n y = b * c ^ n} :=
    { toFun x :=
        ⟨fun i ↦ c * x.1 i, fun i ↦ Nat.mul_pos (by omega) (x.2.1 i),
          by rw [powerSum_smul, x.2.2, mul_comm]⟩
      invFun y :=
        let hpre := hbij.2 ⟨y.1, y.2.2⟩
        let x := Classical.choose hpre
        have hx : scaleSolMap m n b c x = ⟨y.1, y.2.2⟩ := Classical.choose_spec hpre
        ⟨x.1, fun i ↦ by
          have hyi : 0 < c * x.1 i := by
            have heqi : c * x.1 i = y.1 i := congr_fun (congrArg Subtype.val hx) i
            rw [heqi]
            exact y.2.1 i
          exact Nat.pos_of_mul_pos_left hyi, x.2⟩
      left_inv x := by
        ext i
        dsimp
        set hpre := hbij.2 ⟨fun i ↦ c * x.1 i, by rw [powerSum_smul, x.2.2, mul_comm]⟩
        have hx : scaleSolMap m n b c (Classical.choose hpre) =
            scaleSolMap m n b c ⟨x.1, x.2.2⟩ := Classical.choose_spec hpre
        exact congr_fun (congrArg Subtype.val (scaleSolMap_injective hc hx)) i
      right_inv y := by
        ext i
        dsimp
        set hpre := hbij.2 ⟨y.1, y.2.2⟩
        exact congr_fun (congrArg Subtype.val (Classical.choose_spec hpre)) i }
  rw [powerSumPosSolCount_def, posSolCount_def, powerSumPosSolCount_def, posSolCount_def]
  exact (Nat.card_congr posEquiv).symm

/-- If `IsStandardPowerSum m n c`, then
`powerSumPosSolCount m n (b * c ^ n) = powerSumPosSolCount m n b` for all `b`. -/
theorem powerSumPosSolCount_eq_of_isStandardPowerSum {m n c : ℕ}
    (h : IsStandardPowerSum m n c) (b : ℕ) :
    powerSumPosSolCount m n (b * c ^ n) = powerSumPosSolCount m n b := by
  have h' := isStandardPowerSum_iff.mp h
  exact powerSumPosSolCount_eq_of_solCount_eq h'.2.1 h'.2.2.2.1
    (powerSumSolCount_eq_of_isStandardPowerSum h b)

/-- Under `IsStandardPowerSum m n c`, `powerSum m n x = b * c ^ n` has a strictly positive
integer solution if and only if `powerSum m n x = b` does. -/
theorem exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum {m n c : ℕ}
    (h : IsStandardPowerSum m n c) (b : ℕ) :
    (∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b * c ^ n) ↔
      (∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b) := by
  have hn : 1 ≤ n := (isStandardPowerSum_iff.mp h).2.1
  rw [← pos_powerSumPosSolCount_iff hn, powerSumPosSolCount_eq_of_isStandardPowerSum h b,
    pos_powerSumPosSolCount_iff hn]

/-- Under `IsStandardPowerSum m n c`, `powerSum m n x = b * c ^ n` has no strictly positive
integer solution if and only if `powerSum m n x = b` has none. -/
theorem not_exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum {m n c : ℕ}
    (h : IsStandardPowerSum m n c) (b : ℕ) :
    (¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b * c ^ n) ↔
      (¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b) :=
  not_congr (exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum h b)

/-- If `b < m`, then `∑ i : Fin m, x i ^ n = b` has no strictly positive integer solution. -/
theorem not_exists_pos_powerSum_of_lt {m n b : ℕ} (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b := by
  rintro ⟨x, hpos, hx⟩
  have hge : m ≤ powerSum m n x := by
    rw [powerSum_def]
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, x i ^ n :=
        Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow n (x i) (hpos i)
  omega

private theorem not_exists_pos_powerSum_mul_pow_of_solCount_eq {m n c b : ℕ}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hb : b < m)
    (heq : powerSumSolCount m n (b * c ^ n) = powerSumSolCount m n b) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b * c ^ n := by
  rw [← pos_powerSumPosSolCount_iff hn, powerSumPosSolCount_eq_of_solCount_eq hn hc heq,
    pos_powerSumPosSolCount_iff hn]
  exact not_exists_pos_powerSum_of_lt hb

/-- If `IsStandardPowerSum m n c` and `b < m`, then `powerSum m n x = b * c ^ n` has no
strictly positive integer solution. -/
theorem not_exists_pos_powerSum_mul_pow_of_lt {m n c b : ℕ}
    (h : IsStandardPowerSum m n c) (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = b * c ^ n :=
  (not_exists_pos_powerSum_mul_pow_iff_of_isStandardPowerSum h b).mpr
    (not_exists_pos_powerSum_of_lt hb)

/-- If `IsStandardPowerSum m n c`, then `powerSum m n x = c ^ n` has no strictly positive integer
solution. -/
theorem not_exists_pos_powerSum_pow_of_isStandardPowerSum {m n c : ℕ}
    (h : IsStandardPowerSum m n c) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ powerSum m n x = c ^ n := by
  have hb : 1 < m := by have := (isStandardPowerSum_iff.mp h).1; omega
  simpa using not_exists_pos_powerSum_mul_pow_of_lt h hb

/-- For `1 ≤ n` and any `s₁ s₂ : ℕ`, `powerSum 2 (2 * n) x = (2 ^ s₁ * 3 ^ s₂) ^ (2 * n)`
has no strictly positive integer solution. -/
theorem not_exists_pos_powerSum_two_even_pow_two_three {n s₁ s₂ : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧
      powerSum 2 (2 * n) x = (2 ^ s₁ * 3 ^ s₂) ^ (2 * n) :=
  not_exists_pos_powerSum_pow_of_isStandardPowerSum (isStandardPowerSum_two_even_two_three hn)

private theorem pow_add_pow_lt_add_pow {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 2 ≤ n) :
    a ^ n + b ^ n < (a + b) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hpos : 0 < 2 * a * b := Nat.mul_pos (Nat.mul_pos (by decide) ha) hb
    calc
      a ^ 2 + b ^ 2 < a ^ 2 + b ^ 2 + 2 * a * b := Nat.lt_add_of_pos_right hpos
      _ = (a + b) ^ 2 := by ring
  | succ k _ ih =>
    have hle : a ^ (k + 1) + b ^ (k + 1) ≤ (a ^ k + b ^ k) * (a + b) := by
      have hid : (a ^ k + b ^ k) * (a + b) =
          (a ^ (k + 1) + b ^ (k + 1)) + (a ^ k * b + b ^ k * a) := by ring
      rw [hid]
      exact Nat.le_add_right _ _
    have hlt : (a ^ k + b ^ k) * (a + b) < (a + b) ^ k * (a + b) :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    calc
      a ^ (k + 1) + b ^ (k + 1) ≤ (a ^ k + b ^ k) * (a + b) := hle
      _ < (a + b) ^ k * (a + b) := hlt
      _ = (a + b) ^ (k + 1) := (pow_succ (a + b) k).symm

private theorem not_exists_pos_powerSum_two_prime_pow_of_odd {n p s : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hp : p.Prime) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧ powerSum 2 n x = (p ^ s) ^ n := by
  rintro ⟨x, hpos, hx⟩
  rw [powerSum_two] at hx
  have hbinom : (p ^ s) ^ n < (x 0 + x 1) ^ n := by
    rw [← hx]
    exact pow_add_pow_lt_add_pow (hpos 0) (hpos 1) (by omega)
  have hgt : p ^ s < x 0 + x 1 := lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) hbinom
  have hlt0 : x 0 < p ^ s := by
    refine lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) ?_
    have h1 : 0 < x 1 ^ n := pow_pos (hpos 1) n
    omega
  have hlt1 : x 1 < p ^ s := by
    refine lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) ?_
    have h0 : 0 < x 0 ^ n := pow_pos (hpos 0) n
    omega
  have hlt_succ : x 0 + x 1 < p ^ (s + 1) := by
    calc
      x 0 + x 1 < p ^ s + p ^ s := Nat.add_lt_add hlt0 hlt1
      _ = 2 * p ^ s := by ring
      _ ≤ p * p ^ s := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (s + 1) := (pow_succ' p s).symm
  have hdvd : x 0 + x 1 ∣ p ^ (s * n) := by
    have hd := hodd.nat_add_dvd_pow_add_pow (x 0) (x 1)
    rwa [hx, ← pow_mul] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rw [hk] at hgt hlt_succ
  have hsk : s < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hgt
  have hks : k < s + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_succ
  omega

/-- For `3 ≤ n`, prime `p`, and any `s : ℕ`, `powerSum 2 n x = (p ^ s) ^ n` has no strictly
positive integer solution. -/
theorem not_exists_pos_powerSum_two_prime_pow {n p s : ℕ} (hn : 3 ≤ n) (hp : p.Prime) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧ powerSum 2 n x = (p ^ s) ^ n := by
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn with
    ⟨k, rfl⟩ | ⟨q, hq, ⟨k, rfl⟩, hqodd⟩
  · rintro ⟨x, hpos, hx⟩
    rw [powerSum_two] at hx
    have h1 : x 0 ^ k ≠ 0 := pow_ne_zero k (hpos 0).ne'
    have h2 : x 1 ^ k ≠ 0 := pow_ne_zero k (hpos 1).ne'
    have h3 : (p ^ s) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero s hp.ne_zero)
    have heq : (x 0 ^ k) ^ 4 + (x 1 ^ k) ^ 4 = ((p ^ s) ^ k) ^ 4 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 4, hx, ← pow_mul,
        show s * (4 * k) = s * k * 4 by ring]
    exact fermatLastTheoremFour (x 0 ^ k) (x 1 ^ k) ((p ^ s) ^ k) h1 h2 h3 heq
  · have hq3 : 3 ≤ q := by
      rcases hq.eq_two_or_odd with rfl | _
      · exact absurd hqodd (by decide)
      · have := hq.two_le
        omega
    rintro ⟨x, hpos, hx⟩
    apply not_exists_pos_powerSum_two_prime_pow_of_odd (s := s * k) hq3 hqodd hp
    refine ⟨fun i ↦ x i ^ k, fun i ↦ pow_pos (hpos i) k, ?_⟩
    rw [powerSum_two] at hx ⊢
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm k q, hx, ← pow_mul,
      show s * (q * k) = s * k * q by ring]

/-- For `2 ≤ n`, prime `p`, `s : ℕ`, and any family `p₁ : Fin l → ℕ` of `φ`-divisors of `2 * n`
with exponents `s₁ : Fin l → ℕ`,
`powerSum 2 (2 * n) x = (p ^ s * ∏ i : Fin l, p₁ i ^ s₁ i) ^ (2 * n)` has no strictly positive
integer solution. -/
theorem not_exists_pos_powerSum_two_even_mul_prime_pow {n l p s : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (p₁ s₁ : Fin l → ℕ) (hphi : ∀ i : Fin l, IsPhiDivisor (2 * n) (p₁ i)) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧
      powerSum 2 (2 * n) x = (p ^ s * ∏ i : Fin l, p₁ i ^ s₁ i) ^ (2 * n) := by
  have h2n_pos : 1 ≤ 2 * n := by omega
  have hcount : powerSumSolCount 2 (2 * n) ((p ^ s * ∏ i : Fin l, p₁ i ^ s₁ i) ^ (2 * n)) =
      powerSumSolCount 2 (2 * n) ((p ^ s) ^ (2 * n)) := by
    rw [mul_pow]
    exact powerSumSolCount_mul_prod_phiDivisor_two_eq p₁ s₁ ((p ^ s) ^ (2 * n)) hphi
  have hc_pos : 1 ≤ ∏ i : Fin l, p₁ i ^ s₁ i :=
    Finset.prod_pos fun i _ ↦ pow_pos (hphi i).prime.pos _
  have hpos_count :
      powerSumPosSolCount 2 (2 * n) ((p ^ s * ∏ i : Fin l, p₁ i ^ s₁ i) ^ (2 * n)) =
        powerSumPosSolCount 2 (2 * n) ((p ^ s) ^ (2 * n)) := by
    have hmul := powerSumPosSolCount_eq_of_solCount_eq h2n_pos hc_pos
      (by rwa [← mul_pow])
    simpa only [mul_pow] using hmul
  rw [← pos_powerSumPosSolCount_iff h2n_pos, hpos_count, pos_powerSumPosSolCount_iff h2n_pos]
  exact not_exists_pos_powerSum_two_prime_pow (by omega : 3 ≤ 2 * n) hp

/-- For `2 ≤ n`, prime `p`, and `s₁ s₂ s : ℕ`,
`powerSum 2 (2 * n) x = (2 ^ s₁ * 3 ^ s₂ * p ^ s) ^ (2 * n)` has no strictly positive integer
solution. -/
theorem not_exists_pos_powerSum_two_even_two_three_prime {n s₁ s₂ p s : ℕ}
    (hn : 2 ≤ n) (hp : p.Prime) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧
      powerSum 2 (2 * n) x = (2 ^ s₁ * 3 ^ s₂ * p ^ s) ^ (2 * n) := by
  have hrew : 2 ^ s₁ * 3 ^ s₂ * p ^ s = p ^ s * ∏ i : Fin 2, (![2, 3] i) ^ (![s₁, s₂] i) := by
    simp [Fin.prod_univ_two]
    ring
  rw [hrew]
  refine not_exists_pos_powerSum_two_even_mul_prime_pow hn hp ![2, 3] ![s₁, s₂] fun i ↦ ?_
  fin_cases i
  · exact isPhiDivisor_two_of_even (by omega) ⟨n, by ring⟩
  · exact isPhiDivisor_three_of_even (by omega) ⟨n, by ring⟩

/-- For `1 ≤ n`, `1 ≤ k`, `1 ≤ s`, `m ≤ 2 ^ (k + 1) - 1`, and `b < m`,
`powerSum m (2 ^ k * n) x = b * (2 ^ s) ^ (2 ^ k * n)` has no strictly positive integer
solution. -/
theorem not_exists_pos_powerSum_two_pow_mul {m n k s b : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : 1 ≤ s) (hm : m ≤ 2 ^ (k + 1) - 1) (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧
      powerSum m (2 ^ k * n) x = b * (2 ^ s) ^ (2 ^ k * n) :=
  not_exists_pos_powerSum_mul_pow_of_solCount_eq (Nat.mul_pos (Nat.one_le_pow k 2 (by decide)) hn)
    (Nat.one_le_pow s 2 (by decide)) hb (powerSumSolCount_two_pow_mul hn hk hs hm)

/-- For `1 ≤ n`, `1 ≤ k`, `1 ≤ s`, `m ≤ 3 ^ (k + 1) - 1`, and `b < m`,
`powerSum m (2 * 3 ^ k * n) x = b * (3 ^ s) ^ (2 * 3 ^ k * n)` has no strictly positive integer
solution. -/
theorem not_exists_pos_powerSum_two_mul_three_pow_mul {m n k s b : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : 1 ≤ s) (hm : m ≤ 3 ^ (k + 1) - 1) (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧
      powerSum m (2 * 3 ^ k * n) x = b * (3 ^ s) ^ (2 * 3 ^ k * n) :=
  not_exists_pos_powerSum_mul_pow_of_solCount_eq
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow k 3 (by decide))) hn)
    (Nat.one_le_pow s 3 (by decide)) hb (powerSumSolCount_two_mul_three_pow_mul hn hk hs hm)

/-- For `1 ≤ n`, `1 ≤ k`, `1 ≤ s`, `m ≤ 5 ^ (k + 1) - 1`, and `b < m`,
`powerSum m (4 * 5 ^ k * n) x = b * (5 ^ s) ^ (4 * 5 ^ k * n)` has no strictly positive integer
solution. -/
theorem not_exists_pos_powerSum_four_mul_five_pow_mul {m n k s b : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : 1 ≤ s) (hm : m ≤ 5 ^ (k + 1) - 1) (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧
      powerSum m (4 * 5 ^ k * n) x = b * (5 ^ s) ^ (4 * 5 ^ k * n) :=
  not_exists_pos_powerSum_mul_pow_of_solCount_eq
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow k 5 (by decide))) hn)
    (Nat.one_le_pow s 5 (by decide)) hb (powerSumSolCount_four_mul_five_pow_mul hn hk hs hm)

/-- For `1 ≤ n` and `b < 2`, `powerSum 2 (2 * n) x = b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n)` has no
strictly positive integer solution. -/
theorem not_exists_pos_powerSum_two_even_two_three_lt {n s₁ s₂ b : ℕ}
    (hn : 1 ≤ n) (hb : b < 2) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧
      powerSum 2 (2 * n) x = b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n) :=
  not_exists_pos_powerSum_mul_pow_of_solCount_eq (by omega)
    (Nat.mul_pos (Nat.one_le_pow s₁ 2 (by decide)) (Nat.one_le_pow s₂ 3 (by decide))) hb
    (powerSumSolCount_two_mul_two_three hn)

/-- For `m ≤ 4`, `1 ≤ n`, and `b < m`,
`powerSum m (4 * n) x = b * (2 ^ s₁ * 5 ^ s₂) ^ (4 * n)` has no strictly positive integer
solution. -/
theorem not_exists_pos_powerSum_four_mul_two_five {m n s₁ s₂ b : ℕ}
    (hm : m ≤ 4) (hn : 1 ≤ n) (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧
      powerSum m (4 * n) x = b * (2 ^ s₁ * 5 ^ s₂) ^ (4 * n) :=
  not_exists_pos_powerSum_mul_pow_of_solCount_eq (by omega)
    (Nat.mul_pos (Nat.one_le_pow s₁ 2 (by decide)) (Nat.one_le_pow s₂ 5 (by decide))) hb
    (powerSumSolCount_four_mul_two_five hm hn)

/-- For `m ≤ 6`, `1 ≤ n`, `b < m`, and any `e : Fin 6 → ℕ`,
`powerSum m (120 * n) x = b * (∏ i : Fin 6, (![2, 3, 5, 7, 11, 13] i) ^ e i) ^ (120 * n)` has
no strictly positive integer solution. -/
theorem not_exists_pos_powerSum_120_mul_primes {m n b : ℕ} (e : Fin 6 → ℕ)
    (hm : m ≤ 6) (hn : 1 ≤ n) (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧
      powerSum m (120 * n) x =
        b * (∏ i : Fin 6, (![2, 3, 5, 7, 11, 13] i) ^ e i) ^ (120 * n) := by
  have hc : 1 ≤ ∏ i : Fin 6, (![2, 3, 5, 7, 11, 13] i) ^ e i :=
    Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ pow_pos (by fin_cases i <;> decide) _)
  exact not_exists_pos_powerSum_mul_pow_of_solCount_eq (by omega) hc hb
    (powerSumSolCount_120_mul_primes e hm hn)

/-- For `2 ≤ m ≤ 4`, `b < m`, and any `e : Fin 7 → ℕ`,
`powerSum m 36 x = b * (∏ i : Fin 7, (![2, 3, 5, 7, 13, 19, 37] i) ^ e i) ^ 36` has no strictly
positive integer solution. -/
theorem not_exists_pos_powerSum_36_mul_primes {m b : ℕ} (e : Fin 7 → ℕ)
    (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (hb : b < m) :
    ¬ ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧
      powerSum m 36 x =
        b * (∏ i : Fin 7, (![2, 3, 5, 7, 13, 19, 37] i) ^ e i) ^ 36 := by
  refine not_exists_pos_powerSum_mul_pow_of_lt ?_ hb
  exact isStandardPowerSum_of_le_bound hm2 hm4 (by decide) (by decide)
    ![2, 3, 5, 7, 13, 19, 37] ![3, 3, 1, 1, 1, 1, 1] e fun i ↦ by fin_cases i <;> decide

/-- For any `s₁ s₂ s₃ s₄ s₅ : ℕ`,
`powerSum 2 30 x = (2 ^ s₁ * 3 ^ s₂ * 5 ^ s₃ * 7 ^ s₄ * 11 ^ s₅) ^ 30` has no strictly positive
integer solution. -/
theorem not_exists_pos_powerSum_two_30_mul_primes (s₁ s₂ s₃ s₄ s₅ : ℕ) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧
      powerSum 2 30 x = (2 ^ s₁ * 3 ^ s₂ * 5 ^ s₃ * 7 ^ s₄ * 11 ^ s₅) ^ 30 := by
  have hrew : 2 ^ s₁ * 3 ^ s₂ * 5 ^ s₃ * 7 ^ s₄ * 11 ^ s₅ =
      5 ^ s₃ * ∏ i : Fin 4, (![2, 3, 7, 11] i) ^ (![s₁, s₂, s₄, s₅] i) := by
    simp [Fin.prod_univ_four]
    ring
  rw [hrew]
  refine not_exists_pos_powerSum_two_even_mul_prime_pow (n := 15) (p := 5) (s := s₃)
    (by decide) Nat.prime_five ![2, 3, 7, 11] ![s₁, s₂, s₄, s₅] fun i ↦ ?_
  fin_cases i <;> dsimp
  · exact (isPhiDivisor_iff_exists (by decide : 0 < 2 * 15)).mpr
      ⟨Nat.prime_two, 2, by decide, by decide, by decide⟩
  · exact (isPhiDivisor_iff_exists (by decide : 0 < 2 * 15)).mpr
      ⟨Nat.prime_three, 1, by decide, by decide, by decide⟩
  · exact (isPhiDivisor_iff_exists (by decide : 0 < 2 * 15)).mpr
      ⟨by decide, 1, by decide, by decide, by decide⟩
  · exact (isPhiDivisor_iff_exists (by decide : 0 < 2 * 15)).mpr
      ⟨by decide, 1, by decide, by decide, by decide⟩

end PositiveSolutions

end Papers.arxiv_2505_07878
