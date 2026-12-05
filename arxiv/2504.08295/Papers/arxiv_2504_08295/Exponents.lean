module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "Exploring the Relationships
   Between the Divisors of Friends of $10$", arXiv:2504.08295 (v1),
   https://arxiv.org/abs/2504.08295, DOI: https://doi.org/10.5281/zenodo.15206287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08295.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Exponent Restrictions for Prime Divisors of Friends of $10$

Formalization of Theorems 1.1 and 1.2 and their corollaries from Sagar Mandal,
*Exploring the Relationships Between the Divisors of Friends of $10$* (`arXiv:2504.08295v1`):
* **Theorem 1.1**: If $F = 5^{2a_1} \prod_{i} p_i^{2a_i}$ ($p_1 = 5$) is a
  friend of $10$, then not all half-exponents $a_i$ are congruent to $13$ modulo $27$
  (`not_all_half_exp_modEq_thirteen` via the direct $19 \mid \sigma_1(5^{2a_1})$ and
  $27 \mid \sigma_1(19^{2a_2})$ proof in Section 2.1,
  `not_all_half_exp_modEq_thirteen_of_thm1_2` via the contrapositive deduction from Theorem 1.2
  in Section 1, and `not_all_half_exp_modEq_thirteen_of_isFriendOfTen` on canonical
  `F.primeFactors`).
* **Theorem 1.2**: If $F = 5^{2a_1} \prod_{i} p_i^{2a_i}$ ($p_1 = 5$) is a
  friend of $10$, then not all half-exponents $a_i$ are congruent to $1$ modulo $3$
  (`not_all_half_exp_modEq_one` via the prime chain $5 \to 31 \to 331 \to 7$ in Section 2.2, and
  `not_all_half_exp_modEq_one_of_isFriendOfTen` on canonical `F.primeFactors`).
* **Non-squarefree core corollary (Section 1, line 92)**: Not all half-exponents $a_i$ equal $1$,
  so some prime factor of $F$ has exponent at least $4$ (`not_all_half_exp_eq_one` and
  `exists_primeFactor_four_le_factorization`).

## Main declarations

- `Papers.arxiv_2504_08295.not_all_half_exp_modEq_thirteen`: Theorem 1.1 (indexed prime-power
  product form, direct Section 2.1 proof).
- `Papers.arxiv_2504_08295.not_all_half_exp_modEq_one`: Theorem 1.2 (indexed prime-power
  product form, Section 2.2 prime-chain proof).
- `Papers.arxiv_2504_08295.not_all_half_exp_modEq_thirteen_of_thm1_2`: Theorem 1.1 deduced
  from Theorem 1.2 (Section 1, line 88).
- `Papers.arxiv_2504_08295.not_all_half_exp_modEq_one_of_isFriendOfTen` and
  `Papers.arxiv_2504_08295.not_all_half_exp_modEq_thirteen_of_isFriendOfTen`: canonical
  `F.primeFactors` versions for arbitrary friends of $10$.
- `Papers.arxiv_2504_08295.not_all_half_exp_eq_one` and
  `Papers.arxiv_2504_08295.exists_primeFactor_four_le_factorization`: at least one
  half-exponent is $\ge 2$.

## Source correspondence

- `main.tex`, Theorem 1.1 (`\label{thm1.1}`, lines 85–87) &
  Section 2.1 (lines 208–224): `not_all_half_exp_modEq_thirteen`,
  `not_all_half_exp_modEq_thirteen_of_isFriendOfTen`.
- `main.tex`, Section 1 (line 88):
  `not_all_half_exp_modEq_thirteen_of_thm1_2`.
- `main.tex`, Theorem 1.2 (`\label{thm1.2}`, lines 89–91) &
  Section 2.2 (lines 226–228): `not_all_half_exp_modEq_one`,
  `not_all_half_exp_modEq_one_of_isFriendOfTen`.
- `main.tex`, Section 1 (line 92):
  `not_all_half_exp_eq_one`, `exists_primeFactor_four_le_factorization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08295

open Finset
open scoped ArithmeticFunction.sigma

section Helpers

private lemma isLeast_odd_modEq {p q k f : ℕ} (hf1 : 1 < f) (hfodd : Odd f)
    (hfmod : q ^ f ≡ 1 [MOD p ^ k])
    (hmin : ∀ d, 1 < d → d < f → Odd d → ¬ q ^ d ≡ 1 [MOD p ^ k]) :
    IsLeast {m : ℕ | 1 < m ∧ Odd m ∧ q ^ m ≡ 1 [MOD p ^ k]} f := by
  refine ⟨⟨hf1, hfodd, hfmod⟩, fun m hm ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hmin m hm.1 hlt hm.2.1 hm.2.2

private lemma nineteen_pow_twentySeven_modEq : 19 ^ 27 ≡ 1 [MOD 486] := by
  have h3 : 19 ^ 3 ≡ 55 [MOD 486] := by norm_num [Nat.ModEq]
  have h9 : 19 ^ 9 ≡ 163 [MOD 486] := by
    calc 19 ^ 9 = (19 ^ 3) ^ 3 := by norm_num
      _ ≡ 55 ^ 3 [MOD 486] := h3.pow 3
      _ ≡ 163 [MOD 486] := by norm_num [Nat.ModEq]
  calc 19 ^ 27 = (19 ^ 9) ^ 3 := by norm_num
    _ ≡ 163 ^ 3 [MOD 486] := h9.pow 3
    _ ≡ 1 [MOD 486] := by norm_num [Nat.ModEq]

private lemma nineteen_pow_twentySeven_mul_modEq (β : ℕ) : 19 ^ (27 * β) ≡ 1 [MOD 486] := by
  rw [pow_mul]
  simpa only [one_pow] using nineteen_pow_twentySeven_modEq.pow β

private lemma threeHundredThirtyOne_cube_modEq_nine : 331 ^ 3 ≡ 1 [MOD 3 ^ 2] := by
  have h1 : 331 ≡ 7 [MOD 3 ^ 2] := by norm_num [Nat.ModEq]
  calc 331 ^ 3 ≡ 7 ^ 3 [MOD 3 ^ 2] := h1.pow 3
    _ ≡ 1 [MOD 3 ^ 2] := by norm_num [Nat.ModEq]

private lemma threeHundredThirtyOne_cube_modEq_seven : 331 ^ 3 ≡ 1 [MOD 7 ^ 1] := by
  have h1 : 331 ≡ 2 [MOD 7 ^ 1] := by norm_num [Nat.ModEq]
  calc 331 ^ 3 ≡ 2 ^ 3 [MOD 7 ^ 1] := h1.pow 3
    _ ≡ 1 [MOD 7 ^ 1] := by norm_num [Nat.ModEq]

private lemma twentySeven_dvd_sigma_one_nineteen_pow {β : ℕ} (hβ : 1 ≤ β) :
    27 ∣ σ 1 (19 ^ (27 * β - 1)) := by
  have hgeom : 18 * σ 1 (19 ^ (27 * β - 1)) = 19 ^ (27 * β) - 1 := by
    have h := Nat.mul_pred_sigma_one_prime_pow (by decide : Nat.Prime 19) (27 * β - 1)
    rwa [show 27 * β - 1 + 1 = 27 * β from by omega] at h
  have h486 : 486 ∣ 19 ^ (27 * β) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
      (nineteen_pow_twentySeven_mul_modEq β).symm
  obtain ⟨w, hw⟩ := h486
  have hmul : 18 * σ 1 (19 ^ (27 * β - 1)) = 18 * (27 * w) := by
    calc 18 * σ 1 (19 ^ (27 * β - 1))
        = 19 ^ (27 * β) - 1 := hgeom
      _ = 486 * w := hw
      _ = 18 * (27 * w) := by ring
  exact ⟨w, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 18) hmul⟩

private lemma prime_dvd_finset_prod {ι : Type*} {r : ℕ} (hr : r.Prime) (s : Finset ι)
    (f : ι → ℕ) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | insert x t hx ih =>
    rw [Finset.prod_insert hx] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x t, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private lemma sigma_one_eq_prod_indexed {ι : Type*} {I : Finset ι} {F a₁ : ℕ}
    {p a : ι → ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i)) (ha₁ : 1 ≤ a₁)
    (hp : ∀ i ∈ I, (p i).Prime) (hp5 : ∀ i ∈ I, p i ≠ 5)
    (hpinj : Set.InjOn p I) :
    σ 1 F = σ 1 (5 ^ (2 * a₁)) * ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) := by
  have hQ : (∏ i ∈ I, p i ^ (2 * a i)) = (∏ i ∈ I, p i ^ a i) ^ 2 := by
    rw [sq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, two_mul]
  have hcop5 : Nat.Coprime (5 ^ (2 * a₁)) (∏ i ∈ I, p i ^ (2 * a i)) :=
    (Nat.Coprime.prod_right fun i hi ↦
      (Nat.prime_five.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp5 i hi
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hp i hi)).mp hdvd).symm).pow_right
        _).pow_left _
  have hcop5Q : Nat.Coprime 5 (∏ i ∈ I, p i ^ a i) :=
    Nat.Coprime.prod_right fun i hi ↦
      (Nat.prime_five.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp5 i hi
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hp i hi)).mp hdvd).symm).pow_right _
  have hfund := hF.sigma_one_five_pow_mul_sigma_one_sq_eq (hform.trans (by rw [hQ])) ha₁ hcop5Q
  rw [← hQ] at hfund
  rw [hform, hcop5.sigma_one_mul, hfund, ← hF.prod_sigma_one_eq hform ha₁ hp hp5 hpinj]

private lemma exists_index_eq_of_dvd_sigma_one {ι : Type*} {I : Finset ι} {F a₁ r : ℕ}
    {p a : ι → ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i))
    (hp : ∀ i ∈ I, (p i).Prime) (hr : r.Prime) (hr5 : r ≠ 5) (hcop9 : Nat.Coprime r 9)
    (hdvd_sigma : r ∣ σ 1 F) :
    ∃ i ∈ I, p i = r := by
  have hr9F : r ∣ 9 * F := by
    rw [← hF.five_mul_sigma_one_eq]
    exact dvd_mul_of_dvd_right hdvd_sigma 5
  have hrF : r ∣ F := hcop9.dvd_of_dvd_mul_left hr9F
  rw [hform] at hrF
  rcases hr.dvd_mul.mp hrF with hr_five | hr_prod
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp (hr.dvd_of_dvd_pow hr_five)) hr5
  · obtain ⟨i, hi, hr_pi⟩ := prime_dvd_finset_prod hr I _ hr_prod
    exact ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hr (hp i hi)).mp (hr.dvd_of_dvd_pow hr_pi)).symm⟩

private lemma exists_index_eq_of_dvd_sigma_one_primeFactors {F r : ℕ} (hF : IsFriendOfTen F)
    (hr : r.Prime) (hcop9 : Nat.Coprime r 9) (hdvd_sigma : r ∣ σ 1 F) :
    r ∈ F.primeFactors := by
  have hr9F : r ∣ 9 * F := by
    rw [← hF.five_mul_sigma_one_eq]
    exact dvd_mul_of_dvd_right hdvd_sigma 5
  have hrF : r ∣ F := hcop9.dvd_of_dvd_mul_left hr9F
  exact Nat.mem_primeFactors.mpr ⟨hr, hrF, hF.ne_zero⟩

end Helpers

section MainExponentTheorems

/-- **Theorem 1.1** (`\label{thm1.1}`, lines 85–87, proved directly via Section 2.1, lines 208–224):
if $F = 5^{2a_1} \prod_{i \in I} p_i^{2a_i}$ ($p_1 = 5$) is a friend of $10$ with $1 \le a_1$,
$1 \le a_i$, and pairwise distinct primes $p_i \ge 7$, then not all $a_i$ are congruent to $13$
modulo $27$. -/
theorem not_all_half_exp_modEq_thirteen {ι : Type*} {I : Finset ι} {F a₁ : ℕ} {p a : ι → ℕ}
    (hF : IsFriendOfTen F) (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i))
    (ha₁ : 1 ≤ a₁) (hp : ∀ i ∈ I, (p i).Prime) (hp7 : ∀ i ∈ I, 7 ≤ p i)
    (hpinj : Set.InjOn p I) :
    ¬ (a₁ ≡ 13 [MOD 27] ∧ ∀ i ∈ I, a i ≡ 13 [MOD 27]) := by
  rintro ⟨ha₁_mod, ha_mod⟩
  have hp5 : ∀ i ∈ I, p i ≠ 5 := fun i hi ↦ by have := hp7 i hi; omega
  have hsig_eq := sigma_one_eq_prod_indexed hF hform ha₁ hp hp5 hpinj
  have h19_min : IsLeast {m : ℕ | 1 < m ∧ Odd m ∧ 5 ^ m ≡ 1 [MOD 19 ^ 1]} 9 := by
    refine isLeast_odd_modEq (by decide) (by decide) (by norm_num [Nat.ModEq])
      fun d hd1 hd9 hdodd ↦ ?_
    interval_cases d <;> norm_num [Nat.ModEq] at hdodd ⊢
  have h2a1_mod9 : 2 * a₁ + 1 ≡ 0 [MOD 9] := by
    rw [Nat.ModEq] at ha₁_mod ⊢
    omega
  have h19_sig5 : 19 ∣ σ 1 (5 ^ (2 * a₁)) :=
    (dvd_sigma_one_prime_pow_even_iff (by decide : Nat.Prime 19) Nat.prime_five
      (by decide) (by decide : 1 ≤ 1) ⟨one_dvd _, by decide⟩ h19_min a₁).mpr h2a1_mod9
  have h19_sigF : 19 ∣ σ 1 F := h19_sig5.trans ⟨∏ i ∈ I, σ 1 (p i ^ (2 * a i)), hsig_eq⟩
  obtain ⟨j, hj, hpj⟩ := exists_index_eq_of_dvd_sigma_one hF hform hp
    (by decide : Nat.Prime 19) (by decide) (by decide) h19_sigF
  have haj_mod := ha_mod j hj
  have h2aj_dvd27 : 27 ∣ 2 * a j + 1 := by
    rw [Nat.ModEq] at haj_mod
    omega
  obtain ⟨β, hβ_eq⟩ := h2aj_dvd27
  have hβ_pos : 1 ≤ β := by omega
  have h2aj_sub : 2 * a j = 27 * β - 1 := by omega
  have h27_sig19 : 27 ∣ σ 1 (p j ^ (2 * a j)) := by
    rw [hpj, h2aj_sub]
    exact twentySeven_dvd_sigma_one_nineteen_pow hβ_pos
  have h27_sigF : 27 ∣ σ 1 F := h27_sig19.trans (by
    rw [hsig_eq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _)
  exact hF.not_twentySeven_dvd_sigma_one hform ha₁ hp hp7 hpinj h27_sigF

/-- **Theorem 1.2** (`\label{thm1.2}`, lines 89–91, proved via Section 2.2, lines 226–228):
if $F = 5^{2a_1} \prod_{i \in I} p_i^{2a_i}$ ($p_1 = 5$) is a friend of $10$ with $1 \le a_1$,
$1 \le a_i$, and pairwise distinct primes $p_i \ge 7$, then not all $a_i$ are congruent to $1$
modulo $3$. -/
theorem not_all_half_exp_modEq_one {ι : Type*} {I : Finset ι} {F a₁ : ℕ} {p a : ι → ℕ}
    (hF : IsFriendOfTen F) (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i))
    (ha₁ : 1 ≤ a₁) (hp : ∀ i ∈ I, (p i).Prime) (hp7 : ∀ i ∈ I, 7 ≤ p i)
    (hpinj : Set.InjOn p I) :
    ¬ (a₁ ≡ 1 [MOD 3] ∧ ∀ i ∈ I, a i ≡ 1 [MOD 3]) := by
  classical
  rintro ⟨ha₁_mod, ha_mod⟩
  have hp5 : ∀ i ∈ I, p i ≠ 5 := fun i hi ↦ by have := hp7 i hi; omega
  have hsig_eq := sigma_one_eq_prod_indexed hF hform ha₁ hp hp5 hpinj
  have hsig_dvd : ∀ i ∈ I, σ 1 (p i ^ (2 * a i)) ∣ σ 1 F := fun i hi ↦ by
    rw [hsig_eq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  have hmod3_of_one : ∀ x : ℕ, x ≡ 1 [MOD 3] → 2 * x + 1 ≡ 0 [MOD 3] := by
    intro x hx
    change x % 3 = 1 % 3 at hx
    change (2 * x + 1) % 3 = 0 % 3
    omega
  have hmin3 : ∀ p q k : ℕ, q ^ 3 ≡ 1 [MOD p ^ k] →
      IsLeast {m : ℕ | 1 < m ∧ Odd m ∧ q ^ m ≡ 1 [MOD p ^ k]} 3 :=
    fun p q k hq3 ↦ isLeast_odd_modEq (by decide) (by decide) hq3 fun d hd1 hd3 hdodd ↦ by
      rcases hdodd with ⟨m, rfl⟩
      omega
  -- Step 1: 31 ∣ σ(5^{2 a₁}), so 31 = p j₂ for some j₂ ∈ I
  have h31_sig5 : 31 ∣ σ 1 (5 ^ (2 * a₁)) :=
    (dvd_sigma_one_prime_pow_even_iff (by decide : Nat.Prime 31) Nat.prime_five
      (by decide) (by decide : 1 ≤ 1) ⟨one_dvd _, by decide⟩
      (hmin3 31 5 1 (by decide)) a₁).mpr (hmod3_of_one a₁ ha₁_mod)
  obtain ⟨j₂, hj₂, hpj₂⟩ := exists_index_eq_of_dvd_sigma_one hF hform hp
    (by decide : Nat.Prime 31) (by decide) (by decide)
    (h31_sig5.trans ⟨∏ i ∈ I, σ 1 (p i ^ (2 * a i)), hsig_eq⟩)
  -- Step 2: 3 ∣ σ(31^{2 a_{j₂}}) and 331 ∣ σ(31^{2 a_{j₂}}), so 331 = p j₃ for some j₃ ∈ I
  have h3_sig31 : 3 ∣ σ 1 (31 ^ (2 * a j₂)) :=
    (dvd_sigma_one_prime_pow_even_iff Nat.prime_three (by decide : Nat.Prime 31)
      (by decide) (by decide : 1 ≤ 2) ⟨by decide, by decide⟩
      (hmin3 3 31 2 (by decide)) (a j₂)).mpr (hmod3_of_one (a j₂) (ha_mod j₂ hj₂))
  have h331_sig31 : 331 ∣ σ 1 (p j₂ ^ (2 * a j₂)) := by
    rw [hpj₂]
    exact (dvd_sigma_one_prime_pow_even_iff (by norm_num : Nat.Prime 331) (by decide : Nat.Prime 31)
      (by decide) (by decide : 1 ≤ 1) ⟨one_dvd _, by decide⟩
      (hmin3 331 31 1 (by decide)) (a j₂)).mpr (hmod3_of_one (a j₂) (ha_mod j₂ hj₂))
  obtain ⟨j₃, hj₃, hpj₃⟩ := exists_index_eq_of_dvd_sigma_one hF hform hp
    (by norm_num : Nat.Prime 331) (by decide) (by decide) (h331_sig31.trans (hsig_dvd j₂ hj₂))
  -- Step 3: 3 ∣ σ(331^{2 a_{j₃}}) and 7 ∣ σ(331^{2 a_{j₃}}), so 7 = p j₄ for some j₄ ∈ I
  have h3_sig331 : 3 ∣ σ 1 (331 ^ (2 * a j₃)) :=
    (dvd_sigma_one_prime_pow_even_iff Nat.prime_three (by norm_num : Nat.Prime 331)
      (by decide) (by decide : 1 ≤ 2) ⟨by decide, by decide⟩
      (hmin3 3 331 2 threeHundredThirtyOne_cube_modEq_nine) (a j₃)).mpr
      (hmod3_of_one (a j₃) (ha_mod j₃ hj₃))
  have h7_sig331 : 7 ∣ σ 1 (p j₃ ^ (2 * a j₃)) := by
    rw [hpj₃]
    exact (dvd_sigma_one_prime_pow_even_iff Nat.prime_seven (by norm_num : Nat.Prime 331)
      (by decide) (by decide : 1 ≤ 1) ⟨one_dvd _, by decide⟩
      (hmin3 7 331 1 threeHundredThirtyOne_cube_modEq_seven) (a j₃)).mpr
      (hmod3_of_one (a j₃) (ha_mod j₃ hj₃))
  obtain ⟨j₄, hj₄, hpj₄⟩ := exists_index_eq_of_dvd_sigma_one hF hform hp
    Nat.prime_seven (by decide) (by decide) (h7_sig331.trans (hsig_dvd j₃ hj₃))
  -- Step 4: 3 ∣ σ(7^{2 a_{j₄}})
  have h3_sig7 : 3 ∣ σ 1 (7 ^ (2 * a j₄)) :=
    (dvd_sigma_one_prime_pow_even_iff Nat.prime_three Nat.prime_seven
      (by decide) (by decide : 1 ≤ 2) ⟨by decide, by decide⟩
      (hmin3 3 7 2 (by decide)) (a j₄)).mpr (hmod3_of_one (a j₄) (ha_mod j₄ hj₄))
  -- Step 5: j₂, j₃, j₄ are pairwise distinct because p j₂ = 31, p j₃ = 331, p j₄ = 7,
  -- so 27 = 3 * 3 * 3 divides ∏ i ∈ I, σ(p i^{2 a i}) ∣ σ(F), contradicting 9 ∥ σ(F).
  have hj23 : j₂ ≠ j₃ := fun h ↦ by have : p j₂ = p j₃ := congrArg p h; omega
  have hj24 : j₂ ≠ j₄ := fun h ↦ by have : p j₂ = p j₄ := congrArg p h; omega
  have hj34 : j₃ ≠ j₄ := fun h ↦ by have : p j₃ = p j₄ := congrArg p h; omega
  have hsub : ({j₂, j₃, j₄} : Finset ι) ⊆ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hj₂
    · exact hj₃
    · exact hj₄
  have hprod3_dvd :
      (σ 1 (p j₂ ^ (2 * a j₂)) * (σ 1 (p j₃ ^ (2 * a j₃)) * σ 1 (p j₄ ^ (2 * a j₄)))) ∣
        ∏ i ∈ I, σ 1 (p i ^ (2 * a i)) := by
    have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun i ↦ σ 1 (p i ^ (2 * a i))) hsub
    rw [Finset.prod_insert (by simp [hj23, hj24]),
      Finset.prod_insert (by simp [hj34]), Finset.prod_singleton] at h1
    exact h1
  have h27_prod3 : 27 ∣
      σ 1 (p j₂ ^ (2 * a j₂)) * (σ 1 (p j₃ ^ (2 * a j₃)) * σ 1 (p j₄ ^ (2 * a j₄))) := by
    rw [hpj₂, hpj₃, hpj₄]
    obtain ⟨u, hu⟩ := h3_sig31
    obtain ⟨v, hv⟩ := h3_sig331
    obtain ⟨w, hw⟩ := h3_sig7
    exact ⟨u * v * w, by rw [hu, hv, hw]; ring⟩
  have h27_sigF : 27 ∣ σ 1 F :=
    h27_prod3.trans (hprod3_dvd.trans ⟨σ 1 (5 ^ (2 * a₁)), by rw [hsig_eq, mul_comm]⟩)
  exact hF.not_twentySeven_dvd_sigma_one hform ha₁ hp hp7 hpinj h27_sigF

/-- Contrapositive deduction of Theorem 1.1 from Theorem 1.2 (Section 1, line 88):
since $a \equiv 13 \pmod{27}$ implies $a \equiv 1 \pmod 3$, Theorem 1.1 follows immediately
from `not_all_half_exp_modEq_one`. -/
theorem not_all_half_exp_modEq_thirteen_of_thm1_2 {ι : Type*} {I : Finset ι} {F a₁ : ℕ}
    {p a : ι → ℕ} (hF : IsFriendOfTen F)
    (hform : F = 5 ^ (2 * a₁) * ∏ i ∈ I, p i ^ (2 * a i))
    (ha₁ : 1 ≤ a₁) (hp : ∀ i ∈ I, (p i).Prime) (hp7 : ∀ i ∈ I, 7 ≤ p i)
    (hpinj : Set.InjOn p I) :
    ¬ (a₁ ≡ 13 [MOD 27] ∧ ∀ i ∈ I, a i ≡ 13 [MOD 27]) := by
  rintro ⟨ha₁_mod, ha_mod⟩
  refine not_all_half_exp_modEq_one hF hform ha₁ hp hp7 hpinj ⟨?_, fun i hi ↦ ?_⟩
  · rw [Nat.ModEq] at ha₁_mod ⊢
    omega
  · have h := ha_mod i hi
    rw [Nat.ModEq] at h ⊢
    omega

/-- Canonical `F.primeFactors` form of **Theorem 1.2**: for any friend $F$ of
$10$, not all half-exponents $v_p(F) / 2$ ($p \in F.\mathrm{primeFactors}$) are congruent to $1$
modulo $3$. -/
theorem not_all_half_exp_modEq_one_of_isFriendOfTen {F : ℕ} (hF : IsFriendOfTen F) :
    ¬ ∀ p ∈ F.primeFactors, F.factorization p / 2 ≡ 1 [MOD 3] := by
  intro hall
  have hF0 : F ≠ 0 := hF.ne_zero
  have hsq : IsSquare F := hF.isSquare
  have h5mem : 5 ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hF.five_dvd, hF0⟩
  have hfac_even : ∀ p ∈ F.primeFactors, Even (F.factorization p) := by
    intro p _
    obtain ⟨r, rfl⟩ := hsq
    rw [← sq, Nat.factorization_pow]
    exact even_two_mul _
  have hfac_eq : ∀ p ∈ F.primeFactors, F.factorization p = 2 * (F.factorization p / 2) := by
    intro p hp
    obtain ⟨m, hm⟩ := hfac_even p hp
    omega
  have hmod3 : ∀ p ∈ F.primeFactors, 2 * (F.factorization p / 2) + 1 ≡ 0 [MOD 3] := by
    intro p hp
    have h := hall p hp
    change F.factorization p / 2 % 3 = 1 % 3 at h
    change (2 * (F.factorization p / 2) + 1) % 3 = 0 % 3
    omega
  have hmin3 : ∀ p q k : ℕ, q ^ 3 ≡ 1 [MOD p ^ k] →
      IsLeast {m : ℕ | 1 < m ∧ Odd m ∧ q ^ m ≡ 1 [MOD p ^ k]} 3 :=
    fun p q k hq3 ↦ isLeast_odd_modEq (by decide) (by decide) hq3 fun d hd1 hd3 hdodd ↦ by
      rcases hdodd with ⟨m, rfl⟩
      omega
  have hsig_dvd : ∀ p ∈ F.primeFactors, σ 1 (p ^ (2 * (F.factorization p / 2))) ∣ σ 1 F := by
    intro p hp
    rw [← hfac_eq p hp]
    exact Nat.sigma_one_prime_pow_factorization_dvd hp
  have h31_sig5 : 31 ∣ σ 1 (5 ^ (2 * (F.factorization 5 / 2))) :=
    (dvd_sigma_one_prime_pow_even_iff (by decide : Nat.Prime 31) Nat.prime_five
      (by decide) (by decide : 1 ≤ 1) ⟨one_dvd _, by decide⟩
      (hmin3 31 5 1 (by decide)) _).mpr (hmod3 5 h5mem)
  have h31_mem : 31 ∈ F.primeFactors :=
    exists_index_eq_of_dvd_sigma_one_primeFactors hF (by decide) (by decide)
      (h31_sig5.trans (hsig_dvd 5 h5mem))
  have h3_sig31 : 3 ∣ σ 1 (31 ^ (2 * (F.factorization 31 / 2))) :=
    (dvd_sigma_one_prime_pow_even_iff Nat.prime_three (by decide : Nat.Prime 31)
      (by decide) (by decide : 1 ≤ 2) ⟨by decide, by decide⟩
      (hmin3 3 31 2 (by decide)) _).mpr (hmod3 31 h31_mem)
  have h331_sig31 : 331 ∣ σ 1 (31 ^ (2 * (F.factorization 31 / 2))) :=
    (dvd_sigma_one_prime_pow_even_iff (by norm_num : Nat.Prime 331) (by decide : Nat.Prime 31)
      (by decide) (by decide : 1 ≤ 1) ⟨one_dvd _, by decide⟩
      (hmin3 331 31 1 (by decide)) _).mpr (hmod3 31 h31_mem)
  have h331_mem : 331 ∈ F.primeFactors :=
    exists_index_eq_of_dvd_sigma_one_primeFactors hF (by norm_num : Nat.Prime 331) (by decide)
      (h331_sig31.trans (hsig_dvd 31 h31_mem))
  have h3_sig331 : 3 ∣ σ 1 (331 ^ (2 * (F.factorization 331 / 2))) :=
    (dvd_sigma_one_prime_pow_even_iff Nat.prime_three (by norm_num : Nat.Prime 331)
      (by decide) (by decide : 1 ≤ 2) ⟨by decide, by decide⟩
      (hmin3 3 331 2 threeHundredThirtyOne_cube_modEq_nine) _).mpr (hmod3 331 h331_mem)
  have h7_sig331 : 7 ∣ σ 1 (331 ^ (2 * (F.factorization 331 / 2))) :=
    (dvd_sigma_one_prime_pow_even_iff Nat.prime_seven (by norm_num : Nat.Prime 331)
      (by decide) (by decide : 1 ≤ 1) ⟨one_dvd _, by decide⟩
      (hmin3 7 331 1 threeHundredThirtyOne_cube_modEq_seven) _).mpr (hmod3 331 h331_mem)
  have h7_mem : 7 ∈ F.primeFactors :=
    exists_index_eq_of_dvd_sigma_one_primeFactors hF Nat.prime_seven (by decide)
      (h7_sig331.trans (hsig_dvd 331 h331_mem))
  have h3_sig7 : 3 ∣ σ 1 (7 ^ (2 * (F.factorization 7 / 2))) :=
    (dvd_sigma_one_prime_pow_even_iff Nat.prime_three Nat.prime_seven
      (by decide) (by decide : 1 ≤ 2) ⟨by decide, by decide⟩
      (hmin3 3 7 2 (by decide)) _).mpr (hmod3 7 h7_mem)
  have hsub : ({31, 331, 7} : Finset ℕ) ⊆ F.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h31_mem
    · exact h331_mem
    · exact h7_mem
  have hprod_dvd :
      (∏ q ∈ ({31, 331, 7} : Finset ℕ), σ 1 (q ^ F.factorization q)) ∣ σ 1 F := by
    rw [Nat.sigma_one_eq_prod_primeFactors hF0]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun q ↦ σ 1 (q ^ F.factorization q)) hsub
  have h27_sigF : 27 ∣ σ 1 F := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      hfac_eq 31 h31_mem, hfac_eq 331 h331_mem, hfac_eq 7 h7_mem] at hprod_dvd
    obtain ⟨u, hu⟩ := h3_sig31
    obtain ⟨v, hv⟩ := h3_sig331
    obtain ⟨w, hw⟩ := h3_sig7
    exact (show 27 ∣ σ 1 (31 ^ (2 * (F.factorization 31 / 2))) *
      (σ 1 (331 ^ (2 * (F.factorization 331 / 2))) *
        σ 1 (7 ^ (2 * (F.factorization 7 / 2)))) from
      ⟨u * v * w, by rw [hu, hv, hw]; ring⟩).trans hprod_dvd
  have h9F : 27 ∣ 9 * F := by
    rw [← hF.five_mul_sigma_one_eq]
    exact dvd_mul_of_dvd_right h27_sigF 5
  have h3F : 3 ∣ F := by omega
  have h_all_dvd : 9 * 25 * 961 ∣ F := by
    have h9 : 9 ∣ F := by
      have h := hfac_eq 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3F, hF0⟩)
      have hpos : 1 ≤ F.factorization 3 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three hF0 h3F
      exact (show (9 : ℕ) = 3 ^ 2 from rfl) ▸
        (pow_dvd_pow 3 (by omega : 2 ≤ F.factorization 3)).trans (Nat.ordProj_dvd F 3)
    have h25 : 25 ∣ F := by
      have h := hfac_eq 5 h5mem
      have hpos : 1 ≤ F.factorization 5 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_five hF0 hF.five_dvd
      exact (show (25 : ℕ) = 5 ^ 2 from rfl) ▸
        (pow_dvd_pow 5 (by omega : 2 ≤ F.factorization 5)).trans (Nat.ordProj_dvd F 5)
    have h961 : 961 ∣ F := by
      have h31dvd : 31 ∣ F := Nat.dvd_of_mem_primeFactors h31_mem
      have h := hfac_eq 31 h31_mem
      have hpos : 1 ≤ F.factorization 31 :=
        Nat.Prime.factorization_pos_of_dvd (by decide) hF0 h31dvd
      exact (show (961 : ℕ) = 31 ^ 2 from rfl) ▸
        (pow_dvd_pow 31 (by omega : 2 ≤ F.factorization 31)).trans (Nat.ordProj_dvd F 31)
    exact (show Nat.Coprime (9 * 25) 961 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 9 25 by decide).mul_dvd_of_dvd_of_dvd h9 h25) h961
  have h9_ab : (9 : ℕ).abundancyIndex = 13 / 9 := by decide +kernel
  have h25_ab : (25 : ℕ).abundancyIndex = 31 / 25 := by decide +kernel
  have h961_ab : (961 : ℕ).abundancyIndex = 993 / 961 := by
    rw [Nat.abundancyIndex_eq_sigma_one_div, show (961 : ℕ) = 31 ^ 2 from rfl,
      ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hab_prod : (9 * 25 * 961 : ℕ).abundancyIndex = 133393 / 72075 := by
    rw [(show Nat.Coprime (9 * 25) 961 by decide).abundancyIndex_mul,
      (show Nat.Coprime 9 25 by decide).abundancyIndex_mul, h9_ab, h25_ab, h961_ab]
    norm_num
  have hle := Nat.abundancyIndex_le_of_dvd hF0 h_all_dvd
  rw [hF.abundancyIndex_eq, hab_prod] at hle
  norm_num at hle

/-- Canonical `F.primeFactors` form of **Theorem 1.1**: for any friend $F$ of
$10$, not all half-exponents $v_p(F) / 2$ ($p \in F.\mathrm{primeFactors}$) are congruent to $13$
modulo $27$. -/
theorem not_all_half_exp_modEq_thirteen_of_isFriendOfTen {F : ℕ} (hF : IsFriendOfTen F) :
    ¬ ∀ p ∈ F.primeFactors, F.factorization p / 2 ≡ 13 [MOD 27] := by
  intro hall
  refine not_all_half_exp_modEq_one_of_isFriendOfTen hF fun p hp ↦ ?_
  have h := hall p hp
  rw [Nat.ModEq] at h ⊢
  omega

/-- Corollary of Theorem 1.2 (Section 1, line 92): for any friend $F$ of $10$, not all
half-exponents $v_p(F) / 2$ equal $1$. -/
theorem not_all_half_exp_eq_one {F : ℕ} (hF : IsFriendOfTen F) :
    ¬ ∀ p ∈ F.primeFactors, F.factorization p / 2 = 1 := by
  intro hall
  exact not_all_half_exp_modEq_one_of_isFriendOfTen hF fun p hp ↦ by rw [hall p hp]

/-- Corollary of Theorem 1.2 (Section 1, line 92): every friend $F$ of $10$ has a prime factor
$p$ whose half-exponent is at least $2$ (so $p^4 \mid F$, i.e., the square-root core of $F$ is
non-squarefree). -/
theorem exists_primeFactor_four_le_factorization {F : ℕ} (hF : IsFriendOfTen F) :
    ∃ p ∈ F.primeFactors, 2 ≤ F.factorization p / 2 ∧ 4 ≤ F.factorization p := by
  have hnot := not_all_half_exp_eq_one hF
  push Not at hnot
  obtain ⟨p, hp, hne1⟩ := hnot
  have hF0 : F ≠ 0 := hF.ne_zero
  have hpos : 1 ≤ F.factorization p :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hF0
      (Nat.dvd_of_mem_primeFactors hp)
  have heven : Even (F.factorization p) := by
    obtain ⟨r, rfl⟩ := hF.isSquare
    rw [← sq, Nat.factorization_pow]
    exact even_two_mul _
  obtain ⟨m, hm⟩ := heven
  refine ⟨p, hp, ?_, ?_⟩ <;> omega

end MainExponentTheorems

end Papers.arxiv_2504_08295
