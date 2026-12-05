module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of Erd\H{o}s'
   problems about unimodularity", arXiv:2501.10333, https://arxiv.org/abs/2501.10333. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10333.DeltaComparison

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes

/-!
# Superpolynomially Many Local Maxima of $(\delta_1(n, m))_{m \ge n + 2}$

This module formalizes Section 2, Theorem 2 of Stijn Cambie's *Resolution of Erdős' problems
about unimodularity* (`arXiv:2501.10333`), establishing under standard Lean axioms that the
sequence $(\delta_1(n, m))_{m \ge n + 2}$ has $\omega(\exp(n^c))$ plateau local maxima for a
fixed constant $c > 0$, and in particular fails to be unimodal for all sufficiently large $n$:

- **Strict drop at $2 p$**: for $n \ge 2$ and every prime $p > n$,
  $\delta_1(n, 2 p + 1) < \delta_1(n, 2 p)$ (`divisorIooDensity_one_two_mul_prime_succ_lt`).
- **Strict rise at primes $p \asymp \exp(3 n^{1/2})$**: combining
  `divisorIooDensity_one_lt_zero_half_pow` with the prime-extension recursion
  `divisorIooDensity_succ_prime_succ`, we obtain $\delta_1(n, p) < \delta_1(n, p + 1)$ for
  all primes $p \in [\exp(3 n^{1/2}), 2 \exp(3 n^{1/2})]$ when $n$ is large
  (`divisorIooDensity_one_prime_succ_gt_half_pow`).
- **Alternating prime chains**: using `Nat.exists_prime_gt_and_le_add_rpow` with exponent
  $\theta = 2 / 3$, we construct $\ge \frac{1}{11} \exp(n^{1/2})$ alternating prime pairs
  $\exp(3 n^{1/2}) < p_0 < 2 q_0 < p_1 < \dots < 2 q_{r - 1} \le 2 \exp(3 n^{1/2})$,
  producing at least $\frac{1}{11} \exp(n^{1/2})$ distinct plateau local maxima via
  `exists_isSeqPlateauPeak_Icc` and `finite_peaks_divisorIooDensity_one`
  (`eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one`).
- **Superexponential peak growth and eventual non-unimodality**:
  `tendsto_peaks_div_exp_divisorIooDensity_one` (with $c = 1 / 4$) and
  `eventually_not_isSeqUnimodal_divisorIooDensity`.

## Main declarations

- `Papers.arxiv_2501_10333.divisorIooDensity_one_two_mul_prime_succ_lt`
- `Papers.arxiv_2501_10333.divisorIooDensity_one_prime_succ_gt_half_pow`
- `Papers.arxiv_2501_10333.eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one`
- `Papers.arxiv_2501_10333.tendsto_peaks_div_exp_divisorIooDensity_one`
- `Papers.arxiv_2501_10333.eventually_not_isSeqUnimodal_divisorIooDensity`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:main}`,
lines 176–219): Theorem 2 and the proof of $\omega(\exp(n^c))$ local maxima via alternating
primes $p_i$ and $2 q_i$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10333

open Filter Finset

section StepInequalities

/-- For $n \ge 2$ and every prime $p > n$, extending the interval $(n, 2 p)$ by $2 p$ strictly
decreases the density of integers with a single divisor in the interval:
$\delta_1(n, 2 p + 1) < \delta_1(n, 2 p)$. -/
theorem divisorIooDensity_one_two_mul_prime_succ_lt {n p : ℕ} (hn : 2 ≤ n)
    (hp : Nat.Prime p) (hnp : n < p) :
    divisorIooDensity 1 n (2 * p + 1) < divisorIooDensity 1 n (2 * p) := by
  let L : ℕ := (Ioo n (2 * p + 1)).lcm id
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun d hd ↦ by
    have := (mem_Ioo.mp hd).1
    dsimp only [id]
    omega)
  have hdvd_succ : ∀ d ∈ Ioo n (2 * p + 1), d ∣ L := fun _ hd ↦ dvd_lcm hd
  have hdvd_base : ∀ d ∈ Ioo n (2 * p), d ∣ L := fun d hd ↦
    dvd_lcm (mem_Ioo.mpr ⟨(mem_Ioo.mp hd).1, by have := (mem_Ioo.mp hd).2; omega⟩)
  rw [divisorIooDensity_eq_card_div_of_dvd_all hL hdvd_succ 1,
    divisorIooDensity_eq_card_div_of_dvd_all hL hdvd_base 1]
  refine div_lt_div_of_pos_right (Nat.cast_lt.mpr ?_) (Nat.cast_pos.mpr hL)
  set A : Finset ℕ := (Icc 1 L).filter (fun x ↦ divisorIooCount n (2 * p + 1) x = 1)
  set B : Finset ℕ := (Icc 1 L).filter (fun x ↦ divisorIooCount n (2 * p) x = 1)
  have hsub : A ⊆ B := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxIcc, hcnt⟩
    have hndvd : ¬ 2 * p ∣ x := by
      intro h2px
      have hpair : ({p, 2 * p} : Finset ℕ) ⊆ (Ioo n (2 * p + 1)).filter (· ∣ x) := by
        intro d hd
        rcases mem_insert.mp hd with hdp | hd2
        · rw [hdp]
          exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hnp, by omega⟩, (dvd_mul_left p 2).trans h2px⟩
        · rw [mem_singleton.mp hd2]
          exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, Nat.lt_succ_self (2 * p)⟩, h2px⟩
      have hcard2 : 2 ≤ ((Ioo n (2 * p + 1)).filter (· ∣ x)).card := by
        simpa [card_pair (by omega : p ≠ 2 * p)] using card_le_card hpair
      rw [divisorIooCount_def] at hcnt
      omega
    refine mem_filter.mpr ⟨hxIcc, ?_⟩
    rw [divisorIooCount_succ_right (by omega : n < 2 * p) x,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), add_zero] at hcnt
    exact hcnt
  have hcnt_2p : divisorIooCount n (2 * p) (2 * p) = 1 := by
    rw [divisorIooCount_def]
    have hfilt : (Ioo n (2 * p)).filter (· ∣ 2 * p) = {p} := by
      ext d
      simp only [mem_filter, mem_Ioo, mem_singleton]
      refine ⟨fun ⟨⟨hnd, hd2p⟩, hdvd⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hpd : p ∣ d
        · rcases hpd with ⟨k, rfl⟩
          have hk2 : k ∣ 2 := (mul_dvd_mul_iff_left hp.ne_zero).mp (mul_comm 2 p ▸ hdvd)
          have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p * k)
          have hk_lt : k < 2 := by nlinarith
          have hk1 : k = 1 := by omega
          rw [hk1, mul_one]
        · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
          have hd2 : d ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
          have hd_le2 : d ≤ 2 := Nat.le_of_dvd two_pos hd2
          omega
      · rw [h]
        exact ⟨⟨hnp, by omega⟩, dvd_mul_left p 2⟩
    rw [hfilt, card_singleton]
  have h2p_mem_B : 2 * p ∈ B := by
    have h2p_dvd_L : 2 * p ∣ L := hdvd_succ (2 * p) (mem_Ioo.mpr ⟨by omega, Nat.lt_succ_self _⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_of_dvd hL h2p_dvd_L⟩, hcnt_2p⟩
  have h2p_not_A : 2 * p ∉ A := by
    intro hmem
    have hcnt := (mem_filter.mp hmem).2
    rw [divisorIooCount_succ_right (by omega : n < 2 * p) (2 * p),
      ite_eq_left_iff.mpr (fun h ↦ absurd dvd_rfl h), hcnt_2p] at hcnt
    omega
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
  rw [heq] at h2p_not_A
  exact h2p_not_A h2p_mem_B

private lemma nine_half_mul_le_exp_three_sqrt (n : ℕ) :
    (9 / 2 : ℝ) * (n : ℝ) ≤ Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  have h := Real.pow_div_factorial_le_exp (3 * Real.sqrt (n : ℝ)) (by positivity) 2
  have hsq : (3 * Real.sqrt (n : ℝ)) ^ 2 = 9 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hsq, hfac] at h
  linarith

/-- For sufficiently large $n$ and every prime $p \in [\exp(3 n^{1/2}), 2 \exp(3 n^{1/2})]$,
extending the interval $(n, p)$ by $p$ strictly increases the density of integers with a single
divisor in the interval: $\delta_1(n, p) < \delta_1(n, p + 1)$. -/
theorem divisorIooDensity_one_prime_succ_gt_half_pow :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ (p : ℝ) →
      (p : ℝ) ≤ 2 * Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) →
      divisorIooDensity 1 n p < divisorIooDensity 1 n (p + 1) := by
  obtain ⟨N₁, hN₁⟩ :=
    divisorIooDensity_one_lt_zero_half_pow (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 2)
  refine ⟨max N₁ 1, fun n hn p hp hp_lo hp_hi ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hexp_ge : (9 / 2 : ℝ) * (n : ℝ) ≤ Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
    nine_half_mul_le_exp_three_sqrt n
  have hnp : n < p := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact_mod_cast (by linarith : (n : ℝ) < (p : ℝ))
  have hm_lo : (1 / 2 : ℝ) * Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ ((p - 1 : ℕ) : ℝ) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    linarith
  have hm_hi : ((p - 1 : ℕ) : ℝ) ≤ 2 * Real.exp (3 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    linarith
  have hlt := hN₁ n hn_N1 (p - 1) hm_lo hm_hi
  rw [Nat.sub_add_cancel hp.one_le] at hlt
  rw [divisorIooDensity_succ_prime_succ 0 hp hnp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcomb : ((p - 1 : ℝ) / (p : ℝ)) * divisorIooDensity 1 n p +
      (1 / (p : ℝ)) * divisorIooDensity 1 n p = divisorIooDensity 1 n p := by
    field_simp [hp_pos.ne']
    ring
  have hmul : (1 / (p : ℝ)) * divisorIooDensity 1 n p < (1 / (p : ℝ)) * divisorIooDensity 0 n p :=
    mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hp_pos)
  linarith

end StepInequalities

section AlternatingPrimeChain

private lemma exists_prime_pair_step {X₀ x₀ u : ℝ} (hx₀1 : 1 ≤ x₀) (hx₀X : 2 * X₀ ≤ x₀)
    (hprime : ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (2 / 3 : ℝ))
    (hu_lo : x₀ ≤ u) (hu_hi : u ≤ 2 * x₀) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ u < (p : ℝ) ∧ p < 2 * q ∧
      (2 * q : ℝ) ≤ u + 6 * x₀ ^ (2 / 3 : ℝ) := by
  have hx₀_pos : 0 < x₀ := by linarith
  have hX₀_pos : 0 ≤ X₀ ∨ X₀ < 0 := le_or_gt 0 X₀
  have h2rpow : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have h2x₀_rpow : (2 * x₀) ^ (2 / 3 : ℝ) ≤ 2 * x₀ ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow zero_le_two hx₀_pos.le]
    exact mul_le_mul_of_nonneg_right h2rpow (Real.rpow_nonneg hx₀_pos.le _)
  have hx₀_rpow_le : x₀ ^ (2 / 3 : ℝ) ≤ x₀ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx₀1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hu_ge_X₀ : X₀ ≤ u := by linarith [hx₀X, hu_lo, hx₀_pos]
  obtain ⟨p, hp_pr, hup, hp_hi⟩ := hprime u hu_ge_X₀
  have hu_rpow : u ^ (2 / 3 : ℝ) ≤ 2 * x₀ ^ (2 / 3 : ℝ) :=
    (Real.rpow_le_rpow (by linarith) hu_hi (by norm_num)).trans h2x₀_rpow
  have hp_le_4x₀ : (p : ℝ) ≤ 4 * x₀ := by linarith
  have hp2_ge_X₀ : X₀ ≤ (p : ℝ) / 2 := by linarith
  obtain ⟨q, hq_pr, hp2q, hq_hi⟩ := hprime ((p : ℝ) / 2) hp2_ge_X₀
  have hp2_rpow : ((p : ℝ) / 2) ^ (2 / 3 : ℝ) ≤ 2 * x₀ ^ (2 / 3 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) (by linarith : (p : ℝ) / 2 ≤ 2 * x₀)
      (by norm_num)).trans h2x₀_rpow
  have hp_lt_2q : p < 2 * q := by
    have : (p : ℝ) < ((2 * q : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨p, q, hp_pr, hq_pr, hup, hp_lt_2q, ?_⟩
  linarith

private lemma exists_alternating_prime_chain {X₀ x₀ : ℝ} (hx₀1 : 1 ≤ x₀) (hx₀X : 2 * X₀ ≤ x₀)
    (hprime : ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (2 / 3 : ℝ)) :
    ∀ r : ℕ, 6 * (r : ℝ) * x₀ ^ (2 / 3 : ℝ) ≤ x₀ →
      ∃ p q : ℕ → ℕ,
        (∀ j < r, Nat.Prime (p j) ∧ Nat.Prime (q j)) ∧
        (∀ j < r, x₀ < (p j : ℝ) ∧ p j < 2 * q j ∧
          (2 * q j : ℝ) ≤ x₀ + 6 * ((j + 1 : ℕ) : ℝ) * x₀ ^ (2 / 3 : ℝ)) ∧
        (∀ j, j + 1 < r → 2 * q j < p (j + 1)) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    have hrpow_nn : 0 ≤ x₀ ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hr_prev : 6 * (r : ℝ) * x₀ ^ (2 / 3 : ℝ) ≤ x₀ := by
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hr
      nlinarith
    obtain ⟨p, q, hpr, hbd, hord⟩ := ih hr_prev
    let u : ℝ := if r = 0 then x₀ else (2 * q (r - 1) : ℝ)
    have hu_lo : x₀ ≤ u := by
      dsimp only [u]
      split_ifs with hr0
      · exact le_rfl
      · have hprev := hbd (r - 1) (by omega)
        have hlt : (p (r - 1) : ℝ) < (2 * q (r - 1) : ℝ) := by
          exact_mod_cast hprev.2.1
        linarith [hprev.1]
    have hu_le : u ≤ x₀ + 6 * (r : ℝ) * x₀ ^ (2 / 3 : ℝ) := by
      dsimp only [u]
      split_ifs with hr0
      · subst hr0; simp
      · have hprev := hbd (r - 1) (by omega)
        have hsub : r - 1 + 1 = r := by omega
        simpa only [hsub] using hprev.2.2
    have hu_hi : u ≤ 2 * x₀ := by linarith
    obtain ⟨p_new, q_new, hp_new, hq_new, hup, hpq_new, h2q_new⟩ :=
      exists_prime_pair_step hx₀1 hx₀X hprime hu_lo hu_hi
    let p' : ℕ → ℕ := fun j ↦ if j = r then p_new else p j
    let q' : ℕ → ℕ := fun j ↦ if j = r then q_new else q j
    refine ⟨p', q', fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [p', q']
      split_ifs with heq
      · exact ⟨hp_new, hq_new⟩
      · exact hpr j (by omega)
    · dsimp only [p', q']
      split_ifs with heq
      · rw [heq]
        refine ⟨lt_of_le_of_lt hu_lo hup, hpq_new, ?_⟩
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
      · exact hbd j (by omega)
    · dsimp only [p', q']
      have hj_ne : j ≠ r := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne)]
      split_ifs with heq
      · have hr0 : r ≠ 0 := by omega
        have hj_eq : j = r - 1 := by omega
        have hu_eq : u = (2 * q j : ℝ) := by
          dsimp only [u]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), hj_eq]
        have hlt_r : ((2 * q j : ℕ) : ℝ) < (p_new : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hlt_r
      · exact hord j (by omega)

end AlternatingPrimeChain

section MainTheorems

/-- Exponential lower bound on the number of plateau local maxima of
$(\delta_1(n, m))_{m \ge n + 2}$: eventually in $n$, there are at least
$\frac{1}{11} \exp(n^{1/2})$ distinct plateau local maxima. -/
theorem eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one :
    ∀ᶠ n : ℕ in atTop,
      (1 / 11 : ℝ) * Real.exp ((n : ℝ) ^ (1 / 2 : ℝ)) ≤
        ({k : ℕ |
          IsSeqPlateauPeak (fun m ↦ divisorIooDensity 1 n (m + (n + 2))) k}.ncard : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := divisorIooDensity_one_prime_succ_gt_half_pow
  obtain ⟨X₀, hX₀2, hprime⟩ :=
    Nat.exists_prime_gt_and_le_add_rpow (θ := 2 / 3) (by norm_num) (by norm_num)
  rw [eventually_atTop]
  refine ⟨max (max N₁ 196) ⌈(2 * X₀) ^ 2⌉₊, fun n hn ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn196 : 196 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hnX : ⌈(2 * X₀) ^ 2⌉₊ ≤ n := (le_max_right _ _).trans hn
  set s : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  have hs_eq : s = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hs_ge14 : 14 ≤ s := by
    rw [hs_eq]
    have h196 : (14 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn196
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)] using Real.sqrt_le_sqrt h196
  have hs_ge_2X₀ : 2 * X₀ ≤ s := by
    rw [hs_eq]
    have hsq : (2 * X₀) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnX)
    simpa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * X₀)] using Real.sqrt_le_sqrt hsq
  set x₀ : ℝ := Real.exp (3 * s)
  have hx₀X : 2 * X₀ ≤ x₀ := by
    have hadd := Real.add_one_le_exp (3 * s)
    linarith
  have hx₀1 : 1 ≤ x₀ := by linarith
  have hx₀_rpow_two_thirds : x₀ ^ (2 / 3 : ℝ) = Real.exp (2 * s) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hx₀_rpow_one_third : x₀ ^ (1 / 3 : ℝ) = Real.exp s := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hx₀_split : Real.exp s * x₀ ^ (2 / 3 : ℝ) = x₀ := by
    rw [hx₀_rpow_two_thirds, ← Real.exp_add]
    congr 1
    ring
  set r : ℕ := ⌊Real.exp s / 6⌋₊
  have hr_bound : 6 * (r : ℝ) * x₀ ^ (2 / 3 : ℝ) ≤ x₀ := by
    have hr_le : (r : ℝ) ≤ Real.exp s / 6 := Nat.floor_le (by positivity)
    have h6r : 6 * (r : ℝ) ≤ Real.exp s := by linarith
    have hnn : 0 ≤ x₀ ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
    exact (mul_le_mul_of_nonneg_right h6r hnn).trans_eq hx₀_split
  obtain ⟨p, q, hpr, hbd, hord⟩ := exists_alternating_prime_chain hx₀1 hx₀X hprime r hr_bound
  have hexp_ge : (9 / 2 : ℝ) * (n : ℝ) ≤ x₀ := nine_half_mul_le_exp_three_sqrt n
  let a : ℕ → ℝ := fun m ↦ divisorIooDensity 1 n (m + (n + 2))
  have hpeak_ex : ∀ j < r,
      ∃ k ∈ Set.Icc (p j + 1 - (n + 2)) (2 * q j - (n + 2)), IsSeqPlateauPeak a k := by
    intro j hj
    have ⟨hp_pr, hq_pr⟩ := hpr j hj
    have ⟨hxp, hp2q, h2q_hi⟩ := hbd j hj
    have h2q_le_2x₀ : (2 * q j : ℝ) ≤ 2 * x₀ := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj
      have hnn : 0 ≤ x₀ ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
      have hmul : 6 * ((j + 1 : ℕ) : ℝ) * x₀ ^ (2 / 3 : ℝ) ≤ 6 * (r : ℝ) * x₀ ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      linarith
    have hp_le_2x₀ : (p j : ℝ) ≤ 2 * x₀ := by
      have hp_lt_2q_r : (p j : ℝ) < (2 * q j : ℝ) := by exact_mod_cast hp2q
      linarith
    have hn2_lt_p : n + 2 < p j := by
      have hn_r : (196 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn196
      have : ((n + 2 : ℕ) : ℝ) < (p j : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hn_lt_q : n < q j := by
      have hn_r : (196 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn196
      have hlt : (p j : ℝ) < (2 * q j : ℝ) := by exact_mod_cast hp2q
      have : (n : ℝ) < (q j : ℝ) := by linarith
      exact_mod_cast this
    have hrise : a (p j + 1 - (n + 2) - 1) < a (p j + 1 - (n + 2)) := by
      dsimp only [a]
      rw [show p j + 1 - (n + 2) - 1 + (n + 2) = p j by omega,
        show p j + 1 - (n + 2) + (n + 2) = p j + 1 by omega]
      exact hN₁ n hn_N1 (p j) hp_pr hxp.le hp_le_2x₀
    have hdrop : a (2 * q j - (n + 2) + 1) < a (2 * q j - (n + 2)) := by
      dsimp only [a]
      rw [show 2 * q j - (n + 2) + 1 + (n + 2) = 2 * q j + 1 by omega,
        show 2 * q j - (n + 2) + (n + 2) = 2 * q j by omega]
      exact divisorIooDensity_one_two_mul_prime_succ_lt (by omega) hq_pr hn_lt_q
    exact exists_isSeqPlateauPeak_Icc (by omega) (by omega) hrise hdrop
  classical
  let pk : ℕ → ℕ := fun j ↦ if h : j < r then (hpeak_ex j h).choose else 0
  have hpk_spec : ∀ j (hj : j < r),
      pk j ∈ Set.Icc (p j + 1 - (n + 2)) (2 * q j - (n + 2)) ∧ IsSeqPlateauPeak a (pk j) := by
    intro j hj
    dsimp only [pk]
    split_ifs
    exact (hpeak_ex j hj).choose_spec
  have hpk_step : ∀ j, j + 1 < r → pk j < pk (j + 1) := by
    intro j hj
    have h1 := (hpk_spec j (by omega)).1.2
    have h2 := (hpk_spec (j + 1) hj).1.1
    have hord_j := hord j hj
    have hn2_lt : n + 2 < p (j + 1) := by
      have hn_r : (196 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn196
      have hxp := (hbd (j + 1) hj).1
      have : ((n + 2 : ℕ) : ℝ) < (p (j + 1) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hpk_strict : ∀ i j, i < j → j < r → pk i < pk j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact hpk_step i hj
    | succ k hik ih => exact (ih (by omega)).trans (hpk_step k hj)
  have hpk_inj : Set.InjOn pk (range r : Set ℕ) := by
    intro i hi j hj heq
    rw [coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (hpk_strict i j hlt hj).ne
    · rfl
    · exact absurd heq.symm (hpk_strict j i hgt hi).ne
  let S : Set ℕ := {k : ℕ | IsSeqPlateauPeak a k}
  have hS_fin : S.Finite := finite_peaks_divisorIooDensity_one (by omega)
  have hsub : (((range r).image pk : Finset ℕ) : Set ℕ) ⊆ S := by
    intro k hk
    rcases mem_image.mp (mem_coe.mp hk) with ⟨j, hj, rfl⟩
    exact (hpk_spec j (mem_range.mp hj)).2
  have hr_le_ncard : r ≤ S.ncard := by
    calc r = ((range r).image pk).card := by
          rw [card_image_of_injOn hpk_inj, card_range]
      _ = (((range r).image pk : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ S.ncard := Set.ncard_le_ncard hsub hS_fin
  have hexp_ge14 : 14 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hr_ge : (1 / 11 : ℝ) * Real.exp s ≤ (r : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Real.exp s / 6)
    dsimp only [r]
    linarith
  exact hr_ge.trans (Nat.cast_le.mpr hr_le_ncard)

/-- There exists a fixed constant $c > 0$ such that the number of plateau local maxima of
$(\delta_1(n, m))_{m \ge n + 2}$ grows strictly faster than $\exp(n^c)$:
$|\{k : \mathrm{IsSeqPlateauPeak}\,(\delta_1(n, \cdot + n + 2))\,k\}| / \exp(n^c) \to \infty$
as $n \to \infty$. -/
theorem tendsto_peaks_div_exp_divisorIooDensity_one :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun n : ℕ ↦
          ({k : ℕ | IsSeqPlateauPeak (fun m ↦ divisorIooDensity 1 n (m + (n + 2))) k}.ncard : ℝ) /
            Real.exp ((n : ℝ) ^ c))
        atTop atTop := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max (max N₁ 16) ⌈(22 * max B 0) ^ 2⌉₊, fun n hn ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn16 : 16 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hnB : ⌈(22 * max B 0) ^ 2⌉₊ ≤ n := (le_max_right _ _).trans hn
  set s : ℝ := Real.sqrt (n : ℝ)
  set t : ℝ := Real.sqrt s
  have hs_rpow : (n : ℝ) ^ (1 / 2 : ℝ) = s := (Real.sqrt_eq_rpow (n : ℝ)).symm
  have ht_rpow : (n : ℝ) ^ (1 / 4 : ℝ) = t := by
    dsimp only [t, s]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hs_ge4 : 4 ≤ s := by
    have h16 : (4 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn16
    simpa [s, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt h16
  have ht_ge2 : 2 ≤ t := by
    have h4 : (2 : ℝ) ^ 2 ≤ s := by linarith
    simpa [t, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt h4
  have ht_sq : t ^ 2 = s := Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))
  have hsub_ge : (1 / 2 : ℝ) * s ≤ s - t := by nlinarith
  have hcard := hN₁ n hn_N1
  rw [hs_rpow] at hcard
  rw [ht_rpow]
  have hexp_step : (1 / 22 : ℝ) * s ≤ ((1 / 11 : ℝ) * Real.exp s) / Real.exp t := by
    rw [mul_div_assoc, ← Real.exp_sub]
    have h1 : (1 / 2 : ℝ) * s ≤ Real.exp ((1 / 2 : ℝ) * s) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * s)]
    have h2 : Real.exp ((1 / 2 : ℝ) * s) ≤ Real.exp (s - t) := Real.exp_le_exp.mpr hsub_ge
    linarith
  have hB_le : B ≤ (1 / 22 : ℝ) * s := by
    have hsq : (22 * max B 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnB)
    have h22 : 22 * max B 0 ≤ s := by
      simpa [s, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 22 * max B 0)] using Real.sqrt_le_sqrt hsq
    have hBmax : B ≤ max B 0 := le_max_left B 0
    linarith
  exact hB_le.trans (hexp_step.trans (div_le_div_of_nonneg_right hcard (Real.exp_pos t).le))

/-- For all sufficiently large $n$, the sequence $(\delta_1(n, m))_{m \ge n + 2}$ is not
unimodal. -/
theorem eventually_not_isSeqUnimodal_divisorIooDensity :
    ∀ᶠ n : ℕ in atTop, ¬ IsSeqUnimodal (fun m ↦ divisorIooDensity 1 n (m + (n + 2))) := by
  filter_upwards [eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one,
    eventually_ge_atTop 484] with n hcard hn484 hunim
  have hs_ge22 : 22 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h484 : (22 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn484
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22)] using Real.sqrt_le_sqrt h484
  have hexp_gt22 : 22 < Real.exp ((n : ℝ) ^ (1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp ((n : ℝ) ^ (1 / 2 : ℝ))]
  have hle1 :
      ({k : ℕ |
        IsSeqPlateauPeak (fun m ↦ divisorIooDensity 1 n (m + (n + 2))) k}.ncard : ℝ) ≤ 1 := by
    exact_mod_cast hunim.ncard_peaks_le_one
  linarith

end MainTheorems

end Papers.arxiv_2501_10333
