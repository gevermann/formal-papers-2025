module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marc Chamberland and Karl Dilcher, "Sums of the floor
function related to class numbers of imaginary quadratic fields",
arXiv:2510.04387 (2025-10-05), https://arxiv.org/abs/2510.04387v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2510_04387/README.md. -/

public import Papers.arxiv_2510_04387.Conjectures
public import Papers.arxiv_2510_04387.FloorSums
public import Papers.arxiv_2510_04387.OddPrimeCases
public import Papers.arxiv_2510_04387.PrimePowers
public import Papers.arxiv_2510_04387.QuadraticResidues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Subfamily Asymptotic Limits

Lean 4 formalization of the subfamily asymptotic limits `(7.11)`–`(7.14)` in Section 7 of
Marc Chamberland and Karl Dilcher, *Sums of the floor function related to class numbers of
imaginary quadratic fields* (`floor11.tex`, `arXiv:2510.04387`).

## Main declarations

* **Filter non-vacuity (`NeBot`) witnesses:**
  - `neBot_atTop_inf_prime`, `neBot_atTop_inf_prime_mod_four_eq_one`,
    `neBot_atTop_inf_sqfree_prime_mod_four_eq_one`, `neBot_atTop_inf_prime_mod_four_eq_three`,
    `neBot_comap_mul_primes_mod_four_eq_three`, `neBot_atTop_inf_sqfree_mod_four_eq_one`,
    `neBot_atTop_inf_sqfree_mod_four_eq_three` (non-triviality of every restricted subfamily
    filter used in the asymptotic limits below).
* **Limits supporting `(7.11)` (`f(n) / n → 1 / 8`):**
  - `tendsto_bouniakowskiDefect_two_pow_even_div` (even powers `2^{2β}`, via `(6.1)`),
  - `tendsto_bouniakowskiDefect_two_pow_odd_div` (odd powers `2^{2β+1}`, via `(6.2)`),
  - `tendsto_bouniakowskiDefect_four_mul_prime_div` (subfamily `4p` for primes `p`, via `(4.4)`).
* **Limits supporting `(7.12)` (`f(n) / n → 0`):**
  - `tendsto_bouniakowskiDefect_prime_mod_four_eq_one_div` (primes `p ≡ 1 (mod 4)`, via `(1.5)`),
  - `tendsto_bouniakowskiDefect_sqfree_prime_mod_four_eq_one_div` (squarefree products of primes
    `p ≡ 1 (mod 4)`, via `(5.1a)(i)`),
  - `tendsto_bouniakowskiDefect_prime_pow_even_div` (even prime powers `p^{2β}`, via `(6.3)(i)`
    and `(6.4)`),
  - `tendsto_bouniakowskiDefect_prime_pow_odd_div_of_mod_four_eq_one` (odd prime powers `p^{2β+1}`
    for `p ≡ 1 (mod 4)`, via `(6.3)(ii)`),
  - `tendsto_bouniakowskiDefect_two_primes_mod_four_eq_three_div` (products `pq` of distinct primes
    `p ≡ q ≡ 3 (mod 4)` assuming `Conjecture7_2`, via `(7.4)`),
  - `tendsto_bouniakowskiDefect_sqfree_mod_four_eq_one_div` (odd squarefree `n ≡ 1 (mod 4)`
    assuming `Conjecture7_3`, via `(7.5)`).
* **Limits supporting `(7.13)` (`f(n) / n → -1 / 8`):**
  - `tendsto_bouniakowskiDefect_two_mul_prime_mod_four_eq_one_div` (subfamily `2p` for primes
    `p ≡ 1 (mod 4)`, via `(4.3)(i)`),
  - `tendsto_bouniakowskiDefect_two_mul_sqfree_prime_mod_four_eq_one_div` (subfamily `2n` for
    squarefree products of primes `p ≡ 1 (mod 4)`, via `(5.1a)(ii)`),
  - `tendsto_bouniakowskiDefect_two_mul_prime_div` (subfamily `2p` for primes `p ≡ 3 (mod 4)`,
    via `(4.3)(ii)`).
* **Limits supporting `(7.14)` (`f(n) / n → -1 / 4`):**
  - `tendsto_bouniakowskiDefect_prime_div` (primes `p ≡ 3 (mod 4)`, via `(1.6)`),
  - `tendsto_bouniakowskiDefect_prime_pow_odd_div_of_mod_four_eq_three` (odd prime powers
    `p^{2β+1}` for `p ≡ 3 (mod 4)`, via `(6.5)`),
  - `tendsto_bouniakowskiDefect_sqfree_mod_four_eq_three_div` (odd squarefree `n ≡ 3 (mod 4)`
    assuming `Conjecture7_3`, via `(7.6)`).
-/

@[expose] public section

namespace Papers.arxiv_2510_04387

open Filter Topology

/-! ### Auxiliary Asymptotic Bounds -/

private lemma ratCast_eq {a b : ℚ} (h : a = b) : (a : ℝ) = (b : ℝ) := congrArg Rat.cast h

private lemma tendsto_inv_pow_two_atTop :
    Tendsto (fun β : ℕ ↦ (1 / 2 : ℝ) ^ β) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma tendsto_two_mul_nat : Tendsto (fun β : ℕ ↦ 2 * β) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩

private lemma tendsto_inv_prime_pow_atTop {p : ℕ} [hp : Fact p.Prime] :
    Tendsto (fun β : ℕ ↦ (1 / (p : ℝ)) ^ β) atTop (nhds 0) := by
  have hp_lt1 : (1 / (p : ℝ)) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.out.pos)]
    exact_mod_cast hp.out.one_lt
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_lt1

private lemma tendsto_inv_prime_pow_two_mul_add_one_atTop {p : ℕ} [Fact p.Prime] :
    Tendsto (fun β : ℕ ↦ (1 / (p : ℝ)) ^ (2 * β + 1)) atTop (nhds 0) :=
  tendsto_inv_prime_pow_atTop.comp ((tendsto_add_atTop_nat 1).comp tendsto_two_mul_nat)

private lemma tendsto_sqrt_atTop_real : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  refine fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
  calc b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

private lemma tendsto_sqrt_mul_log_div_self :
    Tendsto (fun x : ℝ ↦ Real.sqrt x * Real.log (4 * x) / x) atTop (nhds 0) := by
  have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |> fun h ↦ by simpa using h
  have hcomp : Tendsto (fun x : ℝ ↦ Real.log (Real.sqrt x) / Real.sqrt x) atTop (nhds 0) :=
    hlog.comp tendsto_sqrt_atTop_real
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.sqrt x * Real.log (4 * x) / x =
        2 * (Real.log (Real.sqrt x) / Real.sqrt x) + Real.log 4 * (1 / Real.sqrt x) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hlog4 : Real.log (4 * x) = Real.log 4 + 2 * Real.log (Real.sqrt x) := by
      calc Real.log (4 * x) = Real.log 4 + Real.log x := Real.log_mul (by norm_num) hx.ne'
        _ = Real.log 4 + Real.log (Real.sqrt x * Real.sqrt x) := by rw [hsq]
        _ = Real.log 4 + (Real.log (Real.sqrt x) + Real.log (Real.sqrt x)) := by
            rw [Real.log_mul hsq_ne hsq_ne]
        _ = Real.log 4 + 2 * Real.log (Real.sqrt x) := by ring
    rw [hlog4]
    calc Real.sqrt x * (Real.log 4 + 2 * Real.log (Real.sqrt x)) / x
        = Real.sqrt x * (Real.log 4 + 2 * Real.log (Real.sqrt x)) /
            (Real.sqrt x * Real.sqrt x) := by rw [hsq]
      _ = 2 * (Real.log (Real.sqrt x) / Real.sqrt x) + Real.log 4 * (1 / Real.sqrt x) := by
            field_simp [hsq_ne]; ring
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt x) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop_real
  simpa using (hcomp.const_mul 2).add (hinv.const_mul (Real.log 4))

private lemma hStarNat_nonneg (d : ℕ) : 0 ≤ (hStarNat d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hStarNat]
  · have : NeZero d := ⟨hd.ne'⟩
    rw [hStarNat_eq]; exact_mod_cast hStar_nonneg d

private lemma hStarNat_le_of_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (hStarNat d : ℝ) ≤ 6 * Real.sqrt (n : ℝ) * (2 + Real.log (4 * (n : ℝ))) / Real.pi := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
  have hsqrt : Real.sqrt (d : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hdn_r
  have hlog : Real.log (4 * (d : ℝ)) ≤ Real.log (4 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_nn : 0 ≤ Real.log (4 * (d : ℝ)) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
  calc (hStarNat d : ℝ) = (hStar d : ℝ) := by rw [hStarNat_eq]
    _ ≤ 6 * Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := hStar_le d
    _ ≤ 6 * Real.sqrt (n : ℝ) * (2 + Real.log (4 * (n : ℝ))) / Real.pi := by gcongr

private lemma tendsto_hStarNat_upper_div_atTop :
    Tendsto (fun n : ℕ ↦
      (6 * Real.sqrt (n : ℝ) * (2 + Real.log (4 * (n : ℝ))) / Real.pi) / (n : ℝ))
      atTop (nhds 0) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (6 * Real.sqrt (n : ℝ) * (2 + Real.log (4 * (n : ℝ))) / Real.pi) / (n : ℝ) =
        (6 / Real.pi) *
          (Real.sqrt (n : ℝ) * Real.log (4 * (n : ℝ)) / (n : ℝ) +
            2 * (1 / Real.sqrt (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hn_pos.ne', hsq_ne]; rw [hsq]; ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) * Real.log (4 * (n : ℝ)) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_sqrt_mul_log_div_self.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop_real).comp tendsto_natCast_atTop_atTop
  simpa using (h1.add (h2.const_mul 2)).const_mul (6 / Real.pi)

private lemma tendsto_hStarNat_div_atTop :
    Tendsto (fun d : ℕ ↦ (hStarNat d : ℝ) / (d : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ tendsto_hStarNat_upper_div_atTop
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [Real.norm_of_nonneg (div_nonneg (hStarNat_nonneg d) (Nat.cast_nonneg d))]
  exact div_le_div_of_nonneg_right (hStarNat_le_of_le hd le_rfl) (Nat.cast_nonneg d)

private lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set a := Real.sqrt (M : ℝ)
    set b := Real.sqrt ((M + 1 : ℕ) : ℝ)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ M)
    have ha_sq : a ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    have hb_sq : b ^ 2 = (M : ℝ) + 1 := by
      dsimp [b]; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hdiff : (b - a) * (b + a) = 1 := by nlinarith [ha_sq, hb_sq]
    have hstep : 1 / b ≤ 2 * (b - a) := by rw [div_le_iff₀ hb_pos]; nlinarith [hdiff, hab, ha_nn]
    linarith

private lemma sum_sqrt_divisors_le (n : ℕ) :
    ∑ d ∈ n.divisors, Real.sqrt (d : ℝ) ≤
      3 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · set M := Nat.sqrt n
    have hM_sq : M ^ 2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
    have hM_le : (M : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hM_sq)
    have hsqrt_M_le : Real.sqrt (M : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_le_sqrt hM_le
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ d ^ 2 ≤ n)]
    set S₁ := n.divisors.filter (fun d ↦ d ^ 2 ≤ n)
    set S₂ := n.divisors.filter (fun d ↦ ¬ d ^ 2 ≤ n)
    have hS₁_sub : S₁ ⊆ Finset.Icc 1 M := by
      intro d hd
      simp only [S₁, Finset.mem_filter, Nat.mem_divisors] at hd
      simp only [Finset.mem_Icc]
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd
      exact ⟨by omega, Nat.le_sqrt.mpr (by simpa only [sq] using hd.2)⟩
    have hsum₁ : ∑ d ∈ S₁, Real.sqrt (d : ℝ) ≤
        Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
      calc ∑ d ∈ S₁, Real.sqrt (d : ℝ)
          ≤ ∑ _d ∈ S₁, Real.sqrt (Real.sqrt (n : ℝ)) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            simp only [S₁, Finset.mem_filter] at hd
            exact Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le (by exact_mod_cast hd.2))
        _ = (S₁.card : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by simp
        _ ≤ ((Finset.Icc 1 M).card : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by gcongr
        _ = (M : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by simp [Nat.card_Icc]
        _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by gcongr
    have hsum₂ : ∑ d ∈ S₂, Real.sqrt (d : ℝ) ≤
        Real.sqrt (n : ℝ) * (2 * Real.sqrt (Real.sqrt (n : ℝ))) := by
      have hle_inj : ∑ d ∈ S₂, Real.sqrt (d : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 M, Real.sqrt (n : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        refine Finset.sum_le_sum_of_injOn (fun d ↦ n / d) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          simp only [S₂, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
          have hmul₁ : (n / d₁) * d₁ = n := Nat.div_mul_cancel hd₁.1.1
          have hmul₂ : (n / d₂) * d₂ = n := Nat.div_mul_cancel hd₂.1.1
          have hm1 : 0 < n / d₁ := by
            rcases Nat.eq_zero_or_pos (n / d₁) with hm0 | hmpos
            · rw [hm0, zero_mul] at hmul₁; omega
            · exact hmpos
          rw [← heq] at hmul₂
          exact Nat.eq_of_mul_eq_mul_left hm1 (hmul₁.trans hmul₂.symm)
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
          simp only [S₂, Finset.mem_filter, Nat.mem_divisors] at hd
          simp only [Finset.mem_Icc]
          have hmul : (n / d) * d = n := Nat.div_mul_cancel hd.1.1
          have hm1 : 1 ≤ n / d := by
            rcases Nat.eq_zero_or_pos (n / d) with hm0 | hmpos
            · rw [hm0, zero_mul] at hmul; omega
            · exact hmpos
          have hmlt : n / d < d := by
            by_contra hle; push Not at hle
            have hsq : d ^ 2 ≤ (n / d) * d := by nlinarith
            exact hd.2 (hmul ▸ hsq)
          exact ⟨hm1, Nat.le_sqrt.mpr (by nlinarith)⟩
        · intro d hd
          simp only [S₂, Finset.mem_filter, Nat.mem_divisors] at hd
          have hmul : (n / d) * d = n := Nat.div_mul_cancel hd.1.1
          have hm0 : ((n / d : ℕ) : ℝ) ≠ 0 := by
            intro h0; have hm_nat : n / d = 0 := Nat.cast_eq_zero.mp h0
            rw [hm_nat, zero_mul] at hmul; omega
          have hdiv : (d : ℝ) = (n : ℝ) / ((n / d : ℕ) : ℝ) := by
            have hmul_r : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hmul
            field_simp [hm0]; linarith
          rw [hdiv, Real.sqrt_div (Nat.cast_nonneg n), mul_one_div]
      calc ∑ d ∈ S₂, Real.sqrt (d : ℝ)
          ≤ ∑ m ∈ Finset.Icc 1 M, Real.sqrt (n : ℝ) * (1 / Real.sqrt (m : ℝ)) := hle_inj
        _ = Real.sqrt (n : ℝ) * ∑ m ∈ Finset.Icc 1 M, (1 / Real.sqrt (m : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (M : ℝ)) := by
            gcongr; exact sum_inv_sqrt_Icc_le M
        _ ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (Real.sqrt (n : ℝ))) := by gcongr
    linarith

private lemma tendsto_sum_hStarNat_divisors_filter_div_atTop (P : ℕ → Prop) [DecidablePred P] :
    Tendsto (fun n : ℕ ↦
      (∑ d ∈ n.divisors.filter P, (hStarNat d : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n ↦
    (6 / Real.pi) * (2 + Real.log (4 * (n : ℝ))) *
      (3 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) / (n : ℝ)
  have hu : Tendsto u atTop (nhds 0) := by
    have hy_top : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
      tendsto_sqrt_atTop_real.comp (tendsto_sqrt_atTop_real.comp tendsto_natCast_atTop_atTop)
    have hlog0 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog_y : Tendsto (fun n : ℕ ↦
        Real.log (Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (Real.sqrt (n : ℝ)))
        atTop (nhds 0) := hlog0.comp hy_top
    have hinv_y : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (Real.sqrt (n : ℝ))) atTop (nhds 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hy_top
    have hev : ∀ᶠ n : ℕ in atTop,
        u n = (18 / Real.pi) *
          ((2 + Real.log 4) * (1 / Real.sqrt (Real.sqrt (n : ℝ))) +
            4 * (Real.log (Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (Real.sqrt (n : ℝ)))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      set y := Real.sqrt (Real.sqrt (n : ℝ))
      have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
      have hy2 : y ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hy4 : y ^ 4 = (n : ℝ) := by
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = Real.sqrt (n : ℝ) ^ 2 := by rw [hy2]
          _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hnr : (n : ℝ) = y ^ 4 := hy4.symm
      have hsqr : Real.sqrt (n : ℝ) = y ^ 2 := hy2.symm
      have hlog4 : Real.log (4 * (n : ℝ)) = Real.log 4 + 4 * Real.log y := by
        rw [hnr, Real.log_mul (by norm_num) (pow_ne_zero 4 hy_pos.ne'), Real.log_pow]; ring
      dsimp only [u]
      rw [hlog4, hsqr, hnr]
      field_simp [hy_pos.ne']
      rw [Real.sqrt_sq hy_pos.le]
      ring
    rw [tendsto_congr' hev]
    simpa using
      ((hinv_y.const_mul (2 + Real.log 4)).add (hlog_y.const_mul 4)).const_mul (18 / Real.pi)
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun d _ ↦ hStarNat_nonneg d) (Nat.cast_nonneg n))]
  have hsub : ∑ d ∈ n.divisors.filter P, (hStarNat d : ℝ) ≤
      ∑ d ∈ n.divisors, (hStarNat d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ ↦ hStarNat_nonneg d
  have hsum_all : ∑ d ∈ n.divisors, (hStarNat d : ℝ) ≤
      (6 / Real.pi) * (2 + Real.log (4 * (n : ℝ))) *
        (3 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
    calc ∑ d ∈ n.divisors, (hStarNat d : ℝ)
        ≤ ∑ d ∈ n.divisors,
            ((6 / Real.pi) * (2 + Real.log (4 * (n : ℝ)))) * Real.sqrt (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Nat.mem_divisors] at hd
          have hd1 : 1 ≤ d := by
            rcases Nat.eq_zero_or_pos d with rfl | hpos
            · simp at hd
            · exact hpos
          have hdn : d ≤ n := Nat.le_of_dvd (by omega) hd.1
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
          have hlog : Real.log (4 * (d : ℝ)) ≤ Real.log (4 * (n : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
          calc (hStarNat d : ℝ)
              ≤ 6 * Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := by
                have : NeZero d := ⟨by omega⟩; rw [hStarNat_eq]; exact hStar_le d
            _ ≤ 6 * Real.sqrt (d : ℝ) * (2 + Real.log (4 * (n : ℝ))) / Real.pi := by gcongr
            _ = ((6 / Real.pi) * (2 + Real.log (4 * (n : ℝ)))) * Real.sqrt (d : ℝ) := by ring
      _ = ((6 / Real.pi) * (2 + Real.log (4 * (n : ℝ)))) *
            ∑ d ∈ n.divisors, Real.sqrt (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ ((6 / Real.pi) * (2 + Real.log (4 * (n : ℝ)))) *
            (3 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
          have hlog_nn : 0 ≤ (6 / Real.pi) * (2 + Real.log (4 * (n : ℝ))) := by
            have : 0 ≤ Real.log (4 * (n : ℝ)) :=
              Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
            positivity
          exact mul_le_mul_of_nonneg_left (sum_sqrt_divisors_le n) hlog_nn
  exact div_le_div_of_nonneg_right (hsub.trans hsum_all) (Nat.cast_nonneg n)

/-! ### Non-Vacuity of Restricted Subfamily Filters -/

private lemma list_prod_mod_four_eq_one {L : List ℕ} (hL : ∀ p ∈ L, p % 4 = 1) :
    L.prod % 4 = 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, Nat.mul_mod, hL a (by simp), ih (fun p hp ↦ hL p (by simp [hp]))]

/-- There are infinitely many primes, so `atTop ⊓ Filter.principal {p : ℕ | p.Prime}` is `NeBot`. -/
theorem neBot_atTop_inf_prime : (atTop ⊓ Filter.principal {p : ℕ | p.Prime}).NeBot := by
  refine (Filter.atTop_basis.inf_principal_neBot_iff).mpr fun N _ ↦ ?_
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hpN, hp⟩

/-- There are infinitely many primes `p ≡ 1 (mod 4)`, so the corresponding filter is `NeBot`. -/
theorem neBot_atTop_inf_prime_mod_four_eq_one :
    (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 1}).NeBot := by
  refine (Filter.atTop_basis.inf_principal_neBot_iff).mpr fun N _ ↦ ?_
  let M : ℕ := (2 * N.factorial) ^ 2 + 1
  have hM_gt : 1 < M := by
    have hfac : 0 < N.factorial := Nat.factorial_pos N
    dsimp [M]
    nlinarith
  let p : ℕ := M.minFac
  have hp : p.Prime := Nat.minFac_prime hM_gt.ne'
  have hp_dvd_M : p ∣ M := Nat.minFac_dvd M
  have hp_gt : N < p := by
    by_contra! hle
    have hdvd_fac : p ∣ N.factorial := Nat.dvd_factorial hp.pos hle
    have hdvd_sq : p ∣ (2 * N.factorial) ^ 2 := by
      have : (2 * N.factorial) ^ 2 = 4 * N.factorial * N.factorial := by ring
      rw [this]
      exact dvd_mul_of_dvd_right hdvd_fac _
    exact hp.not_dvd_one ((Nat.dvd_add_right hdvd_sq).mp hp_dvd_M)
  have hM_odd : M % 2 = 1 := by
    have : M = 2 * (2 * N.factorial ^ 2) + 1 := by dsimp [M]; ring
    rw [this, Nat.mul_add_mod]
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_dvd_M
    have h2 : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hp_dvd_M
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(2 * N.factorial : ZMod p), ?_⟩
    have hM_zmod : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp_dvd_M
    have hM_eq : ((2 * N.factorial : ZMod p) * (2 * N.factorial : ZMod p)) + 1 = 0 := by
      simpa [M, sq] using hM_zmod
    exact (eq_neg_of_add_eq_zero_left hM_eq).symm
  have hp_ne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have hp4 : p % 4 = 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  exact ⟨p, hp_gt.le, hp, hp4⟩

/-- The filter of squarefree integers whose prime factors are all `≡ 1 (mod 4)` is `NeBot`. -/
theorem neBot_atTop_inf_sqfree_prime_mod_four_eq_one :
    (atTop ⊓ Filter.principal
      {n : ℕ | Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1}).NeBot := by
  refine neBot_atTop_inf_prime_mod_four_eq_one.mono
    (inf_le_inf_left _ (Filter.principal_mono.mpr ?_))
  intro q ⟨hq, hq4⟩
  refine ⟨hq.squarefree, fun p hp hpd ↦ ?_⟩
  rw [← (hq.dvd_iff_eq hp.ne_one).mp hpd]
  exact hq4

/-- There are infinitely many primes `p ≡ 3 (mod 4)`, so the corresponding filter is `NeBot`. -/
theorem neBot_atTop_inf_prime_mod_four_eq_three :
    (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3}).NeBot := by
  refine (Filter.atTop_basis.inf_principal_neBot_iff).mpr fun N _ ↦ ?_
  let K : ℕ := max N 2
  let M : ℕ := 4 * K.factorial - 1
  have hK_fac : 1 ≤ K.factorial := Nat.factorial_pos K
  have hM_eq : M + 1 = 4 * K.factorial := by omega
  have hM_mod4 : M % 4 = 3 := by
    have : M = 4 * (K.factorial - 1) + 3 := by omega
    rw [this, Nat.mul_add_mod]
  have hp_ex : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % 4 = 3 := by
    by_contra! hno
    have hL : ∀ p ∈ M.primeFactorsList, p % 4 = 1 := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
      have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp_mem
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        have h2 : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpdvd
        omega
      have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hp_odd; omega
      rcases hmod with h1 | h3
      · exact h1
      · exact False.elim (hno p hp hpdvd h3)
    have hprod : M.primeFactorsList.prod = M := Nat.prod_primeFactorsList (by omega)
    have h1 := list_prod_mod_four_eq_one hL
    rw [hprod] at h1
    omega
  rcases hp_ex with ⟨p, hp, hpdvd, hp4⟩
  have hp_gt : N < p := by
    by_contra! hle
    have hdvd_fac : p ∣ K.factorial := Nat.dvd_factorial hp.pos (le_trans hle (le_max_left N 2))
    have hdvd_M1 : p ∣ M + 1 := by
      rw [hM_eq]
      exact dvd_mul_of_dvd_right hdvd_fac 4
    exact hp.not_dvd_one ((Nat.dvd_add_right hpdvd).mp hdvd_M1)
  exact ⟨p, hp_gt.le, hp, hp4⟩

/-- The filter of pairs of distinct primes `(p, q)` with `p ≡ q ≡ 3 (mod 4)` and `p * q → ∞` is
`NeBot`. -/
theorem neBot_comap_mul_primes_mod_four_eq_three :
    (Filter.comap (fun x : ℕ × ℕ ↦ x.1 * x.2) atTop ⊓
      Filter.principal {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2 ∧
        x.1 % 4 = 3 ∧ x.2 % 4 = 3}).NeBot := by
  refine ((Filter.atTop_basis.comap (fun x : ℕ × ℕ ↦ x.1 * x.2)).inf_principal_neBot_iff).mpr
    fun N _ ↦ ?_
  obtain ⟨q, hq_ge, hq_p, hq4⟩ := (Filter.atTop_basis.inf_principal_neBot_iff.mp
    neBot_atTop_inf_prime_mod_four_eq_three) (i := max N 5) trivial
  have hq_le : max N 5 ≤ q := Set.mem_Ici.mp hq_ge
  have hne : (3 : ℕ) ≠ q := by omega
  have hmul : N ≤ 3 * q := by omega
  exact ⟨(3, q), hmul, Nat.prime_three, hq_p, hne, rfl, hq4⟩

/-- The filter of odd squarefree positive integers `n ≡ 1 (mod 4)` is `NeBot`. -/
theorem neBot_atTop_inf_sqfree_mod_four_eq_one :
    (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 1}).NeBot := by
  refine neBot_atTop_inf_prime_mod_four_eq_one.mono
    (inf_le_inf_left _ (Filter.principal_mono.mpr ?_))
  intro p ⟨hp, hp4⟩
  exact ⟨hp.one_lt.le, hp.odd_of_ne_two (by omega), hp.squarefree, hp4⟩

/-- The filter of odd squarefree positive integers `n ≡ 3 (mod 4)` is `NeBot`. -/
theorem neBot_atTop_inf_sqfree_mod_four_eq_three :
    (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 3}).NeBot := by
  refine neBot_atTop_inf_prime_mod_four_eq_three.mono
    (inf_le_inf_left _ (Filter.principal_mono.mpr ?_))
  intro p ⟨hp, hp4⟩
  exact ⟨hp.one_lt.le, hp.odd_of_ne_two (by omega), hp.squarefree, hp4⟩

/-! ### Subfamily Limits Supporting `(7.11)` (`f(n) / n → 1 / 8`) -/

/-- **Subfamily limit `(7.11)` (even powers of `2`, via `(6.1)`).**
`f(2^{2β}) / 2^{2β} → 1 / 8` as `β → ∞`. -/
theorem tendsto_bouniakowskiDefect_two_pow_even_div :
    Tendsto (fun β : ℕ ↦ (bouniakowskiDefect (2 ^ (2 * β)) : ℝ) / ((2 ^ (2 * β) : ℕ) : ℝ))
      atTop (nhds (1 / 8)) := by
  have hev : ∀ᶠ β : ℕ in atTop,
      (bouniakowskiDefect (2 ^ (2 * β)) : ℝ) / ((2 ^ (2 * β) : ℕ) : ℝ) =
        1 / 8 - (1 / 2 : ℝ) ^ (β + 2) + (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (2 * β)) := by
    filter_upwards [eventually_ge_atTop 2] with β hβ
    have hq := bouniakowskiDefect_two_pow_even (by omega : 1 ≤ β)
    rw [show 2 * (β : ℤ) - 3 = ((2 * β - 3 : ℕ) : ℤ) by omega,
      show (β : ℤ) - 2 = ((β - 2 : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast] at hq
    have hr := ratCast_eq hq
    push_cast at hr
    rw [hr, Nat.cast_pow, Nat.cast_ofNat]
    have h2b : (2 : ℝ) ^ (2 * β) = 8 * (2 : ℝ) ^ (2 * β - 3) := by
      have hexp : 2 * β = (2 * β - 3) + 3 := by omega
      conv_lhs => rw [hexp, pow_add]
      ring
    have hb2 : (2 : ℝ) ^ (2 * β) = (2 : ℝ) ^ (β - 2) * (2 : ℝ) ^ (β + 2) := by
      rw [← pow_add]; congr 1; omega
    have hne1 : (2 : ℝ) ^ (2 * β - 3) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (β - 2) ≠ 0 := by positivity
    have hne3 : (2 : ℝ) ^ (β + 2) ≠ 0 := by positivity
    rw [one_div_pow, one_div_pow, add_div, sub_div]
    conv_lhs => arg 1; arg 1; rw [h2b]
    conv_lhs => arg 1; arg 2; rw [hb2]
    field_simp [hne1, hne2, hne3]
  rw [tendsto_congr' hev]
  have h1 := tendsto_inv_pow_two_atTop.comp (tendsto_add_atTop_nat 2)
  have h2 := tendsto_inv_pow_two_atTop.comp tendsto_two_mul_nat
  simpa using (tendsto_const_nhds.sub h1).add (h2.const_mul (3 / 4))

/-- **Subfamily limit `(7.11)` (odd powers of `2`, via `(6.2)`).**
`f(2^{2β+1}) / 2^{2β+1} → 1 / 8` as `β → ∞`. -/
theorem tendsto_bouniakowskiDefect_two_pow_odd_div :
    Tendsto (fun β : ℕ ↦ (bouniakowskiDefect (2 ^ (2 * β + 1)) : ℝ) / ((2 ^ (2 * β + 1) : ℕ) : ℝ))
      atTop (nhds (1 / 8)) := by
  have hev : ∀ᶠ β : ℕ in atTop,
      (bouniakowskiDefect (2 ^ (2 * β + 1)) : ℝ) / ((2 ^ (2 * β + 1) : ℕ) : ℝ) =
        1 / 8 - (1 / 2 : ℝ) ^ (β + 2) + (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (2 * β + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with β hβ
    have hr := ratCast_eq (bouniakowskiDefect_two_pow_odd hβ)
    push_cast at hr
    rw [hr, Nat.cast_pow, Nat.cast_ofNat]
    have h2b : (2 : ℝ) ^ (2 * β + 1) = 8 * (2 : ℝ) ^ (2 * β - 2) := by
      have hexp : 2 * β + 1 = (2 * β - 2) + 3 := by omega
      conv_lhs => rw [hexp, pow_add]
      ring
    have hb2 : (2 : ℝ) ^ (2 * β + 1) = (2 : ℝ) ^ (β - 1) * (2 : ℝ) ^ (β + 2) := by
      rw [← pow_add]; congr 1; omega
    have hne1 : (2 : ℝ) ^ (2 * β - 2) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (β - 1) ≠ 0 := by positivity
    have hne3 : (2 : ℝ) ^ (β + 2) ≠ 0 := by positivity
    rw [one_div_pow, one_div_pow, add_div, sub_div]
    conv_lhs => arg 1; arg 1; rw [h2b]
    conv_lhs => arg 1; arg 2; rw [hb2]
    field_simp [hne1, hne2, hne3]
  rw [tendsto_congr' hev]
  have h1 := tendsto_inv_pow_two_atTop.comp (tendsto_add_atTop_nat 2)
  have h2 := tendsto_inv_pow_two_atTop.comp ((tendsto_add_atTop_nat 1).comp tendsto_two_mul_nat)
  simpa using (tendsto_const_nhds.sub h1).add (h2.const_mul (3 / 4))

/-- **Subfamily limit `(7.11)` (subfamily `4p` for primes `p`, via `(4.4)`).**
`f(4p) / (4p) → 1 / 8` as `p → ∞` along primes. -/
theorem tendsto_bouniakowskiDefect_four_mul_prime_div :
    Tendsto (fun p : ℕ ↦ (bouniakowskiDefect (4 * p) : ℝ) / ((4 * p : ℕ) : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds (1 / 8)) := by
  have hev : ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      (bouniakowskiDefect (4 * p) : ℝ) / ((4 * p : ℕ) : ℝ) =
        1 / 8 + (1 / 16 : ℝ) * (1 / (p : ℝ)) -
          ((deltaPrime p : ℝ) / 4) * ((hStarNat p : ℝ) / (p : ℝ)) := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 5] with p hp5 hp_prime
    have : Fact p.Prime := ⟨hp_prime⟩
    have : NeZero p := ⟨by omega⟩
    have hq := bouniakowskiDefect_four_mul_prime hp5
    have hh : (hStarNat p : ℝ) =
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℝ) := by
      rw [hStarNat_eq, hStar_of_ne_three (by omega)]; norm_cast
    have hr : (bouniakowskiDefect (4 * p) : ℝ) =
        1 / 4 + (p : ℝ) / 2 - (deltaPrime p : ℝ) * (hStarNat p : ℝ) := by
      rw [hh]; have hc := congrArg (Rat.cast : ℚ → ℝ) hq; push_cast at hc; exact hc
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hr, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hp0]; ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun p : ℕ ↦ 1 / (p : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.mono_left inf_le_left
  have hcl : Tendsto (fun p : ℕ ↦ (hStarNat p : ℝ) / (p : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 0) :=
    tendsto_hStarNat_div_atTop.mono_left inf_le_left
  have hdelta_bd : ∀ p : ℕ, ‖(deltaPrime p : ℝ) / 4‖ ≤ 1 := by
    intro p; rw [deltaPrime_def]; split_ifs <;> norm_num
  have hprod : Tendsto (fun p : ℕ ↦ ((deltaPrime p : ℝ) / 4) * ((hStarNat p : ℝ) / (p : ℝ)))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun p : ℕ ↦ (hStarNat p : ℝ) / (p : ℝ)) ?_ hcl
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hnn : 0 ≤ (hStarNat p : ℝ) / (p : ℝ) :=
      div_nonneg (hStarNat_nonneg p) (Nat.cast_nonneg p)
    rw [norm_mul, Real.norm_of_nonneg hnn]
    nlinarith [hdelta_bd p]
  simpa using (tendsto_const_nhds.add (h1.const_mul (1 / 16 : ℝ))).sub hprod

/-! ### Subfamily Limits Supporting `(7.12)` (`f(n) / n → 0`) -/

/-- **Subfamily limit `(7.12)` (primes `p ≡ 1 (mod 4)`, via `(1.5)`).**
`f(p) / p → 0` as `p → ∞` along primes `p ≡ 1 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_prime_mod_four_eq_one_div :
    Tendsto (fun p : ℕ ↦ (bouniakowskiDefect p : ℝ) / (p : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 1}) (nhds 0) := by
  have hev : ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 1},
      (bouniakowskiDefect p : ℝ) / (p : ℝ) = 0 := by
    rw [eventually_inf_principal]
    refine Filter.Eventually.of_forall fun p ⟨hp, hp4⟩ ↦ ?_
    rw [bouniakowskiDefect_prime_eq_zero hp hp4]; simp
  rw [tendsto_congr' hev]
  exact tendsto_const_nhds

/-- **Subfamily limit `(7.12)` (squarefree products of primes `p ≡ 1 (mod 4)`, via `(5.1a)(i)`).**
`f(n) / n → 0` as `n → ∞` along squarefree positive integers whose prime divisors are all
`≡ 1 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_sqfree_prime_mod_four_eq_one_div :
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect n : ℝ) / (n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1})
      (nhds 0) := by
  have hev : ∀ᶠ n : ℕ in
      atTop ⊓ Filter.principal {n : ℕ | Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1},
      (bouniakowskiDefect n : ℝ) / (n : ℝ) = 0 := by
    rw [eventually_inf_principal]
    refine Filter.Eventually.of_forall fun n ⟨hsqf, hn1⟩ ↦ ?_
    rw [bouniakowskiDefect_of_squarefree_prime_mod_four_eq_one hsqf hn1]; simp
  rw [tendsto_congr' hev]
  exact tendsto_const_nhds

/-- **Subfamily limit `(7.12)` (even prime powers, via `(6.3)(i)` and `(6.4)`).**
For every odd prime `p`, `f(p^{2β}) / p^{2β} → 0` as `β → ∞`. -/
theorem tendsto_bouniakowskiDefect_prime_pow_even_div
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Tendsto (fun β : ℕ ↦ (bouniakowskiDefect (p ^ (2 * β)) : ℝ) / ((p ^ (2 * β) : ℕ) : ℝ))
      atTop (nhds 0) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hp_odd; omega
  let c : ℝ := if p % 4 = 1 then 1 / 4 else (1 / 4) * (1 - (2 / ((p : ℝ) - 1)) * (hStar p : ℝ))
  have hev : ∀ᶠ β : ℕ in atTop,
      (bouniakowskiDefect (p ^ (2 * β)) : ℝ) / ((p ^ (2 * β) : ℕ) : ℝ) =
        c * ((1 / (p : ℝ)) ^ β - (1 / (p : ℝ)) ^ (2 * β)) := by
    filter_upwards [eventually_ge_atTop 1] with β hβ
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpb_ne : (p : ℝ) ^ β ≠ 0 := pow_ne_zero _ hp0
    have hp2b : (p : ℝ) ^ (2 * β) = (p : ℝ) ^ β * (p : ℝ) ^ β := by
      rw [← pow_add]; congr 1; omega
    rcases hp_mod with hm1 | hm3
    · have hr := ratCast_eq (bouniakowskiDefect_prime_pow_even_of_mod_four_eq_one hm1 hβ)
      push_cast at hr
      simp only [c, hm1, ↓reduceIte]
      rw [hr, Nat.cast_pow, hp2b, one_div_pow, one_div_pow, hp2b]
      field_simp [hpb_ne]
    · have hr := ratCast_eq (bouniakowskiDefect_prime_pow_even_of_mod_four_eq_three hm3 hβ)
      push_cast at hr
      simp only [c, show p % 4 ≠ 1 by omega, ↓reduceIte]
      rw [hr, Nat.cast_pow, hp2b, one_div_pow, one_div_pow, hp2b]
      field_simp [hpb_ne]
  rw [tendsto_congr' hev]
  have hpow := @tendsto_inv_prime_pow_atTop p hp
  simpa using (hpow.sub (hpow.comp tendsto_two_mul_nat)).const_mul c

/-- **Subfamily limit `(7.12)` (odd prime powers for `p ≡ 1 (mod 4)`, via `(6.3)(ii)`).**
For every prime `p ≡ 1 (mod 4)`, `f(p^{2β+1}) / p^{2β+1} → 0` as `β → ∞`. -/
theorem tendsto_bouniakowskiDefect_prime_pow_odd_div_of_mod_four_eq_one
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Tendsto (fun β : ℕ ↦ (bouniakowskiDefect (p ^ (2 * β + 1)) : ℝ) / ((p ^ (2 * β + 1) : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have heq : (fun β : ℕ ↦
      (bouniakowskiDefect (p ^ (2 * β + 1)) : ℝ) / ((p ^ (2 * β + 1) : ℕ) : ℝ)) =
      fun β : ℕ ↦ (1 / 4 : ℝ) * ((1 / (p : ℝ)) ^ (β + 1) - (1 / (p : ℝ)) ^ (2 * β + 1)) := by
    ext β
    have hr := ratCast_eq (bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_one hp4 β)
    push_cast at hr
    have hpb_ne : (p : ℝ) ^ β ≠ 0 := pow_ne_zero _ hp0
    have hp2b1 : (p : ℝ) ^ (2 * β + 1) = (p : ℝ) ^ β * (p : ℝ) ^ (β + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpb1 : (p : ℝ) ^ (β + 1) = (p : ℝ) * (p : ℝ) ^ β := by rw [pow_succ']
    rw [hr, Nat.cast_pow, one_div_pow, one_div_pow, hp2b1, hpb1]
    field_simp [hp0, hpb_ne]
  rw [heq]
  have hpow1 := (@tendsto_inv_prime_pow_atTop p hp).comp (tendsto_add_atTop_nat 1)
  simpa using (hpow1.sub tendsto_inv_prime_pow_two_mul_add_one_atTop).const_mul (1 / 4 : ℝ)

/-- **Subfamily limit `(7.12)` (products `p * q` of distinct primes `p ≡ q ≡ 3 (mod 4)`,
via `(7.4)`).** Assuming Conjecture 7.2, `f(pq) / (pq) → 0` as `pq → ∞` along products of
distinct primes `p ≡ q ≡ 3 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_two_primes_mod_four_eq_three_div (h : Conjecture7_2) :
    Tendsto (fun x : ℕ × ℕ ↦ (bouniakowskiDefect (x.1 * x.2) : ℝ) / ((x.1 * x.2 : ℕ) : ℝ))
      (Filter.comap (fun x : ℕ × ℕ ↦ x.1 * x.2) atTop ⊓
        Filter.principal {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2 ∧
          x.1 % 4 = 3 ∧ x.2 % 4 = 3})
      (nhds 0) := by
  let U : ℕ → ℝ := fun n ↦
    (6 * Real.sqrt (n : ℝ) * (2 + Real.log (4 * (n : ℝ))) / Real.pi) / (n : ℝ)
  have hU_mul : Tendsto (fun x : ℕ × ℕ ↦ U (x.1 * x.2))
      (Filter.comap (fun x : ℕ × ℕ ↦ x.1 * x.2) atTop ⊓
        Filter.principal {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2 ∧
          x.1 % 4 = 3 ∧ x.2 % 4 = 3})
      (nhds 0) :=
    tendsto_hStarNat_upper_div_atTop.comp (tendsto_comap.mono_left inf_le_left)
  refine squeeze_zero_norm' ?_ hU_mul
  rw [eventually_inf_principal]
  refine Filter.Eventually.of_forall fun x ⟨hx1, hx2, hxne, hx1_4, hx2_4⟩ ↦ ?_
  have : Fact x.1.Prime := ⟨hx1⟩
  have : Fact x.2.Prime := ⟨hx2⟩
  have : NeZero x.1 := ⟨hx1.ne_zero⟩
  have : NeZero x.2 := ⟨hx2.ne_zero⟩
  have hr := ratCast_eq (conjecture7_2_imp_sqfree_bouniakowskiDefect h hxne hx1_4 hx2_4)
  push_cast at hr
  rw [← hStarNat_eq, ← hStarNat_eq] at hr
  have hprod_pos : (0 : ℝ) < ((x.1 * x.2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hx1.pos hx2.pos
  have hb1 := div_le_div_of_nonneg_right
    (hStarNat_le_of_le hx1.pos (Nat.le_mul_of_pos_right x.1 hx2.pos)) hprod_pos.le
  have hb2 := div_le_div_of_nonneg_right
    (hStarNat_le_of_le hx2.pos (Nat.le_mul_of_pos_left x.2 hx1.pos)) hprod_pos.le
  have hnn1 : 0 ≤ (hStarNat x.1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
    div_nonneg (hStarNat_nonneg x.1) hprod_pos.le
  have hnn2 : 0 ≤ (hStarNat x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
    div_nonneg (hStarNat_nonneg x.2) hprod_pos.le
  have heq : (bouniakowskiDefect (x.1 * x.2) : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) =
      -(1 / 2 : ℝ) *
        ((hStarNat x.1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) +
          (hStarNat x.2 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) := by rw [hr]; ring
  rw [heq, norm_mul, Real.norm_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0),
    Real.norm_of_nonneg (add_nonneg hnn1 hnn2)]
  linarith

/-- **Subfamily limit `(7.12)` (odd squarefree `n ≡ 1 (mod 4)`, via `(7.5)`).**
Assuming Conjecture 7.3, `f(n) / n → 0` as `n → ∞` along odd squarefree positive integers
`n ≡ 1 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_sqfree_mod_four_eq_one_div (h : Conjecture7_3) :
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect n : ℝ) / (n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 1}) (nhds 0) := by
  have hev : ∀ᶠ n : ℕ in
      atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 1},
      (bouniakowskiDefect n : ℝ) / (n : ℝ) =
        -(1 / 2 : ℝ) *
          ((∑ d ∈ n.divisors.filter (fun d ↦ d % 4 = 3), (hStarNat d : ℝ)) / (n : ℝ)) := by
    rw [eventually_inf_principal]
    refine Filter.Eventually.of_forall fun n ⟨hn1, hodd, hsf, hn4⟩ ↦ ?_
    have hr := ratCast_eq ((h hn1 hodd hsf).1 hn4)
    push_cast at hr
    rw [hr]; ring
  rw [tendsto_congr' hev]
  have hsum : Tendsto (fun n : ℕ ↦
      (∑ d ∈ n.divisors.filter (fun d ↦ d % 4 = 3), (hStarNat d : ℝ)) / (n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 1}) (nhds 0) :=
    (tendsto_sum_hStarNat_divisors_filter_div_atTop (fun d ↦ d % 4 = 3)).mono_left inf_le_left
  simpa using hsum.const_mul (-(1 / 2 : ℝ))

/-! ### Subfamily Limits Supporting `(7.13)` (`f(n) / n → -1 / 8`) -/

/-- **Subfamily limit `(7.13)` (subfamily `2p` for primes `p ≡ 1 (mod 4)`, via `(4.3)(i)`).**
`f(2p) / (2p) → -1 / 8` as `p → ∞` along primes `p ≡ 1 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_two_mul_prime_mod_four_eq_one_div :
    Tendsto (fun p : ℕ ↦ (bouniakowskiDefect (2 * p) : ℝ) / ((2 * p : ℕ) : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 1}) (nhds (-1 / 8)) := by
  have hev : ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 1},
      (bouniakowskiDefect (2 * p) : ℝ) / ((2 * p : ℕ) : ℝ) = -1 / 8 := by
    rw [eventually_inf_principal]
    refine Filter.Eventually.of_forall fun p ⟨hp, hp4⟩ ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    have hr := ratCast_eq (bouniakowskiDefect_two_mul_prime_mod_four_eq_one hp4)
    push_cast at hr
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [hr, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hp0]; ring
  rw [tendsto_congr' hev]
  exact tendsto_const_nhds

/-- **Subfamily limit `(7.13)` (subfamily `2n` for squarefree products of primes `p ≡ 1 (mod 4)`,
via `(5.1a)(ii)`).** `f(2n) / (2n) → -1 / 8` as `n → ∞` along squarefree positive integers
whose prime divisors are all `≡ 1 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_two_mul_sqfree_prime_mod_four_eq_one_div :
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (2 * n) : ℝ) / ((2 * n : ℕ) : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1})
      (nhds (-1 / 8)) := by
  have hev : ∀ᶠ n : ℕ in
      atTop ⊓ Filter.principal {n : ℕ | Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1},
      (bouniakowskiDefect (2 * n) : ℝ) / ((2 * n : ℕ) : ℝ) = -1 / 8 := by
    rw [eventually_inf_principal]
    refine Filter.Eventually.of_forall fun n ⟨hsqf, hn1⟩ ↦ ?_
    have hr := ratCast_eq (bouniakowskiDefect_two_mul_of_squarefree_prime_mod_four_eq_one hsqf hn1)
    push_cast at hr
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsqf.ne_zero
    rw [hr, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn0]; ring
  rw [tendsto_congr' hev]
  exact tendsto_const_nhds

/-- **Subfamily limit `(7.13)` (subfamily `2p` for primes `p ≡ 3 (mod 4)`, via `(4.3)(ii)`).**
`f(2p) / (2p) → -1 / 8` as `p → ∞` along primes `p ≡ 3 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_two_mul_prime_div :
    Tendsto (fun p : ℕ ↦ (bouniakowskiDefect (2 * p) : ℝ) / ((2 * p : ℕ) : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3}) (nhds (-1 / 8)) := by
  have hev : ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3},
      (bouniakowskiDefect (2 * p) : ℝ) / ((2 * p : ℕ) : ℝ) =
        -1 / 8 - (1 / 4 : ℝ) * ((hStarNat p : ℝ) / (p : ℝ)) := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 5] with p hp5 ⟨hp_prime, hp4⟩
    have : Fact p.Prime := ⟨hp_prime⟩
    have : NeZero p := ⟨by omega⟩
    have hq := bouniakowskiDefect_two_mul_prime_mod_four_eq_three hp5 hp4
    have hh : (hStarNat p : ℝ) =
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℝ) := by
      rw [hStarNat_eq, hStar_of_ne_three (by omega)]; norm_cast
    have hr : (bouniakowskiDefect (2 * p) : ℝ) = -(p : ℝ) / 4 - (1 / 2 : ℝ) * (hStarNat p : ℝ) := by
      rw [hh]; have hc := congrArg (Rat.cast : ℚ → ℝ) hq; push_cast at hc; exact hc
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hr, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hp0]; ring
  rw [tendsto_congr' hev]
  have hcl : Tendsto (fun p : ℕ ↦ (hStarNat p : ℝ) / (p : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3}) (nhds 0) :=
    tendsto_hStarNat_div_atTop.mono_left inf_le_left
  simpa using tendsto_const_nhds.sub (hcl.const_mul (1 / 4 : ℝ))

/-! ### Subfamily Limits Supporting `(7.14)` (`f(n) / n → -1 / 4`) -/

/-- **Subfamily limit `(7.14)` (primes `p ≡ 3 (mod 4)`, via `(1.6)`).**
`f(p) / p → -1 / 4` as `p → ∞` along primes `p ≡ 3 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_prime_div :
    Tendsto (fun p : ℕ ↦ (bouniakowskiDefect p : ℝ) / (p : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3}) (nhds (-1 / 4)) := by
  have hev : ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3},
      (bouniakowskiDefect p : ℝ) / (p : ℝ) =
        -1 / 4 + (1 / 4 : ℝ) * (1 / (p : ℝ)) - (1 / 2 : ℝ) * ((hStarNat p : ℝ) / (p : ℝ)) := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 7] with p hp7 ⟨hp_prime, hp4⟩
    have : Fact p.Prime := ⟨hp_prime⟩
    have : NeZero p := ⟨by omega⟩
    have hq := bouniakowskiDefect_prime_mod_four_eq_three hp7 hp4
    have hh : (hStarNat p : ℝ) =
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℝ) := by
      rw [hStarNat_eq, hStar_of_ne_three (by omega)]; norm_cast
    have hr : (bouniakowskiDefect p : ℝ) =
        (1 / 4 : ℝ) * (1 - (p : ℝ) - 2 * (hStarNat p : ℝ)) := by
      rw [hh]; have hc := congrArg (Rat.cast : ℚ → ℝ) hq; push_cast at hc; exact hc
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hr]; field_simp [hp0]; ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun p : ℕ ↦ 1 / (p : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3}) (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.mono_left inf_le_left
  have hcl : Tendsto (fun p : ℕ ↦ (hStarNat p : ℝ) / (p : ℝ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % 4 = 3}) (nhds 0) :=
    tendsto_hStarNat_div_atTop.mono_left inf_le_left
  simpa using (tendsto_const_nhds.add (h1.const_mul (1 / 4 : ℝ))).sub (hcl.const_mul (1 / 2 : ℝ))

/-- **Subfamily limit `(7.14)` (odd prime powers for `p ≡ 3 (mod 4)`, via `(6.5)`).**
For every prime `p ≡ 3 (mod 4)`, `f(p^{2β+1}) / p^{2β+1} → -1 / 4` as `β → ∞`. -/
theorem tendsto_bouniakowskiDefect_prime_pow_odd_div_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    Tendsto (fun β : ℕ ↦ (bouniakowskiDefect (p ^ (2 * β + 1)) : ℝ) / ((p ^ (2 * β + 1) : ℕ) : ℝ))
      atTop (nhds (-1 / 4)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let a : ℝ := (2 / ((p : ℝ) - 1)) * (hStar p : ℝ)
  have heq : (fun β : ℕ ↦
      (bouniakowskiDefect (p ^ (2 * β + 1)) : ℝ) / ((p ^ (2 * β + 1) : ℕ) : ℝ)) =
      fun β : ℕ ↦ -1 / 4 - (1 / 4 : ℝ) *
        (a * (1 / (p : ℝ)) ^ β - (1 / (p : ℝ)) ^ (β + 1) -
          a * (1 / (p : ℝ)) ^ (2 * β + 1)) := by
    ext β
    have hr := ratCast_eq (bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_three hp4 β)
    push_cast at hr
    have hpb_ne : (p : ℝ) ^ β ≠ 0 := pow_ne_zero _ hp0
    have hp2b1 : (p : ℝ) ^ (2 * β + 1) = (p : ℝ) ^ β * (p : ℝ) ^ (β + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpb1 : (p : ℝ) ^ (β + 1) = (p : ℝ) * (p : ℝ) ^ β := by rw [pow_succ']
    rw [hr, Nat.cast_pow, one_div_pow, one_div_pow, one_div_pow, hp2b1, hpb1]
    dsimp [a]
    field_simp [hp0, hpb_ne]
    ring_nf
  rw [heq]
  have hpow : Tendsto (fun β : ℕ ↦ (1 / (p : ℝ)) ^ β) atTop (nhds 0) :=
    tendsto_inv_prime_pow_atTop
  have hpow1 : Tendsto (fun β : ℕ ↦ (1 / (p : ℝ)) ^ (β + 1)) atTop (nhds 0) :=
    hpow.comp (tendsto_add_atTop_nat 1)
  have hpow2 : Tendsto (fun β : ℕ ↦ (1 / (p : ℝ)) ^ (2 * β + 1)) atTop (nhds 0) :=
    tendsto_inv_prime_pow_two_mul_add_one_atTop
  simpa using
    tendsto_const_nhds.sub
      ((((hpow.const_mul a).sub hpow1).sub (hpow2.const_mul a)).const_mul (1 / 4 : ℝ))

/-- **Subfamily limit `(7.14)` (odd squarefree `n ≡ 3 (mod 4)`, via `(7.6)`).**
Assuming Conjecture 7.3, `f(n) / n → -1 / 4` as `n → ∞` along odd squarefree positive integers
`n ≡ 3 (mod 4)`. -/
theorem tendsto_bouniakowskiDefect_sqfree_mod_four_eq_three_div (h : Conjecture7_3) :
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect n : ℝ) / (n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 3})
      (nhds (-1 / 4)) := by
  have hev : ∀ᶠ n : ℕ in
      atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 3},
      (bouniakowskiDefect n : ℝ) / (n : ℝ) =
        -1 / 4 + (1 / 4 : ℝ) * (1 / (n : ℝ)) -
          (1 / 2 : ℝ) *
            ((∑ d ∈ n.divisors.filter (fun d ↦ d % 4 = 3), (hStarNat d : ℝ)) / (n : ℝ)) := by
    rw [eventually_inf_principal]
    refine Filter.Eventually.of_forall fun n ⟨hn1, hodd, hsf, hn4⟩ ↦ ?_
    have hr := ratCast_eq ((h hn1 hodd hsf).2 hn4)
    push_cast at hr
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hr]; field_simp [hn0]; ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 3}) (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.mono_left inf_le_left
  have hsum : Tendsto (fun n : ℕ ↦
      (∑ d ∈ n.divisors.filter (fun d ↦ d % 4 = 3), (hStarNat d : ℝ)) / (n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n ∧ n % 4 = 3}) (nhds 0) :=
    (tendsto_sum_hStarNat_divisors_filter_div_atTop (fun d ↦ d % 4 = 3)).mono_left inf_le_left
  simpa using
    (tendsto_const_nhds.add (h1.const_mul (1 / 4 : ℝ))).sub (hsum.const_mul (1 / 2 : ℝ))

end Papers.arxiv_2510_04387
